import CerbStopSites
import CerberusImpl
import CerbMem
import CerbCtypeInstances
import CerbCabsInstances
import CabsImport
import CoreParser
import Cabs_to_ail
import Cn_desugaring
import Implementation
import GenTyping
import Translation
import Core_run_aux
import CerbQuote
import Driver
import CerbND
import CerbEscape
-- the `--call` mode's entry (CerbCall.driveCall): `drive` started at a
-- designated function with injected arguments — a port-side harness
-- entry over the generated driver (see CerbCall.lean's header)
import CerbCall

set_option autoImplicit true

/-! The driver accepts Normal (the default), PNVI_ae_udi alone, or
inner_arg_temps alone. The selected set supplies both stdlib selection and
translation/calling convention; the latter mode takes loaded argument
values and allocates parameter objects in the callee, including main.
Run reports go to stderr; quotations carry the same set in their header.
Libc dumps must match the convention and pass the parameter-binder check.
`--call` and mixed switch sets are refused under inner_arg_temps. The active
upstream driver permits recursion into main (tray 64). See SUPPORTED.md
and the matched-mode lane, scripts/test_inner_arg_temps.sh. -/

/-! ## Core stdlib loading -/

/-- Convert a CoreParser.CoreFile from std.core into the tuple the
    desugarer expects: (ailnames, stdlib_fun_map, impl).

    Mirrors `load_core_stdlib` (backend/common/pipeline.ml:32-44) returning
    `Rstd (ailnames, std_funs)` from the StdMode core parser
    (core_parser.mly:1076-1080): the ailnames map is C-name → proxy symbol,
    built EXCLUSIVELY from `[ailname = "..."]` attributes on proc
    declarations (`register_ailname`, core_parser.mly:157-159, invoked only
    at Proc_decl symbolification :1037-1041) — 46 entries for the shipped
    std.core. Declaration names must NOT be keys: translation looks up the
    C identifier (e.g. "malloc", "__builtin_ffs") in this map and
    substitutes the proxy symbol at the call site
    (translation.lem:244-251); keying by declaration name both misses
    every C name AND mis-binds "printf" to the `builtin printf`
    declaration (std.core:283) instead of `printf_proxy` (std.core:289).

    The fun_map keeps ALL declarations (fun + proc + builtin), matching
    symbolify_std (core_parser.mly:1010-1046: Fun/Proc/BuiltinDecl entries).
    CoreParser.mkSym assigns hash-based IDs per string, so all calls to the
    same-named function end up with the same symbol — no renumbering. -/
def loadCoreStdlib (stdFile : CoreParser.CoreFile) :
    Fmap String sym × fun_map Unit :=
  let allDecls := stdFile.funs ++ stdFile.procs ++ stdFile.builtins
  -- Duplicate-key divergence (arc-5 audit 2, F4, documented-deliberate):
  -- Lem_Map.fromList is a foldl of fmapAdd, so on duplicate ailnames the
  -- LAST-in-file entry wins; OCaml's foldrM registration
  -- (core_parser.mly:135-137 + register_ailname :157-159) makes the
  -- FIRST-in-file entry win. std.core is ailname-duplicate-free
  -- (verified), so this is unreachable today — see the capture-site note
  -- in CoreParser.pCoreFileGo.
  let ailnames : Fmap String sym := Lem_Map.fromList stdFile.ailnames
  let funMap : fun_map Unit := Lem_Map.fromList allDecls
  (ailnames, funMap)

/-- Convert impl declarations from a CoreParser.CoreFile into an impl map. -/
def loadCoreImpl (implFile : CoreParser.CoreFile) : impl :=
  implFile.impls.foldl
    (fun acc (name, d) =>
      -- the name was validated against Implementation.impl_map when the
      -- `def <name>` / `fun <name>` declaration was parsed (CoreParser.pDefDecl
      -- and pFunDecl call pImplConstant on the lexeme — the mirror of scan_impl,
      -- which validates every `<…>` lexeme at the lexer; Z2-CP-08, pre-merge
      -- audit F2), so the error arm is unreachable here
      let ic := match CoreParser.pImplConstant name with
        | .ok ic => ic
        | .error e => failwithI (CerbStop.render (.invariant (CerbStopSites.coreImplKey s!"Main.loadCoreImpl: {e}")))
      fmapAddBy implementation_constant_compare ic d acc)
    fmapEmpty

/-! ## C-libc loading (`--libc`, arc-6 S1; the stitch reversed in zero-discrepancy Z3)

The oracle loads `runtime/libc/libc.co` — an OCaml-marshalled `core_dump`
record carrying main / calling_convention / tagDefs / globs / funs /
extern / funinfo (backend/common/pipeline.ml:621-630; reader
`read_core_object` :648-672) — as a LIBRARY, FIRST, before the user TUs
(backend/driver/main.ml:150-156: `core_libraries … @ files`, lib "c"
resolved at :54-77 to plain libc.co, i.e. Normal calling convention).

The Lean pipeline cannot read OCaml Marshal. Its libc artifact is split
in two (decision log D5; scripts/libc_prep.sh):

* BODIES (funs and globs, in file order) come from the PINNED text dump
  `tests/libc/libc.core` — the stock pretty-print of libc.co
  (`cerberus --nolibc --pp=core --pp_core_out=… libc.co`, S0 survey
  §a.1), i.e. the oracle's sequentialised+rewritten libc Core, parsed by
  CoreParser. This is ORACLE-PRODUCED INPUT in the cabs-json trust
  class: pinned and drift-checked fail-closed by libc_prep.sh.

* METADATA (extern, funinfo, tagDefs, calling convention) is NOT in the
  text dump: the stock pp omits extern/funinfo/main entirely
  (pp_extern_symmap and pp_funinfo are unreachable from the CLI,
  pp_core.ml:811-829 + pipeline.ml:536-549) and drops every tagDef whose
  definition site is an #include'd header (pp_cond, pp_core.ml:745-746,
  show_include=false — only `struct fl` survives in the dump). The
  metadata is reconstructed by frontending the SAME 12 libc source TUs
  (runtime/libc/dune:145-146, same order, same include flags) through
  our own desugar/typecheck/translate and linking them with the
  generated Core_linking — the very pipeline that produced libc.co's
  metadata on the OCaml side (extern: `translate_extern_map`,
  translation.lem:4505-4511; funinfo/tagDefs assembly:
  translation.lem:4521-4540; link merge: link_aux/link_extern,
  core_linking.lem:10-46,286-316). `--sequentialise --rewrite` (which
  the oracle's libc.co build additionally applies) are Core-to-Core BODY
  passes; they do not alter extern/funinfo/tagDefs, so the
  reconstruction is exact up to symbol identity.

* SYMBOL IDENTITY IS BEHAVIOUR (zero-discrepancy Z3, census row Z-28,
  detective RC-2): `Core_linking.merge_globs` (core_linking.lem:252-273)
  orders the linked globals by a topological sort whose tie-break is
  `Set_extra.choose` = `Pset.min_elt` (pset.ml:297) under
  `symbol_compare` — digest, then number (symbol.lem:157-160) — and
  `Driver.driver_globals` (driver.lem:1577-1584) allocates them in that
  order, so the (digest, number) of every libc global fixes every later
  address (`(long)&g` is a Defined value under PVI). The oracle's libc.co
  symbols carry the digest of their libc SOURCE file (`Cerb_fresh.set_digest`
  = `Digest.file`, pipeline.ml:181, at the dune build of libc.co) and the
  build's single-supply numbers. The metadata TUs here carry the same
  digests (their cabs-jsons record the oracle's `Digest.file` of the same
  sources — main.ml --cabs-json path) and numbers drawn by the same lem
  elaboration, i.e. order-isomorphic within a TU — so the METADATA
  symbols order exactly as the oracle's. CoreParser's dump symbols do not
  (name-interned: digest "", number = the name's hash — every libc global
  sorted before every program global, in hash order among themselves).

* THE STITCH therefore renames the DUMP onto the METADATA symbols
  (`CoreParser.renameFile`, two namespaces: ordinary identifiers and
  struct/union tags — `struct stat` and the function `stat` coexist):
  - tags by name (the headers' structs recur in every including TU: all
    same-name definitions must agree structurally, fail-closed, and the
    first in symbol order is the rename target — any structurally-equal
    one yields the same layout; every TU's own entry stays in tagDefs, as
    in libc.co);
  - functions by name (the DEFINITION's symbol where a name is declared
    in one TU and defined in another — __strtox/__strtoxd — because that
    is the symbol `link_extern` resolves calls to; checked against
    metaFile.extern's LK_normal/LK_tentative targets, fail-closed);
  - globals by POSITION: metaFile.globs is the metadata's own link order,
    the same `merge_globs` over the same keys and dependency edges as the
    oracle's libc.co link, so it must equal the dump's order (libc.co's
    globs, printed in order by pp_globs, pp_core.ml:832-841). Checked
    entry by entry — kind, ail ctype (tags by name), and name (named
    globals by name; the unnamed string-literal globals print as `a_<n>`
    with the oracle's number and have no name to join on, so position is
    their only join, which is why the whole-list agreement is
    load-bearing and any disagreement refuses the load).
  Unmapped names (locals, labels, std.core procs and proxies such as
  exit_proxy/vprintf_proxy — present in the metadata's funinfo because
  ailname substitution happens at elaboration, translation.lem:244-251)
  keep their CoreParser symbols, which ARE the std.core symbols.
  Same-named static functions in two TUs (`__procfdname`) are one
  name-interned body in the dump; the first metadata symbol in symbol
  order takes it (the other keeps its funinfo entry only).

Assembly mirrors `read_core_object` (pipeline.ml:655-663): stdlib/impl
come from the load context (:657-660), loop_attributes and
visible_objects_env are EMPTY (:661-663; empty visible_objects_env also
preserves safe_map_union's disjointness requirement at link,
core_linking.lem safe_map_union), and main = none — libc.co is a
main-less library; link_main tolerates it (core_linking.lem:50-57).
tagDefs/extern/funinfo are the linked metadata's own maps (the oracle's
libc.co carries exactly these, under exactly these symbols up to the
within-TU numbering offset).

Documented divergences from the oracle's in-memory libc file:
* ProcDecl return base types parse as BTy_unit (not printed by the pp,
  pp_core.ml:783-785) — unread for declaration-only symbols.
* Same-named static functions conflate to one body (name-hash
  interning); fail-closed structural checks make this observable-
  behavior-preserving for the pinned dump.
* Symbol NUMBERS are the Lean supply's, not libc.co's: equal up to a
  per-TU constant offset (the oracle's std.core parse and per-TU
  rewrite passes draw from the same counter), so every `symbol_compare`
  outcome agrees; the absolute number is printed only in `a_<n>` names
  of Illformed_program payloads (Z-04, EXC(a)).
-/

/-- symbolEqual (symbol.lem): digest+number, description ignored. -/
private def libcSymEq : sym → sym → Bool
  | Symbol d1 n1 _, Symbol d2 n2 _ => d1 == d2 && n1 == n2

/-- Source name used to join metadata globals and tags with the dump.
    Local SD_FunArgValue parameters now print with a numbered _fav suffix
    (upstream tray 65); they are not metadata globals and are not joined here.
    Unnamed symbols print as `a_<n>` and are never name-joined. -/
private def libcSymNameOpt : sym → Option String
  | Symbol _ _ (SD_Id s) | Symbol _ _ (SD_ObjectAddress s) | Symbol _ _ (SD_FunArgValue s) => some s
  | _ => none

private def libcSymName : sym → String
  | Symbol _ n sd =>
    match sd with
    | .SD_Id s | .SD_ObjectAddress s | .SD_FunArgValue s => s
    | .SD_None => s!"<SD_None sym {n}>"
    | _ => s!"<unnamed sym {n}>"

/-- The dump prints an unnamed symbol as `a_<n>` (pp_symbol.ml:33-34). -/
private def libcIsUnnamedName (s : String) : Bool :=
  s.startsWith "a_" && s.length > 2 && (s.drop 2).all Char.isDigit

private def identName : identifier → String
  | Identifier _ s => s

/-- Tag positions rekeyed BY NAME onto CoreParser's interning — the
    comparison frame in which two TUs' copies of one header struct (each
    referencing its own TU's tag symbols) are structurally equal. -/
private def libcByNameCtx : CoreParser.RenameCtx :=
  { onSym := id
    onTag := fun s => match libcSymNameOpt s with
      | some n => CoreParser.internSym n
      | none => s }

/-- Structural agreement for same-name tag definitions from different TUs
    (same headers ⇒ identical layouts). Member names, qualifiers and
    ctypes (tags by name) are compared; attributes/alignment are not
    (no_attributes/none throughout the libc headers). -/
private def libcMemberEq
    (m1 m2 : identifier × (attributes × Option alignment × qualifiers × ctype)) : Bool :=
  identName m1.1 == identName m2.1 &&
  qualifiersEqual m1.2.2.2.1 m2.2.2.2.1 &&
  ctypeEqual (CoreParser.renameCtype libcByNameCtx m1.2.2.2.2)
    (CoreParser.renameCtype libcByNameCtx m2.2.2.2.2)

private def libcTagDefEq : tag_definition → tag_definition → Bool
  | StructDef xs1 f1, StructDef xs2 f2 =>
    xs1.length == xs2.length &&
    (List.zip xs1 xs2).all (fun (a, b) => libcMemberEq a b) &&
    (match f1, f2 with
     | none, none => true
     | some (FlexibleArrayMember _ i1 q1 t1), some (FlexibleArrayMember _ i2 q2 t2) =>
       identName i1 == identName i2 && qualifiersEqual q1 q2 &&
       ctypeEqual (CoreParser.renameCtype libcByNameCtx t1) (CoreParser.renameCtype libcByNameCtx t2)
     | _, _ => false)
  | UnionDef xs1, UnionDef xs2 =>
    xs1.length == xs2.length &&
    (List.zip xs1 xs2).all (fun (a, b) => libcMemberEq a b)
  | _, _ => false

/-- Comparators the generated lem code keys these maps with (arc-6 S3: the
    Fmap representation captures the comparator at build time). sym-keyed
    maps: `symbol_compare` (the Ord0 sym instance every generated
    `Map.lookup`/`insert` on syms inlines). -/
private def libcSymMapCmp : sym → sym → LemOrdering := symbol_compare

/-- `map_from_assoc` mirror — backend/common/pipeline.ml:653-654:
    `List.fold_left (fun acc (k, v) -> Pmap.add k v acc) (Pmap.empty compare)`
    — a LEFT fold of `Pmap.add`, so on a duplicate key the later binding
    wins, as in the OCaml. The one assoc list built below (`funs`) is
    duplicate-free by construction (the find?-dedup), so the fold
    direction is unobservable here and the OCaml direction is mirrored
    regardless. -/
private def libcMapFromAssoc {α β : Type} (cmp : α → α → LemOrdering)
    (l : List (α × β)) : Fmap α β :=
  l.foldl (fun acc (k, v) => fmapAddBy cmp k v acc) fmapEmpty

/-! ## Helpers -/

/-- Offset of the first byte that does not start a well-formed UTF-8
    sequence (RFC 3629 shapes: no overlong 2-byte leads, no surrogates, at
    most U+10FFFF), or `none`. Diagnostic only: the accept/refuse decision is
    `String.fromUTF8?`'s. -/
def firstInvalidUtf8 (b : ByteArray) : Option Nat := Id.run do
  let mut i := 0
  while i < b.size do
    let c := b[i]!.toNat
    let n :=
      if c < 0x80 then 1
      else if 0xC2 ≤ c && c ≤ 0xDF then 2
      else if 0xE0 ≤ c && c ≤ 0xEF then 3
      else if 0xF0 ≤ c && c ≤ 0xF4 then 4
      else 0
    if n == 0 || i + n > b.size then return some i
    let c1 := b[i + 1]!.toNat
    if n ≥ 2 && (c1 &&& 0xC0) != 0x80 then return some i
    if n == 3 && ((c == 0xE0 && c1 < 0xA0) || (c == 0xED && c1 ≥ 0xA0)) then return some i
    if n == 4 && ((c == 0xF0 && c1 < 0x90) || (c == 0xF4 && c1 ≥ 0x90)) then return some i
    if n ≥ 3 && (b[i + 2]!.toNat &&& 0xC0) != 0x80 then return some i
    if n == 4 && (b[i + 3]!.toNat &&& 0xC0) != 0x80 then return some i
    i := i + n
  return none

/-- Driver admission failures use stderr and exit 2 before batch records. -/
def driverRefusal (boundary : CerbStop.Boundary) (item : Option String) (detail : String)
    (mover : CerbStop.NonemptyText) : CerbStop.Refusal :=
  CerbStopSites.refusal boundary item detail mover ⟨"CONTRACT.md §2/§3; VALIDATION.md", by decide⟩

/-- Bug-hunt BUG-6 and K-5 (2026-09-29; record
    `docs/2026-09-29_bug-hunt-fixes-record.md` §S3): decode a Cabs JSON
    document read as BYTES, and REFUSE (exit 2, attributed) when it is not
    UTF-8. The oracle's `--cabs-json` exporter writes the bytes ≥ 0x80 of a
    file name (the real path, a `#line` or an `#include` name,
    `backend/lean_export/cabs_json.ml:46` `Cerb_position.file`; the
    preprocessed file name `:49` `lexing_file` since 2026-10-16), of a
    `Loc_other` string (`:62`) and of the text fields (attribute-argument
    strings `:618`/`:620`, magic comments `:675`) raw, so such a document is
    not UTF-8, while the oracle's own run proceeds. Lean strings are
    sequences of Unicode scalar values, so the bridge cannot carry those
    bytes; `IO.FS.readFile` used to throw an uncaught exception here ("Tried
    to read file … containing non UTF-8 data", rc 1), loud but not
    attributed. String-literal fragments and character-constant bodies are
    byte-carriers (one code point per byte, `json_of_bytes`) and never reach
    this refusal. A class (c) refusal (VALIDATION §3(c)); mover: a
    byte-carrier encoding for the file-name, `Loc_other` and text fields. -/
def decodeCabsJson (label : String) (bytes : ByteArray) : IO String := do
  match String.fromUTF8? bytes with
  | some s => return s
  | none =>
    let (off, ctx) := match firstInvalidUtf8 bytes with
      | some i =>
        let lo := if i ≥ 40 then i - 40 else 0
        (s!"{i}", CerbEscape.bytes (bytes.extract lo (min bytes.size (i + 40))))
      | none => ("unknown", "")
    CerbStop.exitRefusals (driverRefusal .cabsJsonUtf8 (some label)
      s!"cerberus-lean: refused — non-UTF-8 Cabs JSON: {label} is not valid UTF-8 (first invalid byte at offset {off}, context \"{ctx}\"). The oracle's --cabs-json exporter copies the bytes ≥ 0x80 of a file name (the real path, a #line or an #include name), of a Loc_other string and of attribute-argument or magic-comment text into the JSON raw (backend/lean_export/cabs_json.ml:46/:49, :62, :618/:620, :675); this port's bridge cannot carry them, because Lean strings are sequences of Unicode scalar values (string-literal and character-constant bytes are byte-carriers and unaffected; see VALIDATION.md §3(c), bug hunt BUG-6/K-5)"
      ⟨"a lossless byte-carrying Cabs JSON bridge", by decide⟩)

/-- Read a Cabs JSON file as bytes and decode it (`decodeCabsJson`). -/
def readCabsJsonFile (path : String) : IO String := do
  decodeCabsJson path (← IO.FS.readBinFile path)

/-- Read all input files' contents. Multi-TU: one cabs-json per
    translation unit, in command-line order — mirroring the OCaml
    driver's `files` list (backend/driver/main.ml:153-156, the per-file
    frontend fold). `--stdin` remains single-TU. -/
def readInputs (args : List String) : IO (List String) := do
  match args with
  | ["--stdin"] => do
    -- read BYTES (bug-hunt BUG-6: a non-UTF-8 document is refused by
    -- decodeCabsJson, not thrown by a text read)
    let stdin ← IO.getStdin
    let mut buf := ByteArray.empty
    let mut done_ := false
    while !done_ do
      let chunk ← stdin.read 65536
      if chunk.isEmpty then done_ := true
      else buf := buf ++ chunk
    return [← decodeCabsJson "<stdin>" buf]
  | [] => throw (IO.Error.userError "usage: cerberus-lean [--batch] [--stdin | FILE.json ...]")
  | files =>
    if files.contains "--stdin" then
      throw (IO.Error.userError "--stdin cannot be combined with file arguments")
    else
      files.mapM readCabsJsonFile

def countDecls : List external_declaration → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | d :: ds =>
    let (funcs, decls, other) := countDecls ds
    match d with
    | .EDecl_func _ => (funcs + 1, decls, other)
    | .EDecl_decl _ => (funcs, decls + 1, other)
    | _ => (funcs, decls, other + 1)

def selfTest [CerberusImpl.ImplProfile] : IO Unit := do
  IO.println "cerberus-lean: loaded"
  match CerberusImpl.sizeof_ity (Signed Int_) with
  | some n => IO.println s!"  sizeof(int) = {n}"
  | none => IO.println "  sizeof(int) = unknown"
  -- the two readers (enum map, tag table): a literal non-enum type consults neither
  let maxInt := CerbMem.maxIval fmapEmpty fmapEmpty (Signed Int_)
  let (.IV _ maxN) := maxInt
  IO.println s!"  max(signed int) = {maxN}"
  let minInt := CerbMem.minIval fmapEmpty fmapEmpty (Signed Int_)
  let (.IV _ minN) := minInt
  IO.println s!"  min(signed int) = {minN}"
  let bytes := CerbMem.intToBytes true 42 4
  let byteStrs := bytes.map fun b => match b with
    | some v => toString v.toNat | none => "?"
  IO.println s!"  intToBytes(42, 4) = {byteStrs}"
  IO.println "  ready"

/-! ## Batch output (differential harness support)

Machine-parseable output mode matching the OCaml driver's `--batch` format
(`backend/common/driver_ocaml.ml`, `string_of_batch_output`), which is also
the format the prototype's `test_interp.sh` parses:

  Defined {value: "Specified(42)", stdout: "", stderr: "", blocked: "false"}
  Undefined {ub: "UB045a_division_by_zero", stderr: "", loc: "..."}
  Error {msg: "..."}

Multiple executions get `EXECUTION i:` header lines, like OCaml.
The `loc:` field is `CerbLocation.simpleLocation` (= `Cerb_location.
simple_location`, driver_ocaml.ml:113/127), the `stderr:` field of an
Undefined line is the KILLED state's accumulated stderr (batch_drive,
driver_ocaml.ml:173-181) and the stdout/stderr fields are `String.escaped`
(batchEscape) — all byte-for-byte with the oracle since the zero-discrepancy
arc (Z-03, Z-72, Z2-P-01; UB location is behaviour [USER 2026-09-03]).
Deviations from OCaml (hand-written latitude, documented):
  - Unspecified/OtherValue payloads print via the arc-10 S3 REAL mirrors of
    String_core.string_of_value (CerbPP.stringFromCore_value; residual
    divergences are enumerated in CerbPP.lean and stay "<...>"-bracketed)
  - the oracle also prints `Time spent: %f seconds` on the TOOL's stderr
    (main.ml:159-160) — not behaviour, not mirrored (zero-discrepancy
    Z2-P-08; every lane filters `^Time spent`)
  - non-UB frontend failures emit an `Error {msg: ...}` line on stdout
    (OCaml puts them on stderr only); fail-closed either way
  - runND returning zero executions emits `Error {msg: "cerberus-lean:
    runND returned no executions"}` + exit 1 where OCaml prints nothing and
    exits 0. DECLARED loud boundary — zero-discrepancy Z-73, RULED
    [USER 2026-09-03] Q8 = A (Q2-10 agreed as recommended): keep the fail-closed
    refusal (a silent exit 0 with no verdict is the fail-open shape the
    working practices ban); the oracle's silent success is an upstream
    question (tray candidate). The fuel arc's `runNDFuel` exhaustion leaf
    has the same shape and inherits this classification. Also declared in
    VALIDATION.md ("Known, LOUD limits of the Lean driver"). -/

/-- OCaml `String.escaped` = `Bytes.unsafe_escape` (the switch's
    `lib/ocaml/bytes.ml:170-212`), by BYTE class: `"` `\\` `\n` `\t` `\r` `\b`
    → the two-character short form; `' ' .. '~'` (32..126) verbatim; every
    other byte → `\ddd`, three DECIMAL digits (`48 + a/100`, `48 + (a/10)
    mod 10`, `48 + a mod 10`). The driver's io strings hold one Char per
    program BYTE (0..255), so the char code IS the byte; the result is pure
    ASCII, hence no UTF-8 re-encoding of bytes >= 0x80 can occur. Zero-
    discrepancy Z2-P-01: the previous subset passed control bytes raw,
    dropped `\b`, and re-encoded 0xC3 0xA9 as four UTF-8 bytes
    (tests/immaculate/libc/zd-z2p01-{stdout,stderr}_escape.c). -/
def batchEscape (s : String) : String :=
  CerbEscape.byteChars s

/-- Batch rendering of the final core value — mirrors OCaml's exit
    selection in batch_drive (driver_ocaml.ml:162-171) composed with
    string_of_batch_exit (driver_ocaml.ml:42-52), which re-wraps the exit
    and prints it with String_core.string_of_value (= Pp_core.pp_value):
    * Specified-integer: case_integer_value → `Specified n` →
      re-wrapped via Impl_mem.integer_ival n (provenance ERASED) →
      pp "Specified(<n>)" — hence the explicit branch here (a direct
      pp of the original value would leak provenance at debug ≥ 3).
    * everything else round-trips to pp_value of the value itself
      (Unspecified included: "Unspecified('<ctype>')", pp_core.ml:304-308). -/
def batchExitValue (v : value) : String :=
  match v with
  | Vloaded (LVspecified (OVinteger ival)) =>
    match eval_integer_value ival with
    | some n => s!"Specified({n})"
    | none => CerbPP.stringFromCore_value v  -- OtherValue arm (driver_ocaml.ml:167)
  | v => CerbPP.stringFromCore_value v

/-- Batch rendering of a driver error — mirrors driver_ocaml.ml:22-30
    (string_of_driver_error). The DErr_memory arm uses the lem-generated
    Show instance for mem_error (driver_ocaml.ml:25-26 calls
    `Mem_common.instance_Show_Show_Mem_common_mem_error_dict.show_method`;
    `Lem_Show.show0` is the same generated method here) so `Error {msg:}`
    lines agree textually with the oracle (arc-14 S1 F1: the previous
    hand-rolled "memory error" summaries were an undocumented divergence,
    visible on the G1 relational kill-paths).
    The DErr_core_run arm mirrors `Pp_errors.string_of_core_run_cause`
    (pp_errors.ml:499-509) text for text (zero-discrepancy Z2-P-05; the
    previous local `Illformed_program: …` renderings were an EXC(a)
    divergence, closed): the four constant strings, and `Unresolved_symbol`
    as `"unresolved symbol: " ^ Pp_ail.pp_id sym ^ " at " ^
    Cerb_location.location_to_string loc` — `pp_id` is
    `Pp_symbol.to_string_pretty` (pp_ail.ml:96; `CerbMem.ppSymbol` is its
    mirror) and `location_to_string` is `CerbLocation.stringFromLocation`.
    The embedded symbol NUMBER inside an Illformed_program payload differs
    by construction (the two supplies' absolute numbering — Z-04/tray 17,
    EXC(a) text). -/
def driverErrorBatchMsg : driver_error → String
  | .DErr_core_run cause =>
    match cause with
    | .Illformed_program s => s!"ill-formed program: `{s}'"        -- pp_errors.ml:500-501
    | .Found_empty_stack s => s!"found an empty stack: `{s}'"      -- :502-503
    | .Reached_end_of_proc => "reached the end of a procedure"     -- :504-505
    | .Unknown_impl => "unknown implementation constant"           -- :506-507
    | .Unresolved_symbol loc sym =>
      s!"unresolved symbol: {CerbMem.ppSymbol sym} at {CerbLocation.stringFromLocation loc}"  -- :508-509
  | .DErr_memory merr => Lem_Show.show0 merr    -- driver_ocaml.ml:25-26
  | .DErr_concurrency s => s!"Concurrency error: {s}"
  | .DErr_other s => s

/-! ## Elaborated-Core signature dump (`--pp-core`, arc-4 S4)

LIMITATION — SIGNATURE-LEVEL ONLY, deliberately. The Lean pipeline has no
real Core EXPRESSION pretty-printer (arc-10 S3 gave CerbPP real
value/ctype/mem-value printer mirrors, but the expression/statement
printers remain among its 25 enumerated placeholders and the generated
Pp.lean is a stub), and building one is explicitly out of scope for this slice
(charter S4: stage differential at whatever granularity is available
WITHOUT building a printer). So `--pp-core` emits a canonical
SIGNATURE-level dump of the translated Core file:

  tagdef struct <name> members=<m1,m2,...>
  tagdef union <name> members=<...>
  glob <name>                      (GlobalDef only — OCaml pp skips GlobalDecl)
  fun <name> arity=<n>
  proc <name> arity=<n>
  procdecl <name> arity=<n>
  builtin <name> arity=<n>

`scripts/test_elab.sh` extracts the same facts from OCaml
`cerberus --nolibc --pp core` output and diffs the two through
`canonicalize_ids.py`. Function/glob BODIES are NOT compared — a
body-level Core differential needs a Lean Core pretty-printer (recorded
as a next-arc item in the S4b scoreboard doc). -/

/-- Mirror of OCaml `Pp_symbol.to_string_pretty` at debug level ≤ 4
    (ocaml_frontend/pprinters/pp_symbol.ml:12-35), which is what
    `--pp core` uses for every symbol we dump. -/
def ppSymbolPretty : sym → String
  | Symbol _ n sd =>
    match sd with
    | .SD_Id str | .SD_ObjectAddress str => str
    | .SD_FunArgValue str => s!"{str}_fav{n}" -- fork pp_symbol remedy, tray 65
    | .SD_unnamed_tag _ => s!"__cerbty_unnamed_tag_{n}"
    | .SD_CN_Id str => str
    | _ => s!"a_{n}"

/-- Signature-level dump of the translated Core file (see module note
    above). Mirrors WHAT OCaml `pp_core.pp_file` prints (incl. appending
    a flexible array member as an ordinary member,
    pp_core.ml:755-760, and skipping GlobalDecl, pp_core.ml:832-841) but
    at declaration granularity only. -/
def ppCoreSignature (coreFile : file Unit) : IO Unit := do
  let identName : identifier → String
    | Identifier _ s => s
  for (s, (_loc, td)) in fmapElements coreFile.tagDefs do
    match td with
    | StructDef membrs flexOpt =>
      let names := membrs.map (fun (i, _) => identName i)
      let names := match flexOpt with
        | some (FlexibleArrayMember _ i _ _) => names ++ [identName i]
        | none => names
      IO.println s!"tagdef struct {ppSymbolPretty s} members={String.intercalate "," names}"
    | UnionDef membrs =>
      let names := membrs.map (fun (i, _) => identName i)
      IO.println s!"tagdef union {ppSymbolPretty s} members={String.intercalate "," names}"
  for (s, g) in coreFile.globs do
    match g with
    | GlobalDef _ _ => IO.println s!"glob {ppSymbolPretty s}"
    | GlobalDecl _ => pure ()   -- OCaml pp_globs prints nothing for these
  for (s, d) in fmapElements coreFile.funs do
    match d with
    | Fun _ params _ => IO.println s!"fun {ppSymbolPretty s} arity={params.length}"
    | Proc _ _ _ params _ => IO.println s!"proc {ppSymbolPretty s} arity={params.length}"
    | ProcDecl _ _ tys => IO.println s!"procdecl {ppSymbolPretty s} arity={tys.length}"
    | BuiltinDecl _ _ tys => IO.println s!"builtin {ppSymbolPretty s} arity={tys.length}"

/-! ## Pipeline -/

/-- OCaml `Filename.concat` (Unix, `stdlib/filename.ml`): `dir ^ file` when
    `dir` is empty or ends with `/`, otherwise `dir ^ "/" ^ file`. The
    oracle builds every runtime path with it (`util/cerb_runtime.ml:9`), and
    the library-location test compares those paths as STRINGS
    (pristine `util/cerb_location.ml:512-523`; the fork's `resolved_library_dirs` since
    quotation hygiene Q1), so the port builds them the same way. -/
def filenameConcat (dir file : String) : String :=
  if dir.isEmpty || dir.endsWith "/" then dir ++ file else dir ++ "/" ++ file

/-- The runtime a `--runtime DIR` / `CERB_INSTALL_PREFIX` prefix denotes:
    `util/cerb_runtime.ml:47` `prefix / "lib" / pkg / "runtime"` with
    `pkg = "cerberus-lib"` (`:3`); `in_runtime` then appends the path
    (`:76-84`; the source-root arm applies only to the OPAM fallback, `:44-49`,
    which this port does not mirror — see `resolveRuntime`). -/
def runtimeOfPrefix (pfx : String) : String :=
  filenameConcat (filenameConcat (filenameConcat pfx "lib") "cerberus-lib") "runtime"

/-- REFUSE (exit 2, attributed) — the runtime-resolution boundary. -/
def refuseRuntime (what : String) : IO α := do
  CerbStop.exitRefusals (driverRefusal .runtime none
    s!"cerberus-lean: refused — runtime: {what} (see VALIDATION.md, bug hunt BUG-2)"
    ⟨"provisioning the configured runtime library", by decide⟩)

/-- The runtime root `resolveRuntime` selects (before its existence check). -/
def resolveRuntimeRoot (cli : Option String) : IO String := do
  match cli with
  | some "" => refuseRuntime "--runtime was given an empty directory; the oracle would resolve `lib/cerberus-lib/runtime` against the working directory, which this port refuses to do"
  | some d => return runtimeOfPrefix d
  | none =>
    match ← IO.getEnv "CERB_INSTALL_PREFIX" with
    | some "" => refuseRuntime "CERB_INSTALL_PREFIX is set but empty; the oracle would resolve `lib/cerberus-lib/runtime` against the working directory, which this port refuses to do"
    | some d => return runtimeOfPrefix d
    | none =>
      refuseRuntime "no runtime given: pass --runtime DIR (runtime = DIR/lib/cerberus-lib/runtime, as the oracle's --runtime) or set CERB_INSTALL_PREFIX; the oracle's OPAM_SWITCH_PREFIX fallback is deliberately NOT mirrored (a shared switch's runtime can differ silently from the checkout's), and the working directory is never searched"

/-- Runtime resolution — mirror of `util/cerb_runtime.ml:38-56`
    `detect_runtime`, bug-hunt BUG-2 (2026-09-29; record
    `docs/2026-09-29_bug-hunt-fixes-record.md` §S2). The driver used to probe
    `runtime/libcore`, `../runtime/libcore` and `../../runtime/libcore`
    relative to the CURRENT DIRECTORY and load the first `std.core` found,
    unpinned: a different `std.core` in the working directory was used
    silently.
    - `--runtime DIR` (the oracle's `-r` / `--runtime DIR`, `backend/driver/main.ml:436-438`,
      stored in `Cerb_runtime.specified_runtime` at `:106`) has the highest
      priority: the `SPECIFIED` arm, runtime = `DIR/lib/cerberus-lib/runtime`.
    - otherwise the `CERB_INSTALL_PREFIX` environment variable: the `ENV_VAR`
      arm, the same construction.
    - DELIBERATE DIVERGENCE ([AGENT] choice in bug-hunt fixes S2, made under the
      operator's authorization to fix BUG-2, [USER 2026-09-29] agreed on
      every point and approved the fixes): the oracle's last arm, `OPAM` — the
      runtime of the switch in `OPAM_SWITCH_PREFIX`, or the build-tree source
      root found through `PATH` (`:21-30`) — is NOT mirrored. The run is
      REFUSED instead: a shared switch's runtime can differ silently from the
      runtime the oracle of a given checkout uses, which is the BUG-2 shape
      again.
    - DELIBERATE DIVERGENCE ([AGENT], same authorization, fail-closed): an EMPTY value (either
      source) is refused. The oracle would build the relative
      `lib/cerberus-lib/runtime`, i.e. resolve the runtime against the
      working directory, which is the lookup BUG-2 removed.
    Every harness passes the oracle's runtime: `scripts/common.sh` exports
    `CERB_INSTALL_PREFIX` = the prefix of its `--runtime=` oracle argument. -/
def resolveRuntime [CerbGlobal.Switches] (cli : Option String) : IO String := do
  let rt ← resolveRuntimeRoot cli
  -- pipeline.ml:36-37 (the oracle's own existence check at stdlib load):
  -- checked here, before any input is read, so a wrong runtime is named as such
  let stdCore := filenameConcat (filenameConcat rt "libcore") CerbDriverConfig.stdCoreName
  unless ← System.FilePath.pathExists stdCore do
    refuseRuntime s!"couldn't find the Core standard library file (looked at: `{stdCore}'); the runtime was resolved from {if cli.isSome then "--runtime" else "CERB_INSTALL_PREFIX"} as DIR/lib/cerberus-lib/runtime"
  return rt

/-- The runtime's three library directories, exactly as the oracle's
    `is_library_location` builds them (pristine `util/cerb_location.ml:514-517`, the fork's
    `resolved_library_dirs` resolving the same three:
    `Cerb_runtime.in_runtime "libc/include"`, `"libcore"`, `"libcore/impls"`). -/
def runtimeLibraryDirs (runtime : String) : List String :=
  ["libc/include", "libcore", "libcore/impls"].map (filenameConcat runtime)

/-- The import-time guard for `CerbLocation.isLibraryLocation`'s suffix test.
    Deliberate divergence [USER 2026-10-19]: retain the oracle's exact
    directory-membership rule (pristine `util/cerb_location.ml:512-523`), but compare
    resolved directories rather than their literal spellings. Thus `./`,
    absolute/relative aliases and symlinks to the same directory agree.
    Relative paths resolve from the importing process's working directory;
    stored source and lexing positions are never rewritten. A missing or
    foreign directory is refused (exit 2), not accepted by suffix alone.
    Since quotation hygiene Q1 (2026-10-26; [USER 2026-10-21] ruling B of the
    D5 re-review) the FORK ORACLE applies the same rule — suffix AND resolved
    membership, `util/cerb_location.ml` `is_library_location`, a fork-ahead
    delta over pristine's literal `<runtime-as-given>/lib/cerberus-lib/runtime/<dir>`
    key (upstream-tray draft 58 is the report) — so an absolute or `./` label
    under a relative --runtime, a relative or `./` label under an absolute one,
    a `#line` alias or a symlinked spelling, for `libcore` as much as
    `libc/include`, is library on BOTH engines and the served UB location is
    the same: `scripts/check_runtime_resolution.sh` pins fixture 001's
    classifiers agreeing and four `#line` plants (`./`, unprefixed, absolute,
    `libcore`) on which both engines report the call site `<11:10--11:23>`.
    The former declared divergence class (D2b/D5) no longer exists.
    Quotation preserves the labels and is unaffected. -/
def refuseLibraryLocations (runtime : String) (source : String) (files : Array String) : IO Unit := do
  let refuse {α : Type} (detail : String) : IO α := do
    CerbStop.exitRefusals (driverRefusal .libraryLocation (some source)
      s!"cerberus-lean: refused — library-location classification: {source}: {detail}. Canonical Core quotation convention: export metadata and run with --runtime=_build/install/default from the project root, or a directory with that fixed relative runtime link; preserve all stored labels (see VALIDATION.md, bug hunt BUG-3 and Core quotation D2b)"
      ⟨"exact resolved runtime-directory classification through the location seam", by decide⟩)
  let exact ← try
      (runtimeLibraryDirs runtime).mapM (fun path => do return (← IO.FS.realPath (.mk path)).toString)
    catch e => refuse s!"cannot resolve this run's runtime library directories: {e}"
  for f in files do
    if CerbLocation.isLibraryPathSuffix f then
      let directory ← try IO.FS.realPath (CerbLocation.dirname f)
        catch e => refuse s!"cannot resolve the source directory of `{f}`: {e}"
      unless exact.contains directory.toString do
        refuse s!"source location `{f}` resolves to directory `{directory}`, outside this run's resolved runtime library directories {exact}; exact membership is required, not a matching suffix"

/-- The canonical relative runtime spelling of the Core quotation convention
    (README "canonical Core quotation convention"; `scripts/libc_prep.sh --jsons`
    exports under it): `--runtime=_build/install/default`, from the project root
    or a consumer directory carrying that fixed relative runtime link. -/
def canonicalRuntimeSpelling : String := "_build/install/default"

/-- Quotation hygiene Q2 ([USER 2026-10-21] ruling C of the Core-quoting D5 re-review,
    `docs/2026-10-20_core-quote-d5-rereview.md` P3-1; record
    `docs/2026-10-26_quotation-hygiene-record.md`): with `--quote-core` or `--quote-libc`
    the driver REFUSES (boundary `runtime`, item `--runtime`, exit 2, empty stdout, no
    module written) unless the runtime was given on the command line in exactly the
    canonical spelling `canonicalRuntimeSpelling` — the VALUE `_build/install/default`
    in either command-line form, `--runtime=DIR` or `--runtime DIR` (both store the value;
    pre-merge review P3-2) — not an absolute or other alias, and not through
    `CERB_INSTALL_PREFIX` — AND every source AND lexing label of the inputs is portable
    (`refuseNonPortableLabels`). Before this a quotation under an absolute runtime, or of
    an input exported under one, succeeded with exit 0 and emitted machine-specific
    absolute labels into the literal (the re-review's probes: 86 and 568 of them) — a
    faithful quotation, but a non-portable artifact produced silently, a fail-open seam
    by the project's standard. The item is `--runtime` for both halves: the labels an
    input carries are the runtime spelling its export ran under. The refusal names the
    offending spelling. Witnesses: `scripts/check_runtime_resolution.sh` (an absolute
    `--runtime`, `CERB_INSTALL_PREFIX` alone, an input with an absolute label, the
    canonical control). -/
def refuseQuotationRuntime (cli : Option String) : IO Unit := do
  let refuse (what : String) : IO Unit :=
    CerbStop.exitRefusals (driverRefusal .runtime (some "--runtime")
      s!"cerberus-lean: refused — runtime: Core quotation (--quote-core/--quote-libc) requires the canonical relative runtime spelling --runtime={canonicalRuntimeSpelling} on the command line, from the project root or a directory carrying that fixed relative runtime link, so that every emitted label is portable; {what}. Canonical Core quotation convention (README; VALIDATION.md §3; quotation hygiene Q2)"
      ⟨"a quotation convention whose labels do not depend on the invocation's runtime spelling", by decide⟩)
  match cli with
  | some s => unless s == canonicalRuntimeSpelling do refuse s!"the given spelling is `{s}`"
  | none =>
    let env := (← IO.getEnv "CERB_INSTALL_PREFIX").getD ""
    refuse s!"the runtime came from CERB_INSTALL_PREFIX=`{env}`, not from --runtime"

/-- Whether a relative path's `..` components climb above the directory it starts from,
    read textually from left to right: a `..` steps up from the depth reached so far, `.` and
    empty components stay, every other component steps down. `a/../b` and cpp's
    `dir/./../other/h.h` for a header included as `"../other/h.h"` from `dir/` stay under
    it; `../x` and `a/../../x` climb above it. -/
def climbsAboveRoot (f : String) : Bool :=
  let step : Option Nat → String → Option Nat
    | none, _ => none
    | some d, ".." => if d == 0 then none else some (d - 1)
    | some d, "." => some d
    | some d, "" => some d
    | some d, _ => some (d + 1)
  ((f.splitOn "/").foldl step (some 0)).isNone

/-- A label is portable iff it is relative and stays under the project root: no leading
    `/`, and no `..` component that climbs above the root (`climbsAboveRoot`). cpp's
    `./`-prefixed spellings, `<built-in>`-style names and a `..` that stays under the root
    (a header included as `"../list/h.h"` from a sibling directory) pass; the label is
    emitted as cpp spelt it, never rewritten. Until 2026-12-08 every `..` component was
    refused, which refused those includes although their labels are relative and under the
    root ([USER 2026-12-08]; record `docs/2026-12-08_portable-label-dotdot-record.md`).
    `some why` names the defect. -/
def portableLabel (f : String) : Option String :=
  if f.startsWith "/" then some "an absolute path"
  else if climbsAboveRoot f then some "escapes the project root through a `..` component"
  else none

/-- The label half of `refuseQuotationRuntime`: every source file name (`files`,
    `CabsImport.positionFiles`) AND every lexing file name (`lexingFiles`,
    `CabsImport.positionLexingFiles`) of the imported Cabs positions of `source` (a user
    TU or a libc metadata TU) must be portable, else REFUSE naming the first offending
    label — source labels first, then lexing labels; each array is sorted, so "first" is
    deterministic. The quotation visitor emits both (`Pos.path` on the source and the
    lexing pair), so a literal is portable only if both are: an absolute source path
    renamed by `#line 1 "rel.c"` carries relative `file` labels and absolute
    `lexing_file` labels, which the first version of this check let through (pre-merge
    review P1-1, 2026-10-27). Called only when quoting. -/
def refuseNonPortableLabels (source : String) (files lexingFiles : Array String) : IO Unit := do
  let refuse (kind f why : String) : IO Unit :=
    CerbStop.exitRefusals (driverRefusal .runtime (some "--runtime")
      s!"cerberus-lean: refused — runtime: Core quotation (--quote-core/--quote-libc) requires portable source and lexing labels, but {source} carries the {kind} `{f}` ({why}); export the input from the project root with --runtime={canonicalRuntimeSpelling} (scripts/libc_prep.sh --jsons for the libc metadata) and a project-relative source path so that cpp emits project-relative labels. Canonical Core quotation convention (README; VALIDATION.md §3; quotation hygiene Q2)"
      ⟨"a quotation convention whose labels do not depend on the export's runtime spelling", by decide⟩)
  for f in files do
    if let some why := portableLabel f then refuse "label" f why
  for f in lexingFiles do
    if let some why := portableLabel f then refuse "lexing label" f why

/-- Bug-hunt BUG-4 (2026-09-29; record `docs/2026-09-29_bug-hunt-fixes-record.md`
    §S4): print a batch `Undefined` line with the `ub:` payload as BYTES. The
    oracle prints the field with `%s` and no escaping
    (`backend/common/driver_ocaml.ml:134-138`, `Printf.bprintf buf "Undefined
    {ub: \"%s\", stderr: \"%s\", loc: \"%s\"}"
    (Undefined.stringFromUndefined_behaviour ub) (String.escaped stderr)
    (Cerb_location.simple_location loc)`), so an `Invalid_format` payload — the
    only UB constructor carrying program data (`undefined.lem:530`, rendered
    `"Invalid_format[" ^ str ^ "]"` at `:1103` from the format string's bytes,
    `formatted.lem:845/859/874`) — reaches stdout as the format's raw bytes. In
    Lean those bytes are byte-carrier Chars (one per C byte, CabsImport
    `getByteStr`); `IO.println` UTF-8-encoded each carrier ≥ 0x80 as two bytes.
    Here every payload Char is written as the one byte it carries. The other
    fields are unchanged: `stderr` is already the `String.escaped` mirror
    (`CerbEscape.byteChars`, callers) and `loc` is the ASCII
    `simple_location` mirror. A payload Char above U+00FF has no OCaml
    counterpart (the producer's byte-domain invariant is broken): refused,
    exit 2, never re-encoded. -/
def validateUndefinedPayload (ub : String) : IO Unit := do
  for c in ub.toList do
    if c.toNat ≥ 256 then
      CerbStop.exitRefusals (driverRefusal .batchUbPayload none
        s!"cerberus-lean: refused — batch UB payload: the undefined-behaviour text holds U+{String.ofList (Nat.toDigits 16 c.toNat)}, outside the byte domain the oracle's byte string can hold (driver_ocaml.ml:134-138 prints the payload's bytes); the byte-carrier invariant of the model's strings is broken (see VALIDATION.md, bug hunt BUG-4)"
        ⟨"preservation of the UB payload byte-carrier invariant", by decide⟩)

def printUndefinedLine (ub : String) (stderr : String) (loc : String) : IO Unit := do
  validateUndefinedPayload ub
  let payload := ub.toList.foldl (fun bytes c => bytes.push c.toNat.toUInt8) ByteArray.empty
  let out ← IO.getStdout
  out.write ("Undefined {ub: \"".toUTF8 ++ payload ++ s!"\", stderr: \"{stderr}\", loc: \"{loc}\"}\n".toUTF8)

/-- Per-TU frontend: desugar → typecheck → translate, under the TU's own
    digest (set by the caller). Mirror of the OCaml per-file frontend
    (`c_frontend` pipeline.ml:180-247 + `c_frontend_and_elaboration`
    pipeline.ml:249-260), factored out of `runPipeline` for the multi-TU
    loop (arc-5 S2). Returns `.error exitCode` on a stage failure (the
    historical exit-code behavior of each failure branch is preserved:
    batch mode 1, human mode 0).

    EVALUATION ORDER: every pure stage call goes through
    `CerberusFresh.forceIO` — the stages read the per-TU digest global
    internally (Symbol.fresh → `digest ()`), and a plain pure `let` here
    would be let-SUNK past the NEXT TU's `setDigestIO`, stamping this
    TU's symbols with the wrong digest (see CerberusFresh.forceIO and
    test/Unit/FreshIntTest.lean testDigestGlobal). This is frontend-only:
    the run receives `runDigest tunits` as data and never reads the global. -/
def frontendTU [LemFuel] [CerberusImpl.ImplProfile] [CerbGlobal.Switches] (quiet : Bool) (supply : Nat) (addressSpaceTop : Int)
    (coreEvalStuff : Fmap String sym × fun_map Unit × impl)
    (ailnames : Fmap String sym) (stdFunMap : fun_map Unit) (coreImpl : impl)
    (tunit : translation_unit) : IO (Except UInt8 (file Unit × Nat)) := do
  let say (s : String) : IO Unit := unless quiet do IO.println s
  -- Desugar Cabs → AIL
  say "  desugaring Cabs → AIL..."
  let cnInit := empty_init
  -- Effect-retirement C1: `supply` is the pipeline's SINGLE fresh-symbol
  -- stream (S1 ruling) — threaded through desugar (incl. its const-expr
  -- mini-runs), elaboration, and back out to the caller.
  -- desugar/translate are reader-lifted since C1 (the reader_consumer
  -- mem-ops in their cones, mem.lem): the reader argument is the
  -- PHASE-APPROPRIATE tag table — EMPTY during desugar/typing/
  -- elaboration, mirroring the oracle's empty Tags global there
  -- (pipeline.ml:253 resets before translate; the union-arm asymmetry
  -- is GONE since the merge-base bump stage 1 M6c — the fork carries
  -- 736690a65's alignof line and CerbMem.offsetofIval passes the explicit
  -- map twice, so offsetof-union-member is MATCH; the empty reader value
  -- here is still the oracle's). The mini-run's own extent still sees the translated
  -- definitions via the reader_seed run_const_expr_driver.
  -- Program-data parameters E-A (2026-09-20): `enum_definitions` is the
  -- FIRST reader (sorted order: enum_definitions, tagDefs). At the desugar
  -- entry the map is EMPTY — every desugar-time read of it is seeded from
  -- the desugar state at its site (record §1, D3), exactly as the oracle's
  -- registry is filled as enums are registered; a miss here would be a
  -- seeding gap (loud: `Ocaml_implementation.typeof_enum: … was not registered`).
  -- Merge-base bump stage 1 (2026-10-29), upstream 334a1563b: the elaboration
  -- environment. Built as backend/common/pipeline.ml:726-737 `mk_elab_config`
  -- builds it, field by field through the model's own readers:
  --   calling_convention0 = if Switches.has_switch SW_inner_arg_temps then Inner_arg_callconv else Normal_callconv
  --   is_PNVI = Switches.is_PNVI (); is_CHERI = Switches.is_CHERI ()
  --   is_CN = String.equal (Cerb_global.backend_name ()) "Cn"
  --   strict_pointer_arith = Switches.has_strict_pointer_arith ()
  --   branching_on_unspec = if has_switch SW_branching_on_unspec_is_nd then Elab_ND else Elab_UB
  -- The last switch is never accepted here ([USER 2026-10-29] Q9: refused by
  -- `judgeSwitches` as an unknown name, R-PNVI-12), so the field is the constant
  -- `Elab_UB` — the value `mk_elab_config` computes with the switch absent.
  let elabConf : elab_config :=
    { calling_convention1 := CerbDriverConfig.callingConvention
      is_PNVI := CerbGlobal.is_PNVI ()
      is_CHERI := CerbGlobal.is_CHERI ()
      is_CN := CerbGlobal.backend_name () == "Cn"
      strict_pointer_arith := CerbGlobal.has_strict_pointer_arith ()
      branching_on_unspec := .Elab_UB }
  -- pipeline.ml:254 `let desug_conf = Cabs_to_ail_effect.{ elab_conf } in`
  let desugConf : desug_config := { elab_conf := elabConf }
  let desugRes ← (CerberusFresh.forceIO
    (fun () => desugar fmapEmpty fmapEmpty supply addressSpaceTop desugConf coreEvalStuff cnInit "main" tunit) : BaseIO _)
  match desugRes with
  | .Result (_, (mainSym, ailProg), supplyAfterDesugar) =>
    say s!"  desugaring succeeded!"
    say s!"    main symbol: {match mainSym with | some _ => "found" | none => "not found"}"
    say s!"    declarations: {List.length ailProg.declarations}"
    say s!"    function defs: {List.length ailProg.function_definitions}"
    say s!"    tag defs: {List.length ailProg.tag_definitions}"
    say s!"    enum defs: {List.length ailProg.enum_definitions}"
    -- The COMPLETE per-TU enum map from the sigma (D3): typing and
    -- elaboration receive what the oracle's registry holds after this TU's
    -- desugaring — the same GCC-rule decisions, as data.
    let enumDefs : Fmap sym integerType := Lem_Map.fromList ailProg.enum_definitions

    -- Step 2: Typecheck AIL (mirrors pipeline.ml:217-219); reader-lifted since
    -- E-A (its layout reads normalise through the enum map)
    say "  typechecking AIL..."
    let ailInput := (mainSym, ailProg)
    let tyRes ← (CerberusFresh.forceIO (fun () =>
      to_exception (fun (p : CerbLocation.Loc × typing_error) => (p.1, AIL_TYPING p.2))
        (annotate_program enumDefs fmapEmpty ailInput)) : BaseIO _)
    match tyRes with
    | .Exception (loc, cause) =>
      if quiet then
        -- OCaml parity: typing-level UB gets a batch Undefined line (main.ml runM)
        match cause with
        | .AIL_TYPING (.TError_UndefinedBehaviour ub) =>
          -- main.ml:173-177: `Undefined { ub; stderr= ""; loc }` through string_of_batch_output
          printUndefinedLine (stringFromUndefined_behaviour ub) "" (CerbLocation.simpleLocation loc)
        | _ =>
          IO.println s!"Error \{msg: \"typechecking failed at {CerbLocation.stringFromLocation loc}\"}"
        return .error 1
      else
        IO.println s!"  typechecking failed!"
        IO.println s!"    at: {CerbLocation.stringFromLocation loc}"
        return .error 0
    | .Result (typedProg, _annots) =>
      say s!"  typechecking succeeded!"
      -- Attribute carriage (2026-11-20, contract D19; docs/2026-11-20_attribute-preservation-record.md): the
      -- staged (non-batch) output lists every attribute of the typed Ail program, one `attribute: ` line each,
      -- from the Lem definition `show_attribute_carriage` (cabs_to_ail.lem) that the oracle prints under
      -- `--pp=ail --ast=ail` (backend/common/pipeline.ml, the Ail printing of `ail_typechecking`), so
      -- scripts/check_attribute_carriage.sh compares the two engines as text. An instrument: nothing reads it.
      for line in show_attribute_carriage typedProg.2 do
        say s!"  attribute: {line}"

      -- Step 3: Translate AIL → Core
      say "  translating AIL → Core..."
      -- C1: the per-TU CerbTags reset (pipeline.ml:253 mirror) is GONE —
      -- there is no global to reset; translate's reader argument below is
      -- the empty table, which IS the oracle's reset-then-elaborate state
      -- (documented divergence from the driver-level bookkeeping, mirror
      -- doctrine; the value-passing replaces the write scaffold).
      -- Mirror backend/common/pipeline.ml:275 `Translation.translate 0 core_stdlib elab_conf core_impl ailtau_prog`
      -- (the calling convention rides in `elabConf` since upstream 334a1563b).
      let (coreFile, supplyAfterTranslate) ← (CerberusFresh.forceIO (fun () =>
        translate enumDefs fmapEmpty supplyAfterDesugar (ailnames, stdFunMap) elabConf coreImpl typedProg) : BaseIO _)
      say s!"  translation succeeded!"
      say s!"    main: {match coreFile.main with | some _ => "found" | none => "not found"}"
      say s!"    funs: {List.length (fmapElements coreFile.funs)}"
      say s!"    globs: {List.length coreFile.globs}"
      return .ok (coreFile, supplyAfterTranslate)
  | .Exception (loc, cause) =>
    if quiet then
      -- OCaml parity (main.ml runM): desugar-level UB gets a batch Undefined line
      match cause with
      | .DESUGAR (.Desugar_UndefinedBehaviour ub) =>
        -- main.ml:166-170: `Undefined { ub; stderr= ""; loc }` through string_of_batch_output
        printUndefinedLine (stringFromUndefined_behaviour ub) "" (CerbLocation.simpleLocation loc)
      | _ =>
        IO.println s!"Error \{msg: \"desugaring failed at {CerbLocation.stringFromLocation loc}\"}"
      return .error 1
    else
      IO.println s!"  desugaring failed!"
      IO.println s!"    at: {CerbLocation.stringFromLocation loc}"
      -- Print cause details
      match cause with
      | .DESUGAR (.Desugar_ConstraintViolation _) => IO.println s!"    cause: DESUGAR ConstraintViolation"
      | .DESUGAR (.Desugar_UndefinedBehaviour ub) =>
        IO.println s!"    cause: DESUGAR UndefinedBehaviour: {stringFromUndefined_behaviour ub}"
      | .DESUGAR (.Desugar_MiscViolation _) => IO.println s!"    cause: DESUGAR MiscViolation"
      | .DESUGAR (.Desugar_NotYetSupported s) => IO.println s!"    cause: DESUGAR NotYetSupported: {s}"
      | .DESUGAR (.Desugar_NeverSupported s) => IO.println s!"    cause: DESUGAR NeverSupported: {s}"
      | .DESUGAR (.Desugar_agnosticFailure s) => IO.println s!"    cause: DESUGAR agnosticFailure: {s}"
      | .DESUGAR .Desugar_illtypedIntegerConstant => IO.println s!"    cause: DESUGAR illtypedIntegerConstant"
      | .DESUGAR (.Desugar_TODO s) => IO.println s!"    cause: DESUGAR TODO: {s}"
      | .DESUGAR _ => IO.println s!"    cause: DESUGAR (other)"
      | .AIL_TYPING _ => IO.println s!"    cause: AIL_TYPING"
      -- pp_errors.ml:47-49 string_of_extension_cause + :574-575 short_message (upstream c8c085d47)
      | .EXTENSION .EXT_GNUlabelAsValue => IO.println s!"    cause: EXTENSION use of GNU address-of-label extension (try --permissive)"
      | .CPP _ => IO.println s!"    cause: CPP"
      | _ => IO.println s!"    cause: (other)"
      return .error 0

/-- Recover the calling-convention distinction that the stock Core text dump
    omits. Translation.lem:4335-4340 gives every fixed C parameter either a raw
    pointer (Normal) or a loaded value (Inner_arg). Its variadic tail at
    :4476-4491 is a final list of (ctype, pointer) pairs in BOTH modes.
    Require a fixed parameter somewhere: an empty/parameterless dump cannot
    establish the pairing. This check precedes the symbol/metadata stitch;
    the oracle checks its retained tag in core_linking.lem:286-287. -/
def checkLibcCallingConvention (mode : calling_convention) (parsed : CoreParser.CoreFile) :
    Except String Unit := do
  let mut hasFixedParameter := false
  let modeName := match mode with
    | Normal_callconv => "Normal_callconv"
    | Inner_arg_callconv => "Inner_arg_callconv"
  for (s, decl) in parsed.procs do
    let params ← match decl with
      | Proc _ _ _ params _ =>
        let types := params.map Prod.snd
        -- Only definitions have the extra variadic carrier, and only at the end.
        match types.reverse with
        | BTy_list (BTy_tuple [BTy_ctype, BTy_object OTy_pointer]) :: fixed =>
          if fixed.isEmpty then
            throw s!"procedure {libcSymName s} has a variadic carrier without a fixed parameter"
          else pure fixed.reverse
        | _ => pure types
      | ProcDecl _ _ params => pure params
      | Fun _ _ _ | BuiltinDecl _ _ _ =>
        throw s!"non-procedure {libcSymName s} in the dump's procedure list"
    for ty in params do
      let paramMatches := match mode, ty with
        | Normal_callconv, BTy_object OTy_pointer => true
        | Inner_arg_callconv, BTy_loaded _ => true
        | _, _ => false
      unless paramMatches do
        throw s!"procedure {libcSymName s} has a fixed parameter incompatible with {modeName}"
      hasFixedParameter := true
  unless hasFixedParameter do
    throw "the dump has no fixed procedure parameter establishing its calling convention"

/-- Load and assemble the libc library Core file (see the module note at
    "C-libc loading" above). -/
def loadLibc [LemFuel] [CerberusImpl.ImplProfile] [CerbGlobal.Switches] (runtime : String) (quiet portableLabels : Bool) (supply0 : Nat) (addressSpaceTop : Int)
    (coreEvalStuff : Fmap String sym × fun_map Unit × impl)
    (ailnames : Fmap String sym) (stdFunMap : fun_map Unit) (coreImpl : impl)
    (libcCorePath : String) (libcTuJsons : List String) :
    IO (Except UInt8 (file Unit × Nat)) := do
  let say (s : String) : IO Unit := unless quiet do IO.println s
  let bail (msg : String) : IO (Except UInt8 (file Unit × Nat)) := do
    if quiet then IO.println s!"Error \{msg: \"libc load failed: {CerbEscape.text msg}\"}"
    else IO.println s!"  libc load failed: {msg}"
    return .error 1
  -- 1. Parse the pinned dump (bodies). The TU digest is the real MD5 of
  --    the pinned file (arc-5 per-TU digest machinery; CoreParser's
  --    interning is digest-independent, so this is provenance-recording).
  say s!"  loading libc bodies from {libcCorePath}..."
  let dumpContent ← IO.FS.readFile ⟨libcCorePath⟩
  let _ ← (CerberusFresh.setDigestIO (CerberusFresh.md5Hex dumpContent) : BaseIO Unit)
  let parsed ← match CoreParser.parseFile dumpContent with
    | .ok f => pure f
    | .error e => return (← bail s!"parsing {libcCorePath}: {e}")
  match CoreParser.checkParameterBinders parsed with
  | .error (proc, binder) =>
    -- Outcome protocol: a declared driver refusal is a REFUSAL envelope; boundary
    -- `libc` (library transport; design-v2 §10 amendment, quotation hygiene Q3,
    -- 2026-10-26 — until then `cli`/`--libc` as a stopgap), item = the refusal's code.
    CerbStop.exitRefusals (driverRefusal .libc (some "R-IAT-LIBC-SYMBOL-LOSS")
      s!"cerberus-lean: refused — --libc: R-IAT-LIBC-SYMBOL-LOSS: procedure {libcSymName proc} binds parameter name {libcSymName binder} again; the Core dump may have lost symbol identity (upstream tray 65)"
      ⟨"a lossless library transport (a numbered-symbol printer or a binary/JSON library format)", by decide⟩)
  | .ok () => pure ()
  say s!"    {parsed.procs.length} proc, {parsed.funs.length} fun, {parsed.globs.length} glob"
  -- 2. Frontend the 12 metadata TUs (same order as runtime/libc/dune's
  --    libc.co link; reverse-consed accumulator exactly as the OCaml
  --    driver fold, main.ml:153-156) and link them. Zero-discrepancy Z3
  --    (Z-28): each TU runs under the digest its cabs-json carries — the
  --    oracle's `Digest.file` of the libc SOURCE (main.ml --cabs-json path
  --    = pipeline.ml:181 c_frontend), i.e. the digest the same source's
  --    symbols carry inside libc.co (runtime/libc/dune:145-146 builds it
  --    from these sources through the same c_frontend).
  say s!"  loading libc metadata from {libcTuJsons.length} TUs..."
  let mut metaFiles : List (file Unit) := []
  let mut supply := supply0
  for j in libcTuJsons do
    let content ← readCabsJsonFile j
    let (digest, tunit) ← match CabsImport.parseJsonWithAllLabels content with
      | .ok (d, t, files, lexing) => do
        -- quotation hygiene Q2: when quoting, every metadata source AND lexing label
        -- must be portable (review P1-1); library classification reads source labels only
        if portableLabels then refuseNonPortableLabels s!"the libc metadata TU {j}" files lexing
        refuseLibraryLocations runtime s!"the libc metadata TU {j}" files
        pure (d, t)
      | .error e => return (← bail s!"cabs-json parse error in {j}: {e}")
    let _ ← (CerberusFresh.setDigestIO digest : BaseIO Unit)
    match ← frontendTU true supply addressSpaceTop coreEvalStuff ailnames stdFunMap coreImpl tunit with
    | .error _ => return (← bail s!"frontend failed for libc metadata TU {j}")
    | .ok (f, supply') => metaFiles := f :: metaFiles; supply := supply'
  let metaFile ← match link metaFiles with
    | .Result f => pure f
    | .Exception (_, _) => return (← bail "linking the libc metadata TUs failed")
  -- Do not silently install the metadata's convention over bodies from the
  -- other mode. The text dump has lost the tag that the oracle linker checks.
  match checkLibcCallingConvention metaFile.calling_convention0 parsed with
  | .error reason =>
    -- boundary `libc`, item the refusal's code (design-v2 §10 amendment, Q3 2026-10-26)
    CerbStop.exitRefusals (driverRefusal .libc (some "IncompatibleCallingConvention")
      s!"cerberus-lean: refused — --libc: IncompatibleCallingConvention: {reason}; dump {libcCorePath} cannot be stitched to these metadata TUs (core_linking.lem:286-287)"
      ⟨"a library dump of the run's calling convention", by decide⟩)
  | .ok () => pure ()
  -- 3. THE STITCH (module note): rename the dump onto the metadata
  --    symbols — tags by name, functions by name, globals by position —
  --    every join fail-closed.
  let stitched : Except String (CoreParser.CoreFile × List (sym × generic_globs Unit Unit)
      × Fmap sym (CerbLocation.Loc × tag_definition)
      × Fmap sym (CerbLocation.Loc × attributes × ctype × List (Option sym × ctype) × Bool × Bool)) := do
    -- (a) tags
    let mut tagMap : Std.HashMap String sym := {}
    let mut tagDefByName : Std.HashMap String tag_definition := {}
    for (s, (_, td)) in fmapElements metaFile.tagDefs do
      let name ← match libcSymNameOpt s with
        | some n => pure n
        | none => throw s!"libc metadata tag symbol without a printable name: {libcSymName s} (cannot name-join)"
      match tagDefByName[name]? with
      | none =>
        tagMap := tagMap.insert name s
        tagDefByName := tagDefByName.insert name td
      | some td' =>
        unless libcTagDefEq td' td do
          throw s!"libc metadata name-join collision with disagreeing content: tagDef '{name}'"
    -- (a') ONE tag symbol per name, on BOTH halves. The run-time
    --     compatibility check (`AilTypesAux.are_compatible`,
    --     ailTypesAux.lem:830-837, reached from every elaborated call through
    --     `PEare_compatible`, core_eval.lem:1090-1099) requires struct/union
    --     tag SYMBOLS to be equal; the oracle satisfies it because a call
    --     site is checked against the CALLER TU's own declaration entry of the
    --     callee (`cfunction` reads funinfo on the pointer's symbol,
    --     core_eval.lem:906, before the extern remap) — both sides carry that
    --     TU's tags. The dump's bodies cannot say which TU they came from, so
    --     their tag references join onto one representative per name; the
    --     metadata's funinfo ctypes, tagDefs (keys and members) and decl-globs
    --     ctypes are moved onto the SAME representative here, so the frame is
    --     consistent — the one-tag-per-name frame of the pre-Z3 loader, now
    --     under a real (digest, number) symbol. Same-name definitions were
    --     checked structurally equal in (a), so every collapsed tagDef is the
    --     same layout. Program↔libc calls are unaffected (the program's own
    --     declaration entry carries its own tags on both sides).
    let metaTagCtx : CoreParser.RenameCtx :=
      { onSym := id
        onTag := fun s => match libcSymNameOpt s with
          | some n => (tagMap[n]?).getD s
          | none => s }
    let mut tagDefs : List (sym × (CerbLocation.Loc × tag_definition)) := []
    for (s, (loc, td)) in fmapElements metaFile.tagDefs do
      let k := metaTagCtx.onTag s
      unless tagDefs.any (fun kv => libcSymEq kv.1 k) do
        tagDefs := tagDefs ++ [(k, (loc, CoreParser.renameTagDef metaTagCtx td))]
    let funinfo := (fmapElements metaFile.funinfo).map fun (s, (loc, attrs, ret, params, v, pr)) =>
      (s, (loc, attrs, CoreParser.renameCtype metaTagCtx ret,
        params.map (fun (n, t) => (n, CoreParser.renameCtype metaTagCtx t)), v, pr))
    -- (b) functions: the definition's symbol wins over declaration-only
    --     entries; among definitions the first in symbol order
    let mut funMap : Std.HashMap String (sym × Bool) := {}
    for (s, d) in fmapElements metaFile.funs do
      let name ← match libcSymNameOpt s with
        | some n => pure n
        | none => throw s!"libc metadata function symbol without a printable name: {libcSymName s} (cannot name-join)"
      let isDef := match d with
        | Proc _ _ _ _ _ | Fun _ _ _ => true
        | ProcDecl _ _ _ | BuiltinDecl _ _ _ => false
      match funMap[name]? with
      | none => funMap := funMap.insert name (s, isDef)
      | some (_, true) => pure ()
      | some (_, false) => if isDef then funMap := funMap.insert name (s, true)
    -- (c) globals, by position over the DEFINITIONS: the dump prints only
    --     GlobalDef entries (pp_globs skips GlobalDecl, pp_core.ml:840-841)
    --     while libc.co — and the linked metadata — also carry the
    --     declaration-only globals, which the driver skips at allocation
    --     (driver.lem:1581) but merge_globs still sorts. The metadata's list
    --     is therefore the libc file's globs (decls included, as in libc.co)
    --     and its GlobalDef subsequence must equal the dump's list.
    let metaDefs := metaFile.globs.filter fun (_, g) => match g with
      | GlobalDef _ _ => true
      | GlobalDecl _ => false
    unless parsed.globs.length == metaDefs.length do
      throw s!"libc stitch: the dump has {parsed.globs.length} global definitions but the linked metadata has {metaDefs.length} (of {metaFile.globs.length} entries) — the two link orders cannot be joined"
    let mut globMap : Std.HashMap String sym := {}
    for (ms, _) in metaFile.globs.filter (fun (_, g) => match g with | GlobalDecl _ => true | _ => false) do
      -- declaration-only entries: one per TU that declares a header
      -- extern (`extern FILE *const __stdout;` in every stdio.h includer),
      -- never in the dump. Bodies that mention the name join onto the
      -- DEFINITION's symbol when libc defines it (below, the definition
      -- overwrites); a name libc only declares joins onto the first
      -- declaration in symbol order — the oracle resolves it through the
      -- extern map to the same target either way.
      match libcSymNameOpt ms with
      | some n => unless globMap.contains n do globMap := globMap.insert n ms
      | none => throw s!"libc stitch: unnamed declaration-only global {libcSymName ms}"
    let mut defNames : Std.HashMap String Unit := {}
    let mut i := 0
    for ((ds, dg), (ms, mg)) in List.zip parsed.globs metaDefs do
      let dname := libcSymName ds
      let dcty := match dg with
        | GlobalDef (_, ct) _ => some ct
        | GlobalDecl _ => none
      let mcty := match mg with
        | GlobalDef (_, ct) _ => some ct
        | GlobalDecl _ => none
      match dcty, mcty with
      | some dct, some mct =>
        unless ctypeEqual (CoreParser.renameCtype libcByNameCtx dct)
            (CoreParser.renameCtype libcByNameCtx mct) do
          throw s!"libc stitch: global definition #{i} '{dname}': the dump's ail ctype differs from the metadata's"
      | _, _ => throw s!"libc stitch: global #{i} '{dname}' is a declaration in the dump (the pp never prints one)"
      match ms with
      | Symbol _ _ (SD_ObjectAddress n) | Symbol _ _ (SD_Id n) =>
        unless n == dname do
          throw s!"libc stitch: global definition #{i} is '{dname}' in the dump but '{n}' in the metadata — the two link orders disagree (the metadata's merge_globs order must equal libc.co's)"
      | Symbol _ n SD_None =>
        unless libcIsUnnamedName dname do
          throw s!"libc stitch: global definition #{i} is '{dname}' in the dump but the unnamed a_{n} in the metadata — the two link orders disagree"
      | _ => throw s!"libc stitch: global definition #{i} '{dname}': unexpected metadata symbol description {libcSymName ms}"
      if defNames.contains dname then
        throw s!"libc stitch: global '{dname}' is defined twice (a static in two TUs) — name-interning cannot keep the two apart"
      defNames := defNames.insert dname ()
      globMap := globMap.insert dname ms   -- a definition wins over its declarations
      i := i + 1
    -- (d) the linker's own resolution must agree with the joins
    for (ident, (_, lk)) in fmapElements metaFile.extern do
      let target := match lk with
        | LK_normal d | LK_tentative d => some d
        | LK_none => none
      match target with
      | none => pure ()
      | some d =>
        let name ← match libcSymNameOpt d with
          | some n => pure n
          | none => throw s!"libc stitch: extern '{identName ident}' resolves to an unnamed symbol"
        let joined := match globMap[name]? with
          | some s => some s
          | none => funMap[name]?.map Prod.fst
        match joined with
        | some s =>
          unless libcSymEq s d do
            throw s!"libc stitch: extern '{identName ident}' resolves to a symbol other than the stitched '{name}'"
        | none =>
          throw s!"libc stitch: extern '{identName ident}' resolves to '{name}', which the dump does not define"
    -- (e) rename
    let ctx : CoreParser.RenameCtx :=
      { onSym := fun s => match libcSymNameOpt s with
          | some n => match globMap[n]? with
            | some s' => s'
            | none => match funMap[n]? with
              | some (s', _) => s'
              | none => s
          | none => s
        onTag := fun s => match libcSymNameOpt s with
          | some n => (tagMap[n]?).getD s
          | none => s }
    let renamed := CoreParser.renameFile ctx parsed
    -- (f) the dump's surviving tagDefs (struct fl) must agree with the
    --     metadata's — fail-closed consistency between the two halves
    for (s, (_, td)) in renamed.tagDefs do
      match tagDefs.find? (fun kv => libcSymEq kv.1 s) with
      | none => throw s!"dump tagDef '{libcSymName s}' missing from metadata"
      | some (_, (_, td')) =>
        unless libcTagDefEq td td' do
          throw s!"dump tagDef '{libcSymName s}' disagrees with metadata"
    -- (g) the libc globs: the metadata's list (libc.co's order, decls
    --     included), each definition's body taken from the renamed dump
    --     under the now-shared symbol
    let mut globs : List (sym × generic_globs Unit Unit) := []
    for (ms, mg) in metaFile.globs do
      match mg with
      | GlobalDecl (bty, ct) => globs := globs ++ [(ms, GlobalDecl (bty, CoreParser.renameCtype metaTagCtx ct))]
      | GlobalDef _ _ =>
        match renamed.globs.find? (fun kv => libcSymEq kv.1 ms) with
        | some (_, g) => globs := globs ++ [(ms, g)]
        | none => throw s!"libc stitch: no dump body for global definition '{libcSymName ms}' after renaming"
    pure (renamed, globs, libcMapFromAssoc libcSymMapCmp tagDefs, libcMapFromAssoc libcSymMapCmp funinfo)
  let (renamed, globs, tagDefs, funinfo) ← match stitched with
    | .ok f => pure f
    | .error e => return (← bail e)
  -- 4. Fun map from the renamed dump. Proc definitions win over ProcDecl
  --    entries for the same symbol (the pp emits both for names declared
  --    in one TU and defined in another — __strtox/__strtoxd; only a
  --    Proc body satisfies call_proc, core_run.lem:46-51). Duplicate
  --    Proc definitions (static __procfdname in two TUs) keep the first.
  let mut funs : List (sym × generic_fun_map_decl Unit Unit) := []
  for (s, d) in renamed.funs ++ renamed.procs ++ renamed.builtins do
    match funs.find? (fun kv => libcSymEq kv.1 s) with
    | none => funs := funs ++ [(s, d)]
    | some (_, existing) =>
      match existing, d with
      | ProcDecl _ _ _, Proc _ _ _ _ _ =>
        funs := funs.map (fun kv => if libcSymEq kv.1 s then (kv.1, d) else kv)
      | _, _ => pure ()
  say s!"    metadata: {(fmapElements tagDefs).length} tagDefs, {(fmapElements metaFile.extern).length} extern, {(fmapElements funinfo).length} funinfo"
  -- 5. Assemble (read_core_object mirror, pipeline.ml:655-663).
  return .ok ({
    main := none
    calling_convention0 := metaFile.calling_convention0
    tagDefs := tagDefs
    -- program-data parameters E-A: the read_core_object mirror carries NO enum
    -- map (pipeline.ml:666 fills no registry for a .co input; record W2). The
    -- metadata TUs' own enum decisions are inert here: the dump's enum tags
    -- are library (`""`-digest) symbols the stitch never renames.
    enumDefs := fmapEmpty
    stdlib := stdFunMap
    impl0 := coreImpl
    globs := globs
    funs := libcMapFromAssoc libcSymMapCmp funs
    extern := metaFile.extern
    funinfo := funinfo
    loop_attributes1 := fmapEmpty
    visible_objects_env0 := fmapEmpty
  }, supply)


/-- Publish a fully rendered module by same-directory rename. A failed write
    leaves the destination untouched; scratch creation is exclusive. -/
private def writeQuoteModule (output source : String) : IO (Except String Unit) := do
  try
    let scratch : System.FilePath := output ++ ".cerb-quote-" ++ toString (← IO.monoNanosNow)
    IO.FS.createDir scratch
    try
      let temporary := scratch / "module.lean"
      IO.FS.writeFile temporary source
      IO.FS.rename temporary output
    finally
      IO.FS.removeDirAll scratch
    return .ok ()
  catch e =>
    return .error s!"output {output}: {e}"

/-- Run the pipeline over one or more translation units (multi-TU, arc-5
    S2). `tunits` carries (source digest, parsed Cabs) per TU in
    command-line order — the digest is the oracle's `Digest.file` the
    cabs-json carries (CabsImport.parseJson; zero-discrepancy Z3). Per TU: set the TU digest, then
    desugar→typecheck→translate (`frontendTU`); the resulting Core files
    are linked with the generated `Core_linking.link` exactly as the
    OCaml driver does (backend/driver/main.ml:278-281), tag definitions
    are taken from the LINKED file (main.ml:284-285), and execution
    proceeds as before. Single-TU behavior is byte-identical: the chatter
    order is preserved and `link [f]` folds over the empty tail,
    returning `f` unchanged (core_linking.lem:309-316).

    `batch` selects machine-parseable output (see above); `ppCore` stops
    after linking and dumps the signature-level Core summary (see
    `ppCoreSignature`); the default human-readable mode is unchanged (and
    keeps its historical exit-code behavior: 0 even on semantic stage
    failures). -/
def runPipeline [LemFuel] [CerberusImpl.ImplProfile] [CerbGlobal.Switches] (runtime : String) (batch : Bool) (ppCore : Bool)
    (firstTrace : Bool)
    -- the address-space top (address-space-bound slice, 2026-09-17): ONE value for
    -- both entry points — the desugarer's const-expr mini-run (via frontendTU →
    -- desugar) and the execution driver (initial_driver_state) — from `--address-space-top`
    (addressSpaceTop : Int)
    (callFn : Option (String × List Int)) (traceNodes : Bool)
    (libc : Option (String × List String))
    (quoteCore quoteLibc : Option String)
    (progArgs : List String)
    (tunits : List (String × translation_unit)) : IO UInt8 := do
  -- Quotation stops at the prepared execution value, with machine-shaped errors.
  let quoting := quoteCore.isSome || quoteLibc.isSome
  let quiet := batch || ppCore || quoting
  let quoteError (msg : String) : IO UInt8 := do
    IO.println s!"Error \{msg: \"Core quotation failed: {CerbEscape.text msg}\"}"
    return 1
  let say (s : String) : IO Unit := unless quiet do IO.println s
  -- Per-TU parse summary — kept ABOVE the stdlib load so single-TU chatter
  -- stays byte-identical to the pre-multi-TU driver
  for (_, tunit) in tunits do
    let (TUnit decls) := tunit
    let (funcs, declCount, other) := countDecls decls
    say s!"cerberus-lean: parsed {List.length decls} external declarations"
    say s!"  functions: {funcs}, declarations: {declCount}, other: {other}"

  -- Load core stdlib (once, before any TU digest is set — std.core symbols
  -- are interned with digest "" by CoreParser.mkSym, matching OCaml where
  -- the prelude parse happens before any Cerb_fresh.set_digest)
  say "  loading core stdlib..."
  -- Z-01: the library file is stamped with its path so that
  -- CerbLocation.isLibraryLocation holds for its nodes (pipeline.ml:29-35
  -- loads `Filename.concat (in_runtime "libcore") "std.core"`;
  -- core_parser.mly:1571 regions). Bug-hunt BUG-2 (2026-09-29): the path is
  -- built from the resolved runtime exactly as the oracle builds it, so the
  -- stamp is also the oracle's string (the exact library test holds).
  -- Mirror backend/common/pipeline.ml:34; the existence check uses this same selector.
  let stdCorePath := filenameConcat (filenameConcat runtime "libcore") CerbDriverConfig.stdCoreName
  -- pipeline.ml:36-37: the oracle reports a missing stdlib as an error
  unless ← System.FilePath.pathExists stdCorePath do
    refuseRuntime s!"couldn't find the Core standard library file (looked at: `{stdCorePath}'); the runtime was resolved from --runtime / CERB_INSTALL_PREFIX (DIR/lib/cerberus-lib/runtime)"
  let stdContent ← IO.FS.readFile stdCorePath
  let stdFile ← match CoreParser.parseLibraryFile stdCorePath stdContent with
    | .ok f => pure f
    | .error e => throw (IO.Error.userError s!"failed to parse {CerbDriverConfig.stdCoreName}: {e}")
  let allStdDecls := stdFile.funs ++ stdFile.procs ++ stdFile.builtins
  say s!"    raw: {stdFile.funs.length} fun, {stdFile.procs.length} proc, {stdFile.builtins.length} builtin = {allStdDecls.length} total"
  let (ailnames, stdFunMap) := loadCoreStdlib stdFile
  say s!"    ailnames: {List.length (fmapElements ailnames)} entries"
  say s!"    stdlib funs: {List.length (fmapElements stdFunMap)} entries"
  -- Cerberus fork (fix/stdio-exit-flush M1c, 2026-11-06; upstream-tray report 24; mirror of
  -- backend/driver/main.ml `prelude`, the `Pmap.remove "printf"` under `not nolibc`): with the C
  -- library linked (`--libc`), std.core's proxy for the identifier `printf` is withheld from the
  -- elaboration of the PROGRAM's translation units, so a `printf` call resolves by linking to the
  -- library's own `printf` (stdio.c), sequenced with the FILE buffer (C17 7.21.3) where the proxy
  -- wrote past it. The library's own twelve metadata TUs (`loadLibc`) keep the full map, as the
  -- oracle builds libc.co under --nolibc. The Cabs JSON carries no trace of the mode: both engines
  -- consume one translation unit and decide by their own linking.
  let userAilnames : Fmap String sym :=
    if libc.isSome then fmapDeleteBy defaultCompare "printf" ailnames else ailnames
  if libc.isSome then say "    ailnames: `printf` withheld for the program's TUs (libc mode: the library's own printf)"

  -- Load implementation file
  say "  loading implementation..."
  -- pipeline.ml:47 `Filename.concat (core_stdlib_path ()) ("impls/" ^ impl_name ^ ".impl")`
  -- under the same runtime tree (Z-01; BUG-2 as above)
  let implPath := filenameConcat (filenameConcat runtime "libcore") "impls/gcc_4.9.0_x86_64-apple-darwin10.8.0.impl"
  -- pipeline.ml:48-49: missing impl file is an error on the oracle too
  unless ← System.FilePath.pathExists implPath do
    refuseRuntime s!"couldn't find the implementation file (looked at: `{implPath}')"
  let implContent ← IO.FS.readFile implPath
  let implFile ← match CoreParser.parseLibraryFile implPath implContent with
    | .ok f => pure f
    | .error e => throw (IO.Error.userError s!"failed to parse impl file: {e}")
  let coreImpl := loadCoreImpl implFile
  say s!"    impl constants: {List.length (fmapElements coreImpl)} entries"

  -- Build the implementation
  say "  building implementation..."
  let coreEvalStuff : Fmap String sym × fun_map Unit × impl :=
    (ailnames, stdFunMap, coreImpl)

  -- Per-TU frontend fold — mirror of backend/driver/main.ml:153-156:
  --   except_foldlM (fun core_files (is_lib, file) ->
  --     frontend ... file core_std >>= fun core_file ->
  --     return (core_file::core_files)) [] ... files
  -- The accumulator is REVERSE-consed (first file ends up LAST) and is
  -- handed to Core_linking.link as-is — mirrored exactly here. Failures
  -- short-circuit in file order, like except_foldlM.
  --
  -- --libc: the libc library file is processed FIRST, before the user
  -- TUs, exactly as the OCaml driver folds `core_libraries … @ files`
  -- (main.ml:150-156) — so it ends up LAST in the reverse-consed list
  -- handed to Core_linking.link, mirroring the oracle's link order.
  let mut coreFiles : List (file Unit) := []
  let mut origins : List CerbQuote.Provenance := []
  let mut convertedLibc : Option (CerbQuote.Provenance × file core_run_annotation) := none
  -- Effect-retirement C1 (S1 ruling [USER 2026-08-31]): the ONE
  -- fresh-symbol stream, seeded here and threaded through every phase
  -- (per-TU desugar + const-expr mini-runs + elaboration) and into the
  -- run-init seed below — collisions impossible by construction; the
  -- former 2^20 desugar/ambient stratification is gone.
  let mut supply : Nat := 0
  match libc with
  | some (libcCore, libcTus) =>
    match ← loadLibc runtime quiet quoting supply addressSpaceTop coreEvalStuff ailnames stdFunMap coreImpl libcCore libcTus with
    | .error code => return code
    | .ok (libcFile, supply') =>
      let origin := CerbQuote.libcProvenance libcFile
      coreFiles := [libcFile]
      origins := [origin]
      if quoteLibc.isSome then convertedLibc := some (origin, convert_file libcFile)
      supply := supply'
  | none => pure ()
  for (digest, tunit) in tunits do
    -- Frontend-only per-TU digest; execution receives `runDigest tunits`.
    -- Before the TU's frontend stages — mirror of
    -- `Cerb_fresh.set_digest filename` at the top of the OCaml c_frontend
    -- (backend/common/pipeline.ml:181; ref cell util/cerb_fresh.ml:7-10).
    -- The digest is the ORACLE'S: `Digest.file` of the C source, carried
    -- by the cabs-json (main.ml --cabs-json path; CabsImport.parseJson,
    -- fail-closed) — zero-discrepancy Z3 (Z-28): symbol digests order the
    -- linked globals (merge_globs), so the value itself is behaviour in
    -- libc mode. (Until Z3 this hashed the cabs-json text, a different
    -- value under which every program global sorted after the libc's.)
    -- Placement note: OCaml sets the digest before its C PARSE; our Cabs
    -- deserialization already happened in main — harmless, Cabs carries
    -- no Symbol.sym, so no symbol is created before the set.
    -- BaseIO variant: a discarded pure call is dead-code-eliminated
    -- (CerbTags set/reset pattern, arc-4 S3b).
    let _ ← (CerberusFresh.setDigestIO digest : BaseIO Unit)
    match ← frontendTU quiet supply addressSpaceTop coreEvalStuff userAilnames stdFunMap coreImpl tunit with
    | .error code => return code
    | .ok (coreFile, supply') =>
      coreFiles := coreFile :: coreFiles
      origins := CerbQuote.translatedProvenance coreFile :: origins
      supply := supply'

  -- Link the translated Core files — main.ml:278-281:
  --   prelude >>= main >>= begin function
  --     | [] -> assert false | f::fs -> Core_linking.link (f::fs) end
  -- link = List.foldl (link_aux) over the reverse-consed list
  -- (core_linking.lem:309-316; extern-map merge by identifier with
  -- tentative-definition resolution, link_extern core_linking.lem:10-46).
  -- The run-time cross-TU call remap `core_extern =
  -- Core_linking.create_extern_symmap file` (core_linking.lem:319-328) is
  -- already live in the generated driver (driver.lem:1512).
  match link coreFiles with
  | .Exception (loc, cause) =>
    let msg := match cause with
      | CORE_LINKING (DuplicateExternalName (Identifier _ str)) =>
        s!"linking failed: duplicate external name: {str}"
      | CORE_LINKING DuplicateMain => "linking failed: duplicate main"
      | CORE_LINKING IncompatibleCallingConvention =>
        "linking failed: incompatible calling convention"
      | _ => "linking failed"
    if quiet then
      -- deviation note (as for other frontend failures): OCaml prints
      -- linking errors via Pp_errors on stderr only (main.ml runM
      -- Exception branch); we emit a batch Error line on stdout —
      -- fail-closed either way, exit 1 both sides
      IO.println s!"Error \{msg: \"{msg} at {CerbLocation.stringFromLocation loc}\"}"
      return 1
    else
      IO.println s!"  linking failed!"
      IO.println s!"    at: {CerbLocation.stringFromLocation loc}"
      IO.println s!"    cause: {msg}"
      return 0
  | .Result coreFile =>
    -- chatter only for a real multi-TU link: single-file human-mode
    -- output stays byte-identical to the pre-multi-TU driver
    if tunits.length != 1 then
      say s!"  linking succeeded! ({tunits.length} translation units)"
    -- C1: the driver-level tag bookkeeping (main.ml:284-285
    -- reset+set from the LINKED file) is GONE — the load→seed loop is
    -- closed: the value in hand (runFile.tagDefs below) seeds the
    -- execution directly (documented divergence from the OCaml driver's
    -- global writes, mirror doctrine).

    -- --pp-core: signature-level dump of the (linked) Core, then stop
    -- (no execution). See the ppCoreSignature module note for the
    -- granularity limitation.
    if ppCore then
      ppCoreSignature coreFile
      return 0

    -- Step 4: Prepare for execution (mirrors driver_ocaml.ml)
    say "  preparing for execution..."
    let runFile := convert_file coreFile
    if quoting then
      -- Render all requested values before publishing any module. In particular,
      -- a refusal in the final file cannot leave an earlier library output.
      let mut modules : List (String × String) := []
      if let some output := quoteLibc then
        let some (origin, library) := convertedLibc
          | return (← quoteError "libc: no converted library was loaded")
        let source ← match CerbQuote.moduleSource CerbGlobal.Switches.switches origin library with
          | .ok source => pure source
          | .error e => return (← quoteError s!"libc: {e.message}")
        modules := [(output, source)]
      if let some output := quoteCore then
        let origin ← match CerbQuote.linkedProvenance origins coreFile with
          | .ok origin => pure origin
          | .error e => return (← quoteError e.message)
        let source ← match CerbQuote.moduleSource CerbGlobal.Switches.switches origin runFile with
          | .ok source => pure source
          | .error e => return (← quoteError e.message)
        modules := modules ++ [(output, source)]
      for (output, source) in modules do
        match ← writeQuoteModule output source with
        | .ok () => pure ()
        | .error e => return (← quoteError e)
      return 0
    -- C1: CerbMem's struct/union layout reads receive runFile.tagDefs by
    -- VALUE (reader_consumer, mem.lem) — no global set is needed or
    -- possible.
    let fsState := CerbFS.fs_initial_state
    -- Entry shape (b), charter section 1.3: the supply-parameterized
    -- pure constructor — one draw (the run-init seed) from the stream.
    -- The address-space top is the run's parameter (the same value the
    -- desugarer was seeded with above).
    let (drSt, _supplyFinal) := initial_driver_state supply addressSpaceTop (runDigest tunits) runFile fsState
    say s!"  executing Core..."
    -- Reader seed: execution-slice entry — the linked table, passed as
    -- the value in hand (the load→seed loop is closed).
    -- --call: run the designated function on the injected argument
    -- values via CerbCall.driveCall (drive with the startup symbol
    -- resolved by name + the caller protocol for the parameters)
    -- instead of drive's main-startup path.
    -- argv — pipeline.ml:598,602: ("cmdname" :: args) both batch and
    -- non-batch; progArgs is the parsed --args list (empty without the
    -- flag, so the historical ["cmdname"] argv is byte-unchanged).
    let driverAction := match callFn with
      | none => drive runFile.enumDefs runFile.tagDefs false runFile ("cmdname" :: progArgs)
      | some (fname, argInts) =>
        CerbCall.driveCall runFile.enumDefs runFile.tagDefs (runDigest tunits) runFile fname
          (argInts.map CerbCall.intValue)
    -- --first (arc-5 S3): single-trace runner for programs whose exhaustive
    -- trace set is combinatorially large (libxml2-scale differentials);
    -- see CerbND.runND1 for the OCaml counterpart + divergence record.
    -- --trace-nodes (arc-7 S3): branch-0 single trace + ND-node labels on
    -- stdout (Step-coverage evidence instrument; see CerbND.runND1Trace).
    let (nodeLabels, execs) :=
      if traceNodes then
        CerbND.runND1Trace (fun (k : step_kind) => Lem_Show.show0 k)
          driverAction drSt
      else
        ([], if firstTrace then CerbND.runND1 driverAction drSt
             else CerbND.runND driverAction drSt)
    -- Admission is atomic with respect to final batch output: a later bad UB
    -- payload cannot leave earlier Defined/ModelFailure records on stdout.
    if batch then
      for (status, _, _) in execs do
        match status with
        | .Killed _ (.Undef0 _ (ub :: _)) =>
          validateUndefinedPayload (stringFromUndefined_behaviour ub)
        | _ => pure ()
    for l in nodeLabels do
      IO.println s!"NODE {l}"
    if batch then
      if execs.length == 0 then
        IO.println "Error {msg: \"cerberus-lean: runND returned no executions\"}"
        return 1
      let multiple := execs.length > 1
      let mut idx := 0
      for (status, _trace, _finalSt) in execs do
        if multiple then IO.println s!"EXECUTION {idx}:"
        match status with
        | .Active result =>
          IO.println s!"Defined \{value: \"{batchExitValue result.dres_core_value}\", stdout: \"{batchEscape result.dres_stdout}\", stderr: \"{batchEscape result.dres_stderr}\", blocked: \"{if result.dres_blocked then "true" else "false"}\"}"
        | .Killed st reason =>
          -- batch_drive (driver_ocaml.ml:173-181): every Killed arm carries
          -- `String.concat "" (Dlist.toList dr_st.core_state.io.stderr)` —
          -- the KILLED state's accumulated stderr; the plain batch printer
          -- renders it on the Undefined line only (:127 `String.escaped
          -- stderr`; the Error line :138 prints msg alone). Zero-discrepancy
          -- Z-72: this printed `stderr: ""` literally.
          let killedStderr := batchEscape
            (lemListFoldr String.append "" (toList st.core_state0.io.stderr))
          match reason with
          | .Undef0 _loc [] =>
            -- OCaml batch_drive parity: empty UB list is an Error
            IO.println "Error {msg: \"[empty UB, probably a cerberus BUG]\"}"
          | .Undef0 loc (ub :: _) =>
            -- OCaml batch_drive parity: first UB only; loc via simple_location (Z-03)
            printUndefinedLine (stringFromUndefined_behaviour ub) killedStderr (CerbLocation.simpleLocation loc)
          | .Error0 loc msg =>
            if loc == CerbFail.modelFailStopLoc then
              IO.println (CerbFail.batchRecord msg)
            else IO.println s!"Error \{msg: \"{msg}\"}"
          | .Other err =>
            IO.println s!"Error \{msg: \"{driverErrorBatchMsg err}\"}"
        idx := idx + 1
      -- Exit code per OCaml main.ml runM: single Defined → 0,
      -- single Undefined/Error → 1, multiple executions → 0.
      match execs with
      | [(.Active _, _, _)] => return 0
      | [(.Killed _ _, _, _)] => return 1
      | _ => return 0
    else
      IO.println s!"  executions: {execs.length}"
      for (status, _trace, _finalSt) in execs do
        match status with
        | .Active result =>
          IO.println s!"  result: Active"
          match result.dres_core_value with
          | Vloaded (LVspecified (OVinteger ival)) =>
            match eval_integer_value ival with
            | some n => IO.println s!"  return value: {n}"
            | none => IO.println s!"  return value: (could not evaluate)"
          | _ => IO.println s!"  return value: (non-integer)"
        | .Killed _st reason =>
          match reason with
          | .Undef0 loc ubs =>
            IO.println s!"  result: Killed (undefined behaviour)"
            IO.println s!"    at: {CerbLocation.stringFromLocation loc}"
            for ub in ubs do
              IO.println s!"    ub: {stringFromUndefined_behaviour ub}"
          | .Error0 loc msg =>
            IO.println s!"  result: Killed ({if loc == CerbFail.modelFailStopLoc then "model fail-stop" else "error"}: {msg})"
            IO.println s!"    at: {CerbLocation.stringFromLocation loc}"
          | .Other err =>
            match err with
            | .DErr_core_run cause =>
              let causeStr := match cause with
                | .Illformed_program s => s!"Illformed_program: {s}"
                | .Found_empty_stack s => s!"Found_empty_stack: {s}"
                | .Reached_end_of_proc => "Reached_end_of_proc"
                | .Unknown_impl => "Unknown_impl"
                | .Unresolved_symbol loc (Symbol _ n _) =>
                  s!"Unresolved_symbol: Symbol(_, {n}, _) at {CerbLocation.stringFromLocation loc}"
              IO.println s!"  result: Killed (core_run error: {causeStr})"
            | .DErr_memory merr =>
              match merr with
              | .MerrInternal s => IO.println s!"  result: Killed (memory internal: {s})"
              | .MerrOther s => IO.println s!"  result: Killed (memory other: {s})"
              | .MerrOutsideLifetime s => IO.println s!"  result: Killed (outside lifetime: {s})"
              | .MerrAccess _ _ => IO.println s!"  result: Killed (memory access error)"
              | _ => IO.println s!"  result: Killed (memory error)"
            | .DErr_concurrency s => IO.println s!"  result: Killed (concurrency: {s})"
            | .DErr_other s => IO.println s!"  result: Killed (other: {s})"
      return 0

/-! ## Entry point -/

/-- THE HARNESS DEFAULT FUEL (`--fuel N`, fuel-parameter arc 2026-09-04).
    Fuel is a PARAMETER of the semantics — the LemLib `[LemFuel]` instance
    every fuel'd function reads — instantiated exactly once, here, at the
    executable's entry ([USER 2026-09-03]: fuel is an execution parameter
    whose value does not matter to the semantics — 10^8 or any other value
    may be chosen when calling the interpreter — and defaults chosen in
    test suites and the like are fine). This is THE ONLY PLACE a fuel numeral
    may live in this repository: no generated module, seam, test or
    speclab file may carry one (`scripts/check_no_fuel_numerals.sh`, which
    allowlists exactly the definition line below and the `letI` that
    builds the instance in `main`). 10^8 is the former budget of the
    driver family (docs/2026-09-02_fuel-arc-design.md §4 sizing: past
    every gate lane's timeout, reachable only by measure.sh-scale probes);
    it is a harness choice, overridable per run, and no theorem depends
    on it. -/
def defaultFuel : Nat := 100000000  -- FUEL-DEFAULT (the one allowed fuel numeral)

/-- The default top of the address space — the concrete allocator's initial cursor
    (`CerbMem.initialMemState`, `MemState.lastAddress`), a PARAMETER of the semantics since
    the address-space-bound slice (2026-09-17; [USER 2026-09-16] ruled that the semantics be
    quantified over such bounds). Upstream's value (`memory/concrete/impl_mem.ml:508` before
    the slice; now `Driver_ocaml.address_space_top_default`), so matched mode is unchanged;
    overridable per run by `--address-space-top N`; the ONE address-space numeral the Lean
    text may carry (`scripts/check_no_fuel_numerals.sh`, the A-shapes). It enters the run at
    its TWO entry points — the desugarer (the const-expr mini-run's driver state) and the
    execution driver — from this one value. -/
def defaultAddressSpaceTop : Int := 0xFFFFFFFFFFFF  -- ADDRESS-SPACE-DEFAULT (the one allowed address-space numeral)

/-- The address-space top's DOMAIN (C4, pre-merge audit + the consumer's review, 2026-09-18): an
    address must fit an LP64 pointer, so `0 < top < 2^(8 · sizeof_pointer)` = `2^64` — derived from
    `CerberusImpl.sizeof_pointer = some 8` (ocaml_implementation.ml `DefaultImpl.sizeof_pointer =
    Some 8`, the fork oracle's converter derives the same bound), not a numeral of its own; a missing
    pointer size (`none`) makes the domain EMPTY — every top is refused (fail-closed). The consumer's
    invariant `MemWF.la_wf` needs `lastAddress ≤ 2^64` and `la_pos` positivity; consumer theorems
    quantify `∀ top` under this domain. -/
def addressSpaceLimit : Nat := match CerberusImpl.sizeof_pointer with
  | some bytes => 2 ^ (8 * bytes)
  | none => 0

/-- Zero-discrepancy Z-24/Z-25 (charter §2.3; [USER 2026-09-03] Q7: REFUSE,
    do not plumb): every `--`-prefixed token the positional parser does not
    accept is REFUSED — loud (exit 2) and feature-ATTRIBUTED (exception class
    (c): "a LOUD, feature-attributed refusal where the oracle answers is
    allowed; a different answer, or a silent absorption, never is"). It used
    to become a FILE NAME (`uncaught exception: no such file or directory …
    file: --switches=PNVI`, rc 1 — loud but not attributed; the same for
    `--concurrency` and for a KNOWN flag out of its canonical position,
    e.g. `--batch x.json --first`). -/
def refuseFlag (flag : String) : IO Unit := do
  let feature :=
    if flag == "--iso" then
      "the ISO switch set (switches.ml:144-151 `set_iso_switches`: strict_pointer_arith, strict_reads, zap_dead_pointers, strict_pointer_equality, strict_pointer_relationals, PNVI_ae_udi) is not supported — each of its switches is refused under --switches, and the oracle's rm_unspecs Core pass it enables (backend/common/pipeline.ml:579) has no Lean counterpart"
    else if flag == "--concurrency" then
      "concurrency is not supported by this port (the oracle's own --concurrency mode is non-functional at b9aeedcb4: `internal error: CONCURRENCY IS BROKEN`); matched mode runs atomics sequentially on both engines"
    else if flag == "--batch" || flag == "--pp-core" || flag == "--parse-core" || flag == "--first" then
      "known flag out of its canonical position (`--batch`, `--pp-core` or `--parse-core` must be argv[0]; `--first` must immediately follow `--batch`/`--pp-core`)"
    else
      "unknown flag; this port accepts only --batch | --pp-core | --parse-core (argv[0]), --first, --stdin, --quote-core <out.lean>, --quote-libc <out.lean>, --libc <core> --libc-tu <json>, --call <f> [--call-args <ints>], --args <str>, --trace-nodes, --fuel <N>, --address-space-top <N>, --runtime <DIR>, --switches PNVI_ae_udi | inner_arg_temps (each alone; every other switch set is refused)"
  CerbStop.exitRefusals (driverRefusal (if flag == "--concurrency" then .concurrency else if flag == "--iso" then .switches else .cli) (some flag)
    s!"cerberus-lean: refused — {flag}: {feature} (see VALIDATION.md, zero-discrepancy Z-24)"
    ⟨"implementation and validation of the requested command-line feature", by decide⟩)

/-- The refusal reason for ONE element of a REFUSED `--switches` value (PNVI arc S1,
    2026-10-05; S4, 2026-10-07; design docs/2026-10-04_pnvi-ae-udi-design.md §B.4.2, §D.3,
    §F.3, §F.4, §F.13). The names are the oracle's (`ocaml_frontend/switches.ml:60-102`
    `read_switch`). Two non-default whole sets are supported: `PNVI_ae_udi` alone
    and `inner_arg_temps` alone (`judgeSwitches`). Mixed sets and every other value
    are refused, each element with its own reason.
    The oracle is FAIL-OPEN on an unknown name (switches.ml:140-141: "failed to parse
    switch '…' --> ignoring." and the run proceeds without it); this port refuses
    (exception class (c), §F.4). -/
def switchRefusalReason (name : String) : String :=
  match name with
  | "PNVI_ae_udi" =>
    "PNVI-ae-udi (switches.ml:82-83, SW_PNVI `AE_UDI) is supported only as the WHOLE switch set, `--switches=PNVI_ae_udi` (the set validated against the oracle by scripts/test_pnvi.sh); this list names other elements too, so the set is refused"
  | "PNVI" | "PNVI_ae" =>
    "the PNVI-plain / PNVI-ae provenance variants (switches.ml:78-81) are not validated by any lane (their shared impl_mem.ml arms are mirrored, design §F.3, but only PNVI_ae_udi has a differential lane)"
  | "strict_pointer_arith" | "permissive_pointer_arith" =>
    "the pointer-arithmetic mode switch (switches.ml:62-65, SW_pointer_arith) is not supported: its impl_mem.ml arms are loud kills in CerbMem (seam-hygiene H2)"
  | "strict_reads" =>
    "strict reads (switches.ml:66-67) are not supported: CerbMem's arm is a loud kill, and the oracle's rm_unspecs Core pass (backend/common/pipeline.ml:579) has no Lean counterpart"
  | "forbid_nullptr_free" | "zap_dead_pointers" | "strict_pointer_equality" | "strict_pointer_relationals" | "zero_initialised" =>
    "this impl_mem.ml switch is not supported: its arm is a structured refusal in CerbMem (seam-hygiene H2)"
  | "inner_arg_temps" =>
    "inner_arg_temps (switches.ml:84-85) is supported only as the WHOLE switch set, `--switches=inner_arg_temps`; combinations, including PNVI_ae_udi, are not validated and are refused"
  | "permissive_printf" =>
    "permissive printf (switches.ml:86-87) is not validated by any lane"
  | "CHERI" =>
    "CHERI is the memory model of the separate cerberus-cheri executable (backend/driver/main.ml:134-137); this port has the concrete model only, and CerbGlobal.is_CHERI is a build constant"
  | "revoke_dead_pointers" | "cornucopia" | "at_magic_comments" | "magic_comment_char_dollar" | "copy_prop" =>
    "this upstream switch (switches.ml:92-101) has no counterpart in this port's lem model"
  | _ =>
    "unknown switch name — the oracle prints `failed to parse switch '…' --> ignoring.` and runs on without it (switches.ml:140-141, fail-open: alone, that is the DEFAULT semantics); this port refuses (design §G R20, R-PNVI-12)"

/-- The override class of a switch name (switches.ml:104-132 `pred`): two names of one
    class in one list make the oracle DROP the later one ("switch '…' would override a
    previous switch --> ignoring.", switches.ml:136-139, fail-open). -/
def switchClass (name : String) : String :=
  match name with
  | "strict_pointer_arith" | "permissive_pointer_arith" => "pointer_arith"
  | "PNVI" | "PNVI_ae" | "PNVI_ae_udi" => "PNVI"
  | "revoke_dead_pointers" | "cornucopia" => "revocation"
  | other => other

/-- The oracle's switch-name domain: the names `read_switch` maps to `Some _`
    (switches.ml:61-102). Any other name is "failed to parse" there (:140-141) — it never
    enters the list, so it can never be overridden nor override (PNVI arc S4 Part 1: a
    repeated UNKNOWN name used to be labelled "override" here; S1 review L5 item 2). -/
def knownSwitch (name : String) : Bool :=
  name ∈ ["strict_pointer_arith", "permissive_pointer_arith", "strict_reads",
    "forbid_nullptr_free", "zap_dead_pointers", "strict_pointer_equality",
    "strict_pointer_relationals", "PNVI", "PNVI_ae", "PNVI_ae_udi", "inner_arg_temps",
    "permissive_printf", "zero_initialised", "CHERI", "revoke_dead_pointers", "cornucopia",
    "at_magic_comments", "magic_comment_char_dollar", "copy_prop"]

/-- REFUSE a `--switches` value (`flag` is the argv text: `--switches=V` or
    `--switches V`): one line per element, each naming the element and its reason, then
    exit 2. Called for every value but the supported whole sets (`judgeSwitches`); an empty
    value too (cmdliner's `opt (list string)`, backend/driver/main.ml:589-591). The override class is recorded
    only for a KNOWN name, as the oracle's `set` does (switches.ml:134-141: an unknown name
    is "failed to parse" every time, never "would override"). -/
def refuseSwitches (flag value : String) : IO Unit := do
  let names := value.splitOn ","
  let mut seen : List String := []
  for n in names do
    let reason :=
      if n.isEmpty then "an empty switch name"
      else if knownSwitch n && seen.contains (switchClass n) then
        s!"{switchRefusalReason n}; ALSO it would override a previous switch of the same class in this list (the oracle prints `switch '…' would override a previous switch --> ignoring.` and drops it, switches.ml:136-139, fail-open; design §G R20, R-PNVI-11)"
      else switchRefusalReason n
    IO.eprintln (CerbStop.render (.refusal (driverRefusal .switches (some n)
      s!"cerberus-lean: refused — {flag}: this semantics switch set is not supported (supported whole sets are `--switches=PNVI_ae_udi` and `--switches=inner_arg_temps`) — `{n}`: {reason} (see CONTRACT.md §2/§3 and VALIDATION.md, semantics switches)"
      ⟨"implementation and validation of this complete switch set", by decide⟩)))
    if knownSwitch n then seen := seen ++ [switchClass n]
  IO.Process.exit 2

/-- Judge a `--switches` value (PNVI arc S4, 2026-10-07; design §D.3, §E S4, §F.3, §F.4):
    the supported non-default sets are `PNVI_ae_udi` alone and `inner_arg_temps` alone,
    in either the `=` or space form. They become `[.PNVI .AE_UDI]` and
    `[.inner_arg_temps]`, respectively, in the run's `CerbGlobal.Switches`.
    Anything else is refused by `refuseSwitches`, each element with its reason:
    another switch name, plain PNVI / PNVI_ae (§F.3), a mixed list, an override
    (R-PNVI-11), an unknown name (R-PNVI-12), the empty value. The oracle accepts many of
    these and ignores some silently (§C.5); the refusals are class (c). -/
def judgeSwitches (flag value : String) : IO (List CerbGlobal.CerbSwitch) := do
  if value == "PNVI_ae_udi" then return [.PNVI .AE_UDI]
  if value == "inner_arg_temps" then return [.inner_arg_temps]
  refuseSwitches flag value
  -- refuseSwitches exits 2; falling through would be an internal error (fail-closed)
  CerbStop.exitInvariant (CerbStopSites.invariant ⟨"Main.judgeSwitches", by decide⟩
    "refuseSwitches returned"
    ⟨"Main.refuseSwitches must terminate after emitting every refused element", by decide⟩)

/-- `--switches` given to `--parse-core` (S1 review L5 item 1): the value is judged by
    the switch parser itself (its own per-element refusal), never the generic
    "unknown flag" text; the supported set is refused HERE because the Core text parser
    runs no semantics, so a switch set would be silently ignored. `tok` is the
    `--switches…` token, `next?` the following argv word (the value of the space form). -/
def refuseSwitchesParseCore (tok : String) (next? : Option String) : IO Unit := do
  let (flag, value) ← if tok.startsWith "--switches=" then
      pure (tok, (tok.drop "--switches=".length).toString)
    else match next? with
      | some v => pure (s!"--switches {v}", v)
      | none => do
        IO.eprintln "cerberus-lean: --switches requires an argument"
        IO.Process.exit 1
  let _ ← judgeSwitches flag value
  CerbStop.exitRefusals (driverRefusal .switches (some value)
    s!"cerberus-lean: refused — {flag}: --parse-core runs only the Core text parser, which reads no switch set; the switch would be silently ignored (see CONTRACT.md §2)"
    ⟨"a semantics execution mode which consumes the switch set", by decide⟩)

/-- The usage text of `--help` (2026-11-25). A description for a reader, not a contract: the
    accepted command line is what the parser below accepts and `refuseFlag` refuses, and
    lean_frontend/CONTRACT.md states what is supported. Kept free of numerals on purpose
    (the fuel and address-space defaults are named, not repeated). -/
def usageText : String :=
"cerberus-lean: the Lean port of the Cerberus C semantics (driver)

The input is Cabs JSON, the parsed C that the OCaml driver exports:
  cerberus --runtime=DIR --cabs-json file.c > file.json
To run a C file through both engines in one step, use scripts/run_c.sh in the repository.

usage:
  cerberus-lean --batch [--first] [OPTIONS] FILE.json [FILE.json ...]
        run; print one verdict line per execution (every execution, or one with --first)
  cerberus-lean --pp-core [--first] [OPTIONS] FILE.json [FILE.json ...]
        print the elaborated Core signature, do not run
  cerberus-lean [OPTIONS] FILE.json [FILE.json ...]
        run and print a human-readable report (the lanes use --batch)
  cerberus-lean --parse-core FILE.core [FILE.core ...]
        parse Core text files
  cerberus-lean
        with no argument: a small self-test
  cerberus-lean --help | -h
        this text; only as the sole argument

A mode flag, when given, is the first argument, and --first directly follows --batch or
--pp-core. --stdin reads one input from standard input in place of a file; do not combine it
with files. An argument that does not start with two dashes is read as a file name, and an
option takes the next argument as its value whatever that argument is.

options:
  --runtime DIR             the installed runtime (DIR/lib/cerberus-lib/runtime); otherwise the
                            CERB_INSTALL_PREFIX environment variable; there is no default
  --libc CORE --libc-tu J   run with the C library: the pinned libc Core text and each of its
                            metadata JSON files (scripts/libc_prep.sh --jsons), given together
  --impl-profile NAME       implementation profile: default (signed plain char) or hafnium
  --switches NAME           PNVI_ae_udi or inner_arg_temps, each alone; every other set is refused
  --fuel N                  step budget, a positive number (the driver has a default)
  --address-space-top N     top of the address space (the driver has upstream's default)
  --args STR                the program's command-line arguments
  --call F [--call-args I]  call the function F with integer arguments, in place of main
  --quote-core OUT.lean     write the elaborated Core as a Lean module; --quote-libc OUT.lean
                            does the same for the C library alone. Both have further
                            requirements on the other arguments: lean_frontend/README.md
  --trace-nodes             print nondeterminism tree nodes

environment:
  LEAN_ABORT_ON_PANIC       must be set (any value) for every invocation except this help:
                            without it an internal failure would print and continue with a
                            default value, so the driver refuses to start

An unknown flag, a known flag out of position and an unsupported feature are refused with a
structured message; a command line with no input, or with its last option missing a value, ends
with a usage or error line. In these cases the exit status is not zero and nothing has been run.
Documentation: lean_frontend/README.md (build and first run), CONTRACT.md (what is supported),
VALIDATION.md (why to trust it).
"

def main (args : List String) : IO Unit := do
  -- `--help` / `-h` as the SOLE argument (2026-11-25): print the usage text, exit 0. Tested
  -- before everything else, the LEAN_ABORT_ON_PANIC refusal included: printing the usage runs
  -- no semantics, so there is nothing for a panic to corrupt. In any other position `--help`
  -- is an unknown flag, refused as before.
  if args == ["--help"] || args == ["-h"] then
    IO.print usageText
    IO.Process.exit 0
  -- Zero-discrepancy Z2-FL-03 (Z2 audit @ 9e86fe67c; fail-closed hygiene):
  -- a Lean `panic!` — this port's fail-stop mirror of every OCaml
  -- failwith/assert/uncaught exception (CerbFloat.truncToInt, CerbMem.killM
  -- and casePtrval, CerbUtils builtins, CerbDecode, LemLib.failwithI) —
  -- PRINTS and CONTINUES with `default` unless the runtime aborts: without
  -- LEAN_ABORT_ON_PANIC, `(int)NaN` printed `Defined {value: "Specified(0)",
  -- …}` exit 0 where the oracle is an uncaught Z.Overflow, exit 125 — a
  -- crash-to-VALUE conversion, the banned fail-open shape. The runtime tests
  -- PRESENCE of the variable (measured: "1", "0" and "" all abort; unset
  -- continues). Every harness sets it (scripts/common.sh run_cerberus_lean;
  -- LEAN_ABORT_ON_PANIC=1 at each direct invocation) — refuse otherwise.
  match ← IO.getEnv "LEAN_ABORT_ON_PANIC" with
  | some _ => pure ()
  | none =>
    CerbStop.exitRefusals (driverRefusal .abortFlag (some "LEAN_ABORT_ON_PANIC")
      "cerberus-lean: refused — LEAN_ABORT_ON_PANIC is not set: a Lean panic! (this port's fail-stop mirror of every OCaml failwith/assert/uncaught exception) would print and then CONTINUE with a default value, converting a crash into a verdict; set LEAN_ABORT_ON_PANIC=1 (every harness does: scripts/common.sh run_cerberus_lean; see VALIDATION.md, zero-discrepancy Z2-FL-03)"
      ⟨"setting LEAN_ABORT_ON_PANIC in the launching environment", by decide⟩)
  -- CLI ORDER CONTRACT (sem:N7, arc-14 S1 F6; zero-discrepancy Z-24): this
  -- is a POSITIONAL flag parser (not cmdliner like the oracle). The
  -- contract: `--batch` or `--pp-core` must be argv[0]; `--first` must
  -- immediately follow it; `--parse-core` is matched against the raw args
  -- head. Any other `--`-prefixed token — an unknown flag, an oracle flag
  -- this port does not support, or a KNOWN flag out of position — is
  -- REFUSED by `refuseFlag` (loud, attributed, exit 2); it used to be
  -- silently treated as a filename. `--stdin` is the one `--` positional.
  -- --batch: machine-parseable output for the differential harness
  -- --pp-core: signature-level elaborated-Core dump (test_elab.sh)
  let batchMode := args.head? == some "--batch"
  let ppCoreMode := args.head? == some "--pp-core"
  let parseCoreMode := args.head? == some "--parse-core"
  let rest0 := if batchMode || ppCoreMode then args.drop 1 else args
  -- --first (optional, after --batch/--pp-core): single-trace execution —
  -- the Lean-side analogue of OCaml `--mode=random` (one trace instead of
  -- the exhaustive set). See CerbND.runND1 (arc-5 S3 seam).
  -- audit F3: a bare leading `--first` (no `--batch`/`--pp-core`) is NOT
  -- the single-trace switch — it stays in the scan and is refused
  let firstTrace := (batchMode || ppCoreMode) && rest0.head? == some "--first"
  let rest1 := if firstTrace then rest0.drop 1 else rest0
  -- --libc <pinned.core> --libc-tu <json> … (arc-6 S1): additive libc
  -- mode — load the pinned libc Core text dump plus the 12 metadata TU
  -- cabs-jsons (scripts/libc_prep.sh --jsons) and link the resulting
  -- library file BEFORE the user TUs (see loadLibc / runPipeline).
  -- [AGENT:S1] explicit flags (not an auto-load convention): libc-enabled
  -- runs are NEW harness modes per the arc-6 charter; standing corpora
  -- must be byte-for-byte unaffected, which an auto-load could silently
  -- break.
  -- --call <fname> [--call-args <int,int,…>]: the function-call harness
  -- mode — execute the designated function on the given integer
  -- arguments (injected as Core values via CerbCall.driveCall) instead
  -- of drive's main-startup path. --trace-nodes additionally
  -- prints the branch-0 ND-node labels (Step-coverage evidence; works in
  -- the main-startup mode too).
  let mut libcCore : Option String := none
  let mut libcTus : List String := []
  let mut quoteCore : Option String := none
  let mut quoteLibc : Option String := none
  let mut callName : Option String := none
  let mut callArgsStr : Option String := none
  let mut progArgsStr : Option String := none
  let mut traceNodes : Bool := false
  -- --fuel <N> (fuel-parameter arc): the run's fuel, a positive integer;
  -- absent = `defaultFuel`. Accepted anywhere after the mode flag (the
  -- same canonical position as --libc/--call/--args); zero or a
  -- non-numeral is REFUSED (exit 2): a run at fuel 0 kills at the first
  -- bind — never a verdict — and a silent fallback to the default would
  -- be the fail-open shape the working practices ban.
  let mut fuelStr : Option String := none
  -- --address-space-top <N> (address-space-bound slice, 2026-09-17): the run's
  -- address-space top, a positive integer; absent = `defaultAddressSpaceTop`
  -- (upstream's value); zero or a non-numeral is REFUSED (exit 2), exactly like
  -- --fuel — a silent fallback would be the fail-open shape the practices ban.
  let mut addressSpaceTopStr : Option String := none
  -- --runtime DIR / --runtime=DIR (bug-hunt BUG-2, 2026-09-29): the oracle's
  -- flag of the same name (backend/driver/main.ml:436-438); see resolveRuntime
  let mut runtimeArg : Option String := none
  -- --switches <list> / --switches=<list> (PNVI arc S1, 2026-10-05): the oracle's
  -- cmdliner option (backend/driver/main.ml:589-591, `opt (list string)`, both forms;
  -- design §F.13). PARSED here, JUDGED below (`judgeSwitches`: `PNVI_ae_udi` alone is
  -- accepted, every other value refused); a repeated option is refused as cmdliner
  -- does. (flag text as given, value)
  let mut switchesArg : Option (String × String) := none
  -- --impl-profile <name> / --impl-profile=<name> (impl-profile S2, 2026-11-22): the
  -- run's implementation profile, by the selector names the fork's oracle driver takes
  -- (backend/driver/main.ml `--impl-profile`): `default` (upstream's DefaultImpl) or
  -- `hafnium` (upstream's HafniumImpl, plain char unsigned). PARSED here, JUDGED below;
  -- an unknown name and a repeated option are refused (exit 2).
  let mut implProfileArg : Option String := none
  let mut restArgs : List String := []
  -- --parse-core consumes its file list itself (below); nothing to scan
  let mut pending := if parseCoreMode then [] else rest1
  while true do
    match pending with
    | [] => break
    | "--quote-core" :: v :: rest =>
      if quoteCore.isSome || v.isEmpty || v.startsWith "--" then
        CerbStop.exitRefusals (driverRefusal .cli (some "--quote-core")
          "cerberus-lean: refused — --quote-core requires one nonempty output path and cannot be repeated"
          ⟨"Core quotation admission for this option combination", by decide⟩)
      quoteCore := some v; pending := rest
    | "--quote-libc" :: v :: rest =>
      if quoteLibc.isSome || v.isEmpty || v.startsWith "--" then
        CerbStop.exitRefusals (driverRefusal .cli (some "--quote-libc")
          "cerberus-lean: refused — --quote-libc requires one nonempty output path and cannot be repeated"
          ⟨"Core quotation admission for this option combination", by decide⟩)
      quoteLibc := some v; pending := rest
    | ["--quote-core"] | ["--quote-libc"] =>
      IO.eprintln "cerberus-lean: --quote-core/--quote-libc require an output path"
      IO.Process.exit 1
    | "--libc" :: v :: rest => libcCore := some v; pending := rest
    | "--libc-tu" :: v :: rest => libcTus := libcTus ++ [v]; pending := rest
    | "--call" :: v :: rest => callName := some v; pending := rest
    | "--call-args" :: v :: rest => callArgsStr := some v; pending := rest
    | "--args" :: v :: rest =>
      -- the oracle's cmdliner rejects a repeated option ("option --args cannot be
      -- repeated", exit 124); taking the last value silently was a divergence
      -- (bug-hunt fixes pre-merge audit L3)
      if progArgsStr.isSome then
        CerbStop.exitRefusals (driverRefusal .cli (some "--args")
          "cerberus-lean: option --args cannot be repeated (as the oracle's command line)"
          ⟨"a single command-line occurrence matching upstream admission", by decide⟩)
      progArgsStr := some v; pending := rest
    | "--trace-nodes" :: rest => traceNodes := true; pending := rest
    | "--fuel" :: v :: rest => fuelStr := some v; pending := rest
    | "--address-space-top" :: v :: rest => addressSpaceTopStr := some v; pending := rest
    | "--runtime" :: v :: rest =>
      if runtimeArg.isSome then refuseRuntime "option --runtime cannot be repeated (the oracle's cmdliner rejects it, exit 124; pre-merge audit L3)"
      runtimeArg := some v; pending := rest
    | "--switches" :: v :: rest =>
      if switchesArg.isSome then
        CerbStop.exitRefusals (driverRefusal .cli (some "--switches")
          "cerberus-lean: option --switches cannot be repeated (as the oracle's command line)"
          ⟨"a single command-line occurrence matching upstream admission", by decide⟩)
      switchesArg := some (s!"--switches {v}", v); pending := rest
    | "--impl-profile" :: v :: rest =>
      if implProfileArg.isSome then
        CerbStop.exitRefusals (driverRefusal .cli (some "--impl-profile")
          "cerberus-lean: option --impl-profile cannot be repeated"
          ⟨"a single command-line occurrence of the implementation profile", by decide⟩)
      implProfileArg := some v; pending := rest
    | ["--libc"] | ["--libc-tu"] | ["--call"] | ["--call-args"]
    | ["--args"] | ["--fuel"] | ["--address-space-top"] | ["--runtime"] | ["--switches"] | ["--impl-profile"] =>
      IO.eprintln "cerberus-lean: --libc/--libc-tu/--call/--call-args/\
        --args/--fuel/--address-space-top/--runtime/--switches/--impl-profile require an argument"
      IO.Process.exit 1
    | a :: rest =>
      if a.startsWith "--runtime=" then
        if runtimeArg.isSome then refuseRuntime "option --runtime cannot be repeated (the oracle's cmdliner rejects it, exit 124; pre-merge audit L3)"
        runtimeArg := some (a.drop "--runtime=".length).toString; pending := rest; continue
      if a.startsWith "--switches=" then
        if switchesArg.isSome then
          CerbStop.exitRefusals (driverRefusal .cli (some "--switches")
            "cerberus-lean: option --switches cannot be repeated (as the oracle's command line)"
            ⟨"a single command-line occurrence matching upstream admission", by decide⟩)
        switchesArg := some (a, (a.drop "--switches=".length).toString); pending := rest; continue
      if a.startsWith "--impl-profile=" then
        if implProfileArg.isSome then
          CerbStop.exitRefusals (driverRefusal .cli (some "--impl-profile")
            "cerberus-lean: option --impl-profile cannot be repeated"
            ⟨"a single command-line occurrence of the implementation profile", by decide⟩)
        implProfileArg := some (a.drop "--impl-profile=".length).toString; pending := rest; continue
      -- Z-24: a `--` token here is not a file name (except `--stdin`). A `--switches`
      -- value already scanned is judged FIRST, so `--switches=V --batch …` reports V's
      -- own verdict before the position refusal (S1 review L5 item 1)
      if a.startsWith "--" && a != "--stdin" then
        if let some (flag, value) := switchesArg then
          let _ ← judgeSwitches flag value
        refuseFlag a
      restArgs := restArgs ++ [a]; pending := rest
  -- --switches (PNVI arc S4): the run's switch set — `CerbGlobal.defaultSwitches` (= `[]`,
  -- switches.ml:47-48) without the option, or one supported whole set from judgeSwitches;
  -- every other value is refused here (`judgeSwitches`). Supplied below beside the fuel.
  let switchSet : List CerbGlobal.CerbSwitch ← match switchesArg with
    | none => pure CerbGlobal.defaultSwitches
    | some (flag, value) => judgeSwitches flag value
  -- --impl-profile (impl-profile S2): the run's implementation profile and the upstream
  -- name it stands for. `default` without the option. An unknown name is REFUSED (exit
  -- 2), as the oracle driver's flag refuses it: no phase runs under an unknown profile.
  let implProfile : CerberusImpl.ImplProfile ← match implProfileArg with
    | none => pure CerberusImpl.defaultImpl
    | some sel => match CerberusImpl.profileOfSelector sel with
      | some p => pure p
      | none =>
        CerbStop.exitRefusals (driverRefusal .cli (some "--impl-profile")
          s!"cerberus-lean: refused — --impl-profile={sel}: unknown implementation profile (the profiles are: default, hafnium)"
          ⟨"one of the implementation profiles default, hafnium", by decide⟩)
  -- --args "ARG1 ARG2 ..." — the oracle's flag of the same name
  -- (backend/driver/main.ml:512-514): one string, split on whitespace
  -- runs (main.ml:111-113, Str.split "[ \t]+" — empty pieces dropped,
  -- leading/trailing whitespace ignored). Extra argv entries for the
  -- executed program's main; "cmdname" is always prepended at the
  -- drive call (pipeline.ml:598,602 mirror in runPipeline).
  let progArgs : List String := match progArgsStr with
    | none => []
    | some s => ((s.replace "\t" " ").splitOn " ").filter (· ≠ "")
  let fuel : Nat ← match fuelStr with
    | none => pure defaultFuel
    | some s => match s.toNat? with
      | some n =>
        if n == 0 then do
          CerbStop.exitRefusals (driverRefusal .fuelArg (some s)
            s!"cerberus-lean: refused — --fuel {s}: the fuel must be a positive integer (fuel 0 kills at the first bind: never a verdict; see VALIDATION.md, fuel)"
            ⟨"a positive decimal fuel argument", by decide⟩)
        else pure n
      | none => do
        CerbStop.exitRefusals (driverRefusal .fuelArg (some s)
          s!"cerberus-lean: refused — --fuel {s}: not a decimal numeral (the fuel is a positive integer; default {defaultFuel}; see VALIDATION.md, fuel)"
          ⟨"a positive decimal fuel argument", by decide⟩)
  -- The SHARED GRAMMAR (C5, re-review R1; [AGENT orchestrator], mirror doctrine): "nonempty ASCII
  -- decimal digits, 0 < value < 2^64" on BOTH engines. `String.toNat?` alone also accepts single
  -- underscore separators (`6_4` = 64), which the fork's digit-only converter refuses — so the
  -- string is validated as digits FIRST; `--fuel` (Lean-only, no mirror) keeps its parser.
  let addressSpaceTop : Int ← match addressSpaceTopStr with
    | none => pure defaultAddressSpaceTop
    | some s => match (if !s.isEmpty && s.all Char.isDigit then s.toNat? else none) with
      | some n =>
        -- the DOMAIN 0 < top < 2^64 (addressSpaceLimit; the fork oracle's converter refuses with the
        -- SAME sentence — mirror doctrine; only its exit code is cmdliner's)
        if n == 0 || n ≥ addressSpaceLimit then do
          CerbStop.exitRefusals (driverRefusal .addressSpaceArg (some s)
            s!"cerberus-lean: refused — --address-space-top {s}: the address-space top must fit an LP64 pointer: 0 < top < 2^64 (CerberusImpl.sizeof_pointer = some 8; the allocator's initial cursor; default {defaultAddressSpaceTop}; see VALIDATION.md, address-space top)"
            ⟨"an address-space-top argument in the LP64 pointer domain", by decide⟩)
        else pure (n : Int)
      | none => do
        CerbStop.exitRefusals (driverRefusal .addressSpaceArg (some s)
          s!"cerberus-lean: refused — --address-space-top {s}: not a decimal numeral (the address-space top is a decimal positive integer, 0 < top < 2^64; default {defaultAddressSpaceTop}; see VALIDATION.md, address-space top)"
          ⟨"an address-space-top argument in the LP64 pointer domain", by decide⟩)
  let callFn : Option (String × List Int) ← match callName, callArgsStr with
    | none, none => pure none
    | none, some _ => do
      IO.eprintln "cerberus-lean: --call-args without --call"
      IO.Process.exit 1
    | some n, argStr => do
      let parts := match argStr with
        | none => []
        | some "" => []
        | some s => s.splitOn ","
      let mut vals : List Int := []
      for p in parts do
        match p.trimAscii.toString.toInt? with
        | some v => vals := vals ++ [v]
        | none => do
          IO.eprintln s!"cerberus-lean: --call-args: not an integer: {p}"
          IO.Process.exit 1
      pure (some (n, vals))
  if switchSet.contains .inner_arg_temps && callFn.isSome then
    -- Outcome protocol (landed 2026-10-22): a declared driver refusal is a REFUSAL
    -- envelope, boundary `cli`, like `refuseFlag`'s (post-rebase adaptation, 2026-10-26).
    CerbStop.exitRefusals (driverRefusal .cli (some "--call")
      "cerberus-lean: refused — --call: inner_arg_temps is unsupported by CerbCall, whose injected call site implements only Normal_callconv (see CerbCall.lean and SUPPORTED.md)"
      ⟨"a CerbCall call site for the inner_arg_temps calling convention", by decide⟩)
  let libc : Option (String × List String) ← match libcCore, libcTus with
    | some c, tus =>
      if tus.isEmpty then do
        IO.eprintln "cerberus-lean: --libc requires at least one --libc-tu (metadata TU cabs-json)"
        IO.Process.exit 1
      else pure (some (c, tus))
    | none, [] => pure none
    | none, _ :: _ => do
      IO.eprintln "cerberus-lean: --libc-tu without --libc"
      IO.Process.exit 1
  let quoting := quoteCore.isSome || quoteLibc.isSome
  if quoting && (ppCoreMode || firstTrace || callName.isSome || callArgsStr.isSome ||
      progArgsStr.isSome || traceNodes) then
    CerbStop.exitRefusals (driverRefusal .cli (some "Core quotation")
      "cerberus-lean: refused — Core quotation cannot be combined with --pp-core, --first, --call, --call-args, --args or --trace-nodes"
      ⟨"Core quotation admission for this option combination", by decide⟩)
  -- impl-profile S2 (2026-11-22 [AGENT]): Core quotation is REFUSED under a non-default
  -- implementation profile. The quoted module is elaborated Core (constants evaluated,
  -- conversions chosen under the run's profile) that a consumer replays under an instance
  -- of its own; the module does not record the profile, so a hafnium quotation replayed
  -- at the default instance would be a mixed configuration. Declared, not silently run.
  if quoting && implProfile != CerberusImpl.defaultImpl then
    CerbStop.exitRefusals (driverRefusal .cli (some "Core quotation")
      "cerberus-lean: refused — Core quotation under --impl-profile=hafnium: the quoted module does not record the implementation profile it was elaborated under (see CONTRACT.md D20)"
      ⟨"Core quotation under the default implementation profile", by decide⟩)
  if quoteLibc.isSome && libc.isNone then
    IO.eprintln "cerberus-lean: --quote-libc requires --libc and its --libc-tu metadata"
    IO.Process.exit 1
  if let (some program, some library) := (quoteCore, quoteLibc) then
    if (System.FilePath.mk program).normalize == (System.FilePath.mk library).normalize then
      CerbStop.exitRefusals (driverRefusal .cli (some "--quote-core/--quote-libc")
        "cerberus-lean: refused — --quote-core and --quote-libc require distinct output paths"
        ⟨"Core quotation admission for this option combination", by decide⟩)
  -- Effect-retirement C1 (charter section 5): the debug-level global is
  -- DELETED — the model returns values, the driver prints; the former
  -- human-mode level-2 write here was already vestigial (its only
  -- reader, the dbg_trace print_debug, was referenced by nothing).
  -- Also gone (charter sections 3.4/7.1): the ambient fresh counter and
  -- its 2^20 floor probe — the fresh-symbol supply is a SINGLE stream
  -- threaded explicitly from runPipeline (S1 ruling); collisions are
  -- impossible by construction, so there is no stratification invariant
  -- left to probe.
  if args.length == 0 then
    -- the self-test reads the default implementation profile (impl-profile S1): no
    -- argument, so no selection
    (letI : CerberusImpl.ImplProfile := CerberusImpl.defaultImpl; selfTest)
    return

  -- --parse-core: test the Core text parser
  if args.head? == some "--parse-core" then
    let files := args.drop 1
    -- audit F2 (Z-24 contract): this branch consumed every token as a file
    -- name; a `--` token here is refused like everywhere else
    let mut rest := files
    while true do
      match rest with
      | [] => break
      | a :: more =>
        if a == "--switches" || a.startsWith "--switches=" then refuseSwitchesParseCore a more.head?
        if a.startsWith "--" && a != "--stdin" then refuseFlag a
        rest := more
    -- No file at all is a malformed command line, not a pass (2026-11-25, pre-merge review of
    -- the usage text): the loop below ran zero times and the driver exited 0 in silence, so a
    -- caller whose file list expanded to nothing read success. Same shape as the other modes.
    if files.isEmpty then
      IO.eprintln "usage: cerberus-lean --parse-core FILE.core [FILE.core ...]"
      IO.Process.exit 1
    let mut failures := 0
    for file in files do
      let input ← if file == "--stdin" then do
          let mut buf := ""
          let mut done_ := false
          while !done_ do
            let line ← (← IO.getStdin).getLine
            if line.isEmpty then done_ := true
            else buf := buf ++ line
          pure buf
        else IO.FS.readFile file
      let label := if file == "--stdin" then "<stdin>" else file
      match CoreParser.parseFile input with
      | .ok cf =>
        let total := cf.funs.length + cf.procs.length + cf.impls.length +
                     cf.tagDefs.length + cf.globs.length + cf.builtins.length
        if total == 0 && input.trimAscii.toString.length > 0 then
          IO.eprintln s!"{label}: ERROR: parser returned .ok but 0 declarations from {input.trimAscii.toString.length} non-whitespace chars"
          IO.eprintln s!"{label}: first 120 chars of input: {input.take 120}"
          failures := failures + 1
        else
          IO.println s!"{label}: Core file: {cf.funs.length} fun, {cf.procs.length} proc, {cf.impls.length} def/impl, {cf.tagDefs.length} struct/union, {cf.globs.length} glob, {cf.builtins.length} builtin"
      | .error e =>
        IO.eprintln s!"{label}: ERROR: {e}"
        failures := failures + 1
    if failures > 0 then
      IO.Process.exit 1
    return

  if quoteCore.isSome && libc.isSome && restArgs.isEmpty then
    CerbStop.exitRefusals (driverRefusal .cli (some "--quote-core")
      "cerberus-lean: refused — Core quotation: --quote-core with --libc requires a user TU; use --quote-libc for the standalone library"
      ⟨"Core quotation admission for this option combination", by decide⟩)
  let libraryOnly := quoting && libc.isSome && restArgs.isEmpty
  if (batchMode || ppCoreMode || quoting) && restArgs.isEmpty && !libraryOnly then
    IO.eprintln "usage: cerberus-lean [--batch|--pp-core] [--first] [--quote-core OUT.lean] [--quote-libc LIB.lean --libc CORE --libc-tu META.json ...] FILE.json [FILE2.json ...]"
    IO.Process.exit 1

  -- Default: parse Cabs JSON (one per translation unit) and run pipeline.
  -- All cabs-jsons are deserialized up front (fail-fast on any parse
  -- error); the OCaml driver's per-file C PARSE is interleaved with its
  -- frontend fold (main.ml:153-156), but our deserialization is the
  -- Lean-side half of the --cabs-json bridge, not the C parse — its
  -- placement is an artifact of the split and carries no symbol state
  -- (Cabs has no Symbol.sym). Per-TU digests are set inside
  -- runPipeline's frontend loop (pipeline.ml:181 mirror).
  -- bug-hunt BUG-2: the runtime is resolved like the oracle's (resolveRuntime),
  -- never searched for relative to the working directory
  let runtimeDir ← @resolveRuntime ⟨switchSet⟩ runtimeArg
  -- quotation hygiene Q2 ([USER 2026-10-21] ruling C): a quotation under a
  -- non-canonical runtime spelling is refused before any input is read
  if quoting then refuseQuotationRuntime runtimeArg
  let contents ← if libraryOnly then pure [] else readInputs restArgs
  let mut tunits : List (String × translation_unit) := []
  let mut idx := 0
  for content in contents do
    idx := idx + 1
    match CabsImport.parseJsonWithAllLabels content with
    | .error e =>
      if batchMode then
        IO.println s!"Error \{msg: \"cabs-json parse error: {CerbEscape.text e}\"}"
      IO.eprintln s!"cerberus-lean: parse error: {e}"
      IO.Process.exit 1
    | .ok (digest, tunit, files, lexing) =>
      -- bug-hunt BUG-3: suffix-library ⇒ exact-library, or refuse
      let name := restArgs.getD (idx - 1) "<input>"
      -- quotation hygiene Q2: when quoting, every source AND lexing label must be
      -- portable (review P1-1); library classification reads source labels only
      if quoting then refuseNonPortableLabels s!"the input {name}" files lexing
      refuseLibraryLocations runtimeDir s!"the input {name}" files
      tunits := tunits ++ [(digest, tunit)]
  -- The ONE instantiation of the ambient fuel (fuel-parameter arc): every
  -- fuel'd function below `runPipeline` reads this instance; nothing else
  -- in the repository builds one (`scripts/check_no_fuel_numerals.sh`).
  -- Beside it, the run's instance of the switch set — one of the supported whole sets
  -- (PNVI arc S1, 2026-10-05; S4, 2026-10-07; inner_arg_temps 2026-10-21): `⟨switchSet⟩` — the default `CerbGlobal.defaultSwitches` (= `[]`,
  -- switches.ml:47-48) unless a supported whole switch set was given (judged above); one
  -- general path, the set only selects the arms (no PNVI-only entry point). No other
  -- instance of `CerbGlobal.Switches` exists in this repository
  -- (speedbump: `scripts/check_no_fuel_numerals.sh` rule W1).
  -- Between them, the run's implementation profile (impl-profile S1/S2, 2026-11-22):
  -- `implProfile`, selected above by `--impl-profile` — upstream's `DefaultImpl`
  -- (`CerberusImpl.defaultImpl`, the value `Ocaml_implementation.get ()` holds when `set`
  -- was never called) without the option. Every phase below `runPipeline` reads THIS
  -- instance (constant evaluation, typing, elaboration, Core's signedness tests, the
  -- ranges, store/load, the decoder). The import above does not: a Cabs document is the
  -- same under every profile (the preprocessor and the parser do not read it). No instance of `CerberusImpl.ImplProfile` is declared in this repository
  -- (speedbump: rule W3).
  let code ← (letI : LemFuel := ⟨fuel⟩; letI : CerberusImpl.ImplProfile := implProfile; letI : CerbGlobal.Switches := ⟨switchSet⟩; runPipeline runtimeDir batchMode ppCoreMode firstTrace
    addressSpaceTop callFn traceNodes libc quoteCore quoteLibc progArgs tunits)
  -- Report completed runs on stderr: batch stdout contains only verdict tokens.
  -- Emit after execution so a panic's diagnostic envelope remains intact. Quotation
  -- stays silent and carries the same report in its module header instead.
  if !quoting && !ppCoreMode then
    IO.eprintln (CerbDriverConfig.switchReport switchSet)
  if code != 0 then
    IO.Process.exit code
