# Holes in the Core text parser: fragment entry points with antiquotation — slice record (2026-11-21)

Worker [AGENT] (Claude Opus 5.5). Branch `feature/core-parser-holes`, base mainline `mdd/cerberus-lean`
`dd0f52fe6`. No charter: the slice was asked for directly by the operator, for a consumer (Cirilline, an Iris-Lean
program logic over `Core_reduction` that quotes Core programs into Lean terms). Every line in a code block below is
a machine output copied as printed.

## 0. Rulings and decisions

- [USER 2026-11-21] The consumer needs to write Core fragments in Lean source in which it chooses the symbols
  itself and splices Lean terms it already has (building terms incrementally), and string-parsing whole files
  gives neither. The operator asked for the hole syntax to be added to this repository's Core parser, with the
  intent that the change be integrated here rather than kept as a consumer-side copy.
- [AGENT 2026-11-21] Holes are spelled `@[text]`. `@` occurs nowhere in Core's lexical grammar
  (`parsers/core/core_lexer.mll`), so no Core text lexes differently. `text` is opaque to the parser (brackets
  nest; nothing else is read).
- [AGENT 2026-11-21] The parser builds concrete values, not Lean terms, so a hole becomes a SYMBOL that records
  it: `Symbol "@hole:<kind>" <byte offset of the @> (SD_Id text)`. Every name the parser interns has digest `""`
  (`mkSym`), and `symbolEquality`/`symbol_compare` compare the digest first, so a hole symbol never equals a parsed
  name, and two holes never share an offset. The consumer replaces the hole symbols in its own quotation.
- [AGENT 2026-11-21] Holes are accepted ONLY by two new entry points, `parseExprFragment` and
  `parsePexprFragment`. `parseFile` and `parseLibraryFile` refuse any text with a hole opener `@[` outside
  comments and string literals, through the pre-parse scan they already run (the arc-14 F3 collision scan,
  extended by one arm); so no hole symbol reaches a parsed file. The alternative, threading a flag through every
  parser, would have touched every combinator's type.
- [AGENT 2026-11-21] Names outside holes are interned exactly as in a file (`mkSym`). Whether a consumer accepts
  them is the consumer's policy: it can refuse every symbol with digest `""`.
- [AGENT 2026-11-21] No zero-discrepancy row. The `Z2-CP-nn` numbering belongs to the closed Z2 census
  (`2026-09-03_zero-discrepancy-design.md` §2.4c, every row disposed in code), and holes are not a Lean-vs-oracle
  difference: no text is accepted by both parsers with different results. They are declared instead as the
  `enum` ctype arm is, a DELIBERATE DIVERGENCE NOTE in the code ("a documented superset of the OCaml core
  grammar"), with a subsection in VALIDATION.md §3 and the CONTRACT.md §3 row (listed in §5 below).
- [AGENT 2026-11-21] One consumer note, for Cirilline, the consumer of the new API. cerberus-sl and
  cerberus-caesium get none: on Core text nothing they can observe changed (the file entry points refuse only `@[`,
  which no Core text contains, §2.3); the only other effect is ten new public names in namespace `CoreParser`
  (listed in the note).

## 1. The change (`lean_frontend/CoreParser.lean`)

- Section "Holes: antiquotation in Core fragments": `HoleKind` (`sym`, `pexpr`, `expr`), `Hole` (kind, offset,
  trimmed text), `Hole.toSym`, `Hole.ofSym?`, the kernel round trip `Hole.ofSym?_toSym`, and the lexer `lexHole`.
- Three positions accept a hole:
  - `lexSymId` (binders, `save`/`run` labels and parameters, `struct`/`union` tags, `member_shift`'s tag,
    declaration names): kind `sym`;
  - `pPexprAtom`, first-character dispatch on `@`: kind `pexpr`; a hole followed by `(` is a callee, kind `sym`,
    `PEcall (Sym _) args`, as for a name;
  - `pExprAtom`, first-character dispatch on `@`: kind `expr`, carried as `pure(<hole>)` (`Epure (PEsym _)`), since
    Core has no bare symbol in that position.
- `ScanSt.hole`, set by the scan arm `'@' :: '['` (after the comment and string arms), and the refusal in
  `parseRaw`. The scanner keeps its name `scanHashCollisions` (it now returns the whole `ScanSt`), so the
  registered fuel-0 failure site (register row 138, message naming `scanHashCollisions`) is unchanged;
  `collisionMessage` factors the existing fail-stop text, unchanged, for the two callers.
- Section "Fragment entry points": `runFragment` (the collision tripwire as for a file, then leading whitespace and
  comments, the expression, end of input), `parseExprFragment` and `parsePexprFragment`. Parse-time position
  markers are erased to `Loc.unknown` by the existing `relocE`/`relocPE` at `{ lib := none }`, as `parseFile`
  does.
- `renameExpr` and `renamePexpr`: public wrappers of the existing private `renameE`/`renamePE` (the libc stitch's
  traversal), for consumers and for the tests below.

## 2. Evidence

### 2.1 Unit tests (`test/Unit/CoreParserTest.lean`, `testHoles`, 18 new checks)

Six checks compare a fragment with holes, its hole symbols renamed to the names in them (`renameExpr` /
`renamePexpr` with `internSym`), to the same fragment written with names; one checks that a fragment without holes
equals a file's procedure body; the rest pin kinds, offsets, texts and refusals.

```text
=== Holes (fragment entry points) ===
  ✓ binder, expr and pexpr holes
  ✓ tuple binders, unseq, neg action
  ✓ save and run labels and parameters
  ✓ sequencing (layout rule) with expr holes
  ✓ callee hole
  ✓ nested brackets in a hole's text
  ✓ pexpr hole: kind, offset, trimmed text
  ✓ callee hole: kind sym
  ✓ binder hole: kind sym
  ✓ expr hole: kind expr, as pure(<hole>)
  ✓ a parsed name is not a hole
  ✓ fragment = file body (positions erased alike)
  ✓ empty hole
  ✓ unterminated hole
  ✓ trailing input after the fragment
  ✓ parseFile refuses a hole
  ✓ parseLibraryFile refuses a hole
  ✓ parseFile: `@[` in comments is not a hole

Done: 315 passed, 0 failed
```

The 297 pre-existing checks (315 − 18) all pass, the std.core, impl and libc.core pins among them.

### 2.2 Gates run

```text
check_handwritten_sync: OK (57 hand-written files byte-identical to lean_frontend/generated/; manifest lean_frontend/handwritten_copy.manifest)
```

```text
check_failure_reach: OK (235 pure failure sites = the 235 register rows exactly (233 in the exec dependency closure + 2 unresolved-owner; key = file/owner/token/message, shared keys lengthened, both directions); position classes unchanged; 0 DISCARDABLE; reach UNREACHABLE-BY-INVARIANT=174 REACHABLE=40 UNKNOWN=21; every row sealed; tally line consistent)
```

`lake build CerberusLean cerberus-lean` (every root and the driver): `Build completed successfully (409 jobs).`

### 2.3 The refusal never fires on Core text

No `.core` or `.impl` file in the repository (182 files outside `.lake`, the runtime's std.core and impl file and
the pinned `tests/libc/libc.core` among them) contains `@[`: `grep -l '@\['` over them printed nothing.

### 2.4 The consumer

Cirilline's two file-quoted samples, which read `.core` files through `parseFile` and state that the quoted term
is their hand-written term by `rfl`, rebuild against this branch:

```text
✔ [1179/1181] Built CirillineExamples.CoreFile (21s)
✔ [1180/1181] Built CirillineExamples.A12File (36s)
✔ [1181/1181] Built CirillineExamples.A13File (36s)
Build completed successfully (1181 jobs).
```

## 3. Not run

- `scripts/test_core.sh` (C → oracle `--pp core` → `CoreParser`): this worktree has no local opam switch
  (`Error: Local opam switch not found at …/_opam`). The lane's inputs are `@`-free pp output (§2.3 covers the
  committed ones), so the refusal cannot fire on them, and the lexer is unchanged on them.
- The complete `scripts/test_unit.sh` and the Tier A ladder: not run by the worker. Both are the orchestrator's
  before landing; the pre-merge review is not done.
- Every Lake invocation above ran UNCAPPED: `scripts/capped` printed `systemd-run NOT FOUND; running UNCAPPED`.

## 4. Declared boundaries

- A hole's text is opaque and ends at the first `]` that balances its `[`: a text containing an unbalanced `]`
  (for instance inside a Lean string literal) cannot be written as a hole.
- Holes are not accepted where the parser reads something other than a symbol or an expression: types, ctypes,
  values, patterns' constructors, impl constants, memory orders.
- The file refusal is an over-approximation by a lexical scan: `@[` inside an impl constant `<<…>>` or a quoted
  ctype `'…'` would also be refused. Neither can contain `@` in Core text (§2.3).
- The hole symbol's number is a byte offset into the fragment's input; it is meaningful only to the consumer that
  replaces it, which must replace every hole before the term is used.

## 5. Documents

- `CoreParser.lean`: the section comment "Holes: antiquotation in Core fragments", with its DELIBERATE DIVERGENCE
  NOTE, and the section comment "Fragment entry points".
- `CONTRACT.md` §3, the row "Core text (CoreParser)": the fragment entry points as a Lean-only consumer API, the
  check count (292 → 315), this record; open question: holes stop at symbol and expression positions.
- `VALIDATION.md` §3, new subsection "Core text fragments with holes (consumer API, 2026-11-21)".
- `CLAUDE.md`: the `CoreParser.lean` row and the `core-parser-test` count.
- `docs/2026-11-21_consumer-note-cirilline-core-parser-holes.md`: the consumer contract (what each hole becomes,
  what the consumer must replace, the new names).
