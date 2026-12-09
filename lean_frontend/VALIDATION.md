# VALIDATION — why you should trust this semantics

**Documentation check, 2026-09-25:** implementation `bb487dda7c56981e76d67f53ae16e874cfe5ed61`;
Lem `67ec5de70e02e280bb348a4ba826696b76116732` (the Lem pin has since moved to `2d3a492758cb23dc4e417f2961983d25b36ce130` by functional re-pins (via `77ad4fa` and `4e70bb5`, both merged; the current pin `2d3a492` itself is PROVISIONAL — the head of the unmerged lem-lean branch `arc/pnvi-switches`, not yet on `mdd/lean-backend`), generated OCaml byte-identical at each: [re-pin record](docs/2026-10-04_lem-repin-4e70bb5-record.md), [PNVI S1 record](docs/2026-10-05_pnvi-s1-switch-parameter-record.md)). Current follow-up gates and remaining
publication checks are in [the follow-up record](docs/2026-09-25_public-readiness-followup.md);
earlier baseline inventories are in [the remediation record](docs/2026-09-24_public-readiness-remediation.md).
Older dated measurements below remain historical evidence. Original evidence
archives removed from the tracked tree remain recoverable from history;
[the dated inventory](docs/2026-09-24_evidence-archive-untracking.md) records
identities and recovery instructions.

An executable semantics is trusted for what it has been *checked*
against, and this document is the honest inventory: the rule the port is
held to, the exceptions and how each is tested, the register of
deliberate deviations, every known difference and its class, then what
is compared against what, how often, and what the gates guarantee. There
is no delivered proof that the Lean port equals the compiled OCaml
implementation. That compiler/runtime correspondence remains an external
reference boundary, so the validation story is (a) **structural**: both
implementations are generated from one Lem model, and the hand-written residue mirrors its
OCaml counterpart line-by-line; and (b) **empirical**: an industrialized
differential-testing surface with pinned, fail-closed baselines. A green
build is never the signal; the differential baselines are.

The current [supported profile](SUPPORTED.md)
separates shared-source, logical-definition, native-execution and consumer
claims. Validation-foundations adds an independently compiled pristine
oracle, a shared byte observation contract, an executable LADDER runner,
and a cold provider client. The
[audit repair record](docs/2026-09-06_validation-foundations-audit-repairs.md)
identifies the corrected 32/32 Tier A+B pass, C1/C4 reporting, cold build/proof
and failure measurements. The original delivery and first audit remain dated
history. The [fresh document review](docs/2026-09-06_validation-foundations-document-review.md)
corrects a material fuel-correspondence overclaim and three minor issues;
those were the remaining exits in that dated review. The operator reported
customer acceptance on 2026-09-24 (SUPPORTED.md); the present cleanup does
not infer fresh reporting/audit certification from that acceptance.
Missing historical logs are
explicitly inventoried; they are not evidence of a current pass. See
[the observation contract](docs/2026-09-05_observation-contract.md)
for sequence/set projections and the printer's observational limits.

## 0. The aims and the rule

The four aims, in priority order — [USER 2026-09-03]: (1) match
cerberus-ocaml exactly wherever there is no STRONG evidence that it is
incorrect with respect to ISO C; (2) where cerberus-ocaml appears clearly
incorrect, do the correct thing and log it cleanly for an upstream fix;
(3) design so that consumers (e.g. refined-cerberus) get the most useful
version of the semantics; (4) within the remaining design latitude, fail
closed, i.e. default to behaviour that is safe for the correctness of the
executable semantics and for downstream customers.

**The rule** — [USER 2026-09-03] (charter
`docs/2026-09-03_zero-discrepancy-design.md` §1.1): every *execution*
discrepancy is by definition a bug; machinery that supports proof is
allowed but must have no semantic or execution effect whatsoever, and
every legacy permission is revoked.

For cerberus-lean: **Lean ≠ oracle (matched mode) on a program both run
= bug.** The oracle's own deviations from ISO C are MIRRORED faithfully
and recorded in the upstream tray (`docs/upstream-tray/INDEX.md`; drafts and filed reports are distinguished there) — the rule is Lean ≠ oracle,
not Lean ≠ ISO. Every previously "declared", "documented-deliberate",
"unobservable" or "temporal-boundary" divergence was re-classified on
2026-09-03 into the classes of §1; the label is not a class, and this
document no longer uses those words for anything but history.

**The referent is the logical semantics** — [USER 2026-09-03]
(`docs/2026-09-03_logical-semantics-referent-ruling.md`): OCaml limits
hardcoded because of OCaml-level execution issues are forbidden too; the
real referent is the logical semantics. What the port
mirrors is the lem model, the Core stdlib and ISO C where the model is
silent — not the OCaml runtime's execution accidents (`Z.Overflow` from
a host-int conversion, `Division_by_zero` from a missing guard,
`Stack_overflow`, 63-bit `int` wrap). A one-sided oracle failure is
therefore of one of two KINDS: (1) a `failwith`/`assert` the model writes
deliberately — a design choice, mirrored as a fail-stop carrying the
OCaml text; (2) an OCaml-execution artifact — NOT mirrored: Lean
implements the logical meaning at that point, the case is logged (tray)
and pinned (immaculate Lean-right/oracle-wrong pair), and it is admitted
to the register (§2) BY CLASS.

**The 2026-10-03 rule and its synthesis with the referent ruling** —
[USER 2026-10-03]: the general rule is no innovation relative to
Cerberus-upstream unless something is very obviously a bug; the project is
poorly placed to resolve semantic discrepancies, so it does not, and falls
back to loudly rejecting (either as unsupported, or matching
upstream). The two rulings are reconciled by the synthesis [USER
2026-10-03] agreed to as option (1), on: where upstream's OWN semantics
defines the answer and only OCaml's machinery crashes on the way (a host
artifact), Lean computes that answer (the R3 treatment; R7 for the
alignment reads); where no answer is defined, or Lean's "answer" was
garbage, Lean makes a loud stop mirroring the crash (`Division_by_zero` in
`op_ival`, Z2-M-01; the negative `IntExp` exponent). Applied in
`docs/2026-10-03_total-arith-and-bookkeeping-record.md` §7 (the former
open item O-3 there is resolved).

**UB location is behaviour** — [USER 2026-09-03], option (1) agreed: the `loc`
field of an `Undefined` line (and the `stderr` bytes) are part of the
verdict the semantics reports; every lane compares whole `Undefined
{…}` lines since Z1 (`docs/2026-09-03_zero-discrepancy-Z1-record.md` §4).
**Successful output bytes are behaviour too**: since the P0 instrument
repair (2026-09-05, whole-project audit F3;
`docs/2026-09-05_p0-instruments-record.md` §F3) `test_exec.sh` — the
main lane and everything built on it — compares the WHOLE `Defined {…}`
line (value, the program's captured stdout and stderr, blocked) as one
token; before it only the `value: "…"` field was compared, so two
`Defined` lines with the same value and different stdout/stderr read
MATCH. Validation foundations migrated the six required lanes and inventoried
older callers to the shared byte codec and actual-status capture. The
[observation contract](docs/2026-09-05_observation-contract.md) defines the
fields and each lane's sequence/set projection. GCC native exit comparison
and the independent litmus reference remain explicitly weaker projections;
the initial candidate had 67 actual-entry plants, and the repaired candidate
passed all 90 in its identified full run (see the audit repair record).

Terminology. **oracle** = the OCaml Cerberus built from this
repository's `.lem` + OCaml sources, run in the MATCHED MODE (same
`--nolibc`/libc linkage, `--mode=exhaustive` or `--first` ≙ single trace,
default switches, no `--concurrency`, the default address-space top — neither
engine passes `--address-space-top`, §7). **upstream** / **pristine** =
un-forked Cerberus @ `c3ff8c53f` (merge-base bump stage 1, 2026-10-30; was `b9aeedcb4`) — as source, `deps/cerberus-upstream`; as an
ENGINE, the independently compiled build (pristine source + upstream Lem
`3802cb0`, git archives, `DUNE_CACHE=disabled`, hash-pinned manifest) that
`scripts/ensure_independent_oracle.py` keeps standing at
`.validation-foundations/independent-oracle-v2`. **execution discrepancy** = on a
program both engines run, a difference in the outcome class
(`Defined`/`Undefined`/`Error`/tool failure), the value, the UB code, the
UB location, stdout/stderr bytes, or the trace set. **mirror** = make the
Lean text compute what the OCaml text computes, with a `file:line` cite.

**The reference doctrine** (WP-O, 2026-09-16 — [USER 2026-09-16] flagged the
danger that the OCaml Cerberus serves as the oracle while also being
changed; record
`docs/2026-09-16_pristine-oracle-instrument-record.md`). Pristine upstream
`c3ff8c53f` is THE reference (the stage-1 merge-base since 2026-10-30; `b9aeedcb4` before). The fork's OCaml is the shared model's
**mirror twin**: it is built from the same `.lem` the Lean port is generated
from, so a shared-model edit moves the fork oracle and Lean TOGETHER and every
fork-vs-Lean lane is blind to it by construction. The fork's deviations from
pristine are therefore a separately gated inventory: the register
`scripts/upstream_oracle_differences.json` (schema 2 — every row classed
`diagnostic-text` | `resource` | `missing-feature` | `shared-model-fix` | `address-layout`
(both engines right; the addresses differ because the fork's edited library TUs order the linked globals differently — 2026-11-06),
cited to an upstream-tray draft, an ISO-fix register id or a dated record,
with a rationale and both engines' full signatures) is the ONLY permitted
list of fork≠pristine behaviours OBSERVED on the walked corpora; the fork's
source-level deltas from upstream are the reviewed
`scripts/fork_drift_manifest.txt` (§6, `check_fork_drift.sh`), of which the
register is the behavioural projection — a delta with no register row is
either unobservable on the corpora or a missing case, and the S1 charter's
three-way report is how a slice shows which. LADDER Tier B row 10
(`scripts/test_upstream_oracle.py`) is the register's gate: pristine vs fork
over every corpus the fork-vs-Lean lanes GATE on (the Tier A/B baselines)
plus the `tests/ci` and csmith reporting corpora — `test_ci_sweep.sh`'s
fourteen other suites (Tier C row C4, a scoreboard with no baseline) are not
walked and are named as such in the lane's report — every unexplained
difference RED, a pristine-side non-termination admitted only through a
cited `resource`/`shared-model-fix` row (never the fork side), stale rows
RED, and a REGISTERED case always judged by its row: a registered case whose
fork side times out, or a both-sides timeout on a registered case, is RED —
the pin moved.
Since 2026-10-03 the register has 8 `shared-model-fix` rows of that era (23 of 29 rows at 2026-11-07, derived from the committed register: the 8 below, D14's 2, D15's 2, D18's 6, and the five allocator/alignas-era rows listed with them; `address-layout` 5, `diagnostic-text` 1). They are `multi_tu_tray/node` (draft 37;
draft 38's consult was reverted, §3), the four allocator rows, and the three `_Alignas`
completeness rows of draft 47 (§3). The inner_arg_temps close-out adds one
`diagnostic-text` row for `immaculate/nolibc/zd-z2fl03-nan-to-int`: I0b's
upstream `3230aa494` backport adds two evaluator frames to the existing
Normal `Z.Overflow` failure. Both processes still exit 125 with empty
stdout and the same exception. The row binds exactly the two projected
stderr signatures, with the control and disposition in the
[close-out record](docs/2026-10-25_inner-arg-temps-closeout-record.md).
Frame functions, order and count remain compared; every other moved
signature is a separate finding. The inventory at
`e9f9d049f`, counted 2026-09-24, had 7 `shared-model-fix` rows (the three cross-TU
struct-value cases of upstream-tray drafts 37/38/39, where the fork answered
`Specified(7)` and pristine loops or rejects; and the two allocator
exhausted-regime witnesses of draft 44, `minimal/112-…`/`113-…`, where
pristine returns an overlapping, misaligned allocation and the fork kills out
of memory — §3; plus the corresponding two `immaculate/nolibc/tray44-*`
wrappers, separately registered). This is seven case rows, not seven
distinct defects. The earlier zero-row `diagnostic-text` inventory relied
on the position-only projection, which remains unchanged: [USER 2026-09-17]
(option (2) agreed): the lane's
diagnostic projection normalises source positions inside OCaml backtrace
frames — and, since the allocator-soundness slice's C1b (2026-09-17; the
[USER 2026-09-17] ruling recorded in §3), the position in the exception HEADER
line `File "…", line N, characters A-B: <text>`, path and text compared raw —
so a both-crash pair whose frames or header differ only there is a
`matching_failure`, not a row; and [USER 2026-09-17] (option (1) agreed): a
BOTH-sides timeout at the lane's own bound is the counted, non-failing
`matching_incomplete` class, never a row (one-sided timeouts and signal kills
stay fatal). A
SHARED-MODEL SLICE runs the three-way `pristine | fork | lean` report
(`test_upstream_oracle.py --with-lean`, LADDER Tier C row C5) over the full
pristine corpus and may add register rows only with a citation; a
fork≠pristine difference no existing citation explains is a finding for the
operator, never a row the slice writes itself.

## 1. The exception classes and their operational tests

Exactly five classes are not bugs. Each has a test a lane or a reader can
apply; anything that fails every test is a BUG-FIX row (mirror + tray).

**(a) Failure-path MESSAGE TEXT** may differ; the failure-vs-success
classification must be identical. *Test:* both engines fail on the input
(both `Error`, or both tool crashes — exit 125 uncaught exception on the
oracle, exit 134 `PANIC` under `LEAN_ABORT_ON_PANIC=1` on Lean), and only
the text differs. A crash on one side and a verdict on the other is NOT
(a). *Standing members:* the `Illformed_program` text (`Main.lean`
`driverErrorBatchMsg` vs `pp_errors.ml:501`; the libxml2-uri lane pins
it modulo the embedded symbol id, tray 17); the both-crash immaculate
pairs (`MATCH | L=CRASH`: `g2-memcmp-uninit`, `g4-bswap64-overflow`,
`g5-decode-multichar`, the `zd-z2*` pairs; `offsetof-union-member` left the
list at the merge-base bump's M6c — both engines answer);
front-end rejections reported on stderr by the oracle and as an `Error
{msg: …}` line on stdout by Lean (exit class identical — measured on 112
reject rows, Z1 record §2). Quoted PANIC texts carry build-relative line
numbers (`CerbMem:2075:6` today) — never compare them byte-wise. Since C-TF1 (2026-09-08, `docs/2026-09-08_monadic-failstop-record.md`) the
seven hand-written memory-model fail-stops are TYPED kills
(`Error0 CerbFail.modelFailStopLoc msg`) printed as the batch record
`ModelFailure {msg: "…"}` with exit 1, where the oracle dies with an
uncaught exception (exit 125): a both-fail pair, class (a) — the immaculate
pin label `L=CRASH` covers it under the lane's reviewed coarse crash
policy; the codec never lets a `ModelFailure` count as semantic agreement.

**(b) RESOURCE LIMITS** — Lean must not fail where the oracle succeeds;
the converse is acceptable. *Test:* the oracle completes the input
(within the lane bound) and Lean does not → a **(b)-VIOLATION**, i.e. a
BUG carrying a named mover, not a tolerated limit; loudness (`HANG`,
`KILL`, `TIMEOUT` classes) is necessary, not sufficient. A wall-clock
row is tolerated ONLY per row with measured completion at a larger bound
(charter Q5). *Standing members:* §3 lists them with their movers.
**(b)/fuel** — fuel exhaustion is accepted under (b), [USER 2026-09-03]
ruling that fuel is a reasonable exception because the semantics can
always be re-run with more fuel; the bound is a PARAMETER (`--fuel N`,
§7), and a FUEL row is never counted as agreement.

**(c) MISSING FEATURES** — [USER 2026-09-03]: missing features are
allowed deviations if they are cleanly identified; CerbFS, like
concurrency, is an obscure feature whose support is uncertain.
*Test:* the Lean side REFUSES — non-zero exit AND a message
that names the missing feature and the boundary (not a symptom: a
file-not-found error for a flag is loud but not attributed) — where the
oracle answers. A different answer, or a silent absorption (an errno, a
default, a zero) is never (c). *Standing members:* §3.

**(d) ISO-CORRECTNESS FIXES — the register (§2).** [USER 2026-09-03]:
a short, listed set of fixes is in keeping with the purpose of
cerberus-lean, but the bar for such a fix must be
extremely high. *Test:* the deviation is an enumerated register entry
meeting criteria (i)–(vii) (or admitted BY CLASS as a kind-2 artifact,
§0), individually [USER]-ruled, pinned as a Lean-right/oracle-wrong
immaculate pair, with the `-- ISO-fix register R<n>` code marker. Nothing
else may deviate toward ISO.

**(e) NAMED DEVIATIONS — the register (§2b).** [USER 2026-09-28]:
named deviations are acceptable where the mismatch cannot easily be
resolved. *Test:* the difference is an enumerated register entry that
states the mechanism, why neither mirroring nor a loud refusal is
practical, the channels it covers, and a mover (or "none: upstream
artefact"); it is individually [USER]-ruled, pinned by immaculate DIFF
witnesses carrying the Lean value, and marked at the Lean site with
`-- named-deviation register N<n>`. A difference that CAN be refused
cheaply is refused under (c) instead; (e) is never a way to keep serving
something that could be refused.

Two further dispositions are not exceptions but are named here so no
reader mistakes them for one: **kind-1 fail-stops** are mirrored
(`panic!` with the OCaml text; the typed-failure pass — scheduled,
`docs/2026-09-03_typed-failure-outcomes-ruling.md` — will turn them into
a distinguished outcome so in-process consumers see the oracle's failure
class rather than a default value); **instrument artefacts** (a
pretty-printer filter, a stale scoreboard snapshot, a lane's extractor)
have no execution content and are fixed as instruments.

## 2. The ISO-fix register (class (d))

Submission status (2026-09-26): the register's upstream reports 10, 11, 13 and 40 were
communicated privately to the Cerberus maintainers by the operator — [USER 2026-09-26]
reported having notified the Cerberus maintainers, which is the private filing — and
are recorded as **Sent** (transmitted, no public issue URL) in the
[tray status table](docs/upstream-tray/INDEX.md#submission-status); report 01 is **Filed**
(#1009); report 19 (the DEFERRED row R4) stays Draft. Since 2026-11-07 reports 10, 11 and 13 are also
"fixed in the fork" (contract D18, the oracle moved to the Lean engine's behaviour) and their rows R1/R2/R3
are RETIRED below. That private notification is how the
"filed upstream" criterion is met for these rows; the tests enforce registered behavior and
cannot enforce submission or upstream acceptance, which remain operator actions.


The ONE licence for a deliberate Lean deviation TOWARD ISO C (criteria
(i)–(vii) and the tightened (ii′) RATIFIED [USER 2026-09-03], charter
§1.4/§7 Q2/Q3). The policy requires an unambiguous oracle bug against a cited ISO
clause, a second independent oracle agreeing with Lean, upstream filing,
pinned in the immaculate lane as a Lean-right/oracle-wrong pair that
flips to MATCH — retiring the entry — when upstream fixes it,
individually [USER]-ruled, soft cap ≤ 10, and a grep-able code marker
`-- ISO-fix register R<n>` at the Lean site. Kind-2 OCaml-execution
artifacts (§0) are admitted BY CLASS under the referent ruling; the
register still lists them for visibility, the pin and the tray
cross-reference. Anything not listed here is a BUG-FIX (mirror + tray),
whatever a comment used to call it.

| entry | oracle behaviour (site) | ISO clause | 2nd oracle | tray | immaculate pin(s) | Lean code site | ruling |
|---|---|---|---|---|---|---|---|
| **R1** — **RETIRED 2026-11-07** (fix/half-mirrors-oracle, `docs/2026-11-07_half-mirrors-oracle-record.md`: the fork's oracle carries the `\?` arm — `decode.ml`, a fork-ahead delta, tray 10 "fixed in the fork"; both engines answer 63 in every literal form and the pins `g5-decode-question` / `zd-e2-ptr-string-literals` are `MATCH`; the `CerbDecode.lean` marker is a historical note). Historical text: | `'\?'` / `"\?"` make `decode_character_constant` FAILWITH (decode.ml has no `\?` arm; `translation.ml:3032` for the string-literal form): uncaught exception, exit 125 | C11 §6.4.4.4#1 (`\?` is a simple escape sequence), #4 (value = `'?'` = 63) | gcc exit 63; `"a\?b"` → bytes `97 63 98 0`; `ptr_string_literals.c` output = gcc byte-for-byte | 10 (+ string-literal addendum, noodle E2) | `g5-decode-question` ORACLE_CRASH / L=Specified(63); `zd-e2-ptr-string-literals` ORACLE_CRASH / L=Specified(0) + the gcc byte string | `CerbDecode.lean` `| "\\?" => 63` (marker `-- ISO-fix register R1`) | **ADMITTED** [USER 2026-09-03] |
| **R2** — **RETIRED 2026-11-07** (fix/half-mirrors-oracle, `docs/2026-11-07_half-mirrors-oracle-record.md`: the fork's oracle `escaped_char` mirrors `CerbDecode.escaped_char` arm for arm — `decode.ml`, a fork-ahead delta, tray 11 "fixed in the fork"; every byte 0..255 round-trips on both engines, measured, and the pins `g5-escape-roundtrip` / `zd-r2-highbyte` / `zd-r2-crash-digit9` are `MATCH`; the `CerbDecode.lean` marker is a historical note). Historical text: | `%c`-stored char round-trips through `Decode.escaped_char` (= `Char.escaped`, decimal `\ddd`, decode.ml:221-222) then the OCTAL reader (decode.ml:184-197) inside `formatted.lem:769-771` `store_chars_in_array`: 127 is stored as 87. The same round trip corrupts every stored byte ≥ 128 and every control byte (200 → 128, 255 → 173), and CRASHES the oracle (uncaught `decode_character_constant` failure, rc 125) on any byte whose decimal escape contains a 9 (19, 29, …, 190–199, e.g. 0xC3 = 195, the usual UTF-8 lead byte) — scope widened 2026-09-29 from the bug hunt's K-1 (`docs/2026-09-29_discrepancy-bug-hunt.md`); same mechanism, same fix | C11 §7.21.6.1#8 (`%c`: the `int` argument converted to `unsigned char` is written) | gcc 127; widened rows gcc 200 / 199 (measured 2026-09-30, `gcc -O0`) | 11 | `g5-escape-roundtrip` DIFF / L=Specified(127); `zd-r2-highbyte` DIFF / L=Specified(200) (oracle 128); `zd-r2-crash-digit9` ORACLE_CRASH / L=Specified(199) | `CerbDecode.escaped_char` (hex `\xNN`, exact round-trip; marker `-- ISO-fix register R2`) | **ADMITTED** [USER 2026-09-03]; scope widened [USER 2026-09-29] (the operator agreed with every point of the bug-hunt report and approved its fixes) |
| **R3** — **RETIRED 2026-11-07** (fix/half-mirrors-oracle, `docs/2026-11-07_half-mirrors-oracle-record.md`: the fork's oracle `memcmp` counts on `Z` — `impl_mem.ml`, a fork-ahead delta, tray 13 "fixed in the fork"; both engines report `UB_CERB002a` at the memop on every huge size and the pin `s4b-memcmp-hugesize` is `MATCH`; the `CerbMem.lean` marker is a historical note; the declared difference Z2-M-13, a negative count, retires with it: both engines run zero iterations). Historical text: | `memcmp` with a huge size: uncaught `Z.Overflow` at `impl_mem.ml:2660` `Z.to_int` — a host-int conversion raised BEFORE the semantic path (a KIND-2 OCaml-execution artifact, §1(d)) | (ii′) shape: no ISO answer for a UB program; the semantics' own checked per-byte load yields `UB_CERB002a` | the class ruling stands in for (ii′)(3): the referent is the logical semantics, and a host-language exception is not part of it ([USER 2026-09-03], `docs/2026-09-03_logical-semantics-referent-ruling.md`); tray 13's Z-native remedy on a scratch oracle build remains the check to run when the draft is filed, not a condition of admission | 13 | `s4b-memcmp-hugesize` ORACLE_CRASH / L=UB_CERB002a (stays as recorded) | `CerbMem.lean` memcmp (line-mirror minus the conversion; marker `-- ISO-fix register R3` at the `getBytes` size use, added 2026-10-03) | **ADMITTED BY CLASS (kind 2)** — the referent ruling [USER 2026-09-03] as read by the orchestrator (`docs/2026-09-03_logical-semantics-referent-ruling.md`, consequences list), CONFIRMED by the operator [USER 2026-09-05, option (2) agreed]; supersedes the Z1 entry's "ADMITTED CONDITIONAL on Z4's (ii′)(3)" |
| **R5** | `float_of_string` (`Impl_mem.str_fval`, `memory/concrete/impl_mem.ml:2523-2524`; the Lem-level `Cerb_floating.of_string`, `util/cerb_floating.ml:8-16`, reaches the same routine) → `caml_float_of_hex` (OCaml 5.4.0 `runtime/floats.c:355` `f = (double)(int64_t) m;`, `:369` `f = ldexp(f, exp);`) rounds TWICE for a subnormal result (the ≤64-bit mantissa → 53 bits → the subnormal's shorter precision): `0x8000000000000BFp-1082` reads as `0x1p-1023`, one quantum below the correctly rounded `0x1.0000000000002p-1023`. Scope: hexadecimal literals with more than 53 significant bits whose value is subnormal and whose 53-bit pre-rounding lands on a tie. The defect is the OCaml RUNTIME's, no Cerberus source involved (also R3's host-artifact class under the referent ruling [USER 2026-09-03]) | C11 §6.4.4.2#3, last sentence: "For hexadecimal floating constants when FLT_RADIX is a power of 2, the result is correctly rounded." (`tools/n1570.json`; the decimal/non-power-of-2 latitude in the same paragraph does not apply) | gcc exit 1 on the pin program (`return 0x8000000000000BFp-1082 == 0x1.0000000000002p-1023;`); Python 3 `float.fromhex` → equal, bits `0x0008000000000001` | `ocaml/01-float-of-hex-double-rounding-subnormal.md` (OCaml-target draft, TRUE BUG) + 40 (Cerberus-facing, INHERITED / minor) | `r5-hex-subnormal-double-rounding` DIFF / `L=VAL:{value: "Specified(1)", stdout: "", stderr: "", blocked: "false"}` (oracle `Specified(0)`); flips to MATCH and retires the entry when the OCaml runtime is fixed | `CerbFloat.lean` `roundToBinary64Bits` — the single exact rounding (marker `-- ISO-fix register R5`); the correctly rounded bits are also pinned in `test/Unit/FloatLiteralTest.lean` | **ADMITTED** [USER 2026-09-15] (agreed to the orchestrator's recommendation to admit the row as R5 and keep the correctly rounded conversion, and dispatched the worker; charter `docs/2026-09-11_codex-charter-semantics-audit-repairs.md` §6) |
| **R6** — **RETIRED 2026-10-30** (merge-base bump stage 1, `docs/2026-10-29_merge-base-bump-stage1-record.md` §6: upstream 766073467, carried by the new base `c3ff8c53f`, fixed `Cerb_floating.mul` to `( *. )` — the Cerberus #1009 fix; tray 01 closed as carried by the base; the `CerbFloat.lean` marker is a historical note). Historical text: | lem's `Float.floatMul` had the OCaml target `Cerb_floating.mul = (+.)` — ADDITION (`util/cerb_floating.ml:5`, a copy-paste slip next to the correct `add`/`sub`/`div`). UNREACHABLE: in the kernel constant-dependency closure of the exec entries and of the front-end entries (`tests/failure-probes/FailureReach.lean`, the failure-reach instrument; measured 2026-10-03: `FAILURE_REACH CerbFloat.floatMul false false`, while `CerbMem.opFval` is `true`) `CerbFloat.floatMul` is in neither; its only users are the generated `Defacto_memory.impl_op_fval` (the defacto model, not the executing concrete model, whose `op_fval` multiplies with `*.`, `impl_mem.ml:2529-2537`, mirrored by `CerbMem.opFval`) and float.lem's `NumMult` instance, which no lem code in either cone applies | C11 §6.5.5#4 (the result of `*` is the product) | gcc multiplies (any program) | 01 (Filed: Cerberus #1009, operator 2026-08-19) | none possible — no C program reaches the site, so criterion (iv)'s Lean-right/oracle-wrong pin cannot exist; the reachability claim above is what stands in for it | `CerbFloat.floatMul` (real multiplication; marker `-- ISO-fix register R6`) | **ADMITTED** [USER 2026-10-03] as option (2), the canonical unambiguous-mistake case with no semantic ambiguity, to be simply fixed (proposed by the worker 2026-10-03; record `docs/2026-10-03_total-arith-and-bookkeeping-record.md` §4, §8) |
| **R7** — **RETIRED 2026-10-30** (merge-base bump stage 1, `docs/2026-10-29_merge-base-bump-stage1-record.md` §4.7: upstream b3e11ea33, carried by the new base `c3ff8c53f`, moved sizeof/alignof out of the memory interface and computes them unbounded in `Ocaml_implementation.sizeof_ty`/`alignof_ty`; the four `Z.to_int al_n` reads are gone; the pristine oracle at `c3ff8c53f`, the fork oracle and Lean agree on all three pins, re-recorded `MATCH`; the `CerberusImpl.lean` markers are rewritten at M6). Historical text: | `_Alignas(N)` with `N` ≥ 2^62 (a power of two, front-end accepted): the member-alignment reads `Z.to_int al_n` in `Concrete.alignof` (`impl_mem.ml:248` struct, `:267` union) and in `Ocaml_implementation.alignof` (`ocaml_implementation.ml:483`/`:501`, the desugarer's `alignof_ty`) raise `Z.Overflow` (uncaught, exit 125, pristine AND fork) — a host-int conversion, the same KIND-2 class as R3: upstream's own Lem interface is unbounded (`implementation.lem:27` `alignof_ty … -> maybe nat`; `mem.lem:191` `alignof_ival` returns an `integer_value`), and `impl_mem.ml` itself marks this conversion class a known limitation (`:1063` "TODO: the Z.to_int on the sizeof() will raise Overflow on huge structs", likewise `:1143`, `:1216`, `:1558`, `:2810`) | (ii′) shape, as R3: upstream's own semantics defines the answer (the unbounded layout); C11 §6.7.5#3/#4 for the alignment rules it applies | the in-range analogues computed by the oracle itself: `offsetof` past a 2^62-aligned member = 2^62 and `sizeof` of the union = 2^62 on BOTH engines (offsetsof/union sizeof keep the `Z`); the 2^61 control `zd-ta-alignas-2p61-control` MATCH | none drafted yet | `zd-ta-alignas-huge-sizeof` ORACLE_CRASH / L=`Specified(0)` (sizeof = 2^63, `(int)` → 0); `zd-ta-alignas-huge-union-alignof` ORACLE_CRASH / L=`Specified(0)` (alignof = 2^62, `(int)` → 0); `zd-ta-alignas-huge-desugar` ORACLE_CRASH / L=`ERR:{msg: "MerrOther "Concrete.allocator: failed (out of memory)""}` — arithmetic in the record §7 | `CerbMem.alignofCtype_lemFuel` struct/union folds and `CerberusImpl.alignof_ty` (unbounded `Nat`; marker `-- ISO-fix register R7`) | **ADMITTED** — [USER 2026-10-03] on the pre-merge audit's F1 (`docs/2026-10-03_total-arith-pre-merge-audit.md`) agreed with the analysis and approved it (classify the alignment-overflow sites R3-style), under the synthesis [USER 2026-10-03] agreed to as option (1) (where upstream's own semantics defines the answer and only OCaml's machinery crashes on the way, Lean computes it). A separate row rather than an extension of R3: R3 is one site with its own tray (13) and pin, and each row retires on its own when upstream fixes its site; R7's sites, pins and ruling are different, only the class is shared |

R4 (`dynamic_addrs`, tray 19) is DEFERRED [USER 2026-09-03] — mirrored,
not admitted (charter §2.6). The gate that asserts the register and the
marker set are in bijection is owed (charter §1.4 (vii)); today the
markers are `CerbDecode.lean` R1/R2, `CerbMem.lean` R3 (memcmp, added
2026-10-03), `CerbFloat.lean` R5 R6, `CerbMem.lean`/`CerberusImpl.lean` R7 (`grep "ISO-fix register R"`;
R6 and R7 RETIRED 2026-10-30 by the merge-base bump, R1, R2 and R3 RETIRED 2026-11-07 by the oracle-side fixes of
fix/half-mirrors-oracle (contract D18) — their markers are historical notes, kept so the grep still finds the
sites; the live register is R5 alone).

## 2b. The named-deviation register (class (e))

| Id | Difference and mechanism | Why not mirrored or refused | Witnesses | Lean site | Mover | Status |
|---|---|---|---|---|---|---|
| **N1** | A function pointer's NUMBER, observed through an integer conversion (`(intptr_t)&f`), the bytes of a stored function pointer, or `%p` of `(void*)fp`. In libc mode the same numbering artefact also changes function IDENTITY on the oracle: its funptrmap is keyed by number alone (`impl_mem.ml:1206`, upstream FIXME `:1044`), and a user function can draw the number of a libc static and replace its entry, so the oracle calls the wrong function (a spurious UB041 in the witness) where Lean, numbering from one supply, is correct (bug hunt BUG-1, 2026-09-29; tray 48; witness `zd-funptr-libc-conflate` DIFF / L=`Specified(1)`). Both engines serve the function symbol's number (`impl_mem.ml:1203-1220`, `:1047`; mirrored in `CerbMem.memValueToBytes`/`reconstructValue`), but that number is a fresh-supply artefact: the oracle's Core parser draws one per `std.core` symbol before the user TU (`core_parser.mly:184,220`), `CoreParser.lean` mints hashes. nolibc: oracle = Lean + 483 on the probes | Mirroring would mean reproducing the oracle's draw count for `std.core` (a numbering dependency the §5 renumbering principle calls a defect). Refusing: every stored function pointer uses these bytes, and `%p` prints through the pure printer with no memory state, so a precise refusal needs a byte-representation change. The integer conversion was refused for a few hours and broke libc's `atexit`, which round-trips a function pointer through `uintptr_t` (`runtime/libc/src/stdlib.c:194-199`); a round trip never observes the number, so refusing the conversion refuses correct programs (`docs/2026-09-28_funptr-int-refusal-record.md`) | `zd-funptr-int-direct` and `zd-funptr-int-voidptr` DIFF / L=`Specified(47)` (oracle 530); `zd-funptr-bytes-deviation` DIFF / L=`Specified(19)` (oracle 502); `zd-funptr-printf-deviation` DIFF / L=`(@empty, 0xa0)` (oracle `0x283`); the round trip is served and MATCHes (`zd-funptr-call-control`, libc_exec `040`/`041` atexit) | `CerbMem.intfromptr` `PVfunction` arm and `CerbMem.memValueToBytes` `PVfunction` arm (marker `-- named-deviation register N1`) | none planned: upstream artefact, tray 46; a representation change could refuse it later | **ADMITTED** [USER 2026-09-28] (agreed with option (1); named deviations are acceptable where the mismatch cannot easily be resolved); integer channel added [USER 2026-09-28] (agreed to the proposed `atexit` handling); libc-mode identity consequence added [USER 2026-09-29] (agreed on every point and approved the fixes) |
| **N2** | A NaN's sign and payload bits in memory. Lean stores a float as `Float.toBits`, which canonicalizes every NaN to `0x7ff8000000000000` (measured; the disassembly of `lean_float_to_bits` in Lean 4.32.2 is `ucomisd; movq; movabs $0x7ff8000000000000; cmovnp`; re-measured by value on Lean 4.35.0 at the toolchain move, 2026-10-26: `Float.toBits` of `0/0`, `-(0/0)`, `Float.ofBits 0x7ff0000000000001` and `Float.ofBits 0xfff8000000000000` all read `0x7ff8000000000000`); the OCaml stores `Int64.bits_of_float` (`impl_mem.ml:1190`), which keeps them. Observed through the bytes of a stored NaN, union punning, `memcpy` of a double into an integer, and libc code that reads a double's bytes (e.g. a `signbit`) | Mirroring: Lean has no portable access to a NaN's bits (`Float.toBits`, `toString` and `toUInt64` all lose them). Refusing: every C variable lives in memory in this model, so refusing to store a NaN would refuse every program that merely computes one (e.g. to test `isnan`); the stored bytes carry no record that they came from a NaN, so no read-side refusal is precise. Printing a NaN with `%f` IS refused (it is precise; `CerbFloat.formatFixed`) | `zd-nan-bytes-deviation` DIFF / L=`Specified(127)` (oracle 255, gcc 255) | `CerbMem.memValueToBytes` `MVfloating` arm, both forms (marker `-- named-deviation register N2`) | a bit-level float representation (C floats as bit patterns with IEEE arithmetic in Lean, following x86 NaN rules; queued arc, TODO.md, [USER 2026-09-29] agreed to queue it as proposed); a native float-bits seam was rejected (a new kernel-opaque boundary, host-CPU-dependent); upstream note `lean4/03` | **ADMITTED** [USER 2026-09-29] (agreed on all three points, on the orchestrator's recommendation to register the pre-merge audit's F2 as N2) |
| **N3** | Float constants in the libc Lean loads. Lean loads libc from the pinned text dump `tests/libc/libc.core`, which the oracle's Core printer writes with `%.12g` (`pp_core.ml:279-282`); the oracle runs the compiled `libc.co`, whose doubles are exact. The one lossy literal is line 60849, `1.84467440737e+19` for `0x1p64` = 2^64 (`runtime/libc/src/internal.c:303`, decfloat), parsed back 9 551 872 below 2^64, so Lean's `strtod` sets `ERANGE` near `DBL_MAX` where the oracle does not. ISO C11 §6.4.4.2#3 requires `0x1p64` to be exactly 2^64: the oracle is right, Lean is wrong | Fixing it within the dump needs an exact printer; an opt-in printing mode used only for the dump was rejected ([USER 2026-09-30]: deviations are not fixed with special-case paths that work only in one situation); the principled fixes (a round-tripping Core printer everywhere, or building libc from its C sources, which also fixes Z1-A1's missing libc locations) are queued work. No precise refusal exists | the inventory check `scripts/check_libc_float_literals.py` (row 1): every float literal of the dump = the reviewed register `scripts/libc_float_literals.txt` (24 literals, 1 LOSSY-N3), as multisets, both directions; a 12-significant-digit literal may not be registered exact; 8 plants | `CoreParser.lean` float-literal note (marker `NAMED DEVIATION N3`) | a round-tripping Core printer, or libc built from its C sources (TODO.md) | **ADMITTED** [USER 2026-09-30] (chose option (3) for now, leaving (1) or (2) as possible later work) |
| **N4** | A UB raised INSIDE C-library code reports no source location on the Lean engine: `loc: "<unknown location>"` where the oracle reports the C location (witness since 2026-11-04: `tests/libc_exec/042-strlen-unterminated-loc.c`, `strlen` on an unterminated array, the load in musl's loop at `string.c:357` — oracle `UB_CERB002a_out_of_bound_load … loc: "<357:9--357:11>"`, Lean the same UB at `<unknown location>`; the first witness, `016-strstr-twoway-oob.c` (two-way `strstr`, `memcmp(n, n+p, ms+1)` at `string.c:265`, oracle `<265:22--265:26>`), carried the class from 2026-10-30 until the macro-type-rank fix of 2026-11-04 removed its out-of-bounds read, which was tray 20's 32-bit narrowing of `ip+1` inside the library — both engines now answer `Specified(10)` = gcc, and the row is `MATCH`; the limitation itself is unchanged). Mechanism: Lean runs libc from the pinned Core TEXT dump `tests/libc/libc.core`; the oracle's Core printer emits no location annotations (`pp_core.ml` `show_locations = false`, `maybe_print_location` prints nothing) and `CoreParser.lean` has no grammar for them, so every memop/load/store inside libc runs with an empty annotation list on Lean while the oracle's in-memory Core keeps the C locations. Latent until upstream f4a3a3d54 (base `c3ff8c53f`) made `memcmp` load at the memop's `loc` (before: `Cerb_location.unknown` on the oracle too, so the row matched by coincidence). | A transport limitation, not a semantic difference: the verdict, value, stdout and stderr agree; only the location field is missing on Lean, and the oracle's location is the reference. Fixing it is a transport slice (printer, parser, libc re-pin, quotation impact), queued in TODO. Since contract D15 (2026-11-06) a printf-format UB of a libc-mode program (`UB153b`, `Invalid_format`, …) is raised inside the library's `vfprintf` (`stdio.c:717`), as `fprintf`'s always was, so such programs join this class (`tcc/17_enum` on the ci-sweep scoreboard; none in a gated libc-mode baseline). | `tests/libc_exec/042-strlen-unterminated-loc.c` (`test_libc_exec.sh` class `LOC_ONLY`, reviewed in `tests/libc_exec/dispositions.txt`; `test_inner_arg_temps.sh` class `LOC_ONLY-FIRST` with a dated `disposition` in its baseline; 016's retired lines are kept there as comments); both lanes' selftests plant the classifier (the pair accepted; a real Lean location, a differing UB, an oracle unknown, a length or other-observation difference rejected) | `CerbMem.memcmpM` → `loadM` (the mirror is faithful: it reports the `loc` it is given); `Main.loadLibc`/`CoreParser` (the transport) | the queued slice "locations in the Core text transport" (TODO) | OPEN, declared 2026-10-30 ([AGENT], orchestrator ruling on the merge-base bump stage 1 finding; the operator may overrule) |

## 3. Every known Lean-vs-oracle difference, by class

The enumeration is the census — charter
`docs/2026-09-03_zero-discrepancy-design.md` §2 (77 rows at birth + the
Z1/Z2 additions §2.4b/§2.4c), one row per known difference with its
class, evidence and disposition; rows change class only by a commit that
cites its evidence. This section is the standing summary of what is NOT
a bug today and what is a bug still open, in the class vocabulary.

**(a) message text** — the members listed in §1(a). Nothing else.

**(e) named deviations** — the §2b register (N1: a function pointer's
number through an integer conversion, its bytes or `%p`; N2: a NaN's sign
and payload bits in memory; N3: float constants rounded in the pinned libc dump).
Nothing else.

**(b) resource — VIOLATIONS with named movers (bugs, not limits):**

- *Zero-initialised static aggregates above ~8 × 10^6 elements* HANG
  (exit 124, CPU/wall < 0.1; `char g[10000000]` does not complete,
  `char g[8000000]` does; the oracle completes 10 M in ~76–246 s). The
  mechanism is the Lean runtime entering closures by call in a
  function-typed monad's run loop (one `lean_apply_*` frame per element)
  plus the runtime's overflow-handler deadlock (tray `lean4/01`); record
  `docs/2026-09-02_mem-scale-record.md` §S1'. Movers: a lem-backend
  run-loop rendering of the monadic list combinators (lem-lean; TODO.md)
  and the upstream `.lem` accumulate-and-reverse shape (tray 18). Not a
  stack-size knob (a bigger stack only moves the silent onset).
- *Byte-list memory representation* — a large or program-computed
  allocation the oracle never touches is materialised on Lean
  (`tests/suite/parsing/array.c` out-of-memory panic; `pr20621-1.c`;
  `mem_malloc_4gb_lazy.c` OOM-KILLED at 6G). Mover: the representation
  change (chunked/sparse bytes with a compact unspecified-region form —
  `CerbMem.lean` byte path; profile first). Z2-M-04 already made
  `allocate_region` lazy for the untouched case, which moved
  `mem_calloc_overflow.c` from OOM-KILLED to agreement (Z4 docs record
  §2).
- *Exhaustive-mode wall-clock margins* — Lean is ~15–20× slower on
  recursion-heavy shapes with the same verdicts at a larger bound.
  Tolerated ONLY per row with measured completion: `pr63209.c`,
  `pr69320-4.c` have it (AGREE at 60–90 s); the 9 csmith `TIMEOUT` rows
  and the 11 gcc-lane `SKIP_LEAN_TIMEOUT` rows do NOT yet — each is a
  (b)-VIOLATION pending evidence until measured once (the code half of
  Z4).
- *(b)/fuel*: fuel exhaustion (`lem: fuel exhausted`, the FUEL class in
  every classifying lane; `sia_csmith_477/769` at the lane bound) — the
  accepted class, with the parameter (§7).

**(c) missing features — loud, attributed refusals (not bugs):**

- *Semantics switches* (`--switches=…`, `--iso`): since PNVI arc S4 (2026-10-07,
  `docs/2026-10-07_pnvi-s4-lane-record.md`) `--switches=PNVI_ae_udi` is supported
  as a whole set, matched against the oracle by `scripts/test_pnvi.sh`
  (LADDER Tier A row 14; instance `⟨[.PNVI .AE_UDI]⟩`). The second supported
  whole set is `--switches=inner_arg_temps` (instance `⟨[.inner_arg_temps]⟩`),
  with matched runtime/calling convention, separate libc pins and the row-15
  lane described below. Normal remains the default. Both cmdliner forms are
  accepted. `--call` under inner_arg_temps is a named refusal because its
  injected call site implements Normal only. Every other value is REFUSED, each element with its reason (`Main.judgeSwitches` /
  `refuseSwitches`; exit 2, attributed; [AGENT] Q7 recommendation "REFUSE now … plumbing … is
  not wanted", accepted [USER 2026-09-03] for the rest): the other switch names, plain `PNVI`/`PNVI_ae` (unvalidated,
  design §F.3), mixed lists, `--iso`, and the two places the ORACLE is fail-open
  (design §C.5) — an override in one list (**R-PNVI-11**: the oracle prints "would override
  a previous switch --> ignoring." and runs on) and an unknown name (**R-PNVI-12**: "failed
  to parse switch … --> ignoring."); witnesses `scripts/check_cli_refusals.sh` (row 1).
  **Refusals inside the PNVI-ae-udi semantics** — class (c), [USER 2026-10-05] accepted the
  PNVI recommendations except for mirroring crashes and obviously wrong behaviour, which are
  to be refusals: the upstream arms on the PNVI path that crash, print debug output or call
  themselves wrong are `CerbMem.pnviRefusal` refusals (exit 134 under `LEAN_ABORT_ON_PANIC`,
  message `PNVI_ae_udi refusal (unsupported upstream arm): R-PNVI-nn: …`, design §G, §H):
  R-PNVI-01 (`combine_prov`'s `Prov_symbolic` arm, impl_mem.ml:390-394) and -01b
  (`provs_of_bytes`, shadowed by -01), -02 (`find_overlaping`'s `assert false`), -03 (its
  silently dropped third candidate), -04 (`lookup_iota`'s `Not_found`), -05 (`abst`'s "This is
  wrong" `DoubleAlloc` arm), -06 (pure `array_shift_ptrval` on a symbolic pointer), -07
  (`case_ptrval` on a symbolic pointer), -08 (`diff_ptrval`'s invariant failure), -10 (the
  stdout `Printf.printf` arm of `eff_array_shift_ptrval`). **Fork ≠ Lean on these rows, by
  design**: where the oracle crashes (-01, -06, -07 in the lane) or answers through the
  flagged arm (-05), Lean refuses; the lane records each such row as `REFUSAL R-PNVI-nn
  ORACLE_CRASH|ORACLE_VERDICT` with the oracle's side hash-pinned — a registered refusal,
  never agreement, never "both crash alike". Witnessed in the lane: -01 (4 upstream litmus
  files), -05, -06, -07 (`tests/pnvi_refusals/`); the others by compile-time pins
  (`test/Unit/PnviArmsTest.lean`); reach: -01b/-02/-04 (unreachable by invariant) and -03
  (UNKNOWN) are the failure-reach register's reviewed rows, while -08 and -10 are MONADIC
  sites (`pnviRefuseM`) outside that pure-site census — their reach is UNREVIEWED.
  **Default path unchanged** (design §H, §H.1): the (A)/(B)/(C)-shaped upstream sites that are
  ALSO on the default path stay exactly as before (mirrored fail-stops / kill-without-print),
  including `eff_array_shift_ptrval`'s `PVfunction` arm — R-PNVI-09, reclassified a
  default-path look-alike and NOT placed — pending the queued default-path consistency review;
  the default set `[]` stays bit-identical (every default lane at its baseline).
  Matched default-switch mode is the contract for every other input; since 2026-09-05 the `CerbGlobal`
  config/switch surface is eleven plain `def`s of the driver's DEFAULT
  configuration (kernel-transparent, `rfl` lemmas — no opaque boundary
  row remains; `docs/2026-09-05_cerbglobal-defs-record.md`), so every
  `Switches.has_switch` read in the exec cone evaluates as the oracle's
  default by definition;
  since the seam-hygiene slice (2026-09-19, `docs/2026-09-18_seam-hygiene-record.md`
  §4) every switch-conditioned arm of `impl_mem.ml` is written in `CerbMem` in the
  explicit `if has_switch … then <loud kill> else <default>` shape — `CerbSwitch`
  carries the four switches those arms test (`strict_pointer_equality`,
  `strict_pointer_relationals`, `pointer_arith PERMISSIVE|STRICT`,
  `zero_initialised`, mirroring `switches.ml`), so the specialisation to the empty
  set is kernel-visible (`CerbGlobal.has_switch_*_eq`, by `rfl`; since PNVI arc S1, 2026-10-05, the switch set is the
  instance-implicit parameter `[CerbGlobal.Switches]` and the facts are `has_switch_*_default` at `⟨[]⟩`, the
  instance `Main.lean` supplies — `docs/2026-10-05_pnvi-s1-switch-parameter-record.md`) and greppable, and
  the Z2 record's formerly DECLARED row Z2-M-20 is closed; `using_concurrency` is `def … := false` with
  `using_concurrency_eq : using_concurrency () = false := rfl`, its
  parameterisation remains separate work; the concurrency feature branch is parked.
  The oracle's switches CHANGE the answer (under `PNVI_ae_udi` an integer→pointer UB043
  becomes a value), so each unsupported switch is a feature we do not have, not a
  difference we hide; `PNVI_ae_udi` is the one we have, under its own lane.
- *Concurrency* (`--concurrency`): REFUSED, attributed — "not supported;
  the oracle's own mode is non-functional at `b9aeedcb4`" (`internal
  error: CONCURRENCY IS BROKEN`, `nondeterminism.ml:64` via `smt2.ml:38`).
  In matched mode atomics run sequentially and AGREE on both engines
  (`elab_atomic_qualifier_seq.c`, 8 traces each). The operator declared the SC prototype failed on
  2026-09-24 (ruling in TODO.md). It and `feature/concurrency` are parked
  records, with no announcement dependency. The refusal is the contract.
- *CerbFS*: REFUSED IN FULL since 2026-09-28 (contract D2, [USER
  2026-09-28] chose refusal as the safer option;
  `docs/2026-09-28_cerbfs-refuse-all-record.md`): every one of the 25
  `fs_*` operations, including `read` on any fd (so C-level stdin),
  fails loudly (`PANIC … CerbFS refusal (fail-closed fs-model boundary):
  <op> …`, exit 134). `write`/`vprintf` on fds 1/2 never reach CerbFS
  (the driver routes them to the stdout/stderr records). The served
  subset it replaced had thin positive coverage and served a wrong answer
  on path spellings (the external pathleak report,
  `docs/2026-09-28_cerbfs-path-hotfix-record.md`). Mover: a
  SibylFS-faithful filesystem model (TODO.md).
- *Inline assembly* (contract D9, 2026-10-05; [USER 2026-10-05] ruled that
  inline asm is a loud refusal; `docs/2026-10-05_asm-refusal-record.md`):
  REFUSED in BOTH engines — a refusal, not an ISO fix (it invents no asm
  semantics; §2 is untouched). Upstream erases inline assembly: an asm
  statement desugars to a skip (`cabs_to_ail.lem`, "TODO: erasing inline
  assembly for now") and an asm label on a declarator is dropped by the
  parser (`c_parser.mly` `asm_register`), so a program whose meaning lives in
  its asm ran as if it were absent (real-C census §4.5: `Specified(1)` on both
  engines where gcc gives 5). Now an asm statement — basic, extended,
  `asm goto`, reached or not — fails desugaring in the SHARED `.lem`
  (`Desugar_NotYetSupported "inline assembly (asm statement) is
  unsupported"`: oracle exit 1 with `feature not yet supported: …`; Lean
  `--batch` exit 1 with `Error {msg: "desugaring failed at <asm loc>"}`, the
  cause line naming the feature without `--batch`), and an asm label fails in
  the SHARED parser (`unimplemented keyword 'asm (inline assembly label on a
  declarator is unsupported)'`, exit 1, `--exec` and `--cabs-json` alike — no
  Cabs reaches Lean). Not attributed, but already loud upstream: file-scope
  `asm(...)` (not in the grammar — a syntax error) and `__asm(...)` (an
  undeclared identifier). Witnesses: `scripts/check_asm_refusal.sh` (row 1).
  No gated lane row moved; five Tier C scoreboard rows (`torture_not_std_compliant`)
  move MATCH → reject when the scoreboard is next re-recorded. A deliberate
  fork ≠ pristine difference (below; `scripts/fork_drift_manifest.txt`).
- *Item G: two upstream TODOs of the concrete memory model* (contract D10,
  2026-10-20; [USER 2026-10-20] ruled that where upstream left a case to a TODO
  the fork leaves it or refuses loudly, never inventing a verdict;
  `docs/2026-10-20_item-g-refusals-record.md`): REFUSED in BOTH engines — a
  refusal, not an ISO fix (no UB verdict is invented; §2 is untouched).
  (G1) `memcpy` on overlapping objects: upstream's `impl_mem.ml` `memcpy`
  carries `(* TODO: if ptrval1 and ptrval2 overlap ==> UB *)` (b9aeedcb4
  :2636) and copies byte-wise, so both engines gave `Specified(7)` on tray 56's
  witness; now the memory model's copy dies when both pointers are concrete
  in the same allocation (`Prov_some`), or both are device-memory pointers
  (`Prov_device`: the fixed `device_ranges` an integer cast reaches; the
  pre-merge audit's P2-1 probes `(char*)0xABC`/`(char*)0x40000000` answered
  `Specified(5)`/`Specified(111)` on both engines before the arm), with
  intersecting `[a1, a1+n)`/`[a2, a2+n)`, `n > 0`; the remaining shapes
  cannot complete a copy (`Prov_none` fails at the first byte,
  `Prov_symbolic` dies in the pure `array_shift_ptrval`, `PVnull`/`PVfunction`
  fail in `load`) — except one NAMED RESIDUAL, still served on both engines:
  an allocation/device pair, reachable only when an allocation lies inside a
  device range, i.e. under the fork-only `--address-space-top` (outside
  CONTRACT §2's promise; `Specified(56)` on both at top 2756), not refused
  because without the allocation's bounds, which `memcpy` never consults, it
  cannot be told from an out-of-bounds run into device memory (record §2). It
  fires before ANY access check (a dead or out-of-bounds overlapping copy is
  refused, not reported as that UB) (oracle `failwith`; Lean
  `CerbMem.memcpyM` `failwithI`):
  `Concrete.memcpy: refused - memcpy on overlapping objects (…) - the fork
  refuses rather than decides (item G1, 2026-10-20)`. (G2) an allocation with
  an alignment that is not a positive power of two: upstream's `std.core:385`
  `aligned_alloc_proxy` checks only `size rem_t align = 0` and the allocator
  rounds to any alignment, so `aligned_alloc(3, 9)` allocated (tray 57); now
  the ALLOCATOR of both memory models dies, after its out-of-memory kill and
  before the remainder (oracle `failwith`; Lean `CerbMem.allocator`, the leaf
  carried as the message of a kill so `allocator_active_sound` keeps its
  hypothesis-free statement): `Concrete.allocator: refused - allocation with an
  invalid alignment N (…) - the fork refuses rather than decides (item G2,
  2026-10-20)`. Alignment zero is OUT OF SCOPE and unchanged (tray 34's
  `Division_by_zero` at `std.core:385`'s `rem_t`). Shape: oracle uncaught
  `Failure`, exit 125; Lean abort under `LEAN_ABORT_ON_PANIC=1`, exit 134, the
  texts byte-identical — since 2026-10-26 (quotation hygiene Q3, the design-v2
  §10 amendment) the Lean text is the `detail` (after `Refused: `) of an
  outcome-protocol REFUSAL envelope on the panic channel, boundary `memory`,
  item `Concrete.memcpy` / `Concrete.allocator`, `upstream` citing the TODO;
  the witness decodes it with the shared codec and compares the detail with
  the oracle's text. Measured 2026-10-20 over every exec-type lane: the
  alignments reaching the allocator are 1, 2, 4, 8, 16 and — on exactly one
  row — 3; `_Alignas(3)` is a front-end constraint violation and never reaches
  it. Witnesses: `scripts/check_item_g_refusals.sh` (row 1). Two gated lane
  rows were literally these cases — `tests/coverage/mem4/mem4-020-memcpy-overlap.c`
  (Tier A row 3, "the observable is what each engine reports") and
  `tests/libc_exec/009-aligned-alloc-3.c` (row 5, the Z2 alignment-arithmetic
  control) — each a deliberate control of the superseded stance; both are
  RETIRED with their baseline rows ([USER 2026-10-20]: the witness script
  carries their purpose — the refusals, and the valid-alignment arithmetic
  controls). A deliberate fork ≠ pristine difference (below).
- *Union initializers designating a non-first member, item U* (contract D11,
  2026-10-20; [USER 2026-10-20] ruled, under the same rule as item G, that union
  initializers are refused rather than fixed and that no initialization
  semantics is claimed obvious; `docs/2026-10-20_union-init-refusal-record.md`):
  REFUSED in BOTH engines — a refusal, not an ISO fix (§2 is untouched). The
  LIVE initializer desugarer is `frontend/model/desugaring_init.lem` (called
  from `cabs_to_ail.lem:3527-3528`; `cabs_to_ail.lem`'s own `constructValue`
  is dead code), whose `constructValue_aux` builds EVERY braced union
  initializer as the FIRST member whatever the designators say (upstream's
  `TODO: this is only correct if the first member was the one initialised`,
  b9aeedcb4 :576, and its level-0 print `constructValue_aux: is WRONG for
  union ==> always assigning the first member`, :592; the init-map key
  `Elem_union` has no member identity), so `union U { int i; unsigned char
  c[4]; } u = { .c = {1,2,3,4} }` gave `u.c[0]*100 + u.c[3]` = 0 on both engines
  (gcc 104) — twelve such rows in tray 59 (a). Now `moveTo_aux`'s Union arm —
  the one place the designated member is decidable — `error`s when a member
  designator on a union names a non-first member (any depth, any storage
  class, arrays of unions, nested unions, compound literals, a union inside a
  struct): oracle `Cerb_debug.error` (`internal error: <text>` + uncaught
  `Failure`, exit 125), Lean `failwithI` (abort, exit 134), one text by
  generation: `Desugaring_init.moveTo_aux: refused - union initializer
  designating a member other than the first (union U: designator .c, first
  member i); C17 6.7.9#17-19 (…); upstream's desugaring_init.lem
  constructValue_aux builds every braced union initializer as the FIRST member
  whatever the designators say (…) - the fork refuses rather than decides
  (item U, 2026-10-20)`. Unchanged and agreeing with the oracle: positional and
  first-member-designated forms (incl. `{ 9, .a = 2 }` → 2, so the one predicate
  covers mixed lists: a mixed list is silently wrong only when it names a
  non-first member), `{ 0 }` on a smaller first member (Unspecified on both),
  a union inside a struct positional or first-designated; the anonymous-union-in-struct
  path, which this refusal never reached (members spliced into the enclosing struct),
  is refused by D12 since 2026-10-26 (its control retired from the script). Measured 2026-10-20
  over every union-containing program of `tests/` (39 outside csmith, 1285
  csmith, Tier B), `lean_frontend/corpus`, the CN, libxml2 and pKVM sources
  and the libc (libc.co rebuilt under the new desugarer; the 12 metadata TUs
  regenerated): exactly ONE gated program refuses —
  `tests/coverage/union3/union3-003-union-init.c` (Tier A row 3, `{ .c = 'A' }`
  with `c` the second member, right before only by representation overlap) —
  REPORTED under the slice's STOP rule and then RETIRED with its baseline row
  ([USER 2026-10-20], the item-G precedent for a control of the superseded
  stance: the project tolerates no silently wrong answer, and a MATCH on a
  wrong answer is not evidence; the witness script carries its shape). Witnesses: `scripts/check_union_init_refusals.sh` (row
  1). Not refused, reported (tray 59 (b)): a struct/union VALUE as a member
  initializer and a designated union compound literal in the initializer
  position are constraint violations on both engines; the anonymous-union
  layout (59 (c), `sizeof` 12, no aliasing) is D12's class. A deliberate fork ≠
  pristine difference (below).
- *Anonymous struct/union members, the upstream-uncertainty survey's cluster A*
  (contract D12, 2026-10-26; [USER 2026-10-20] ruled in the survey
  (`docs/2026-10-20_upstream-uncertainty-survey-record.md` §0/§2.1) that they are
  refused in the shared Lem and reported upstream, tray 60; [USER 2026-10-26]
  dispatched the slice; `docs/2026-10-26_anonymous-members-refusal-record.md`):
  REFUSED in BOTH engines — a refusal, not an implementation (§2 is untouched).
  Upstream's `desugar_struct_declaration` (`frontend/model/cabs_to_ail.lem`;
  pristine b9aeedcb4 :2697) handles a struct-declaration with NO declarator whose
  type specifier is a tagless struct/union (C17 6.7.2.1#13) by returning the
  anonymous member's member list, splicing it flat into the containing aggregate
  (`struct S { union { int b; char c; }; int d; }` desugars to `struct S { int b;
  char c; int d; }`, under upstream's own `this may be WRONG ==> anonymous
  Struct/Union` prints), so the member loses its own storage: `sizeof` 8 where gcc
  has 4, no aliasing between `b` and `c`, brace-elided initializers one slot late
  (`{1, 2, 3}` puts the 3 into `c` and leaves `d` 0), false UB081/UB036/pointer-
  equality verdicts — 25 silent-wrong probes, both engines and pristine agreeing;
  designated initializers naming the members were the one shape that answered
  right, by name lookup alone. Now that arm `error`s at the member's DECLARATION
  (whether or not the type is used; nested members at the innermost; a typedef'd
  tagless specifier used bare, block scope, compound literals, `_Alignas` all
  refuse): oracle `Cerb_debug.error` (`internal error: <text>` + uncaught
  `Failure`, exit 125), Lean `failwithI` (abort, exit 134), one text by
  generation naming the member's kind: `Cabs_to_ail.desugar_struct_declaration:
  refused - anonymous union member (a struct-declaration with no declarator whose
  type specifier is a tagless union; C17 6.7.2.1#13); upstream splices its members
  into the containing aggregate's member list (…) - the fork refuses rather than
  decides (survey cluster A, tray 60, 2026-10-26)`. Unchanged and agreeing with
  the oracle: the same shapes with NAMED members (`union { … } u;` elided, braced,
  sizeof, aliased; a named struct inside a struct; a tagless type WITH a
  declarator; a tagless file-scope object); a TAGGED struct without a declarator,
  a typedef'd tagged specifier and `int;` stay the 6.7.2.1#2 constraint violation.
  Measured 2026-10-26 on the new oracle over every corpus the lanes walk (5567
  non-csmith files incl. the libc, CN and pKVM sources; 1669 csmith): exactly ONE
  gated program refuses — `tests/coverage/struct/struct-008-anon-struct.c` (Tier A
  row 3, MATCH 12: an anonymous struct accessed by name) — RETIRED with its
  baseline row per the charter under the item-G/union3-003 precedent (a MATCH on a
  case the fork now refuses is not evidence; the witness script carries its
  shape); the union-initializer script's anonymous-union control (D11's named
  carve-out) retired likewise, its shape a witness here. Two ci-sweep scoreboard
  rows (no baseline) change class at their next deliberate re-record:
  `gcc-torture/breakdown/success/anon-1.c` (MATCH → both engines refuse) and
  `suite/desugaring/13-non_anonymous_empty_sdecltors.error.c` (its first line is an
  anonymous member; CERB_REJECT → the refusal). Witnesses:
  `scripts/check_anonymous_members_refusal.sh` (row 1), every witness pinning its
  whole text. A deliberate fork ≠ pristine difference (below).
- *Compound assignment whose left operand contains a side effect, the
  upstream-uncertainty survey's cluster B* (contract D13, 2026-10-29; [USER
  2026-10-20] ruled in the survey (`docs/2026-10-20_upstream-uncertainty-survey-record.md`
  §2.2/§3) that it is refused in the shared Lem and the one-binding elaboration
  filed upstream, tray 61; [USER 2026-10-29] dispatched the slice; `docs/2026-10-29_compound-assignment-refusal-record.md`):
  REFUSED in BOTH engines — a refusal, not an implementation. Upstream's
  `AilEcompoundAssign` arm (`frontend/model/translation.lem`; pristine b9aeedcb4
  :2505-2531) rewrites `E1 op= E2` to `E1 = E1 op E2` and elaborates `E1` twice,
  under its own `TODO: this elaboration is wrong because it duplicates any
  side-effect in E1` (:2506): a call in the lvalue runs twice (`a[g()] += 4` 24,
  gcc 14) and `a[i++] += 5`, `*p++ += 7`, `a[--i] += 6`, `(p++)->v += 5`, a comma
  in the subscript are reported as `UB035_unsequenced_race` (false: C17 6.5.16#3,
  6.5.16.2#3) — 9 silent-wrong probes, both engines and pristine agreeing. Now the
  arm `error`s when a syntactic walk over `e1` finds a postfix `++`/`--`, an
  assignment, a compound assignment (the prefix forms), a comma, a call (pure or
  not), an assert, a `va_*` builtin, a statement expression or a compound literal
  anywhere inside it: oracle `Cerb_debug.error` (`internal error: <text>` +
  uncaught `Failure`, exit 125), Lean `failwithI` (abort, exit 134), one text by
  generation with the location prefix (`<file>:<line>:<col>:: `, the cursor on the
  operator): `Translation.translate_expression: refused - compound assignment
  whose left operand contains a side effect (…) - the fork refuses rather than
  decides (survey cluster B, tray 61, 2026-10-29)`. The stop is a pure `error`
  and not the neighbouring GNU `?:` arm's `E.record_error_at`: measured, the
  constant-expression mini-run (`mini_pipeline.lem:157`, plain `runStateM`)
  discards a recorded error and executes the placeholder (the `?:` arm in an
  enum, a `case` label, a `_Static_assert` or an array size dies with an
  unrelated text on both engines; a `case (a[i++] += 1):` label reaches that run
  point and now gets the attributed refusal). Declared approximations: every
  call counts and a `_Generic`'s controlling expression and every association,
  selected or not, are walked (over; review P3-1); a
  VOLATILE read inside the lvalue's address computation is NOT counted (under,
  against 5.1.2.3#2 — on the Core the volatile object itself is loaded once by
  the rvalue copy, only a volatile subscript twice; `volatile` has no semantics
  in the model). Unchanged and agreeing with the oracle: a side effect in the
  RIGHT operand only, plain `=`/`++` on a post-incremented subscript, `*p += 1`,
  `s.v |= 4`, `a[f] <<= 2`, a volatile object or subscript, a `sizeof` operand
  (the desugarer types it away); the bit-field case stays the `feature not yet
  supported: bit-fields` rejection. Measured 2026-10-29 on the new oracle through
  elaboration over every corpus the lanes walk (5591 files under `tests/`,
  `lean_frontend/corpus` and the CN corpus; 1669 csmith; the libxml2 and pKVM TUs
  with their lanes' arguments; the libc restaged): NO baselined row moves; one
  ci-sweep scoreboard row (no baseline) changes class at its next deliberate
  re-record, `gcc-torture/breakdown/success/990222-1.c` (`(*--ptr += 1)`;
  `UB_MATCH UB:UB035_unsequenced_race` → the refusal). Witnesses:
  `scripts/check_compound_assignment_refusal.sh` (row 1), every witness pinning
  its whole text, location included. A deliberate fork ≠ pristine difference
  (below).
- *The macro integer types' conversion rank, tray 20* (contract D14, 2026-11-04; [USER
  2026-11-04] approved the fork fix; record `docs/2026-11-04_macro-type-ranks-record.md`):
  the SHARED rank functions normalise their operands through the implementation's
  alias table outside CHERI, carry the two `long long` rows and fail loudly on an
  unranked constructor, where upstream compared bare `Size_t`/`Ptrdiff_t`/`Wchar_t`/
  `Intptr_t`-family/`Enum` constructors and narrowed every such operand to `unsigned
  int` against the `int` family (C17 6.3.1.1#1, 7.19#2). `Wchar_t` and `Wint_t` are
  NOT normalised since 2026-11-14 ([USER 2026-11-14]; record
  `docs/2026-11-14_wchar-rank-record.md`): upstream's model gives them ranges that
  contradict their alias (tray 62), a rank from the alias made the mainline answer
  `WCHAR_MAX > 0` with 0 from `9b15a1f69` up to (not including) `0b10975b6`, and their
  rank comparisons are upstream's again, exactly — a program whose only macro-typed
  operands are `wchar_t`/`wint_t` prints pristine's line (14,309 measured), none of
  40,020 measured programs without such an operand moved; a program that mixes one
  with another macro type keeps D14 for the other operand and is not claimed equal to
  pristine (`(x+sz)+i`, contract D14). Both engines by generation;
  a 483-program matrix over gcc 13.3.0, pristine c3ff8c53f and both engines: 196 wrong
  before, 0 after on every program both sides complete, Lean = oracle throughout.
  Moved: the libc Core (247 conditionals; the dumps, the quotation pins and the
  float-literal register re-derived), `tests/libc_exec/016` (two-way `strstr`'s
  out-of-bounds read was the narrowing of `ip+1`; now `Specified(10)` = gcc, so N4's
  witness moved to `042-strlen-unterminated-loc.c`) and `015` (`strpbrk` off by one:
  `strcspn`'s set loop stopped after its first character because `!x` on a `size_t`
  was `== 0` under the narrowed conversions; now gcc's 16); nothing else in any gated
  corpus (a 7204-file Core-diff sweep and a 3457-file libc-mode exec sweep). Unchanged,
  declared: the typing's NON-STD `Size_t`/`Intptr_t` arms (`size_t op long long` typed
  `size_t`, values equal; a false UB036 on `intptr_t` against an unsigned 64-bit
  partner — filed), a negative `wchar_t` store (tray 62). Witnesses:
  `scripts/check_macro_type_ranks.sh` (row 1: a 114-program core; `--full`, Tier B row
  16: all 126, macro-versus-macro pairs and the limit macros included) — under `--full`
  104 pinned to gcc's line on both engines, 19 KEPT
  rows (a `wchar_t` or `wint_t` operand) pinned to pristine's line on both engines, 2
  to the fork's declared residuals, 1 gap control —, pristine's lines the negative
  control of the first kind and the fork's lines of 2026-11-04 to 2026-11-14 that of
  the KEPT rows. A deliberate fork ≠ pristine difference (below), except on the KEPT
  rows, where fork = pristine is the pinned property.
- *Program termination: the `atexit` handlers run and the streams are flushed; a libc-mode `printf` is the library's
  own, tray 24/25* (contract D15, 2026-11-06; [USER 2026-11-04] agreed the fix pass; record
  `docs/2026-11-05_stdio-exit-flush-record.md`): with the C library linked the SHARED driver routes the startup
  function's return through the library's `exit` (C17 5.1.2.2.3), the library's `exit` flushes every open stream after
  the handlers (7.22.4.4#2-#4), each engine withholds std.core's `printf` proxy from a libc-mode program so `printf`
  resolves to the library's own and its output is sequenced with the `FILE` buffer (7.21.3; `vfprintf` flushes the
  pending buffer before the builtin writes), and `vprintf` is defined (7.21.6.10); `--nolibc` is unchanged for every
  program that does not itself define `exit` with external linkage (UB C17 7.1.3): the 787-program nolibc sweep moved nothing; a program-defined `exit` of the library's shape `void (signed int)` is routed like the library's and, should it return, is refused by a loud kill (never a second routing, never a verdict); a definition of another shape is not routed. Both engines: the driver by generation, the library through the pinned dumps, the proxy rule
  mirrored (main.ml `prelude`, `Main.lean`). Moved (a 447-program libc-mode sweep, 17 rows): `tests/libc_exec/034`
  and `041` to gcc's lines (the fix); `012`, four `immaculate/libc/zd-z28-*` rows, nine PNVI litmus rows and
  `cheri-ci/0332` by the libc-mode global-layout shift of the edited library TUs (every value identical, addresses
  four bytes apart; `address-layout` register rows); `tcc/17_enum`'s printf-format UB now located inside the library's
  `vfprintf` (`<717:10--717:40>`; Lean `<unknown location>` there, N4). Declared: the status beyond 0..255 as the C
  int, `_Exit`/`quick_exit`/`abort` after buffered output as the shipped library prints them (7.22.4.5#2), a handler
  calling `exit` as musl's text. Witness: `scripts/check_stdio_exit.sh` (row 1), 46 programs (34 gcc-pinned, 6
  fork-pinned with gcc's line beside, 1 gap control, 5 nolibc controls incl. the review's three programs that define
  `exit` themselves; the total and the class counts pinned), pristine's lines the negative control (33 moved). A deliberate fork ≠ pristine difference (below).
- *Formatted output: the conversions the formatter does not implement refuse; the `*` width/precision, the `j`/`z`/`t`
  types, `snprintf`'s length and the `0`/`#` flags follow the standard, trays 26/16/68/69/70* (contract D16, 2026-11-07;
  [USER 2026-11-04] agreed the fix pass under the standing bar; record `docs/2026-11-07_printf-refusals-record.md`): the
  SHARED `formatted.lem` parses the full 7.21.6.1#7-#8 syntax and REFUSES, with one attributed text per class (the
  D11/D12/D13 form: oracle `internal error:` + uncaught `Failure` exit 125, Lean `failwithI` abort 134, byte-identical),
  every floating conversion other than `%f`/`%lf` and the `L` modifier (upstream: a false `Invalid_format` UB), `%n`,
  `%ls`, `%lc` (upstream: uncaught internal errors), a `*` argument without a constant value and a `%%` specification
  carrying a `*` width or precision (`%*%`: UB by 7.21.6.1#8; upstream crashed; the review's P2-1); it reads a `*` width or
  precision from an `int` argument (7.21.6.1#5; upstream crashed), normalises the `j`/`z`/`t` expected types through
  the alias table (7.21.6.1#7; `%jd` of an `intmax_t` was a false UB153b), returns `snprintf`'s would-be length, formats
  at `n = 0` and passes a format's UB verdict through (7.21.6.5#2-#3; the truncated length, 0, a crash before), pads
  the `0` flag's zeros after the sign/base and spaces an infinity, keeps `#`'s point on `%f` (7.21.6.1#6), and makes a
  non-`l` modifier with `%s` UB158 (7.21.6.1#7; a crash before). The libc C text is untouched (the formatter is the
  Core builtin's model; `libc_prep --check` pin unchanged). Kept as upstream's judgement, pinned and filed: the strict
  7.21.6.1#9 reading of a wrong-signedness `int` argument (tray 27), the `DUMMY` verdicts, the padded `%5%`, the space
  flag on an unsigned conversion, the `%s`-of-a-non-pointer crash. Moved (the record's §4): `tests/libc_exec/026`,
  `027`, `028` to gcc's values (both engines; `shared-model-fix` register rows); `tests/coverage/fmt/fmt-014`/`fmt-015`
  UB_MATCH → CERB_SKIP (both engines refuse `%e`/`%g`: a class move from the false `Invalid_format`, re-recorded with
  the reason), `fmt-043` UB_MATCH → MATCH (`%jd`), `fmt-003`/`005`/`010`/`020`/`022` MATCH → MATCH with both engines at
  gcc's text (the `0`/`#` flags); `tests/immaculate/nolibc/ts-fmt-star-width`/`-precision` `MATCH | L=CRASH` → the
  values (hand-edited); no csmith, ci-sweep, float, bytes, minimal, debug, verify, multi-TU, PNVI or stdio_exit row. Witness:
  `scripts/check_printf_refusals.sh` — row 1 runs its 32-program CORE (every refusal and fixed class once; the plants),
  Tier B row 15 (`--full`) the whole 161-program matrix in libc mode (18 refusals pinned whole on both engines, 101
  gcc-pinned, 3 fork-pinned with gcc's line beside, 38 UB rows with the location projected (N4), the NaN gap control,
  4 nolibc controls; the totals and the class counts pinned per mode), pristine's lines the negative control (75 moved). A
  deliberate fork ≠ pristine difference (below).
- *The constant-expression predicates: address constants, `?:`, `_Generic`, string literals, the comma, tray 09 (28 and
  29 merged into it)* (contract D17, 2026-11-07; [USER 2026-11-04] agreed the fix pass; record
  `docs/2026-11-07_address-constants-record.md`): the SHARED desugarer predicates that decide C17 6.7.9#4 accept every
  form 6.6#3-#9 lists (`&` through `[]`, `.`, `->` and `*`; the decay of a static array; string literals; `?:` and
  `_Generic` over constants; address constant ± integer constant expression through pointer casts; `_Generic` in the
  integer-constant contexts, where the wildcard arm crashed) and reject the comma, the non-static `&` and the value
  reads 6.6#3/#9 forbid, where upstream rejected the former with its own diagnostic and ran the latter; the accepted
  set is exactly upstream's plus those forms (the pre-merge review's P1-1 ruling: `(int *)(long)&g`, the offsetof idiom,
  `&g ? 3 : 4` and `_Generic` over `(long)&g` keep upstream's UB055 / rejection; `(long)ga` and `(long)&g` upstream's
  acceptance). Both engines by generation; a 472-program table over gcc 13.3.0 `-std=c11 -pedantic-errors`, pristine
  c3ff8c53f and both engines: 77 over-strict rejections, 3 fail-open acceptances and 84 crashes before; after, 94 rows
  the fork accepts and pristine does not (every one gcc-accepted and a listed form), 12 rows pristine accepts and the
  fork does not (every one gcc-rejected), 0 engine disagreements, 26 declared rows, 1 residual fail-open of upstream's
  (`(long)&g - (long)&ga[0]`), the 4 GNU-`?:` crashes (TODO's). Moved (a 7413-file `--pp=core` sweep of every corpus the
  lanes walk): 8 rejections now run at gcc's values (four gcc-torture programs on the ci-sweep scoreboard, the two
  noodle-probe tray reproducers, the survey's `si-09`/`si-10`), `ci/0268-address-invalid-type.error.c` (`int x = &1;`)
  reports the desugarer's 6.7.9#4 constraint where the typing's `cannot take address of an rvalue` came first (a
  `diagnostic-text` register row), `csmith_findings/oracle/init_addr_const.c` reaches draft 08's invalid-node crash
  one stop earlier (pristine crashes on it without the formerly rejected line); no gated baseline row moves. Declared:
  an unevaluated `?:` branch or an unselected `_Generic` association that is not constant is rejected (the comma there
  included: upstream's rejection kept); a compound literal's address, `"hello"[1]` and a `const` object's value keep
  upstream's rejection, `(long)&g`, `(long)ga` and `(int *)16` its acceptance, `(int)&g` its UB024 at execution (6.6#10).
  Witness: `scripts/check_address_constants.sh` (row 1), 244 programs — 183 pinned to gcc's line on both engines, 39
  rejections pinned as both engines' constraint diagnostics, 21 declared, 1 gap control —, pristine's lines the
  negative control (113 moved). A deliberate fork ≠ pristine difference (below).
- *No parsed construct is silently discarded* (contract D19, 2026-11-20; `docs/2026-11-20_attribute-preservation-record.md`,
  census `docs/2026-11-20_discarded-constructs-census.md`): every attribute the grammar accepts reaches Ail (its
  entity's slot, or the sigma's `carried_attributes` with placement and declared identifier); the guarantee is
  carriage, not meaning. Both engines print the carriage from one Lem definition (`show_attribute_carriage`: the
  oracle after the Ail tree under `--pp=ail --ast=ail`, the Lean driver in its staged output), so the witness compares
  them as text. Outside attributes: the `for`-init alignment and the `_Noreturn` return operand are fixed, the
  type-name alignment is a constraint violation, and six forms are declared refusals with whole pinned texts.
  `cerb::with_address` is refused by the parser wherever it is written, with any arguments (one text; 184 pinned
  rows over 32 placements and five argument shapes). A `parse` row observes the oracle's parser only: no Cabs JSON
  exists, so the Lean engine is not run on it.
  Witnesses: `scripts/check_attribute_carriage.sh` (row 1: the 147-program core; `--full`, Tier B row 17: 419 programs)
  and `scripts/check_discarded_constructs.sh` (row 1: 56 programs); negative control: pristine's answers
  (`pristine.txt`; for the attribute lines they are derived from pristine's Ail dump, which has no carriage block, and
  labelled so). What the witnesses do NOT show: that a consumer reads the table, or that no other parsed construct is
  dropped — the census is a reading of the grammar and the desugarer, probe-confirmed, not a proof of completeness.
  Deliberate fork ≠ pristine differences (below).
- *`LEAN_ABORT_ON_PANIC` required* (Z2-FL-03): the driver refuses to
  start (exit 2) without it (one exception since 2026-11-25: `--help` or
  `-h` as the sole argument prints the usage text and runs nothing), because a Lean `panic!` — the fail-stop
  mirror of every OCaml failwith/assert/uncaught exception — would
  otherwise print and CONTINUE with a default value. Every harness sets
  it (`scripts/common.sh run_cerberus_lean`).
- *Zero executions from `runND`* (Z-73, [USER 2026-09-03] Q8 = A): Lean
  prints `Error {msg: "cerberus-lean: runND returned no executions"}` and
  exits 1 where the oracle prints nothing and exits 0 — a DECLARED loud
  boundary (a silent success with no verdict is the fail-open shape the
  working practices ban; the oracle's behaviour is a tray candidate).
- *Runtime resolution* (bug hunt BUG-2, fixed 2026-09-29,
  `docs/2026-09-29_bug-hunt-fixes-record.md` §S2): `std.core` and the
  `.impl` file come from `--runtime DIR` or `CERB_INSTALL_PREFIX`
  (runtime = `DIR/lib/cerberus-lib/runtime`, the oracle's SPECIFIED and
  ENV_VAR arms, `util/cerb_runtime.ml:38-56`); without either the driver
  REFUSES (exit 2, `cerberus-lean: refused — runtime: …`). The oracle's
  OPAM arm (`OPAM_SWITCH_PREFIX` or the build-tree source root) is
  deliberately not mirrored: a shared switch's runtime can differ silently
  from the checkout's. An empty value is refused (the oracle would resolve
  it against the working directory). The working directory is never
  searched (it used to be, first `runtime/libcore/std.core` found wins).
  Witnesses: `scripts/check_runtime_resolution.sh` (row 1).
- *Library-location classification outside the runtime* (bug hunt BUG-3,
  fixed 2026-09-29, same record): a Cabs location whose directory ends in
  `runtime/libcore`, `runtime/libcore/impls` or `runtime/libc/include`
  but is not that directory of THIS run's runtime is REFUSED at import
  (exit 2, `cerberus-lean: refused — library-location classification: …`).
  [USER 2026-10-19] (Core quotation D2b): the import guard compares
  resolved directories, retaining exact membership in the same three runtime
  directories. Equivalent absolute/relative spellings and symlinks agree;
  missing and foreign directories refuse. The pure model still tests the
  suffix; stored source and lexing positions are never rewritten. Relative
  paths resolve against the importing process's working directory.
  [USER 2026-10-21] ruling B (quotation hygiene Q1, 2026-10-26): the FORK
  ORACLE classifies by the same rule — `util/cerb_location.ml`
  `is_library_location` is library iff the directory carries a runtime
  library suffix AND its resolved real path is one of the run's three
  resolved runtime library directories (the port's suffix test plus its
  import guard; a directory with the suffix that cannot be resolved is
  refused by the port at import and by the oracle WHEN THE LOCATION IS
  REACHED — the oracle classifies lazily at execution, so such a plant in a
  function the program never calls is served by the oracle and refused by
  the port, a refinement in the tolerated direction; pre-merge review P3-1)
  — a fork-ahead delta over pristine's literal
  comparison of `Filename.dirname path` with the key
  `<runtime-as-given>/lib/cerberus-lib/runtime/<dir>` as spelled, under
  which cpp's own `./_build/.../libc/include/*.h` positions under
  `--runtime=_build/install/default` were non-library and the served UB
  location moved with the spelling ([upstream draft 58](docs/upstream-tray/58-relative-runtime-library-location.md)
  is the report; `scripts/fork_drift_manifest.txt` pins the file; the
  fork ≠ pristine inventory below lists it). So the two engines classify
  every served input identically, and the formerly admitted divergence class
  no longer exists: `scripts/check_runtime_resolution.sh` pins fixture 001's
  classifiers agreeing (both `true` on the `./` label, the oracle `false` on a
  foreign `runtime/libcore` directory) and four `#line` plants (`./`,
  unprefixed, absolute, `libcore`) on which both engines report the call site
  `<11:10--11:23>`; a plant whose engines disagree is red. The quoted literal
  is unaffected: its stored labels are preserved.
  Portable libc metadata uses `scripts/libc_prep.sh --jsons OUTDIR`, whose
  exporter runs from the project root with `--runtime=_build/install/default`
  and relative source/include paths. Consume this metadata from the project
  root, with the same runtime spelling for portable quotation artifacts.
- *Non-canonical quotation invocations* (quotation hygiene Q2, 2026-10-26;
  [USER 2026-10-21] ruling C of the Core-quoting D5 re-review): with
  `--quote-core` or `--quote-libc` the driver REFUSES (boundary `runtime`,
  item `--runtime`, exit 2, empty stdout, no module written) unless the
  runtime was given on the command line with the VALUE
  `_build/install/default` — in either form, `--runtime=_build/install/default`
  or `--runtime _build/install/default`; the value is what is checked
  (pre-merge review P3-2) — (not an absolute or other alias, not
  `CERB_INSTALL_PREFIX` alone) AND every source label (`file`) AND every
  lexing label (`lexing_file`) of every input — user TUs and libc metadata
  TUs — is portable: relative and under the project root (no leading `/`, no
  `..` component that climbs above the root; until 2026-12-08 every `..`
  component was refused, which refused a header included as `"../list/h.h"`
  from a sibling directory although its label stays under the root —
  [USER 2026-12-08], `docs/2026-12-08_portable-label-dotdot-record.md`; such
  a label is emitted as cpp spelt it, never rewritten). Both label classes are walked because the quotation
  visitor emits both (`Pos.path`); the first version checked `file` only, so
  an absolute source renamed by `#line 1 "rel.c"` quoted with its absolute
  lexing labels (pre-merge review P1-1, fixed 2026-10-27; the witness's
  `#line`-renamed case). The refusal names the offending spelling or the
  first offending label, source labels before lexing labels
  (`Main.refuseQuotationRuntime`, `Main.refuseNonPortableLabels`). Before this a quotation under an absolute
  runtime, or of an input exported under one, succeeded silently with
  machine-specific absolute labels in the literal (the re-review's P3-1: a
  faithful quotation, a non-portable artifact, a fail-open seam). Execution
  (`--batch`) is unaffected: it accepts every spelling, under the mirrored
  classification rule above. Witnesses: `scripts/check_runtime_resolution.sh`
  (an absolute `--runtime`, `CERB_INSTALL_PREFIX` only, an absolute-label
  input, the canonical control).
- *Non-UTF-8 bytes in the Cabs JSON* (bug hunt BUG-6 and K-5, refused since
  2026-09-29, `docs/2026-09-29_bug-hunt-fixes-record.md` §S3; before that a
  class-(b) residual that died with an uncaught exception, rc 1, and listed
  only the text fields). The oracle's `--cabs-json` exporter copies the bytes
  ≥ 0x80 of a FILE NAME (the real path, a `#line` or an `#include` name,
  `cabs_json.ml:46` `Cerb_position.file`; the input path the lexer was given, `:49`
  `lexing_file`), of a `Loc_other` string (`:62`),
  of attribute-argument strings (`:618`/`:620` — WHOLE strings,
  `c_parser.mly:1771-1775` concatenates the literal's fragments before the
  exporter sees them) and of magic-comment text (`EDecl_magic`, `:675`)
  into the JSON raw, so the document is not UTF-8 while the oracle's own run
  proceeds. Lean strings are Unicode scalar values, so the bridge cannot
  carry them: `Main.decodeCabsJson` REFUSES (exit 2, `cerberus-lean: refused
  — non-UTF-8 Cabs JSON: …`, naming the fields, the boundary and the first
  invalid offset) — user TUs, `--stdin` and the libc metadata TUs alike.
  String-literal fragments and character-constant bodies are byte-carriers
  (since the 2026-09-11 fix, `docs/2026-09-11_semantics-audit-repairs-record.md`
  §D2) and never reach it. Witnesses: `scripts/check_cabs_json_utf8.sh` (row
  1: `#line` raw byte, `#line` octal escape, a real file name, an `#include`
  name, an attribute string; ASCII controls agree with the oracle). Mover:
  a byte-carrier encoding for the file-name, `Loc_other` and text fields.
- *Accepted command line:* `--batch | --pp-core | --parse-core` (argv[0]),
  `--first`, `--stdin`, `--libc <core>`/`--libc-tu <json>`, `--call <f>`
  [`--call-args`], `--args <str>`, `--trace-nodes`, `--runtime <DIR>` / `--runtime=<DIR>`, `--fuel <N>`, `--address-space-top <N>`
  (address-space-bound slice, 2026-09-17: the run's address-space top, a positive
  integer; absent = upstream's value; 0 or a non-numeral refused, exit 2 — §7); any
  other `--` token, or a known flag out of its canonical position, is
  refused (Z-24; it used to be treated as a file name).

**(d)** — the register, §2 (R1, R2, R3, R5, R6, R7).

The libc-mode allocation-address ordering defect **Z-28 is fixed** by the
Z3 mirror (`2ddc1300c`, already in mainline). The
[Z3 record](docs/2026-09-05_zero-discrepancy-Z3-record.md) records the source
repair and the address-printing programs' agreement. The old committed
sweep's STDOUT_DIFF rows are historical, not an outstanding Z3 implementation
task; current measurements are in the CI reporting record.

The `aligned_alloc(0, n)` row **Z2-M-01 is mirrored** (2026-10-03): upstream's
`op_ival` `IntRem_t`/`IntRem_f` (`impl_mem.ml:2481-2484`) have no zero guard,
so `std.core:385`'s `size rem_t align` raises `Division_by_zero` (uncaught,
exit 125); Lean's `CerbMem.integerRem_t`/`integerRem_f`/`integerDiv_t` now
fail-stop on a zero divisor in the same place (both-crash `MATCH | L=CRASH`,
`zd-z2m01-*`), under the [USER 2026-10-03] rule (no innovation relative to
Cerberus-upstream unless something is very obviously a bug; otherwise
fall back to loudly rejecting, either as unsupported or matching
upstream). The Z2 record's §10.1 recommendation (a Core-level UB045 or a
`std.core:385` guard) is withdrawn as invention under that rule
([record](docs/2026-10-03_total-arith-and-bookkeeping-record.md)).
The same record's sweep (§2) found two more crash sites, both reachable
through a front-end-accepted `_Alignas(2^62)`: upstream reads member
alignments through `Z.to_int` (`impl_mem.ml:248/:267`,
`ocaml_implementation.ml:483/:501`), which raises `Z.Overflow` outside
OCaml's native int range. They were briefly mirrored as stops; under the
2026-10-03 rulings (record §7) they are a host artifact where upstream's own
semantics defines the answer, so Lean computes it — ISO-fix register R7,
pins `zd-ta-alignas-huge-*` ORACLE_CRASH (R7 RETIRED 2026-10-30: upstream
b3e11ea33 removed those reads, the pins are `MATCH`). The sweep's unreachable sites and
operator items are listed in the record.

**Still open (bugs by the rule; each with its owner):**

- *Desugar-time `alignof` of a union-containing type: the oracle crashes, Lean
  answers* (merge-base bump stage 1, pre-merge review P1, 2026-10-30; record
  `docs/2026-10-29_merge-base-bump-stage1-record.md` §6b). Two `_Alignas` on
  one declaration or an aligned redeclaration whose type contains a union
  (`_Alignas(union U) _Alignas(1) char c;`) apply `cabs_to_ail_effect.lem`
  `get_alignof`'s closure; upstream's `Ocaml_implementation.alignof` union
  arm at `c3ff8c53f` reads the Tags global (`ocaml_implementation.ml:566`),
  UNSET during desugaring, so the fork oracle and pristine `c3ff8c53f` crash
  with `Failure("Tags definitions must be set by Tags.set_tagDefs before any
  use")` (exit 125) where Lean's one-map wrapper `CerberusImpl.alignof_ty`,
  pristine `b9aeedcb4` and the pre-merge fork oracle answer (`Specified(8)`,
  `Specified(0)`, `Specified(8)` on the three reproducers; the no-union
  control agrees on every engine). The second half of tray 67's
  b3e11ea33..736690a65 window: upstream's ONE line `Pmap.find tag_sym
  tagDefs` closes it (measured on a patched pristine build), and then also
  makes the oracle ANSWER `offsetof-union-member` (today a both-crash pin),
  so the Lean union arms must read the threaded map with it. OWNER: the
  operator's ruling on extending the 736690a65 backport — GIVEN [USER
  2026-10-30] and applied at M6c (record §6c): the fork oracle carries the
  line, `CerbMem.offsetofIval` passes the explicit map twice, and the three
  shapes are pinned MATCH in the immaculate lane (`zd-ta-alignas-union-twice`,
  `-union-redecl`, `-struct-union-twice`), as is `offsetof-union-member`
  (both engines `Specified(0)`, no longer a crash pair). RESOLVED; kept
  here until stage 2 absorbs 736690a65 (a fork-ahead delta, tray 67).
- *libc-body UB locations* (Z1-A1): a UB raised INSIDE a libc C body
  carries the libc source location on the oracle and `<unknown
  location>` on Lean (the `--libc` pin is the oracle's Core TEXT dump,
  which has no locations). BUG-FIX with a named mover: a libc pin vehicle
  that carries locations. Surfaces as `UB_DIFF` rows in the sweep
  re-record.
- *In-process consumers and the library-location check* (bug-hunt fixes
  pre-merge audit L4): the driver refuses, at import, any location whose
  path passes `CerbLocation.isLibraryLocation`'s suffix test but not the
  exact membership test against the resolved runtime directories. D2b accepts
  equivalent path spellings; since quotation hygiene Q1 (2026-10-26) the fork
  oracle classifies by the same suffix-and-resolved-membership rule, so the
  Z-67 retirement holds for the driver under every spelling (the `#line`
  agreement pins above), not only under matching literal spellings. This does
  not change the quoted literal. A consumer calling `CabsImport.parseJson`
  and `isLibraryLocation` directly bypasses the guard and keeps the
  foreign-directory Z-67 residual (a user file under a directory merely
  named `runtime/libcore` is library by the suffix test and non-library on
  the oracle); applying the resolved guard removes that class.
- *In-process consumers and kind-1 fail-stops*: no universal `drive`
  conformance theorem follows from avoiding known failure sites; byte,
  runtime-state and other obligations also remain. `failwithI` has an
  opaque logical definition with a default-valued implementation and a
  native panic override. When a result is discarded, even the native
  executable can erase the failure. Kernel reduction can also discard a
  mapped projection whose native execution aborts. The measured probes and
  strict-result correspondence proposal are in the
  [failure census](docs/2026-09-06_failure-census-and-correspondence.md).
  The earlier typed-failure ruling remains recorded; implementation beyond
  this charter's census/proposal awaits the final design discussion.
- *Instruments, not semantics:* `test_elab.sh`'s 3 recorded DIFF rows are
  a pretty-printer main-file filter difference (Z-40; `Main.lean
  ppCoreSignature` should mirror `pp_cond`); the committed
  `tests/ci_sweep/results/*.tsv` are a 2026-08-22 snapshot whose 43
  `CERB_INCONSISTENT` rows and `pr44468.c` row are stale (Z-42/Z-75) — a
  row that SURVIVES the re-record as `CERB_INCONSISTENT` is a
  bridge-attribution question, never INSTRUMENT by default. Both are the
  code half of Z4.
- *Oracle-suspect rows* (Lean == oracle ≠ ISO/gcc) are CORRECT under the
  rule and are NOT open bugs here: each is mirrored, pinned so a future
  "fix" toward ISO trips the exec lane, and recorded as a tray draft (INDEX
  20–35). The gcc lane records them as `TRIAGED_*` today; the distinct
  `PINNED_TRAY_<n>` class (a confirmed shared-source oracle bug with a
  draft; the pin flips to AGREE on the upstream fix, any other movement
  is a regression) is owed by the code half of Z4 (charter §4.2).

**Fork ≠ pristine — the register (`scripts/upstream_oracle_differences.json`,
schema 2; gate: LADDER Tier B row 10).** These are not Lean-vs-oracle rows:
they are the fork OCaml's reviewed deviations from pristine upstream
`c3ff8c53f` (re-derived 2026-10-30 at the stage-1 merge-base; `b9aeedcb4` before) as OBSERVED on row 10's corpora — the mirror twin's own exception
list (§0, the reference doctrine). Source-level fork≠upstream deltas that no
walked corpus witnesses are recorded as content pins in
`scripts/fork_drift_manifest.txt` (§6) and become register rows only once a
corpus observes them — a deliberate shared-model FIX the fork takes ahead of
upstream is nevertheless listed BELOW the moment it lands, with its citation
and pins, so the inventory here is complete even where the register is
silent; and "unobserved on the corpora" is a CLAIM to be tested by seeking a
witness, never assumed — the allocator fix of 2026-09-16 was first labelled
UNOBSERVABLE here and the label was FALSE (a 13-line program witnesses it;
its rows are below, added by the part-one pre-merge audit's finding M1). Every row binds both engines' signatures (exit status, stdout
sha256, stderr sha256 under the lane's diagnostic projection) and moves only
by a cited re-record.

- **`shared-model-fix` (1 row; citations upstream-tray draft 37,
  `tests/multi_tu_tray/README.md`):** `multi_tu_tray/node` — pristine does
  not terminate (`Ctype_aux.are_compatible` recurses forever on a
  self-referential struct defined in two TUs, draft 37; rc 124 at the lane's
  30 s bound — one of the two pristine-side incompletes the register admits, with
  `coverage/alignas/alignas-001`, where pristine also hangs (tray 47)). The
  fork's `are_compatible` terminates (draft 37's assumed-compatible set), so
  the fork reaches `PEmemberof(struct)`'s exact-tag guard, which is upstream's
  text: `Error {msg: "ill-formed program: \`PEmemberof(struct) ==> mismatched
  tags: Symbol(531, SD_Id("node")) vs Symbol(502, SD_Id("node"))'"}` rc 1, the
  same rejection pristine gives every other cross-TU struct value in the tray.
  The row retires (the case moves into `tests/multi_tu/`) when upstream fixes
  draft 37. Row 6b pins fork OCaml == Lean on the same input.
  History: from D3 (2026-09-15, `dbe633ec5`) until 2026-10-03 the fork also
  carried draft 38's `are_compatible` consult at that guard. `node`,
  `arr-2-2-return` and `arr-incomplete-ptr-return` then answered
  `Specified(7)`, and the latter two had rows here (pristine rejected them at the
  exact-tag guard). The consult was REVERTED on 2026-10-03 (branch
  `fix/mirror-upstream-d38-alignas`, record
  `docs/2026-10-03_mirror-upstream-d38-alignas-record.md`), under the [USER 2026-10-03] rule
  (no innovation relative to Cerberus-upstream unless something is very
  obviously a bug; the project is poorly placed to resolve semantic
  discrepancies, so it does not, and falls back to loudly rejecting, either as
  unsupported or matching upstream). cerberus-sl confirmed it does not rely on
  cross-TU `PEmemberof`. Those two cases now agree with pristine, so their rows
  are gone. Draft 39's one-token array-bound fix stays.
- **`shared-model-fix` — the allocator's EXHAUSTED regime (2 rows, added 2026-09-17
  by C1c; citations upstream-tray draft 44 +
  `docs/2026-09-16_allocator-soundness-address-bound-record.md`; TRUE BUG / model
  soundness; [USER 2026-09-16] ruled it unambiguously wrong and allowed a fix ahead
  of upstream):** `minimal/112-allocator-exhausted-single-request` and
  `minimal/113-allocator-exhausted-single-request-overlap`. Pristine `b9aeedcb4`
  `memory/concrete/impl_mem.ml:1254` (the same text at `c3ff8c53f` `:1077`, re-observed 2026-10-30; VIP twin `:209`) aligns the new base with
  the truncating-division idiom `z - (if q < 0 then -m else m)` over the
  EUCLIDEAN `quomod = ediv_rem` (`:9`), so once the cursor is below the request
  (`z = last_address - sz < 0`, within `-align/2 < z`) the allocation SUCCEEDS at
  an address in `(0, align)` — overlapping the live object at the cursor,
  misaligned. OBSERVABLE at upstream's own bound by ONE request larger than the
  cursor: the program reads its cursor as `(uintptr_t)malloc(1)` and requests
  `a - 7` bytes (`malloc_proxy`'s 8-byte argument temporary puts the cursor at
  `a - 8`; `z = -1`, `IvMaxAlignment` 8) — pristine `Defined {value:
  "Specified(6)", stdout: "", stderr: "", blocked: "false"}` rc 0 (112) and
  `"Specified(106)"` (113: address 6, + 100 "ends above the cursor", + 0 "not
  8-aligned"); the fork AND Lean `Error {msg: "MerrOther "Concrete.allocator:
  failed (out of memory)""}` rc 1. Found by the part-one pre-merge audit
  (`docs/2026-09-17_allocator-part-one-audit-premerge.md` M1, branch
  `audit/allocator-part-one`); UNOBSERVED by every previously walked corpus (no
  corpus program requested within `align/2` of its cursor) — the §0 doctrine's
  missing-case disjunct, now closed: both witnesses are `tests/minimal` rows
  (`scripts/exec_baseline.txt`, class `CERB_SKIP`: the exec lane does not sample Lean after an oracle `Error {` line, so these two rows GATE nothing on the Lean side — fork = Lean on them is evidenced by the kernel theorem, the unit witness's exact kill text and the three-engine report's `lean_agreement`, not by a pinned baseline; a gating pin is `tests/immaculate/nolibc` rows, part two's first instrument commit) and register rows. The C1
  text of this entry called the deviation "UNOBSERVABLE at upstream's bound
  (~2^48 bytes of cumulative allocation needed)" — FALSE; one request suffices.
  The fork takes remedy 1 in BOTH OCaml models (`memory/concrete/impl_mem.ml:
  1255-1263`, `memory/vip/impl_mem.ml:210-218`: the existing out-of-memory kill
  BEFORE rounding, then a plain align-down; the dead branch deleted) and in the
  Lean mirror (`CerbMem.lean` `allocator`, line by line), with the GENERAL kernel
  theorem `CerbMem.allocator_active_sound` (`CerbMemAllocatorProofs.lean`: an
  ACTIVE allocation is `align`-aligned, strictly positive, its end `a + sz` at or
  below the cursor — disjoint from everything at or above it, for `sz ≥ 0` — and
  becomes the cursor; no hypothesis on `sz`/`align`; axioms `propext`,
  `Classical.choice`, `Quot.sound`) and `allocator_below_request_kills` (remedy 1
  in kernel terms), plus the runtime witness `allocator-soundness-test` (the four
  draft-44 states on the actual `CerbMem.allocator`, the pre-fix values as the
  negative control). Fork engines AGREE with each other (Tier A rows 1–4b unmoved;
  the two new exec rows are `CERB_SKIP`, see above — the agreement on them is the theorem + witness + three-engine report); both files' content pins moved
  (`scripts/fork_drift_manifest.txt`, header notes "allocator-soundness C1"/"C1c").
  The rows retire when upstream takes the fix. A tiny address-space bound (the
  charter's part two, C2/C3) widens the witness set; it does not create it.
- **`shared-model-fix` — `_Alignas` completeness (3 rows, added 2026-10-03; branch
  `fix/mirror-upstream-d38-alignas`; record
  `docs/2026-10-03_mirror-upstream-d38-alignas-record.md` §2; citation upstream-tray
  draft 47):** `desugar_alignment_specifier` (`cabs_to_ail.lem`) applies C11
  §6.5.3.4#1 (via §6.7.5#5) to `_Alignas(type-name)`, reusing
  `AlignofInvalidApplication`. The rulings are [USER 2026-09-27] F-A2 (a
  constraint violation, and it goes in the tray if not there already)
  and [USER 2026-10-03], agreeing to keep only the completeness check and mirror
  upstream on alignment compatibility.
  - `coverage/alignas/alignas-001-self-char.c`: pristine does not terminate
    (rc 124). It is admitted only through this cited row.
  - `alignas-002-fwd-char.c` and `-003-self-int.c`: pristine raises an uncaught
    `Not_found` (rc 125).
  - On all three, the fork prints the `AlignofInvalidApplication` constraint
    diagnostic on stderr, rc 1. They are `CERB_SKIP` in
    `scripts/exec_coverage_baseline.txt`, because the exec lane does not sample
    Lean after an oracle refusal that has no batch verdict.
  - Lean refuses at the same source location (`Error {msg: "desugaring failed at
    <loc>"}`, rc 1). The record's three-engine table is the evidence for that; no
    pinned lane row covers it.
  - The control `alignas-004` agrees on every engine.

  The alignment-COMPATIBILITY half that the record branch `fix/alignas-p2d3`
  (`cf4af48f8`) also wrote was deliberately not taken. `ctype_aux.lem` keeps
  upstream's `(*TODO alignment*)` placeholders. The `cabs_to_ail.lem` content pin
  and the generated `cabs_to_ail.ml` delta pin moved
  (`scripts/fork_drift_manifest.txt`, header note "task 2"). The rows retire when
  upstream takes draft 47's fix.
- **Fork refusal — inline assembly (0 register rows; added 2026-10-05; contract
  D9; record `docs/2026-10-05_asm-refusal-record.md`):** the fork REFUSES what
  pristine ERASES (§3(c) above): `cabs_to_ail.lem`'s `CabsSasm` arm fails with
  `Desugar_NotYetSupported` where upstream returns `AilSskip`, and
  `c_parser.mly`'s `asm_register` action raises `Cparser_unimplemented_keyword`
  where upstream drops the label. No program on row 10's walked corpora
  contains inline assembly (grep over `tests/`, `runtime/`, `lean_frontend/`,
  the CN corpus and the libxml2 TUs, record §2), so the register has no row;
  the content pins (`cabs_to_ail.lem`, the NEW `parsers/c/c_parser.mly` row)
  and the generated `cabs_to_ail.ml` delta pin moved
  (`scripts/fork_drift_manifest.txt`, header note "fix/asm-refusal"). Upstream
  disposition: none planned — the refusal is the fork's contract, not a fix
  for upstream to take [AGENT].
- **Fork-ahead rule — library-location classification by resolved directory
  (0 register rows; added 2026-10-26, quotation hygiene Q1; [USER 2026-10-21]
  ruling B of `docs/2026-10-20_core-quote-d5-rereview.md`; record
  `docs/2026-10-26_quotation-hygiene-record.md`):** the fork's
  `util/cerb_location.ml` `is_library_location` classifies a location as
  library iff its directory carries a runtime library suffix AND resolves to
  one of the run's three resolved runtime library directories — the Lean
  port's rule — where pristine compares `Filename.dirname path` literally
  with `<runtime-as-given>/lib/cerberus-lib/runtime/<dir>`. Observable only
  on a label whose spelling differs from that literal key (cpp's `./`-prefixed
  header positions under a relative `--runtime`, an absolute label under a
  relative runtime, a relative one under an absolute runtime, a `#line`
  alias, a symlink): pristine reports a library-located UB inside the library
  function, the fork at the call site. Row 10's walked corpora run both
  engines under one absolute runtime spelling on real files, so no walked
  case carries such a label and the register has no row (the B10 re-run after
  the change is quoted in the record); the witnesses are
  `scripts/check_runtime_resolution.sh`'s classifier probe and `#line`
  agreement pins. The content pin is the NEW `[source-content]` row for
  `util/cerb_location.ml` (`scripts/fork_drift_manifest.txt`, header note
  "quotation hygiene Q1"). Upstream disposition: draft 58 reports the
  literal-key mismatch; its remedy is implemented in the fork [AGENT].
- **Fork refusal — item G, the memory model's overlap and alignment TODOs
  (0 register rows; 2 corpus controls retired; added 2026-10-20; contract D10;
  record `docs/2026-10-20_item-g-refusals-record.md`):** the fork REFUSES what
  pristine ANSWERS (§3(c) above): `impl_mem.ml` `memcpy` `failwith`s on an
  overlapping copy where upstream's TODO copies byte-wise, and `allocator`
  `failwith`s on an alignment that is not a positive power of two where
  upstream rounds to it. Row 10's walked corpora contained exactly one program
  of each (`tests/coverage/mem4/mem4-020-memcpy-overlap.c`,
  `tests/libc_exec/009-aligned-alloc-3.c`; the lane measurement of record §3),
  both deliberate controls of the superseded stance; both are RETIRED with
  this slice ([USER 2026-10-20], their purpose carried by
  `scripts/check_item_g_refusals.sh`), so the walked corpora hold no such
  program and the register has no row — as for inline assembly above (the
  pristine lane is Tier B, run by the orchestrator; not run in the slice).
  The content pin for `memory/concrete/impl_mem.ml` moved
  (`scripts/fork_drift_manifest.txt`, header note "fix/item-g-refusals"); no
  generated-OCaml delta moved. Upstream disposition: drafts 56/57 stay Draft —
  they report the TODOs; the refusal is the fork's contract [AGENT].
- **Fork refusal — union initializers designating a non-first member, item U
  (0 register rows; 1 corpus control retired; added 2026-10-20; contract D11; record `docs/2026-10-20_union-init-refusal-record.md`):**
  the fork REFUSES what pristine ANSWERS WRONGLY (§3(c) above):
  `desugaring_init.lem`'s `moveTo_aux` Union arm `error`s on a member designator
  naming a non-first member where upstream's `constructValue_aux` builds the
  first member whatever the designators say. Row 10's walked corpora contain
  exactly one such program, `tests/coverage/union3/union3-003-union-init.c`
  (the slice measurement, record §3), RETIRED with its baseline row ([USER
  2026-10-20], as the item-G controls were: a MATCH on an answer right only by
  representation overlap is not evidence; `scripts/check_union_init_refusals.sh`
  carries its shape), so the walked corpora hold no such program and the
  register has no row. The file was byte-identical to upstream before, so the manifest
  gains a `[files]` + `[source-content]` row for `frontend/model/desugaring_init.lem`
  and an `[expected-semantic]` row for the generated `desugaring_init.ml`
  (`scripts/fork_drift_manifest.txt`, header note "fix/union-init-refusal");
  `cabs_to_ail.lem`/`cabs_to_ail.ml` unchanged. Upstream disposition: draft 59
  stays Draft — it reports the TODO and the three neighbouring defects; the
  refusal is the fork's contract [AGENT].
- **Fork refusal — anonymous struct/union members, survey cluster A
  (0 register rows; 1 corpus control retired; added 2026-10-26; contract D12; record `docs/2026-10-26_anonymous-members-refusal-record.md`):**
  the fork REFUSES what pristine ANSWERS WRONGLY (§3(c) above):
  `cabs_to_ail.lem`'s `desugar_struct_declaration` `error`s on a struct-declaration
  with no declarator whose type is a tagless struct/union where upstream splices
  the anonymous member's members into the containing aggregate. Row 10's walked
  corpora contain exactly one such program, `tests/coverage/struct/struct-008-anon-struct.c`
  (the slice measurement, record §3), RETIRED with its baseline row (the
  item-G/union3-003 precedent: a MATCH on a case the fork now refuses is not
  evidence; `scripts/check_anonymous_members_refusal.sh` carries its shape), so
  the walked corpora hold no such program and the register has no row. The
  `[source-content]` pin for `frontend/model/cabs_to_ail.lem` and the
  `[expected-semantic]` pin for the generated `cabs_to_ail.ml` moved
  (`scripts/fork_drift_manifest.txt`, header note "fix/anonymous-members-refusal");
  the fork-vs-upstream delta of that file grew by the helper
  `anonymous_member_refusal` and the arm. The ci-sweep scoreboard (Tier C, no
  baseline) holds two such programs (`gcc-torture/breakdown/success/anon-1.c`,
  `suite/desugaring/13-non_anonymous_empty_sdecltors.error.c`), which move at its
  next deliberate re-record. Upstream disposition: draft 60 stays Draft — it
  reports the splice and asks for the feature; the refusal is the fork's contract
  [AGENT].
- **Fork refusal — compound assignment with a side-effecting left operand, survey cluster B
  (0 register rows; 0 corpus rows retired; added 2026-10-29; contract D13; record `docs/2026-10-29_compound-assignment-refusal-record.md`):**
  the fork REFUSES what pristine ANSWERS WRONGLY (§3(c) above): `translation.lem`'s
  `AilEcompoundAssign` arm `error`s when its left operand contains a side effect where
  upstream elaborates the operand twice. Row 10's walked corpora contain no such program
  (the slice measurement, record §3: 5591 files through elaboration, 1669 csmith, the
  libxml2/pKVM TUs; the only program outside the survey's own probe directory is the
  ci-sweep scoreboard row `gcc-torture/breakdown/success/990222-1.c`, Tier C, no baseline),
  so the register has no row. The `[source-content]` pin for `frontend/model/translation.lem`
  and the `[expected-semantic]` pin for the generated `translation.ml` moved
  (`scripts/fork_drift_manifest.txt`, header note "fix/compound-assignment-refusal"); the
  fork-vs-upstream delta of that file grew by the walker `compound_assign_lhs_has_side_effect`,
  the text helper `compound_assign_refusal` and the arm. Upstream disposition: draft 61 stays
  Draft — it reports the duplication and proposes the one-binding elaboration; the refusal is
  the fork's contract [AGENT].
- **Fork-ahead fix — the macro integer types' conversion rank, tray 20 (2 register rows;
  0 corpus rows retired; added 2026-11-04; contract D14; record `docs/2026-11-04_macro-type-ranks-record.md`):**
  the fork ANSWERS RIGHT what pristine answers wrongly (§3(c) above). Row 10 holds two
  `shared-model-fix` rows, `libc_exec/015-strchr-strstr.c` (pristine stdout `… 15 17`, the
  fork and gcc `… 15 16`: `strpbrk` through musl's `strcspn`, whose set loop stopped
  after its first character) and `libc_exec/016-strstr-twoway-oob.c` (pristine
  `UB_CERB002a_out_of_bound_load` at `string.c:265`, the fork `Specified(10)` = gcc:
  `ip+1` with `ip = SIZE_MAX` was 2^32), both with pristine's wrong value quoted and the
  mechanism named; every other walked row agrees. The `[source-content]` pin for
  `frontend/model/ail/ailTypesAux.lem` moved and the generated `ailTypesAux.ml` ENTERED
  the `[expected-semantic]` section (`scripts/fork_drift_manifest.txt`, header note
  "fix/macro-type-ranks"; layer 2: 32 → 33 differing files). Upstream disposition: tray 20
  carries the patch; the delta leaves when upstream absorbs it [AGENT].
- **Fork-ahead fix — program termination, tray 24/25 (2 `shared-model-fix` rows + 5 `address-layout` rows + 1
  `diagnostic-text` row; 0 corpus rows retired; added 2026-11-06; contract D15; record
  `docs/2026-11-05_stdio-exit-flush-record.md`):** the fork
  ANSWERS RIGHT what pristine answers wrongly (§3(c) above) on `libc_exec/034-stdio-puts-family.c` (pristine stdout
  `p\n1 99 1 10 3 1\n`, the fork and gcc `p\ncf\nwx\n1 99 1 10 3 1\n`: the buffered writes lost at termination and the
  proxy's ordering) and `libc_exec/041-atexit-return.c` (pristine `main\n`, the fork and gcc `main\nbye\n`: the
  handler never ran on `return`); and, both engines RIGHT, the five `address-layout` rows `libc_exec/012-global-alloc-
  order.c` and `immaculate/libc/zd-z28-{addr-layout-b, pointer_from_integer_2g, provenance_equality_uintptr_t_global_yx,
  provenance_lost_escape_1}`: the fork's edited library TUs' source digests order the linked globals (`merge_globs`),
  so every libc-mode address the program prints differs from pristine's, with every non-address value identical; and the
  `diagnostic-text` row `libc_exec/043-printf-format-ub-loc.c` (pristine's `UB153b … loc: "<10:40--10:59>"`, the
  program's printf call; the fork's `loc: "<717:10--717:40>"`, the library's `vfprintf` — the verdict and the UB id
  identical, the location consequence of D15 gated in A5/A15 as `LOC_ONLY`). The
  `[source-content]` pins for `driver.lem`, `main.ml`, `stdio.c`, `stdlib.c` moved/entered and the generated
  `driver.ml` delta re-pinned (`scripts/fork_drift_manifest.txt`, header notes "fix/stdio-exit-flush"). Upstream
  disposition: tray 24 (merged with 25) carries the patch; the delta leaves when upstream absorbs it [AGENT].
- **Fork-ahead fix — the three oracle half-mirrors, trays 10/11/13 (6 `shared-model-fix` rows: 5 added, 1 re-classed
  from `diagnostic-text`; 0 corpus rows retired; added 2026-11-07; contract D18; record
  `docs/2026-11-07_half-mirrors-oracle-record.md`):** the fork ANSWERS RIGHT what pristine answers wrongly or crashes on
  (§3(c) above) — `immaculate/nolibc/g5-decode-question` and `immaculate/nolibc/zd-e2-ptr-string-literals` (pristine an
  uncaught `Failure("decode_character_constant, started like an octal constant, but failed: ?")`, rc 125; the fork and
  gcc `Specified(63)` / the probe's `98 65 66 4 83 52 3 10 9 92 34 39 63 0 4` line: decode.ml's missing `\?` arm, tray
  10), `immaculate/libc/g5-escape-roundtrip` and `immaculate/libc/zd-r2-highbyte` (pristine `Specified(87)` /
  `Specified(128)`, the fork and gcc 127 / 200: `Char.escaped`'s decimal `\ddd` read back as octal by
  `store_chars_in_array`'s round trip, tray 11), `immaculate/libc/zd-r2-crash-digit9` (pristine an uncaught
  `Failure("… but failed: 199")`, the fork and gcc 199; re-classed from `diagnostic-text`, where it sat while BOTH
  engines crashed one frame name apart), `immaculate/libc/s4b-memcmp-hugesize` (pristine an uncaught `Z.Overflow` at
  `Z.to_int size_n`, the fork `UB_CERB002a_out_of_bound_load` at the memop = the Lean engine; gcc exit 1, a UB program:
  tray 13). The ISO-fix register rows R1/R2/R3 that licensed the Lean engine's answers are RETIRED (§2). The
  `[files]` + `[source-content]` rows for `ocaml_frontend/decode.ml` ENTERED and the `memory/concrete/impl_mem.ml`
  pin moved (`scripts/fork_drift_manifest.txt`, header note "fix/half-mirrors-oracle"; layer 2 unchanged). Upstream
  disposition: each of trays 10, 11, 13 carries its patch against `c3ff8c53f`; each delta leaves when upstream absorbs
  it [AGENT].
- **Fork-ahead fix — the constant-expression predicates, tray 09 with 28 and 29 (1 `diagnostic-text` row; 0 corpus
  rows retired; added 2026-11-07; contract D17; record `docs/2026-11-07_address-constants-record.md`):** the fork
  ACCEPTS what pristine rejects and REJECTS what pristine accepts, as the standard says (§3(c) above); every gated
  corpus row agrees before and after. The one register row is the reporting-row case `ci/0268-address-invalid-type.
  error.c` (`int x = &1;`): both reject with exit 1 and empty stdout; pristine's desugarer let the rvalue operand
  through and the typing said `cannot take address of an rvalue of type 'signed int'`, the fork's desugarer says
  `initializer element is not a compile-time constant` first (6.7.9#4 before 6.5.3.2#1; gcc: `lvalue required as
  unary '&' operand`). The `[source-content]` pin for `frontend/model/cabs_to_ail.lem` moved and the generated
  `cabs_to_ail.ml`'s excused-diff hash moved (an already-differing file; `scripts/fork_drift_manifest.txt`, header
  note "fix/address-constants"; layer 2 unchanged at 33 differing files). Upstream disposition: tray 09 carries the
  patch (dry-run clean against c3ff8c53f); the row and the delta leave when upstream absorbs it [AGENT].
- **Fork-ahead fix and refusals — formatted output, trays 26/16/68/69/70 (11 `shared-model-fix` rows + 2 `missing-feature` rows; 0 corpus rows retired; added
  2026-11-07; contract D16; record `docs/2026-11-07_printf-refusals-record.md`):** the fork ANSWERS RIGHT what pristine
  answers wrongly (§3(c) above) on `libc_exec/026-snprintf-truncation.c`, `027-snprintf-exact-fit.c` and
  `028-vsnprintf-wrapper-truncation.c` (`snprintf`'s return is the would-be length: the fork and gcc agree, pristine
  returns the truncated length), `coverage/fmt/fmt-043-j-intmax-ub.c` (`[-7]` = gcc; pristine a false
  UB153b), `coverage/fmt/fmt-003`/`005`/`010`/`020`/`022` (the `0` flag after the sign/base and `#`'s point on `%f` = gcc;
  pristine's zeros before the sign) and `immaculate/nolibc/ts-fmt-star-width`/`-precision` (the `*` forms = gcc; pristine
  dies with the `TODO` texts); and, class `missing-feature`, `coverage/fmt/fmt-014-e-unserved-ub.c` and
  `fmt-015-g-unserved-ub.c`: the fork REFUSES `%e`/`%g` (not implemented, one attributed text) where pristine reports
  a false `Invalid_format` UB — the fork claims no answer there, only the declared stop. The `[source-content]` pin for `frontend/model/formatted.lem` moved and the
  generated `formatted.ml` delta was re-pinned (`scripts/fork_drift_manifest.txt`, header note "fix/printf-refusals";
  layer 2 stays at 33 differing files). Upstream disposition: trays 16, 26, 69 and 70 carry the patches, 68 asks for the
  conversions or an explicit error; the fixes leave when upstream absorbs them, the refusals when the conversions are
  implemented [AGENT].
- **`diagnostic-text` (2 rows since 2026-11-07: `ci/0268-address-invalid-type.error.c` in the D17 entry above and `libc_exec/043-printf-format-ub-loc.c` in the D15 entry above; `immaculate/libc/zd-r2-crash-digit9` moved to the D18 entry's `shared-model-fix` rows).** The inner_arg_temps I0b backport adds two
  evaluator frames to `immaculate/nolibc/zd-z2fl03-nan-to-int` while retaining
  exit 125, empty stdout and `Z.Overflow`. Its exact signature pair is
  registered; the control and disposition are in the
  [close-out record](docs/2026-10-25_inner-arg-temps-closeout-record.md).
  Frame count/order are not projected away. The older position-only cases
  remain resolved by [USER 2026-09-17] (option (2) agreed, on the
  orchestrator's question — record §7): the
  lane's diagnostic projection — the one `matching_failure` and the
  register's stderr signature already used (the `Time spent` trailer removed)
  — additionally normalises `line N[-M], characters A-B` positions inside
  OCaml backtrace frames (`Raised at` / `Raised by primitive operation at` /
  `Called from` / `Re-raised at … in file "…"`) in BOTH engines' stderr, and —
  allocator-soundness C1b, 2026-09-17; [USER 2026-09-17] agreed to land C1
  as-is and work on C2/C3 separately,
  given on the orchestrator's proposal that this projection be extended to the
  header (the proposal's text is quoted verbatim in record §S1,
  `docs/2026-09-16_allocator-soundness-address-bound-record.md`) — the same
  position in an OCaml exception HEADER line `File "<path>",
  line N[-M], characters A-B: <text>` (the `Assert_failure`/`Match_failure`
  printers; a fork edit ABOVE an assert site shifts it exactly as it shifts
  frames: C1's +5 lines moved `impl_mem.ml`'s `memcmp` assert 2659 → 2664,
  `immaculate/libc/g2-memcmp-uninit`, record
  `docs/2026-09-16_allocator-soundness-address-bound-record.md` §S1), the path
  and the text after the colon still byte-compared; the exception text, the
  frames' function and file names, non-frame lines (a Cerberus diagnostic
  quoting `line N, characters A-B` included) and every stdout byte (a
  header-shaped stdout line included) are compared untouched, and the raw
  stderr is retained in every capture. A both-crash pair whose frames differ only in positions
  (generated `.ml` line numbers shifted by the fork's `.lem` edits,
  `lem_list.ml` frames from the different Lem runtime, `pipeline.ml`/`main.ml`
  frames from the fork's driver additions) is therefore a `matching_failure`
  — `minimal/097`, the 16 `tests/immaculate` both-crash pins and the 4
  `tests/ci` `.error.c` rows all read so (row 10 `matching_failure` 11 → 28,
  C6 102 → 106) and the 21 rows that had pinned them were DELETED. A genuine
  exception-TEXT difference still needs a cited row of this class
  (plant-tested: an exception-text, frame-function or non-frame-position
  difference stays `difference`).
- **`matching_incomplete` — a REPORTED class, never a register row.** RESOLVED
  [USER 2026-09-17] (option (1) agreed): when BOTH engines exceed the owning lane's
  own bound (status 124 on both sides) the case is counted
  `matching_incomplete` — never agreement, not a failure; any ONE-sided
  timeout (either side) and any 137 stay `incomplete` and fatal exactly as
  before, and no register row is written for a matching timeout (the loader
  still refuses fork-side 124/137). The class is for UNREGISTERED cases: a
  registered case is always judged by its row, so a both-sides timeout (or a
  fork timeout) on a registered case is `difference` — the pin moved
  (pre-merge audit M1, [AGENT] reading flagged to the operator). Standing members: `tests/ci`
  `0023-jump1.c`/`0025-jump3.c` (30 s) and 21 of the first csmith shard's 50
  programs (15 s) — the fork lanes' own `CERB_SKIP` rows. `--corpus ci` and
  `--corpus csmith --shard K/34` are Tier C reporting rows that now exit 0
  (C6: 134 agree / 2 `matching_incomplete` / 106 `matching_failure`; shard
  1/34: 26 / 21 / 3).

### Core quotation instrument boundary

`--quote-core` and `--quote-libc` emit constructor literals for the converted
Core file. The round-trip checks establish computed whole-file representation
agreement on the required inputs and separately inspect elaborated comparator
terms against construction provenance. They do not prove that the literal equals
the frontend's output. All the following are **instrument code outside the exec
cone**, including the printer invoked on the quotation-only driver branch:

- `CerbQuote.lean` has seventeen kernel-opaque `partial def`s:
  `q_ctype`, `q_ctype_`, `q_CerbMem_MemValue`, `q_core_object_type`,
  `q_core_base_type`, `q_generic_pattern`, `q_generic_pattern_`,
  `q_mem_constraint`, `q_loaded_value`, `q_object_value`, `q_value`,
  `q_generic_pexpr`, `q_generic_pexpr_`, `q_generic_expr`, `q_generic_expr_`,
  `intern` and `renderTasks`. Runtime printing and sharing are computed evidence.
  **Instrument-only indexing exemption:** the ten `!` indexing/update sites
  in `internKey`, `planSharing`, `renderTasks` and `render` retain Lean's
  panic-class access. Interned IDs index entries allocated before them;
  child IDs precede parents, and planning/rendering enumerate array bounds.
  Those invariants are source-level evidence, not a kernel proof. Panic is
  kernel-transparent; the invocation recipes set `LEAN_ABORT_ON_PANIC=1` so
  an invariant violation aborts native instrumentation. This exemption is
  confined to the quotation instrument outside the exec cone. D5's attempted
  `failwithI` wrappers were unresolved owners in the failure-reach probe's
  declared import environment; the permitted exemption avoids changing that gate or
  its register (record F12).
- `test/Unit/CoreQuoteTest.lean` has 176 partial definitions: the independent
  datatype visitors `view0` through `view171`, `sameShape`, `census`,
  `expandHelpers` and `comparatorForm`. The latter two support the metaprogrammed
  comparator-syntax check. The development generator
  `test/CoreQuote/CoreQuoteVisitor.lean` has the partial traversal `collect`;
  the unwired D0 probe `test/CoreQuote/probes/CoreQuoteInventory.lean` has the
  partial traversal `inventory`. These development inventories are computed
  evidence too. Neither native comparison, its census, generated auxiliary BEq nor these
  metaprogram checks constitutes a kernel proof of the round-trip relation.
- The `CoreQuoteSupport` Lake library compiles `test/CoreQuote/CoreQuoteCompare.lean`
  and its pipeline dependencies into `libCoreQuoteCompare.so`. The Python runner
  `test/CoreQuote/CoreQuoteRoundTrip.py` loads this test plugin with `--plugin`
  and its dependencies with `--load-dynlib`; those native computations are part
  of the instrument. At test time it compiles the existing `native/md5.c` with
  `lake env leanc -shared -fPIC -DLEAN_EXPORTING` to expose the frontend digest
  symbols to the plugin. This reuses the existing digest implementation.
- The runner reads Lake's shared-library dependency traces, requiring the schema
  version `"2025-09-10"`. That toolchain-specific dependency-loading convention,
  the Python orchestration, source audit and emitted comparator selection are
  outside the kernel evidence. An unrecognized trace schema is an error.

Literal elaboration and the named replay gates `lake env leanchecker LibcLiteral`
and `lake env leanchecker LinkedLiteral` load no test plugin. Tier B requires
GNU `time` (probed as `gtime` or `time` on PATH) for wall-time/peak-RSS measurement;
its absence is a named prerequisite failure. They check the emitted definitions against their imported Lean
environment; they do not establish the missing connection to frontend execution.
**Named mover: the printer-correctness bridge (Core quotation charter option B).**
The delivered instrument is option A. Coverage, refusals, canonical runtime
convention, replay measurements and the complete re-pin recipe are in the
[consumer note](docs/2026-10-18_consumer-note-cerberus-caesium-core-quote.md);
Tier A row 1 and Tier B row 13 are the round-trip gates.

## 3b. Deviations the consumer relies on (cerberus-sl)

The rule is [USER 2026-10-03]: no innovation relative to Cerberus-upstream unless something is
very obviously a bug; otherwise fall back to loudly rejecting (either as unsupported, or
matching upstream). That rule can prompt reverting
deviations taken earlier. Some of those deviations are load-bearing for the consumer, cerberus-sl,
which pins this repository by commit. The operator's framing is that work enabling the Iris
reasoning is not to be reverted ([USER 2026-10-03]).

cerberus-sl stated (orchestrator relay, 2026-10-03) that it relies on the five behaviours below.
The names in the right-hand column are cerberus-sl's own (`CerberusIris/CerberusIris/…`).

| Fork behaviour | Where it is recorded here | What cerberus-sl uses it for |
|---|---|---|
| `--address-space-top N`, the address-space top as a parameter of both engines (pristine has no such flag; §7, `docs/2026-09-17_address-space-bound-part-two-record.md`) | §7 "address-space top"; Tier A row 12 | `Interface.AdmittedTop` (the admitted tops `0 < top < 2^64`) and the theorems quantified over them |
| The run digest as run-state data (`core_run_state.sym_digest`, seeded from the last program TU; D-S, `docs/2026-09-22_run-digest-as-state-record.md`) | §9 boundary list (the FRONTEND digest seam) | `AdequacyG.adequacy_wp_G`'s premise `rs.sym_digest = P.digest` |
| The enum reader: an enum's compatible type is program data (`enum_definitions` / `file.enumDefs`; E-A, `docs/2026-09-20_program-data-parameters-EA-DA-record.md`; unit exe `enum-data-test`) | §9 boundary list ("`CerberusImpl`'s enum registry — LEFT the boundary") | the enum rows (enum layout and `Ivmin`/`Ivmax` read through the pinned reader, e.g. `BoolEnumExamples`) |
| The fail-closed tuple-arity matcher (`match_pattern`/`typecheck_pattern` refuse a tuple-arity mismatch; `docs/2026-09-20_match-pattern-arity-record.md`; unit exe `match-pattern-arity-test`) | that record; upstream-tray draft 45 | `RoundThread.pick_complete` / `pcall_complete` |
| The fuel-indexed ND runner and its exhaustion and out-of-memory outcomes (`CerbND.runNDFuel`, the kill `CerbND.fuelExhaustedKill`, the allocator's `MerrOther "Concrete.allocator: failed (out of memory)"`) | §7 | `CerbND.runNDFuel` / `fuelExhaustedKill` and `Interface.oomOutcome` |

cerberus-sl does NOT rely on cross-TU `PEmemberof` struct compatibility (draft 38). That was
confirmed before the 2026-10-03 revert (§3, `multi_tu_tray/node`).

**Rule.** Before any retrospective revert of a fork deviation (a "mirror upstream" pass, a
register clean-up, a re-pin that drops a fork change), check this list. If the deviation is on
it, or might feed one of these names, ask cerberus-sl first (re-pin notes and consumer questions
go to its repository, `scripts/semantics-pin.env`), and record its answer with the revert. This
list is the consumer's statement as of 2026-10-03. It is not proof that nothing else is used. A
deviation that is absent from it still gets the question whenever the consumer's proofs might
touch it.

### The inner_arg_temps differential lane

`scripts/test_inner_arg_temps.sh --gate` is Tier A row 15. The trust surface
is exact comparison of complete ordered observation sequences between
engines within each mode, plus the dump compatibility/parameter-binder
refusals. It runs its selftest, all 113 minimal inputs, ten fixtures,
sixteen corpus inputs, 45 libc inputs (the 43 single-trace `tests/libc_exec`
files and the 2 under `exhaustive/`), three main/argc/argv witnesses and
upstream backport witnesses 0343/0344 (189 rows; derived from the population
and the baseline, 2026-11-20). Libc and main witnesses
run both engines in both modes; ordinary inputs run matched switched engines.

The oracle-only cross-mode check is a separate sanity instrument: it
compares the SET of distinct complete observations (value, stdout, stderr,
blocked, and complete Error/UB payloads where present), ignoring order and
multiplicity only. A changed set fails loudly as a finding. Normal calls
create/store an object per argument in the caller, adding unsequenced
steps and exhaustive interleavings; inner_arg_temps allocates in the callee
after the call. `libc/exhaustive/001-unseq-order-libc` witnesses two distinct
outcomes with 80 Normal observations and 4 switched observations, engines
agreeing within each mode. Counts are informational, not pinned: unrelated
elaboration changes can alter path enumeration. This sanity check is not
a new trust-surface claim.

Baseline hashes pin sorted distinct full tokens, never values alone or
execution counts. The run-time engine comparison still checks the entire
ordered sequence before baseline lookup. Class, row membership and both
engine hashes must match the baseline. The registered strerror assert is
`BOTH_FAIL`, citing `tests/libc_exec/baseline.txt:38`, never execution
agreement. Other BOTH_FAIL/RESOURCE rows require matching Normal failure
controls; their full failure/status hashes remain pinned, with one
projection since 2026-11-10: a RESOURCE row pins its direction and that a
bound was hit, not whether the memory cap or the wall clock was hit first
(load-dependent; one baseline spelling `KILL|TIMEOUT`, a baseline that pins
the kind is refused, FUEL stays its own kind; the row line and `results.json`
keep the kind). What the merge gives up: a RESOURCE row whose engine changes
persistently from exhausting the memory cap to running out the wall clock, or
back, is silent — that includes a real behavioural change of that shape, and
nothing reports a kind that differs from the last recording. Only Error
failure classification uses the existing narrow Symbol-number projection.

Ordinary inputs are exhaustive without libc. Top-level libc and upstream
witnesses use single-trace AGREE-FIRST (outside CONTRACT §1); the two
exhaustive libc controls require multiple complete observations. Bounded
main witnesses return 0 (argc/argv), 7 (recursion) and 42 (recursion with
argc/argv). Upstream's separate recursive-main guard is bypassed by the
active driver path, so recursion executes. These are finite checks, not
a universal correspondence or termination theorem. Default limits are
4G per subprocess, 30 seconds ordinary and 300 seconds libc.

Selftests strip each engine's switch; mutate Normal Lean results; plant
both dump/mode mismatches and parameter rebindings; create a printer
collision; and corrupt baselines/outcomes. Sequence/set controls accept
cross-mode duplication/reordering but reject within-mode sequence changes
and changes to each observation field. Csmith (`--fuzz COUNT`) is a seeded
single-trace measurement with exact switched-engine comparison and the
same oracle cross-mode set rule. Measurements and commands are in the
[completion record](docs/2026-10-23_inner-arg-temps-closeout-record.md).

Since quotation hygiene Q5 (2026-10-26; the inner_arg_temps review's P2-4) the
same fuzz logic also runs over the committed 1669-file csmith corpus as a
Tier C reporting row, `test_inner_arg_temps.sh --csmith-corpus [--shard K/M]`
(`scripts/inner_arg_temps_lane.py --csmith-corpus`: `test_csmith_corpus.sh`'s
materialisation, single-trace, 30 s and 4G per run; the switched engine pair
on complete sequences, the oracle's Normal-vs-switched distinct-observation
SETS; both-fail rows re-checked against Normal). It has NO baseline: a
disagreement fails the run and is a finding, never re-baselined. The first
sweep's sizes, times and classes are in
`docs/2026-10-26_quotation-hygiene-record.md` Q5. It is a measurement of the
mode over a fixed population, not part of the row-15 trust surface.

### Core text parameter-identity speedbumps (inner_arg_temps repair)

The fork printer gives `SD_FunArgValue` a numbered `name_fav<number>`
spelling. While printing each procedure it rejects any collision between
that spelling and a bare `SD_Id`/`SD_ObjectAddress` name, in either insertion
order, through `Cerb_debug.error` naming the procedure and name. Both
current libc dumps regenerate without that error; the Normal dump and all
42 libc-execution/ten fixture Core outputs are byte-identical to their
pre-repair captures. Hashes and commands are in the
[transport record](docs/2026-10-22_inner-arg-temps-transport-record.md).

On every libc load, including Normal mode and quotation, the Lean loader
rejects a procedure body binder that reuses a formal parameter name:
`R-IAT-LIBC-SYMBOL-LOSS`, exit 2, naming both procedure and name, before
metadata stitching (a REFUSAL envelope of boundary `libc`, item
`R-IAT-LIBC-SYMBOL-LOSS`, since quotation hygiene Q3, 2026-10-26; the dump/mode
calling-convention mismatch likewise, item `IncompatibleCallingConvention`;
both were boundary `cli`, item `--libc`, as a stopgap before the design-v2
§10 amendment). This catches the shape of tray 65's lossy old dump.
The lane's selftest plants a corrupted binder line in each dump and a C
local whose name matches the measured argument-value spelling in the
printer. The parser tests also cover nested case and continuation binders.
These are speedbumps against printer regressions, **not a proof of transport
fidelity**. A valid C block-local shadow of a parameter can be over-refused;
that conservative result is accepted. No general scope analysis is done.

Transport still assumes different symbols live together have different
printed names within a procedure: unnamed symbols are numbered `a_<n>`,
C names are unique within their scopes, and argument values now have their
own numbered spelling. The checks guard the two demonstrated ways this
assumption can fail, not arbitrary scope reuse. Since quotation hygiene Q4
(2026-10-26; the inner_arg_temps review's P2-3) a third SPEEDBUMP — not
transport fidelity — is `scripts/libc_prep.sh --check` (Tier B row 14 as
`--selftest`, a claim-point REPORT rather than a per-commit gate — moved out
of row 1 at the pre-merge review's P3-4, [AGENT 2026-10-27, orchestrator;
relayed by the coordinator]: discipline points get claim-point reports, not
gates): it prints each `.co` at `-d5`
(every symbol `name{number}`), keeps the procs the pinned text transports
and compares, per proc, the bare names that map to more than one symbol
number against the reviewed register `tests/libc/bare_name_census.tsv`
(`scripts/libc_bare_name_census.py`; six rows per variant: `decfloat`'s
block-local `carry`/`tmp`, the `div`/`ldiv`/`lldiv` function-vs-struct-tag
pairs, `vfscanf`'s block-local `tmp`; none a parameter rebinding, none shown
live together). A new, vanished or recounted row fails loudly. The census
is of the printed spelling; the principled fix stays the queued transport
item. The principled queued fix
is numbering every named symbol with metadata joins, or structured
transport; see [TODO](TODO.md#queued-larger-work) and
[tray 65](docs/upstream-tray/65-inner-arg-temps-core-symbol-loss.md).

## 4. What is compared, against what

**The oracle.** The OCaml Cerberus in this repository, built from the
same `.lem` sources (`make prelude-src` + dune). It is an *immovable
object* on the trust boundary. Plain-batch lanes decode complete verdicts
and validate process completion through the shared
[observation contract](docs/2026-09-05_observation-contract.md). `Defined`
includes value, stdout/stderr bytes and blocked state; `Undefined` includes
UB code, stderr and location; `Error` retains its full printed message.
The contract's matrix names each lane's ordering and projection: GCC uses
native exit membership, call-point pins project a single value/UB, and
legacy printer/reference checks retain their documented narrower purpose.
An acknowledged baseline difference or refusal is not observation agreement.

**Attributed stops.** `scripts/observations.py` exposes
`decode_stop(stdout: bytes, stderr: bytes, status: int) -> StopDecode`.
It retains every complete emitted occurrence, with all constructor metadata,
channel, execution index and source position, alongside exact fuel occurrences,
validated legacy/unattributed panics and protocol problems. Empty `stops` is
not evidence of completion. Decode before truncation or status/resource returns;
ordinary program output and ordinary Error messages confer no stop authority.
The [first-delivery note](docs/2026-10-20_consumer-note-cerberus-caesium-outcome-protocol.md)
contains the family table, concrete consumer recipe and loss-before-emission
limits. The sentinel and pure-failure boundaries remain operational limits,
with structural outcomes as their named mover. The incoming D10 overlap/alignment
refusals, D11 union-initializer refusal, D12 anonymous-member refusal and D13 compound-assignment refusal retain their raw diagnostic texts;
`decode_stop` reports validated frames as legacy/unattributed, not INVARIANT or
REFUSAL. The migration map names the memory-model metadata extension and shared
desugarer mapping under WP2; semantic refusal status alone is not wire attribution.

Only PNVI and immaculate add stop-policy corrections in this delivery: an
emitted INVARIANT is unconditionally RED, including against oracle crash/resource
or malformed later output. Their historical CRASH/BOTH_FAIL negative pins do
not identify upstream origin; a validated envelope-less panic is explicitly
legacy, origin unattributed. Other lane policies are unchanged. The normative
resource rule stays: bare 137 is unexplained/RED; a positive owned `oom_kill`
counter is the OOM witness, even when the parent exits successfully. The existing
PNVI `status == 137` resource shortcut is a documented deferred divergence, not
certified by this decoder or amended into that normative rule (design v2 §§8.4/9).

**Pristine upstream, the reference (§0).** The independently compiled
pristine engine (`c3ff8c53f` + upstream Lem `3802cb0` — the stage-1 merge-base since 2026-10-30, `b9aeedcb4` before; kept standing by
`scripts/ensure_independent_oracle.py`, which reuses the lane's own
fail-closed manifest validator and never deletes or overwrites a build) is
compared with the fork OCaml by LADDER Tier B row 10 over every corpus the
fork-vs-Lean lanes GATE on — `tests/{minimal,coverage,debug,float,bytes,
libc_exec}`, `tests/multi_tu` + `tests/multi_tu_tray`, the 213 CN rows, the
libxml2 `uri` harness (libc and nolibc), `tests/immaculate` (nolibc/argv/
libc), `tests/verify` + the `lean_frontend/corpus` main-mode fixtures, and
two legacy CLI modes (855 cases, ~2 min warm); libxml2 `chvalid` is its own
Tier B row (4 slices, ~7 min); `tests/ci` and the csmith corpus are
reporting rows; `test_ci_sweep.sh`'s fourteen other suites (Tier C row C4,
`tests/gcc-torture/breakdown/*`, `tests/tcc`, `tests/suite`,
`tests/pnvi_testsuite`, `tests/hacl-star`, `tests/freebsd`, `tests/examples`,
`tests/cheri-ci` — a scoreboard with no baseline) are not walked and are
named in the report's `not_applicable`. Each corpus runs with the flags,
exclusions and per-case timeout of the lane that owns it (cited in
`corpus()`; `libc_exec` and `uri` at their lanes' 300 s, `immaculate` 60 s,
csmith 15 s, the rest 30 s; the three CLI rows, which no lane owns, at the
lane's default 30 s); the fork-only
interfaces (`--cabs-json`, `--call` and the wrapper TUs that mirror it,
`--pp=core` pin derivations, `--batch-alloc-census`) are named as not
applicable. The register (§3) is the exception list; everything else must
agree — semantically through the shared codec, or as the same failure under
the diagnostic projection (the `Time spent` trailer removed; OCaml backtrace
frame positions normalised, [USER 2026-09-17]); a both-sides timeout at the
lane's own bound is counted `matching_incomplete` ([USER 2026-09-17]) — never
agreement, not a failure — while one-sided timeouts and signal kills stay
fatal. This separates "our fork's
behaviour" from "upstream's behaviour": fork regressions and upstream bugs
are attributed, not conflated, and a shared-model change cannot move the
oracle and Lean together unnoticed. **Three engines on one input:**
`test_upstream_oracle.py --with-lean` (Tier C row C5) adds the Lean engine
through the fork's `--cabs-json` bridge exactly as each owning lane runs it
(bridge and driver under the lane's per-test memory cap `CAPPED_TEST` where
that lane caps: libc_exec, immaculate, uri, chvalid) and reports `pristine |
fork | lean` per case — report-only here (Lean vs
fork is gated by its own lanes); at WP-O's landing every one of its 40
Lean≠fork rows was a recorded pin of the owning lane (record §O2).

**Recorded expectations, where the oracle can't reach.** A few legs
are oracle-independent by design: the `tests/bytes` micro-lane
compares against committed upstream `.exec` records, and the
expectation files under `tests/verify`/`tests/corpus` pin previously
recorded verdicts as drift detection *on top of* the live
oracle-differential run.

## 5. The differential lanes

Normative tiers (what runs when) live in `scripts/LADDER.md`. The
lanes, with their recorded states:

| Lane | Corpus | Bar |
|---|---|---|
| `test_exec.sh --check-baseline` | upstream `tests/minimal` | 113 baseline rows: 90 MATCH + 18 UB_MATCH + 5 CERB_SKIP (derived 2026-09-24 at `e9f9d049f`; exclusions are not agreements) |
| `test_exec.sh` (coverage/debug/float baselines) | upstream suites | rc 0 at pinned baselines (recorded DIFFs unchanged) |
| `test_bytes.sh` | `tests/bytes` | 9/9 at committed upstream `.exec` records + 5/5 reject pins (oracle-independent) |
| `test_memory_access.py` | Paired concrete load/store and ND fixtures in `backend/memory_probe/access_probe.ml` and `test/Unit/MemoryAccess.lean` (Tier A row 13) | Primitive diagnostic with independently specified LP64 expectations, not an oracle differential lane: exact whole-transcript match from each engine, empty stderr and exit 0; in-process erasure checks of results and every sequential state field; drain/re-enable controls; all six ND constructors through unchanged `liftND`; eight instrument controls. Builds `Unit.MemoryAccessProofs`, whose kernel erasure theorems prove literal whole-state/result equality for production load/store at arbitrary fuel (since 2026-10-08 the proofs live in the theorem-only seam `CerbMemAccessFacts.lean` as `CerbMem.loadM_erasure`/`CerbMem.storeM_erasure` and their helpers, citable by a consumer; the test restates each under its old name and text, proved by the seam theorem; record `docs/2026-10-08_memory-access-facts-seam-record.md`). The runtime Lean comparator uses the existing type equality, which ignores annotations; the theorem supplies the stronger equality. See the [WP0 record](docs/2026-09-25_sc-wp0-passive-access.md) for scope and cost evidence. |
| `test_address_space.sh` (+ `--selftest`) | `tests/address_space` (6 programs × tops 64/32/8; LADDER Tier A row 12, address-space-bound part two C3/C4/C5, 2026-09-17/18) | both engines at TINY address-space tops (the fork's FORK-ONLY `--address-space-top N`, cerberus-lean's `--address-space-top N` — the parameter of §7 instantiated where the allocator's exhausted regime is reached by ordinary programs): 18/18 LEAN = FORK complete observations through the shared codec (any difference fatal — the S4 class) AND every fork observation = its pinned row in `tests/address_space/expectations.txt`, fail-closed both directions (an unterminated final row is read — audit F3); the corpus holds ONE genuine discriminator of the draft-44 defect, `window-char-int7@32` (the pre-fix ALLOCATION at address 2 executed by the old-body probe, the C observation `Specified(2)` derived from it; fixed: the kill), and `--selftest` rejects that case forged to its pre-fix observation, a missing/truncated file, phantom/duplicate/malformed rows with and without a final newline, accepts the valid file without its final newline, and checks both CLIs refuse `2^64`, `0x40`, `6_4` and `1_8446744073709551615`, and accept `64` and `2^64 − 1` |
| `test_parse.sh` | tests/minimal + tests/ci | Cabs-JSON bridge, 234 files, 100% |
| `test_core.sh` | tests/minimal (+ tests/ci) | Core text parser vs oracle `--pp=core`, 111/111 minimal |
| `test_elab.sh` | elaboration corpus | recorded same/diff state, rc 0 |
| `test_multi_tu.sh` | `tests/multi_tu` | multi-TU linking differential, all entries |
| `test_multi_tu.sh --failure-class-projection tests/multi_tu_tray` | `tests/multi_tu_tray` (7 cross-TU struct-value cases; LADDER Tier A row 6b, 2026-09-15) | the same differential under the LABELLED WEAKER projection `failure-class` — `Symbol(<digits>, ` elided in Error/Undefined payloads only (the engines number symbols differently); 7/7 MATCH (since 2026-10-03, draft 38 reverted: five `mismatched tags` rejections + the two argument-shape `Specified(7)` rows); the ONLY row not on `full`; two rows are OBSERVED MODELLING-LIMIT pins (`tests/multi_tu_tray/README.md`) |
| `test_libc_exec.sh` (+ `--selftest`) | `tests/libc_exec` | libc-linked execution at the committed baseline; classes `MATCH` / `LOC_ONLY` (the N4 location-only difference, one reviewed row in `tests/libc_exec/dispositions.txt`, fail-closed) / `DIFF` |
| `test_pnvi.sh` (+ `--selftest`) | **TRUST SURFACE** (PNVI arc S4, 2026-10-07, LADDER Tier A row 14): both engines at `--switches=PNVI_ae_udi` over upstream's PNVI litmus suite `tests/pnvi_testsuite` (44, libc mode, exhaustive), the refusal witnesses `tests/pnvi_refusals` (3), the census pKVM allocator drivers (`pkvm-alloc`/`-free`/`-split-merge` in `--first` vs the oracle's one random trace — OUTSIDE CONTRACT §1, their exhaustive sets breach the 4G cap on the oracle; `pkvm-init` exhaustive, its two-execution UB088 set pinned; `page_alloc_census.c` derived at run time, never committed) and `tests/minimal` (113, `--nolibc`) | 164 rows at `tests/pnvi_lane/baseline.txt`, fail-closed both directions with the oracle side hash-pinned per row: 152 AGREE, 3 AGREE-FIRST, 7 registered refusal rows (4 × `REFUSAL R-PNVI-01 ORACLE_CRASH`, `R-PNVI-05 ORACLE_VERDICT`, `R-PNVI-06 ORACLE_CRASH`, `R-PNVI-07 ORACLE_CRASH`), 2 BOTH_FAIL (class (a): `073-exit.libc`/`074-abort.libc`, both "ill-formed program", symbol number differs — as in default mode; BOTH_FAIL admits only one `Error` each equal under the codec's `failure-class` projection, or crash/crash where the oracle's crash is not R-PNVI-named, and pins the Lean side's hash too; an oracle crash an R-PNVI id names requires that refusal); any DIFF/INVALID row, a Lean resource failure where the oracle completes, an empty selection or a missing engine is RED. The oracle's default-mode answer is recorded per row (`default=same|changed`: litmus 27/17, minimal 111/2). `--selftest`: control green; plants RED — Lean ignoring the switch, Lean refusing everything, a refusal turned into an unnamed crash, a refusal mirrored as the oracle's crash text, the oracle's `combine_prov` crash against a Lean `Error`, an Error/Error pair of different failure class, a Lean-side change on a BOTH_FAIL row, the oracle ignoring the switch, a missing engine, an empty selection, and seven doctored baselines (classifier `scripts/pnvi_lane.py`) |
| `test_libxml2_uri.sh` | 16 URIs, 5 TUs, libc | **16/16 byte-identical** lean+libc vs oracle+libc, pinned per-lane expectations |
| `test_libxml2.sh` | libxml2 `chvalid` battery | 4 slices × 1,354 points, byte-equal verdicts (slow tier) |
| `test_cn_coverage.sh` | `deps/cn/tests/cn` | **213/213** at the exact-match baseline (multi-TU drivers, reject lane, manifest bijection) |
| `test_immaculate.sh` | curated pin suite | at baseline (incl. adversarial pins, e.g. the symbol-hash-collision tripwire) |
| `test_gcc_oracle.sh --check-baseline` | tests/minimal + debug + float + immaculate/nolibc + the staged csmith tier (1,997 final-candidate rows: 1,963 + the 34 rows added 2026-09-11/15) | gcc SECOND oracle (oracle-independent): native `gcc -O0` exit status vs the Lean verdict set, `-O2` spot tier, fail-closed triage ledger; at the pinned skip ledger `scripts/gcc_oracle_baseline.txt` (regressions fatal; improvements printed at rc 0). Tier B GATE since 2026-09-02 [USER]. Load caveat: the TIMEOUT-class rows are wall-clock sensitive (TIMEOUT_SECS=30; the slowest csmith rows hand-time at ~17 s on a quiet box, and a busy box — load ≈12 at the 2026-09-02 audit — pushed one over) — a REGRESSION whose only movement is into SKIP_LEAN_TIMEOUT is re-run on a quiet box before it is read as red; no code change. |
| `test_verify.sh` | `tests/verify` + `corpus/` | pin provenance (oracle `--pp=core` re-derivation byte-identical / content-hash) + main-mode differentials + per-function call-point differentials (Lean `--call` vs oracle wrapper TU vs recorded pin) — 127 checks at the Z2 close (record §14) |
| `test_speclab*.sh` (6 scripts) | rendered harness families | five families (scalar/bytes/list/tree/CN-seed): sweeps, deterministic fuzz with byte-wise shrinking, plant tests, pinned-term gates — ~2,000 recorded differential executions, all agreeing |
| `test_csmith_corpus.sh` | 1,669 in-tree csmith programs | classified pinned baseline (sharded; reporting tier full-pass): 0 MISMATCH/DIFF rows; the non-MATCH rows are 499 `CERB_SKIP` (oracle-side) + 9 `TIMEOUT` (derived from `scripts/exec_csmith_corpus_baseline.txt` at `928aa1e76`; the header's per-row narrative is the arc-13 record) |
| `test_ci_sweep.sh` | 2,186-file upstream CI suite | [Repaired candidate measurement](docs/2026-09-06_ci-reporting-results.md): 1,359 matching observations, one UB-location difference, three filesystem refusals, three Lean timeouts and 820 oracle-side non-comparisons. All 15 fresh TSVs/raw records are archived. The default TSVs under `tests/ci_sweep/results/` remain historical (14 from August 22, TCC from September 2); no automatic baseline adoption. |
| `fuzz_csmith.sh` | generated csmith programs | deterministic seeded fuzz kit (reporting tier) |
| `test_upstream_oracle.py` (+ `--plant`) | pristine upstream `c3ff8c53f` (since 2026-10-30; `b9aeedcb4` before) vs fork OCaml over the Tier B row-10 corpus (855 cases: the six Tier A exec corpora, both multi-TU roots, 213 CN rows, uri ×2, immaculate, verify + corpus, 3 CLI rows) | **Tier B row 10 GATE**: `passed; {'semantic_agreement': 822, 'matching_failure': 28, 'reviewed_difference': 3, 'interface_agreement': 2}` at WP-O O5 (2026-09-17; before the two rulings: 822 / 11 / 20 / 2); the 3 reviewed rows are the register's (§3); plants: 19 doctored registers rejected at load (incl. untracked-file, out-of-range-line and `..` citations) and the committed register loads, the compare() timeout/kill/stale matrix (unregistered both-sides 124 → `matching_incomplete`; a registered case judged by its row — its fork timing out or a both-sides timeout is `difference`; one-sided and 137 fatal), the projection plants (frame positions only → `matching_failure`; exception text / frame function / non-frame position → `difference`), a fork-verdict mutation and a REAL registered difference with its row withheld → RED |
| `test_upstream_oracle.py --corpus libxml2_chvalid` | pristine vs fork on the 4 chvalid slices (the fork lane's flags and 300 s bound) | **Tier B GATE**: 4/4 `semantic_agreement` (~7 min) |
| `test_upstream_oracle.py --with-lean` | the same corpus, three engines | Tier C row C5, report-only Lean column: 813 agree / 28 difference / 12 both-undecodable / 2 n/a at WP-O, all 40 Lean≠fork rows recorded pins (§4) |
| `test_upstream_oracle.py --corpus ci` / `--corpus csmith --shard K/34` | `tests/ci` (242 cases) / the 1669 staged csmith programs | Tier C reporting rows, rc 0 since [USER 2026-09-17]: ci `passed; {'semantic_agreement': 134, 'matching_incomplete': 2, 'matching_failure': 106}`; csmith shard 1/34 `subset_passed; {'semantic_agreement': 26, 'matching_failure': 3, 'matching_incomplete': 21}`, ~11 min per shard (~6 h for the corpus — never one step) |

Lane semantics worth knowing:

- **Baselines fail closed in both directions** — with one audited,
  deliberate exception. In the oracle-differential exec lanes
  (`test_exec.sh --check-baseline` and friends) a regression fails
  AND an unexplained improvement fails (silent movement is how errors
  hide). The gcc SECOND-oracle lane (`test_gcc_oracle.sh`) fails on
  regressions only and surfaces improvements loudly at rc 0 (by the
  lane's own audited design: its rows classify oracle-INDEPENDENT
  gcc-agreement, where an improvement is a skip-class row starting to
  agree with gcc — e.g. after an unrelated fix lands on mainline —
  and blocking every commit on re-recording that scoreboard would
  make the gate fire on good news; the improvement is still printed,
  and re-records remain dedicated instrument commits). Since
  2026-09-02 [USER] the lane is a Tier B GATE on that asymmetric
  contract: rc must be 0 at slice boundaries / pre-merge. Baseline
  updates are instrument changes: dedicated commit, justification in
  the header.
- **Plant tests.** Gates and lanes are themselves tested by
  deliberate sabotage: break the thing the gate should catch, watch
  it go red, revert, re-verify green. A gate that has never caught a
  plant is treated as untested code.
- **The oracle guards itself.** The single-supply backstop
  (`CERB_FRESH_FLOOR_VIOLATION`, exit 70) makes a mis-built oracle
  refuse loudly rather than compare wrongly, and the lem-sync
  content-hash gate makes a stale generated tree a build failure on
  both the OCaml and Lean sides.
- **The tolerated renumbering class (upstream divergence, declared).**
  The effect-retirement arc replaced the ambient fresh-symbol counter
  with explicit supply threading; the oracle's dynamic draw SEQUENCE
  moved on affected inputs (eager-batch dispersal — statement lists,
  call-argument batches, elaboration prefixes), so the fork's oracle
  Core dumps diverge from un-forked upstream **textually,
  up-to-renaming of symbol ids, on affected inputs** — same term,
  bijectively renamed, verdicts everywhere unmoved. Ruled TOLERATED
  [USER 2026-08-31, re-affirmed over the enlarged class 2026-09-01]
  with a standing operator principle: output depending on symbol
  numbering beyond binding identity is itself a defect (registered
  finding + upstream candidate, never accommodated). The affected pin
  set and its one-time rebaseline: every moved artifact was admitted
  only on machine-checked same-draw-count + permutation-only
  equivalence (`scripts/check_renumber_only.py`, itself plant-tested
  by `scripts/test_renumber_plants.sh`); the enumeration lives in the
  C1/C2 rebaseline commits and `scripts/fork_drift_manifest.txt`'s
  header note. One numbering-dependent output site was found and
  registered (finding C1-F2: a libxml2-uri diagnostic embedding a raw
  symbol id — upstream candidate; the oracle's own diagnostic does
  the same). Records: `docs/2026-08-31_effect-retirement-design.md`
  §3.6/§9, `docs/2026-09-01_C1-adoption-record.md`,
  `docs/2026-09-01_C2-ratchet-record.md`.

  A documented instance of that principle (2026-10-16, reported by the
  consumer cerberus-caesium, its plan's addendum of 2026-10-16, filing 3):
  the symbol numbers of UNNAMED tags (anonymous structs and unions) start
  from 0 in the Lean pipeline, whose fresh supply is threaded explicitly
  (DESIGN.md, Effects), and from the OCaml driver's global counter in the
  oracle, so within one translation unit they differ by a constant. Same
  term up to renaming; no verdict or lane depends on it; consumers that
  compare printed tag names normalise the offset, as cerberus-caesium's
  translation does. Not a defect on either side and not a fix candidate.

**Per-test resource limits.** Execution lanes use `timeout` with
lane-specific bounds. The seven larger-input harnesses listed in
`scripts/LADDER.md`'s resource-cap convention additionally use a per-test
cgroup RESIDENT-memory cap since mem-scale S2 (2026-09-02, Q2 [USER
2026-09-02]):
`scripts/common.sh` `CAPPED_TEST` → `scripts/capped` with
`CERB_TEST_MEM_MAX` (default 4G), replacing the arc-5 `ulimit -v 4000000`
(a virtual-address-space cap that killed Lean at ~1.7 GB RSS while the
oracle ran to 3.1 GB — record `docs/2026-09-01_mem-scale-profile.md` §2).
The cap does not cover every direct invocation in every script; for example,
`test_exec.sh`'s small-corpus helpers use timeout without `CAPPED_TEST`.
The classifying lanes distinguish a low-CPU timeout (`HANG`, S0) from a cap
breach. A positive capped OOM witness, derived from `memory.events oom_kill`,
identifies a breach at any surviving parent status, including 0 and 1.
It produces the lane's KILL class and never observation agreement. Native
GCC's `SKIP_GCC_KILL`/`O2_SKIP_KILL` are explicit applicability exclusions.
A bare 137 without the witness follows the relevant engine/native protocol,
not an assumed OOM classification. Plants:
`scripts/test_hang_plant.sh`, `scripts/test_kill_plant.sh`.

## 6. The build-time gates (`scripts/test_unit.sh`)

Unit executables (parser tests, pretty-printer mirrors vs recorded
OCaml output, fresh-symbol/native-extern probes, and the compile-time
totality/reader-lifting exemplars `effects-proof-test` /
`totality-proof-test`: every fuel'd wrapper FUEL-PARAMETRIC — `@f ⟨n⟩ =
f_lemFuel n` for every `n`, by rfl —, symbolic equations on the total
layout defs, `tagDefs` an honest parameter — properties of the exec cone
as built; and `fuel-exemplar-test`, the FUEL arc's consumer-shaped ∀-fuel
theorem over the shipped pipeline `@drive ⟨fuel⟩` at the ambient
`[LemFuel]` instance, §7), then the gate scripts — all fail-closed:

| Gate | Guarantee |
|---|---|
| sync gate (`tools/check_handwritten_sync.sh`) | every hand-written file byte-identical to its compiled `generated/` copy (the binary corresponds to the sources); copy set enumerated from `lean_frontend/handwritten_copy.manifest`, the same list the Makefile copies from; every `lean_frontend/*.lean` must be listed; empty set = FAIL. Also a precondition of `build_lean` and of the driver-freshness stamp's Lean record/check (2026-09-02 gap: a green stamp over a stale-copy binary) |
| `check_exec_purity.sh` | the execution slice is free of unsanctioned IO/effects |
| `check_theorem_axioms.sh` | **zero `axiom` declarations anywhere** — hand-written census, generated-tree census, and the recursive census of the consumed LemLib package copy (the effect-retirement end state: `runEffectful` is deleted, `declare {lean} effectful` is refused by lem itself); `runEffectful` token-banned (comment-stripped) across all three trees; the `@[implemented_by]`/`unsafe`/`unsafeBaseIO` seam population pinned to `scripts/unsafebaseio_allowlist.txt`'s PIN rows exactly, both directions (a new seam fails naming itself — this bans an axiom-free reintroduction of the effect projection); the boundary-OPAQUE POPULATION pinned exactly-once, both directions (9 registered rows since `bounded_integer` left on 2026-09-28 (10 after enum-state retirement, derived 2026-09-24 at `e9f9d049f`) — the frontend digest boundary and the pure atoms `CerbFuel.fuelExhaustedLoc`/`CerbFail.modelFailStopLoc`; history: 15 from 2026-09-05 when the 11 `CerbGlobal` config/switch opaques became plain `def`s (`docs/2026-09-05_cerbglobal-defs-record.md`), 16 with C-TF1's `modelFailStopLoc`, 12 when the CerbUtils timing/log trio and `CerbMem.beqMemValueSafe` became plain defs (`docs/2026-09-18_seam-hygiene-record.md` §5.4); an unregistered `opaque` fails naming itself); zero `unsafeCast`; exemplar + `driver2` cones free of `sorryAx`/`ofReduce*`/DAEMON; the FUEL arc's contract lemmas (the nine GENERATED `*_lemFuel_zero`, the `CerbND` runner leaves, the fuel-parametricity `rfl`s `@X ⟨n⟩ = X_lemFuel n`) and the exemplar theorems at the exact allowlist; the full exec-entry set (`driver2`, `drive`, `initial_driver_state`, `desugar`, `annotate_program`, `translate`, `link`, `convert_file`, `CerbCall.driveCall`) at the **exact** axiom allowlist `[propext, Classical.choice, Quot.sound]`; non-kernel decision procedures (`native_decide`/`bv_decide`) grep-banned. Source-scan legs are the primary evidence; the `#print axioms` probes are end-to-end spot checks (they underreport across `partial def` boundaries) |
| `check_sorry_token.sh` | zero `sorry` TOKENS in source text — comment- and string-stripped — over `generated/`, the hand-written seams + tests, and the consumed LemLib copy (the axiom gate probes `sorryAx` in cones only; the tree's last `sorry`, cmm_op.lem's target_rep, was closed by the FUEL arc). Empty scan set = FAIL |
| `test_fuel_classifier.sh` | the one FUEL classifier (`scripts/fuel_classify.sh classify_fuel_outcome`) reads its fixture captures correctly: both fuel forms positive; a genuine `Error` kill, a PANIC without the marker, and program stdout carrying the words all negative (§7) |
| `check_no_fuel_numerals.sh` | **a plant-tested SPEEDBUMP against fuel numerals in the Lean text a consumer reasons against** (fuel-parameter arc, 2026-09-04; [USER 2026-09-03]: any hardcoded magic value that cannot be quantified over is by definition a bug): seams, `generated/`, `test/`, `speclab/`, `tests/**/*.lean` scanned comment-stripped for the enumerated idiomatic shapes F1–F6 (the deleted `lemDefaultFuel`/`driverFuel`/`ndDefaultFuel`; a global `instance : LemFuel`; a worker at a literal counter — bare, parenthesised, hex, or after a carried instance `f_lemFuel ⟨i⟩ 5`; `LemFuel := ⟨…⟩`/`LemFuel := { fuel := … }`/`LemFuel.mk N`/`LemFuel.mk (…)`; a single-component anonymous constructor led by a numeral `⟨N⟩`/`⟨(N : Nat)⟩`/`⟨0x…⟩`/`⟨10^8⟩`; a fuel-named constant defined as a numeral) — the ONE allowed site is Main.lean's `defaultFuel` (+ the `letI` that consumes it), allowlisted by exact line; vacuity-guarded; its `--selftest` plants 29 shapes red (F1–F6, A1–A3 and the switch-set rule W1, next row) and the unplanted set green on every `test_unit.sh` run. What it does NOT guarantee (pre-merge audit M2): indirection through a non-fuel-named constant (`def budget := 100000000; @f ⟨budget⟩`) and arithmetic spellings not led by a numeral are not regex-closable — the selftest records that gap as a KNOWN GAP line; they are review discipline. The BACKSTOP is the typing, not the grep: every fuel'd function demands a `[LemFuel]` instance, no instance exists in library/generated/seam code, and a measured wrapper carries its sufficiency obligation — a numeral can only enter where a human writes an instance |
| `check_no_fuel_numerals.sh` rule W1 | **a SPEEDBUMP against accidental default `CerbGlobal.Switches` instances** (PNVI arc S1, 2026-10-05; proportionality revision 2026-10-07, record `docs/2026-10-05_pnvi-s1-switch-parameter-record.md` §14): the switch set is the instance-implicit `[CerbGlobal.Switches]`; over the same comment-stripped roots as the fuel rules (seams, `generated/`, `test/`, `speclab/`, `tests/**/*.lean`) an `instance` declaration whose same-line header names `Switches` is RED (plain text pattern); Main.lean's `letI` is not an `instance` declaration; vacuity-guarded (`class Switches` must be seen); `--selftest` plants one in a seam, one in `generated/` and one in a unit test, each RED. What it does NOT guarantee: it is NOT adversarially robust — a header split across lines, an alias, an `extends`, an `instance` attribute, an untyped instance or a raw-string desync passes it, by design. The BACKSTOP is that Main.lean's LOCAL instance (`letI`) wins over any global one for every lane, plus review; a consumer's own instance (outside this repository) is the intended use |
| `check_no_fuel_numerals.sh` rule W2 | **a SPEEDBUMP against production calls of the default-pinned `reconstructValue` wrappers** (PNVI arc S2, 2026-10-07, record `docs/2026-10-07_pnvi-s2-data-shapes-record.md`; design record §B.7 condition (b)): `CerbMem.reconstructValue(_lemFuel)` keep their pre-S2 names and types for the consumer but are pinned at `⟨CerbGlobal.defaultSwitches⟩` (closure fixed, taint dropped; kernel-equal to the parameterised pre-S2 reference at `productionDiagnostics`, `test/Unit/ReconstructLegacyTest.lean`; the historical direct-message instance and the changed consumer contract are described in `docs/2026-10-20_consumer-note-cerberus-sl-outcome-protocol.md`); production calls `reconstructValueAbst` with the ambient set. Over the comment-AND-string-stripped seams and `generated/` (the `*_lemMeasureProofs` proof carriers and the theorem-only seam `CerbMemDefaultFacts.lean` excluded — the latter's kernel bridges, PNVI arc S2 review fix F1, NAME the wrappers in their statements), a mention of either old name other than the wrappers' own definition lines (exact-content allowlist, `CerbMem.lean` and its copy) is RED; vacuity-guarded (an allowlisted line must be seen); `--selftest` plants a seam call and a qualified generated-tree call, each RED. What it does NOT guarantee: not adversarially robust — an alias, a call from `test/`/`speclab/`, or a raw-string desync passes it. Not a trust surface: at the default set the two functions agree (kernel), so a stray call moves no lane today; the backstop once a PNVI set is accepted is the PNVI lane (S4) plus review |
| `gen_fuel_parametricity.py --check` | the generated tree's ambient fuel-wrapper SET equals the set pinned by `TotalityProofTest.lean` Part 1's `∀ n, @f ⟨n⟩ = f_lemFuel n` examples, both directions (a new fuel'd function without a pin is RED; `--emit` regenerates the list) — pre-merge audit M1 |
| `check_lakefile_roots.sh` | every `generated/*.lean` — the `_auxiliary` obligation carriers and the `*_lemMeasureProofs` modules included — is a Lake root of the semantics library and every root exists, both directions (lem-lean fuel-measure record §6.4 item 8: an auxiliary module dropped from the roots would silently un-build its obligations); `--selftest` plants a dropped root, a phantom root and an unrooted module |
| `check_exec_totality.sh` | zero `partial` definitions on the execution path (empty allowlist; fuel-totalized recursion with the distinguished fuel-exhaustion outcome, §7) |
| `check_fuel_forms.sh` | **the (A)/(B)/(C) fuel-forms gate** (fuel-parameter arc C2, 2026-09-04; hypotheses C4, 2026-09-05; contract repair P0, 2026-09-05 — `docs/2026-09-05_p0-instruments-record.md` §F2): every fuel'd worker in the compiled environment is MEASURED (obligation of the contract's shape — heads by name, `lemFuel`/`lemHyp` binders, and the ARGUMENT CORRESPONDENCE: the wrapper side is the wrapper on the statement's binders in order, the worker side passes `lemFuel` once at the worker's own `lemFuel` parameter and otherwise only wrapper inputs, and the wrapper's own body unfolds to the worker on those very arguments with the hypothesis' μ at the fuel position; obligation + proof cones ⊆ the standard three), ABSORBING = kill at zero (its `_zero` lemma states THE worker at literal 0 on its own binders and its RHS is the monad's absorbing element; cone ⊆ the standard three; propagation of exhaustion through successor cases is NOT proved — lem-lean TODO row 13), or AMBIENT and then either unreachable from the drive cone (kernel constant closure incl. mutual blocks) or a reviewed row of `scripts/fuel_forms_pending.txt` — both directions; the classifier is `lean_frontend/test/Unit/FuelFormsTool.lean` (runtime `importModules`, no source regex; the fuel binder pinned by its NAME `lemFuel`, the hypothesis-carrying form by its reserved binder `lemHyp` immediately before it, whose type is reported as the `hyp` column); **the gate BUILDS every module it imports before importing it** (hotfix `fix/fuel-forms-carriers` 2026-09-20, finding F-1 — `docs/2026-09-20_fuel-forms-carriers-hotfix-record.md`: `lake build` of the exec entries and every `*_auxiliary`/`*_lemMeasureProofs` carrier, and the selftest's scratch decoys compiled from source — fail-closed, the FAIL naming the module; until then a carrier's `.olean` was imported AS FOUND, and `CerbMem_lemMeasureProofs`' pre-seam-hygiene artifact certified nine obligations vacuously from 2026-09-19 to 2026-09-20). Every MEASURED-under-hypothesis row must equal a row of the REVIEWED register `scripts/fuel_hypotheses.txt` (worker, exact hypothesis text, the frontend invariant with a `.lem:<line>` cite, a reviewer) — both directions, because a CONTRADICTORY hypothesis (`x ≠ x`) passes generation and proves its obligation vacuously (lem-lean measure-hypothesis audit F1). `--selftest` plants six doctored tables, three doctored registers, the F-1 stale-carrier plant P24 (a stale-valid `.olean` over a source that no longer compiles: the gate must FAIL naming the module with the `.olean` untouched) and 15 COMPILED decoys (a same-named theorem of type `True`; the right shape with the wrong worker constant; the real `CerbMem.alignofCtype` obligation under `cty ≠ cty` — MEASURED by shape, RED by the register; a real registered obligation with an EXTRA Prop binder — audit F-A4; the whole-project audit's two decoys verbatim — a `_zero` lemma about `CerbND.runNDFuel` under another worker's name, and `review_shift_lemFuel lemFuel 0 = review_shift x`; wrong fuel position; swapped arguments on either side; a changed measure; a wrapper calling another worker; a premise hidden in the `≤` binder; a well-formed `_zero` positive control; a `_zero` at a term; a `_zero` at fuel 1) — each rejected with its own message; MEASURED/ABSORBING are decided by the fully-qualified name AND the statement's shape against the worker and wrapper definitions (§7, the (A)/(B)/(C) table) |
| lem-sync gate | generated trees content-in-sync with the `.lem` sources (stamped; also wired into the dune graph for the libc `.co` artifacts) |
| `check_fork_drift.sh` | the fork's oracle-side surface equals a reviewed manifest, and generated-OCaml fork-vs-upstream deltas match pinned hashes |
| `check_pin_sites.sh` | the lem-lean pin is ONE value at every site that names it — the manifest `lem-pin`, the Lake `LemLib` rev, the two lake-manifests (`rev` + `inputRev`; three until the micro probe package was retired, 2026-11-14) and the README's newcomer `opam pin` command (fresh-clone finding 2026-09-25; 8 plants) |
| `check_fixture_freeze.sh` | the `corpus/` differential-fixture set matches its hash manifest exactly (additions included) |
| `check_failure_reach.sh` | **the failure-reach register gate** (fuel-pending close-out 2026-09-08 — option C of the pure-failure reachability census `docs/2026-09-07_pure-failure-reachability-census.md`; the TRIPWIRE the parked twin design `docs/2026-09-07_pure-failure-correspondence-design.md` names): rebuilds the one-module declaration-dependency instrument `tests/failure-probes/FailureReach.lean` (fresh scratch Lake package, ~6 s), takes the lexical census (`scripts/failure_census.py`) and requires every PURE `failwithI`/`panic!` site of the exec dependency closure (238) + every pure site with an unresolved kernel owner (2) to equal a row of `scripts/failure_reach_register.txt` — same position class (the census's token-level classifier `scripts/failure_position.py`), the census's reviewed reach class (174 UNREACHABLE-BY-INVARIANT / 44 REACHABLE / 22 UNKNOWN over 240 rows, the 2 unresolved rows among the UNKNOWN; counts rechecked 2026-10-21 after outcome-protocol integration — the PNVI refusal rows were re-reviewed at PNVI S4 once the switch became accepted — the gate's OK line is authoritative), sealed rows — both directions, matched on the key file/owner/token/message (the first 60 whitespace-collapsed chars after the token; inside a group of sites sharing that key the window is lengthened to the minimum that tells them apart, and a group identical even on the full recorded window is a loud FAIL — 2026-10-04, `docs/2026-10-04_failure-reach-key-groups-record.md`); RED naming the rows on a NEW site, a stale row, a moved position class, a DISCARDABLE generated let-binding (the F1 shape: a dead binding of a failure — today 0) or an unsealed class edit. Reach classes are reviewed claims (an invariant NAME with a cite, or a witness under `tests/failure-probes/reach/`), not theorems; the closure is a kernel constant-dependency closure, not a path. `--selftest` plants on scratch copies (a new site in a generated exec-closure definition, a dead let, an unsealed class edit, a phantom row, an edited tally, mis-shaped `lem_if`/`lemSeq` heads (P6/P7), and P8: two same-owner rows' reach classes swapped together with their seals — the pre-merge audit A3 hole, now RED SEAL MISMATCH) plus classifier witnesses C1-C7 and the key-group witness K1 |
| `test_renumber_plants.sh` | the rebaseline-admission instrument (`check_renumber_only.py`) refuses what it must: committed adversarial pairs (string-content/comment-boundary holes + count/token/order plants) fail, positive controls admit with their declared class |
| `check_runtime_resolution.sh --selftest` | the driver's runtime is the oracle's (`--runtime DIR` / `CERB_INSTALL_PREFIX`), never the working directory, and a missing runtime or a suffix-library-but-not-exact location refuses (bug hunt BUG-2/BUG-3, 2026-09-29; §3(c)); since quotation hygiene Q1 (2026-10-26) both engines' actual library-location classifiers are probed on fixture 001's `./` label (both library) and a foreign `runtime/libcore` directory (oracle non-library), and four `#line` plants (`./`, unprefixed, absolute, `libcore`) pin the SAME served UB location on both engines; plants: a runtime-ignoring stub and a refuse-everything stub must fail it |
| `check_cabs_json_utf8.sh --selftest` | a non-UTF-8 Cabs JSON (a raw byte ≥ 0x80 in a file name or attribute string) is refused with the attributed message instead of an uncaught exception, and ASCII controls agree with the oracle (bug hunt BUG-6/K-5, 2026-09-29; §3(c)); plants: a pre-fix uncaught-exception stub and a refuse-everything stub must fail it |
| `check_asm_refusal.sh --selftest` | inline assembly is refused, never erased: 4 asm statements (basic, extended, `asm goto`, in a never-called function) are refused by the oracle and by Lean with the attributed desugar message at the asm location, 3 declarator asm labels are refused by the shared parser for `--exec` and `--cabs-json` (no Cabs JSON), and 2 controls (asm-free; asm only in a comment and a string) agree with the oracle (contract D9, 2026-10-05; §3(c)); plants: a pre-fix erasing oracle (strips the asm, both engines then run it), a Lean-only erasing stub and a refuse-everything pair must fail it |
| `check_item_g_refusals.sh --selftest` | the two item-G memory-model TODOs are refused, never answered: 6 overlapping `memcpy` programs (tray 56's witness, the retired coverage control mem4-020's backward shape, an object onto itself, inside a malloc'd object, and two device-memory overlaps) and 3 invalid-alignment allocations (`aligned_alloc(3, 9)`, `(6, 12)`, `(1000, 2000)`) are refused by the oracle (uncaught `Failure`, exit 125) and by Lean (abort, exit 134, one REFUSAL envelope of boundary `memory` decoded with the shared codec, since 2026-10-26) with byte-identical texts; 9 controls agree with the oracle (adjacent device ranges, adjacent halves, two objects, length 0, realloc's copy, an out-of-bounds non-overlapping copy that is UB on both, `aligned_alloc(16, 32)`, one allocation at each alignment the lanes use — 1, 2, 4, 8, 16 — and the unchanged size-clause UB) and the zero-alignment crash is unchanged on both (contract D10, 2026-10-20; §3(c)); plants: a pre-fix answering pair, a Lean-only answering stub, a refuse-everything pair, a message-without-abort stub and an altered-text stub must all fail it |
| `check_union_init_refusals.sh --selftest` | a braced union initializer designating a member other than the first is refused, never answered: 14 programs (the tray-59 witness `{ .c = {1,2,3,4} }`, static and automatic designated elements, a designated struct member, mixed positional/designated lists, a nested union, an array of unions, a string literal, a scalar second member, the retired coverage control union3-003's shape `{ .c = 'A' }`, a compound literal, a union inside a struct) are refused by the oracle (uncaught `Failure`, exit 125) and by Lean (abort, exit 134) with byte-identical texts; 11 controls agree with the oracle (positional and first-member designated forms incl. `{ 9, .a = 2 }`, a first member that is an array or a partially designated struct, `{ 0 }` read as Unspecified, a union inside a struct positional or first-designated, member assignment; the anonymous-union-in-struct control was retired 2026-10-26 — that class is refused by D12) and the struct-from-struct-variable rejection is unchanged on both (contract D11, 2026-10-20; §3(c)); plants: a pre-fix answering pair, a Lean-only answering stub, a refuse-everything pair, a message-without-abort stub and an altered-text stub must all fail it |
| `check_anonymous_members_refusal.sh --selftest` | an anonymous struct/union member is refused at its declaration, never spliced: 29 programs (the survey's brace-elision, anonymous-first, array, sizeof/offsetof/aliasing/copy, anonymous-struct-in-union, padding and false-UB shapes; the designated, anonymous-struct-sizeof, retired coverage control struct-008, retired union-initializer control and parity-probe shapes that answered right by name lookup alone; nested members, a typedef'd tagless specifier, block scope, a compound literal in the initializer position, `_Alignas`, an unused type, sizeof only) are refused by the oracle (uncaught `Failure`, exit 125) and by Lean (abort, exit 134), each witness pinning its WHOLE text including the member's kind word (`w_s_*` struct, `w_u_*` union) and the two texts compared byte for byte; 10 controls with NAMED members agree with the oracle (a named union elided/braced/sizeof/aliased, a named single-member union, a named struct inside a struct, a union with named members only, a plain union, a tagless type with a declarator, a tagless file-scope object); 3 gap controls (a tagged struct with no declarator, a typedef'd tagged specifier, `int;`) stay the 6.7.2.1#2 constraint violation on both (contract D12, 2026-10-26; §3(c)); plants: a pre-fix answering pair (`Specified(12)`, the retired control's value), a Lean-only answering stub, a refuse-everything pair (its text's kind word read from the file name), a message-without-abort stub and an altered-text stub must all fail it, each with its derived count (58/42/13/32/29) |
| `check_compound_assignment_refusal.sh --selftest` | a compound assignment whose left operand contains a side effect is refused, never elaborated twice: 18 programs (the survey's post-increment, pointer post-increment, call-as-lvalue, shifted and or'ed member, call-in-subscript, pre-decrement, post-incremented pointer member and comma-in-subscript shapes; a pre-increment, a call two levels deep, a comma in a member's subscript, a compound literal lvalue, an assignment in a cast's operand, `va_arg`, a `_Generic` controlling expression, the `^=` and `>>=` operators — every `op=` at least once) are refused by the oracle (uncaught `Failure`, exit 125) and by Lean (abort, exit 134), each witness pinning its WHOLE text including the `<file>:<line>:<col>:: ` location prefix and the two texts compared byte for byte; 11 controls agree with the oracle (a plain subscript, a side effect in the right operand only, plain `=` and `++` on a post-incremented subscript, `*p += 1`, `s.v |= 4`, `a[f] <<= 2`, a side effect only in e2, a volatile object, a volatile subscript — not counted —, a `sizeof` operand); the bit-field gap control stays the `feature not yet supported: bit-fields` rejection on both (contract D13, 2026-10-29; §3(c)); plants: a pre-fix answering pair (`Specified(24)`, cb-02's doubled-call value), a Lean-only answering stub, a refuse-everything pair (its text's location looked up from the file name), a message-without-abort stub and an altered-text stub must all fail it, each with its derived count (36/30/12/19/18) |
| `check_stdio_exit.sh --selftest` | program termination with the C library linked (contract D15, 2026-11-06): 46 programs under `tests/stdio_exit/` in libc mode — the flush at exit (puts/fputs/fwrite/putchar twice and in a loop, an unterminated last write, fflush mid-way, setvbuf full/line/none, `exit()` and the `}` of `main`), the ordered stream (fputs then printf/fprintf/vprintf, `(printf)(...)`, a call through `&printf`, every FILE writer before a printf, printf's return value, stderr, `write(2)`), the atexit handlers (on return, in a callee, three in reverse, a handler that writes, a handler that calls `exit` = the shipped library's text, `exit` from a nested call) and the `exit()` control — each pinned to ONE line both engines must print byte for byte: 34 gcc 13's line (`gcc.txt`), 6 the fork's declared line with gcc's beside it (the status beyond 0..255; `_Exit`/`quick_exit`/`abort` after buffered output, 7.22.4.5#2), the D2 `fopen` gap control (the oracle's line + the Lean refusal), five `--nolibc` controls under the symbol-number projection (the two tray reproducers on upstream's path; the review's three programs that define `exit` themselves: the library's shape routed and, returning, the loud kill; two other shapes not routed); the total (46) and the class counts (34/6/1/5) pinned, so a dropped row fails; a pin that is neither gcc's line nor declared FAILs; `pristine.txt` the negative control (33 moved). Plants: a pristine-replaying pair (13), a Lean-only pristine stub (7), a fixed-line Lean stub (8), an exit-code-forcing oracle wrapper (15), a tampered expectation (3), each at its derived count; the stubs delegate every non-`--exec` invocation (libc_prep.sh's included) to the real oracle. ≈ 70 s for the run, ≈ 110 s with the self-test (measured standalone, 2026-11-06). | row 1 |
| `check_half_mirrors.sh --selftest` | the three oracle half-mirrors closed on the OCaml side (contract D18, 2026-11-07; upstream-tray reports 10, 11, 13): 41 programs under `tests/half_mirrors/` — the tray-11 reproducers and every byte 0..255 through `snprintf`'s `%c` and `%s` stores (libc mode), the tray-13 reproducer and its size/pointer-shape neighbours as UB programs pinned to the fork's memop line on both engines, the tray-10 reproducers and the escape controls under `--nolibc`, one declared fork line, five gap controls that still crash both engines identically (tray 63, tray 62) — each pinned to one line both engines print byte for byte (gcc 13's line, or the fork's declared line with gcc's beside it in `gcc.txt`); pristine `c3ff8c53f`'s lines the negative control (18 moved); the totals pinned; plants: a pristine-replaying pair, a Lean-only pristine stub, a fixed-line Lean stub, an exit-code-forcing oracle wrapper and a tampered expectation, each at its derived count | rc 0 |
| `check_macro_type_ranks.sh --selftest` | the macro integer types other than `wchar_t` and `wint_t` carry their implementation rank, never narrowed to `unsigned int` against the `int` family, and `wchar_t`/`wint_t` behave exactly as upstream's (a program whose only macro-typed operands are those two prints pristine's line): the row-1 CORE is 114 of the 126 programs under `tests/macro_type_ranks/`, `--full` (Tier B row 16) all of them; the counts below are `--full`'s, the core's are 98 gcc-pinned and 13 KEPT. 104 are pinned to gcc 13's batch line and BOTH engines must print it byte for byte with equal exit codes (one dense matrix per macro type and value variant, and two macro-versus-macro matrices — the six header-reachable macro types that carry their rank pairwise, both orders, a big and a small operand per type, positive and negative, `intptr_t` against the signed macro types only — `size_t`, `ptrdiff_t`, `intptr_t`, `uintptr_t`, `intmax_t`, `uintmax_t`, an enum with and one without a negative enumerator — against every standard type and both enums in both operand orders through every operator, the conditional operator and every `op=`; the promotion probes; the direct `__cerbty_*` families; the limit macros of the shipped headers other than `WCHAR_*`/`WINT_*` and the direct `__cerbvar_*` limit spellings, compared with 0, promoted, converted and against `int`/`unsigned`/`long`/`unsigned long`; tray 20's reproducer; the consumer's three programs; the true-bug audit's Set A probes; the siblings measured before the fix; the cluster K controls); `pristine.txt` carries pristine c3ff8c53f's lines (51 of these rows and the typing-residual row differ from them, the script's own count). 19 KEPT rows (`kept.txt`, gcc's line beside each) are pinned to PRISTINE's line — the script requires each pin to equal `pristine.txt`'s line — and both engines must print it with the exit code its verdict implies: the reproducer `WCHAR_MAX > 0` and its `wint_t` sibling, the `WCHAR_*`/`WINT_*` limit macros (compared with 0, promoted, converted, against the four partner types and against every other limit macro), `wchar_t` objects against every standard partner, the enums, the other macro types and themselves, three `Undefined` rows (one of them upstream's false verdict of tray 62) and the five `wchar_t` programs of the 2026-11-04 set; `d14.txt` carries the fork's lines of 2026-11-04 to 2026-11-14 for them (all 19 differ). Two rows are pinned to the fork's line as declared residuals (the NON-STD `Signed Intptr_t` typing arm's false UB036; the `size_t`/`intptr_t`-against-`long long` typing codes) and one gap control pins the negative-`wchar_t`-store crash on both engines (tray 62); the total and the class counts are pinned in the script (contract D14, 2026-11-04, corrected 2026-11-14; §3(c)); the six `limits_*` programs and six of the generated KEPT matrices run under `--full` only (pre-merge review F5, the gate-cruft rule), and the fourteen generated programs are the output of the committed `tests/macro_type_ranks/generate.py` (`--check` regenerates them byte for byte from this tree's oracle, an un-forked Cerberus and gcc); plants: a pristine-replaying pair, a Lean-only pristine stub, a fixed-line Lean stub, an exit-code-forcing oracle wrapper (the Cabs export delegated) on the 13-program plant subset (18/9/13/19), a tampered expectation on its row (2), a D14-replaying pair over every KEPT row of the mode (26 in the core, 38 under `--full`) and a KEPT row tampered to gcc's line (1) must all fail it, each with its derived count |
| `check_address_constants.sh --selftest` | the desugarer's constant-expression predicates accept every §6.6 form and reject the forbidden operators, the accepted set upstream's plus those forms (contract D17, 2026-11-07): 244 programs under `tests/address_constants/`, nolibc — every integer-constant-expression form in a static initializer (literals, character and enumeration constants, `sizeof`/`_Alignof`, cast floating constants, every operator, `?:` in seven shapes incl. dead branches with a division by zero, a negative shift, an overflow, a call or a variable, `_Generic` in six shapes) and the slice's forms in enumerators, case labels, array bounds and `_Static_assert`; the arithmetic forms; every address-constant chain shape (`&` of static objects, array and 2-D elements, members, nested and array-element members, member arrays and their decay, `&*&g`, string literals plus an offset and their elements, function designators under `&`, `*` and casts, pointer casts and chains, `?:`/`_Generic` over address constants, null pointer constants, integer-to-pointer casts) in file-scope, external, block-scope, struct, array, designated and nested initializers; the non-constant forms (the comma, assignment, increments, calls, a variable, value reads through `*`/`[]`/`->`, pointer variables, `&` of an automatic object or a parameter, `(int *)g`, `(long)g`, `&` of a `_Thread_local`) — 183 pinned to gcc 13's batch line on BOTH engines (exit 0), 39 pinned as both engines' constraint rejections where gcc rejects too (the oracle's `constraint violation` line, the Lean `Error {msg: "desugaring failed at <name>.c:<loc>"}` line with its location; a `_Static_assert` pins upstream's UB204 verdict, a file-scope array bound its VLA refusal; an execution UB is not admitted as a rejection), 21 pinned to the fork's declared verdict with gcc's line beside (`FORK_PINNED`: dead-branch and unselected-association non-constants incl. the comma there, a compound literal's address, `"hello"[1]`, a `const` object's value, the 6.6#10 forms kept at upstream's answer — `(int *)(long)&g` and the offsetof idiom UB055, `&g ? 3 : 4` and `_Generic` over `(long)&g` rejected, `(int)&g` UB024 —, upstream's residuals `(long)&g - (long)&ga[0]`, `&g + (int)&g`, `(int *)(double)3`), 1 gap control (the GNU `?:` crash in a case label, `PEcase, mismatched`, TODO); every row's class checked against `gcc.txt` and the declared lists both ways; the total and the class counts pinned (244 = 183/39/21/1); `pristine.txt` the negative control (113 moved) (§3(c)); plants on a 14-program subset, each at its derived count: a pristine-replaying pair (14), a Lean-only pristine stub (7), a fixed-line Lean stub (14), an exit-code-forcing oracle wrapper (9, the gap row's rc included), a tampered expectation (3, the class check included); ≈ 27 s for the run, ≈ 35 s with the self-test (measured standalone, 2026-11-07) | row 1 |
| `check_attribute_carriage.sh --selftest` (row 1: the CORE) / `--full` (Tier B row 17: the whole matrix) | every attribute the grammar accepts is carried to Ail (contract D19, 2026-11-20): row 1 runs 147 of the 419 programs under `tests/attribute_carriage/` (the consumer's ten placements, the `cerb::` rows, one program per placement class, redeclarations, argument tokens, every interpreted attribute on every newly delivered path, `cerb::with_address` at every placement class and argument shape) — both engines print the same pinned `attribute:` lines (61 rows; the oracle must reach the Ail dump and the Lean engine the typed Ail), the pinned verdict (13), stop (4) or the whole refusal text (1), and the oracle's parser the pinned parse stop (68, of which 64 are the one `cerb::with_address` text) | plants on the recorded observations, seven, all REQUIRED to run: `pristine` (both engines answer as pristine: must fail exactly the 118 negative-control rows), an engine that drops the carried table (either side), argument lists cut after their first token, a fixed-line Lean stub, a truncated refusal text, a parser that accepts a refused program; a plant with no row to touch is SKIPPED and a required one that is skipped fails; a pin equal to pristine's answer, a file without a row, a row without a file FAIL |
| `check_discarded_constructs.sh --selftest` | the constructs outside attributes that were dropped or misapplied are fixed, diagnosed or refused (contract D19, 2026-11-20): 56 programs under `tests/discarded_constructs/` on both engines — 25 verdicts at gcc's answer (`gcc.txt`), 7 constraint diagnostics, 10 parse stops (six of them the `#pragma pack` refusal), 4 undefined-behaviour verdicts, 10 refusals pinned whole; the wrapper also pins the force-included header's 14 lines (a line added there moves every lexing line and the libc quotation pins of Tier B row 13) | three plants required and run: `pristine` must fail exactly the 31 moved rows; a copy of the forced header with one more line must be refused; a fixed-line Lean stub; a truncated refusal text (the three carriage plants have no row here and are reported skipped) |
| `check_impl_profile.sh --selftest` | the implementation profile is a property of the run, selected on each engine and read by the desugarer's constant evaluation, typing, elaboration, Core's signedness tests, the ranges and store/load, NOT by the preprocessor or the parser (contract D20, 2026-11-22): 28 programs under `tests/impl_profile/` run under BOTH profiles, both engines exhaustive. 26 are gcc-pinned (4 in libc mode: string and memory functions, `printf`, `realloc`): each engine's verdict equals gcc's byte for byte under `-funsigned-char` (`hafnium`) and `-fsigned-char` (`default`), re-derived from gcc on every run, 25 with different answers under the two profiles (switch labels, array sizes, enumerators, `CHAR_MIN`/`CHAR_MAX`, conversions including function arguments, returns and floating types, comparisons, promotions, arithmetic, literals with high bytes, store/load through `char` lvalues, a union, an `_Atomic char`, the heap, `_Generic`). 1 refusal row (bit-fields, identical under both). 1 preprocessor row: both engines agree with each other and gcc's line is recorded beside it as the declared difference. Every program's Cabs export is byte-identical under the two profiles. 6 refusals (an unknown and a repeated selector on each engine, quotation under `hafnium`, `hafnium` on the VIP driver). The 12 libc sources elaborate (`--pp=core`, without `--sequentialise --rewrite`) to identical Core under both profiles | THE ONLY validation of the `hafnium` profile; needs gcc on the path and fails without it. Negative control: un-patched upstream c3ff8c53f under `HafniumImpl` through its library (`pristine_hafnium.tsv`, 24 programs: 12 store crashes, 1 silently mixed answer; `--pristine-live` re-derives it). 15 plants: 14 TAMPER WITH RECORDED OBSERVATIONS in memory (engines replaying pristine, an engine's `hafnium` verdict replaced by its own `default` one, tampered pins, exit codes, gcc answers and exports, each refusal accepted) and rebuild no engine; one, `live-ignored`, RUNS both engines with the selector omitted and must fail the 21 nolibc rows whose answer depends on the profile. No plant rebuilds an engine with upstream's binding put back (done once by hand, the record's section 3). Not shown: any program outside the 28 under `hafnium`; anything about the preprocessor beyond the one row |
| `check_printf_refusals.sh --selftest` (row 1: the CORE) / `--full` (Tier B row 15: the whole matrix) | the formatter's declared refusals and fixes (contract D16, 2026-11-07; split 2026-11-07 under the gate-cruft rule): row 1 runs the 32-program CORE of `tests/printf_refusals/` in libc mode (4 nolibc controls) — every refusal class once, the texts pinned whole on both engines (9 rows: `%e`, `%Lf`, `%n`, `%ls`, `%lc`, an unspecified `*` argument, `%*%`, `%e` in `snprintf`, `%e` under `--nolibc`), every fixed class once pinned to gcc 13's line on both engines (18 rows: the `*` forms incl. negative and `%*.*f`, `%jd`/`%zd`/`%tu`, `snprintf`'s length and `n = 0`, the `0`/`#` flags and the `#` point, infinities, a plain `%d`), one fork-pinned (`%5%`), 3 UB rows (a `snprintf` format's UB, UB158, the tray-27 reading), the NaN gap control; Tier B row 15 runs the whole 161-program matrix with the same script and expectation files (18 refusals, 101 gcc-pinned, 3 fork-pinned, 38 UB, 1 gap, 4 nolibc; pristine's lines the negative control, 75 moved) | six plants on a nine-program subset: a pristine-replaying pair (18), a Lean-only pristine stub (13), a fixed-line Lean stub (12), an exit-code-forcing oracle wrapper (11), a tampered expectation (5), an other-text Lean stub (17) — each must fail at its derived count; measured: core with plants `core: 103.77 s elapsed, 194944 KB maxrss` (`/usr/bin/time`, `--selftest`, the plants on the nine-program subset then the 32-program core, from the project root, 2026-11-07, 1-minute load ≈ 10 at start; the undivided 161-program run with plants was 455.04 s); the full matrix `full: 277.35 s elapsed, 195004 KB maxrss` (`/usr/bin/time`, `--full`, from the project root, 2026-11-07, load ≈ 4; no plants) |
| `check_libc_float_literals.py --selftest` + check | every float literal of the pinned `tests/libc/libc.core` equals the reviewed register `scripts/libc_float_literals.txt`, as multisets, both directions; a 12-significant-digit literal may not be registered exact (named deviation N3); 8 plants |

Certification-integrity rules ride the gates: validation of
build-rule-affecting changes is cache-disabled from re-derived
generated trees; audits check the artifact the consumer actually
loads (the libc.co staging pattern); quoted outputs are verbatim.

**Warnings are build errors (2026-11-10; no separate gate).** The root package
and the speclab package each carry `-DwarningAsError=true` in their
`moreLeanArgs`, and LemLib carries it in its own package at the pin: a Lean
warning in any `lean_lib`/`lean_exe` module of those three packages (the
generated tree, the hand-written copies, `test/`, speclab's modules) fails
`lake build`, also when the root package is built as a dependency. Not
covered: files compiled outside `lake build` by
`scripts/lean_probe.sh` (`lean -DautoImplicit=false --setup`: gate decoys,
reach instruments and ad-hoc probes; read from the script, not measured); the
C compilation of `native/`. Record `docs/2026-11-10_todo54-repin-record.md`.

## 7. Fuel — the parameter, the exhaustion outcome, the (A)/(B)/(C) forms

**Fuel is a PARAMETER of the semantics; fuel exhaustion is a typed,
distinguished outcome.** Every fuel'd generated function (67 sentinel
declares at the C1 slice; the `declare {lean} fuel val f = \`sentinel\``
form) is a total worker `f_lemFuel (lemFuel : Nat) …` whose wrapper
starts the counter from the LemLib class instance `[LemFuel]` (`def f
[LemFuel] := f_lemFuel LemFuel.fuel`) — or, for a `declare {lean}
fuel_measure val f = \`lemSize x\`` function, from the backend-derived
structural size of its argument (`def ctypeEqual (c c0) := ctypeEqual_lemFuel
(ctype.lemSize c) c c0`: no fuel binder, kernel-computable, with the
generated sufficiency obligation `ctypeEqual_measure_sufficient` proved
in the hand-written `Ctype_lemMeasureProofs.lean`; three such at C1:
`ctypeEqual`, `eq_core_base_type`, `fake_mem_value_eq`, the `Eq`
instance methods) — and every definition that
reaches one takes the same instance-implicit binder (the backend's fuel
lifting; the hand-written seams that reach fuel — the `CerbMem` layout
and (de)serialisation entries, `runND`/`runND1`/`runND1Trace`,
`CerbCall.driveCall`, `Main.runPipeline` — take it too, and the 19
`mem.lem` reps whose implementations read it are `declare {lean}
fuel_consumer`). So the whole run has ONE fuel, instantiated exactly
once at the executable's entry: `cerberus-lean … --fuel N` (default
`Main.lean` `defaultFuel` = 10^8, THE ONLY fuel numeral permitted in
the repository's Lean text — `check_no_fuel_numerals.sh`; 0 or a
non-numeral is refused, exit 2), and a theorem quantifies over it
(`∀ n, @f ⟨n⟩ = f_lemFuel n` by rfl is the parametricity pin for every
wrapper — `totality-proof-test`, `CerbND.*_wrapper_defeq`; the
consumer's hypotheses become `∀ [LemFuel], potential e ≤ LemFuel.fuel →
…`). This is the fuel-parameter arc ([USER 2026-09-03]: fuel is an
execution parameter whose value does not matter to the semantics, one
that may be chosen as 10^8 or any other value when calling the interpreter;
any hardcoded magic value that cannot be quantified over
is by definition a bug); the former constants `CerbFuel.driverFuel`
(10^8, the driver family), `CerbND.ndDefaultFuel` and LemLib's
`lemDefaultFuel` (10^6, everything else) and the per-declaration numeric
budget form are DELETED (lem-lean
`doc/lean-backend/2026-09-03_fuel-parameter-design.md` R1–R3;
`docs/2026-09-04_fuel-parameter-C1-record.md`). Every fuel'd callee
starts from the FULL ambient, never from its caller's remaining
counter.

The exhaustion outcome: for the ND monad's fueled workers (the driver
loop family, the memory-model ND workers, and the `CerbND` runners) the
fuel-zero arm is `NDkilled CerbND.fuelExhaustedKill` = `Error0
CerbFuel.fuelExhaustedLoc "lem: fuel exhausted"`, where
`fuelExhaustedLoc` is a pure, kernel-checked `opaque` constant on the
boundary-opaque census (present exactly once; no native binding). Every
proof is uniform in the opaque atom; the sentinel is a fresh location
for every provable statement — a theorem "every outcome is `Killed _
fuelExhaustedKill` or good" holds under the reading where the atom is a
location no model term denotes, and a program that genuinely kills makes
it unprovable, not false; so no distinctness lemma is needed (corollary:
no `.lem` term, Core text, or JSON input can denote the atom). The
`_zero` lemmas are GENERATED by lem beside each wrapper
(`f_lemFuel_zero … : f_lemFuel 0 … = <sentinel> := rfl`; the nine
ND-typed ones are gate-probed).

**The (A)/(B)/(C) classification (counts as of the translation-fuel slice,
2026-10-18) — the consumer's truth condition, gate-checked by
`scripts/check_fuel_forms.sh` from the kernel environment
(`lean_frontend/test/Unit/FuelFormsTool.lean`; records
`docs/2026-09-04_fuel-parameter-C2-record.md`,
`docs/2026-09-05_fuel-parameter-C3-record.md`,
`docs/2026-09-05_fuel-parameter-C4-record.md`):** every fuel'd worker
(87: 73 generated + 14 hand-written) is

| form | count | meaning | for the consumer |
|---|---|---|---|
| (A) MEASURED | 67 (13 under a hypothesis) | `def f xs := f_lemFuel (<data measure>) xs`; theorem `f_measure_sufficient : [H →] measure ≤ n → f_lemFuel n xs = f xs`, cone ⊆ the standard three (57 generated + 10 `CerbMem` seams by hand: `typeofMval`/`unqualifyAndUnatomic`/`memValueToBytes` unconditional, and — C4 — the layout oracle `sizeofCtype`/`alignofCtype`/`memberAlign`/`offsetsofMembers`/`offsetsof` and `reconstructValue` — since PNVI arc S2 (2026-10-07) also the full reconstruction `reconstructValueAbst` it projects, with its own obligation and register row — under `CerbTagsWf.Acyclic ambient` (`AcyclicPair ambient tagDefs` for `offsetsof`): a rank on tag-environment entries descends along every by-VALUE reference — a theorem hypothesis, not an established frontend invariant, `scripts/fuel_hypotheses.txt`; measures `CerbTagsWf.envBound` & co. = structural size + the environment's weight; plus `showNonNegativeWithBasis_aux` under `2 ≤ b` (lem `assuming`, the first generated hypothesis-carrying row); and — the fuel-pending close-out, 2026-09-08 — the three always-on-path sentinels `hack` (`lemSize pexpr1` under `CerbCoreShape.IsValuePexpr pexpr1`), `to_pure` (`lemSize g` under `CerbCoreShape.IsPureExpr g`) and `to_pures` (`List.length l + 1` under `CerbCoreShape.AllPureExprs l`): the arena is `Epure` of a `PEval` value after `prepare_exit` (driver.lem:1309-1316), the only exit of `driver2`, so each needs ONE hop at `finalize`/`driver_globals`; `CerbCoreShape.lean` is the shape vocabulary, `Driver_lemMeasureProofs.lean` / `Core_aux_lemMeasureProofs.lean` the proofs; and — the parser-progress-measure slice, 2026-09-15 — the two parser workers `many_run`/`many1_run` (`2 * List.length cs + 2` / `+ 1` under `CerbParserProgress.Consumes p`: every result of `parse p cs` leaves a strictly shorter rest; `many`/`many1` were restated as input-indexed recursion so the input IS a parameter — the same parsers on every input, kernel-related to the old workers in `test/Unit/ManyRestatementTest.lean`; the hypothesis is a THEOREM at every printf call site, `CerbParserProgress.callSites_consume`; proofs `Monadic_parsing_lemMeasureProofs.lean`). The six point-free `function` tails joined at C3 — lem d4ba548 hoists the scrutinee into the head as `lemTail`; the two mutual blocks share one counter, so each member's measure bounds the whole block) | fuel-FREE: no `[LemFuel]` in statements (four keep the binder for an ambient callee: `memValueFromValue`, `step_eval_pexpr`, `easy_update_mem_value_aux`, `memcmp_load_aux`; `CerbMem.memValueToBytes` lost its binder at C4 with the layout oracle it read) |
| (B) ABSORBING ("kill at zero") | 13 | `f_lemFuel_zero` states `f_lemFuel 0 xs…` — the worker itself, at literal 0, on the lemma's own binders (P0 gate check) — and its RHS is the monad's absorbing element at the fuel atom: the ND kill (`nd_bind`, `liftND`, `liftAction`, `driver2`, `drive_nonmemory_steps_aux2`, `print_eval_conv_aux`, `load_character_array_aux`), `Result (Error fuelExhaustedLoc fuelExhaustedMsg)` in the undefined monad (`full_eval_pexpr`, `eval_pexpr_aux2`, `eval_pexpr_aux_broken`), the runners' `Killed` | at fuel 0 the result IS the kill; that exhaustion at a deeper fuel propagates through every successor case ("never continues as a value") is NOT proved by this gate — it is lem-lean TODO row 13 (fuel monotonicity), pending |
| (C) OUTSIDE EXEC DEPENDENCY CLOSURE | 7 ambient | not in the kernel constant closure of `drive`/`initial_driver_state`/the runners/`CerbCall.driveCall` (mutual blocks closed): the DEFACTO memory model's `mkUnspec`/`simplify_integer_value_base` (not the wired model), `zeros_aux`, `translate_expression`, `translate_stmt` (front end), `list_unfoldr_aux`, one `CerbMem` reference form (`memValueToBytes_append_lemFuel`; the reconstruct reference form was retired to `test/Unit/ReconstructLegacyTest.lean` in PNVI arc S2) | absent from this dependency closure; no general API unreachability claim |
| PENDING | 0 | reachable AND ambient, each a reviewed row of `scripts/fuel_forms_pending.txt` with its reason — the register is EMPTY (header-only; the gate accepts an empty register and any new reachable ambient worker is RED). History: the 6 point-free tails left the register at C3, the 6 `CerbMem` layout rows and `showNonNegativeWithBasis_aux` at C4, `hack`/`to_pure`/`to_pures` at the 2026-09-08 close-out, and the `ctype_aux` compatibility trio `are_compatible_aux`/`are_compatible_params_aux0`/`are_compatible_params0` on 2026-09-10 — not by a hypothesis but by the shared-model change that makes the block total (a path-local assumed-compatible list of tag pairs, C11 §6.2.7#1's device; `docs/2026-09-10_are-compatible-assumed-set-record.md`, upstream-tray draft 37), measured WITHOUT a hypothesis (`CerbCtypeMeasure`), and `many`/`many1` on 2026-09-15 — by the input-indexed restatement (`many_run`/`many1_run` on the input; `docs/2026-09-11_parser-progress-measure-record.md`, upstream-tray draft 43), measured under `CerbParserProgress.Consumes p`; exhaustion = the opaque panicking sentinel | (none left; statements about a future pending worker would need a depth hypothesis, C2 record §9) |

The Ail-to-Core translation extension (2026-10-18) adds four MEASURED
workers (`translate_constant`, `collect_cases_`, `erase_loop_control_aux`,
`collect_visibles_`), with unconditional structural sufficiency proofs in
`Translation_lemMeasureProofs`, and two AMBIENT workers outside the execution
closure (`translate_expression`, `translate_stmt`). Their zero arms directly
refuse through the opaque leaf `failwithI CerbFuel.fuelExhaustedMsg`.
The earlier recorded-error design was wrong: constant-expression translation
in `Mini_pipeline` runs under plain `runStateM`, which discards errors and
allowed the placeholder to execute as a false UB036 verdict. The direct
refusal has no data-level error channel and requires no `runStateM_errors`
boundary. This is not an absorbing-monad claim. The shell classifier
recognizes the exact `failwithIImpl` PANIC envelope
as FUEL:panic (exit 134), a fatal outcome. `scripts/test_translation_fuel.sh`, run
by row 1, pins two dead-code failures, constant-expression failures under
both `--batch` and `--pp-core`, and five successful controls;
`Unit.TranslationFuelTest` pins wrapper equations and the raw zero-worker
direct refusal equations. The closure above is the gate's drive closure;
both workers are reachable from the driver's frontend entry points.
See the [record](docs/2026-10-18_translation-fuel-record.md)
and [consumer note](docs/2026-10-18_consumer-note-cerberus-caesium-translation-fuel.md).
Whole-frontend totality and correctness of lowering are not established.

The fuel-measure-cost change (Codex D3 `6ce040f06`, landed 2026-09-08 as a
named structural measure — [record](docs/2026-09-07_fuel-measure-cost-record.md)
§D3 and "Landing improvements") keeps this census and all obligation shapes.
`get_ctx` and `get_ctx_unseq_aux` now instantiate their shared counter with
the proved conservative context CALL-DEPTH bound `CerbCoreMeasure.getCtxBound`
on the expression/list state (`Sum.inl g` / `Sum.inr lemTail`) instead of the
whole-arena `lemSize + 1`. The bound is an ordinary structural definition
(`lean_frontend/CerbCoreMeasure.lean`, imported by the generated
`Core_reduction` via `declare {lean} extra_import`; no `WellFounded.fix`, no
erased rank, no macro — the qualified-helper form lem's FM-free validator was
written to accept): one unit per worker frame plus the maximum over the
possible children (`Ewseq`/`Esseq` left operand, `Ebound`/`Eannot` body,
`Eunseq` operand list; a nonempty list its head and tail). The two
sufficiency cones and the seam's lemmas are within the standard three, and
two kernel-checked equalities relate the previous measures' worker results to
the new wrappers. The six environment measures and their acyclicity
hypotheses are unchanged. No frontend acyclicity invariant is newly claimed.

The gate is RED on a NEW reachable ambient worker and on a stale register
row (both directions), on a same-named obligation whose TYPE is not the
contract's shape, on a measured cone outside the standard three, on a
truncated table or a non-partitioning form count, and — C4 — on a worker
MEASURED under a hypothesis with no row of the reviewed register
`scripts/fuel_hypotheses.txt` naming that exact hypothesis (or a stale or
cite-less register row), on an obligation with a binder that is neither
reserved nor a wrapper argument (audit F-A4), and — P0 2026-09-05 — on an
obligation whose argument correspondence fails (a literal or foreign term on
the worker side, `lemFuel` at the wrong position, arguments swapped on either
side, a lower bound that is not the wrapper's measure, a wrapper that does
not call the worker) or a `_zero` lemma not about the worker at literal 0 on
its own binders, or with a cone outside the standard three; `--selftest`
plants six doctored tables, three doctored registers and 15 compiled decoys
(the table row of each carries its own rejection message). The ambient
panic form: exit 134, `lem: fuel exhausted` on stderr — at a tiny fuel
the FRONT END's pure workers exhaust first (measured at C1: `--fuel 1`
on `tests/minimal/001-return-literal.c` is the panic form).
The classifying lanes (`test_exec.sh` and its csmith wrapper,
`test_gcc_oracle.sh`, `test_ci_sweep.sh`, `test_cn_coverage.sh`,
`tests/mem-scale-probes/measure.sh`) assign the FUEL class to both
forms by the printed message (fail-noisy, never agreement;
reporting-only, no soundness rests on it); the byte-compare lanes
(`test_libc_exec.sh`, `test_multi_tu.sh`, `test_verify.sh`,
`test_immaculate.sh`, `test_libxml2_uri.sh`, `test_bytes.sh`) report
DIFF/FAIL; `test_fuel_plant.sh` runs the real driver at `--fuel 1`
(FUEL) and at the default (MATCH). The harness default 10^8 is
unreachable inside any gate lane's timeout (15-30 s ⇒ ≤ 7×10^6 fuel per
invocation); it is exercised only by `measure.sh` (600 s) and unbounded
single probes. Why a fuel row is an accepted Lean-vs-oracle discrepancy
at all — [USER 2026-09-03]: fuel is a reasonable exception because the
semantics can always be re-run with more fuel. That ruling's
frame is §0/§1 of this document: every Lean-vs-oracle execution
discrepancy is a bug; fuel exhaustion is accepted under class (b) with
the rationale that the bound is a PARAMETER of the port rather than a
fixed semantic limit. General sufficient-fuel completion and observation
agreement are not established; they require explicit domain, failure,
state and runtime assumptions. Increasing fuel does not repair known
non-fuel discrepancies, such as the libc UB-location loss in the
[2026-09-06 CI record](docs/2026-09-06_ci-reporting-results.md).
Fuel STABILITY is delivered for the ND infrastructure only (2026-09-09,
`CerbNDFuelProofs.lean`, record `docs/2026-09-08_nd-fuel-stability-record.md`):
for the three runners `runNDFuel`/`runND1Fuel`/`runND1TraceFuel` and for
`nd_bind`/`liftND`/`liftAction`, if the earlier observation contains no
fuel-exhaustion outcome (`NoFuel`), every larger budget yields the SAME
observation — exact order, multiplicity, failure reasons, states and trace
labels — with operands fixed and worker/observer budgets quantified
independently. Fuel monotonicity for the seven driver-level absorbing
workers (`driver2`, `full_eval_pexpr`, …) and whole-interpreter stability
under a larger AMBIENT fuel captured inside operands are NOT provided: they
depend on how each body consumes exhaustion (lem-lean fuel-parameter record
§5) and need composition proofs. A FUEL row is never counted as agreement.
Records: `docs/2026-09-02_fuel-arc-design.md`,
`docs/2026-09-04_fuel-parameter-C1-record.md`.
**The address-space top is a parameter too** (address-space-bound slice,
2026-09-17; [USER 2026-09-16] ruled that the semantics be quantified over such
bounds; record `docs/2026-09-17_address-space-bound-part-two-record.md`,
design DESIGN.md §4). The concrete allocator's initial cursor — upstream's
`last_address = 0xFFFFFFFFFFFF` = 281474976710655 — is no longer a literal in
`memory/concrete/impl_mem.ml`/`memory/vip/impl_mem.ml` or a field default in
`CerbMem.lean`: `Mem.initial_mem_state : integer -> mem_state`
(`CerbMem.initialMemState top`) takes it, `initial_driver_state sup top digest file fs`
and `Cabs_to_ail.desugar sup top …` (the desugar state carries it for the
const-expr mini-run's own driver state) thread it, and each executable
instantiates it ONCE at its entry: `cerberus-lean … --address-space-top N`
(default `Main.lean` `defaultAddressSpaceTop`, THE ONLY address-space numeral
permitted in the repository's Lean text — `check_no_fuel_numerals.sh`'s A1–A3
shapes, plant-tested; 0 or a non-numeral is refused, exit 2) and the fork
oracle's `Driver_ocaml.address_space_top_default` (the fork-only
`--address-space-top N` flag of C3; pristine upstream has no such parameter).
Matched mode passes the flag on neither engine, so every baseline row is
unmoved; the tests choose their own values (`MonadicFailstop.testAddressSpaceTop`,
the speclab gates' `gateAddressSpaceTop`, …) as the ruling allows. **The DOMAIN**
(C4, 2026-09-18 — the pre-merge audit and the consumer's review
`cerberus-sl/docs/2026-09-18_s3-checkpoint-review.md`: their invariant
`MemWF.la_wf` needs `lastAddress ≤ 2^64` and `la_pos` positivity): an address
must fit an LP64 pointer, so `0 < top < 2^64` — `2^(8 · sizeof_pointer)`,
derived on both engines from the implementation's `sizeof_pointer = 8`
(`CerberusImpl.sizeof_pointer`, `ocaml_implementation.ml DefaultImpl`), and
both CLIs refuse anything else — non-decimal spellings included — with the
same sentence (`the address-space top must fit an LP64 pointer: 0 < top <
2^64`; only the exit code is the CLI library's). **The shared grammar** (C5,
re-review R1; [AGENT orchestrator], mirror doctrine): the flag's argument is
"nonempty ASCII decimal digits, `0 < value < 2^64`" on BOTH engines — Lean
validates the digits BEFORE `String.toNat?` (which alone accepts `6_4`), the
fork's converter is digit-only; `18446744073709551615` (= 2^64 − 1) is the
last accepted value on both (LADDER A12 plants P12–P14). **Non-default values are
outside the mirroring promise** (2026-10-03; CONTRACT §2): the parameter is a
DELIBERATE lift for proof use — [USER 2026-10-03] ruled that the
address-space-top restriction is lifted specifically so that Cerberus can be
treated as a proof artifact, accepted the recommendations under that framing,
and ruled that work enabling the Iris reasoning is not reverted — and only its default
mirrors upstream (`impl_mem.ml` `last_address= Z.of_int 0xFFFFFFFFFFFF; (* TODO:
this is a random impl-def choice *)`). The A12 lane's Lean = fork agreement at
tiny tops is evidence about the fork's own extension, not upstream agreement;
at tops ≥ 2^62 the fork oracle's `Z.to_int` on object sizes would raise where
Lean computes (total-arith record §2.3 O-1). The fork's symbolic and CHERI
memory models accept the fork-only flag and ignore it
(`memory/symbolic/impl_mem.ml` and `memory/cheri-coq/impl_mem.ml`
`initial_mem_state (_address_space_top: Z.t)`); those models are fork-oracle
only (separate executables: `cerberus-cheri`; the symbolic driver is commented
out of `backend/driver/dune`) — cerberus-lean has the concrete model alone, and
any model-selecting flag is an unknown flag, refused (Z-24). A consumer theorem quantifies
`∀ top` under that domain, alongside `∀ fuel`; the driver's SETUP needs
`8 ≤ top` — its errno `int` (4 bytes, align 4) is the first object, and a
smaller top kills out of memory BEFORE `main` runs (the consumer review's
second fact: a small top OOMs on errno before the program's own state exists),
so a startup theorem carries that room hypothesis while a client-facing
result may fold the OOM into its admitted outcomes. The exemplar's theorem IS
that startup theorem in miniature: `FuelExemplar.exemplar_certified_shipped_forall
(fuel : Nat) (top : Int) (h : 8 ≤ top)` — ∀ fuel, ∀ top with room for errno —
by the symbolic errno lemma `errnoAction_active` (C4, 2026-09-18; the errno
allocation and store discharged from `8 ≤ top` by the allocator's arithmetic and
the store's guards, the post-setup state `S₁ top` stated explicitly), axioms the
standard trio. A tiny top is a legitimate instance. The allocator's two kills, stated
exactly: it kills when `cursor − size < 0` (`CerbMem.allocator_below_request_kills`,
remedy 1 in kernel terms) and when the aligned-down candidate address is `≤ 0`
(cursor 4, request 4, align 4 kills with cursor = request; cursor 5 kills too);
an ACTIVE result satisfies `CerbMem.allocator_active_sound` — a NECESSARY
condition on active allocations (aligned, positive, ending at or below the
cursor), not a characterisation of failure.

## 8. How often

Per `scripts/LADDER.md`: Tier A (every commit) = `test_unit.sh` +
the exec baselines + bytes + libc_exec + multi_tu + parse + core +
elab + the uri gate + cn_coverage; Tier B (slice boundaries,
pre-merge) adds the full libxml2 battery, the tests/ci suites,
`test_verify.sh`, `test_immaculate.sh`, the speclab gate lanes, the
gcc second-oracle lane (`test_gcc_oracle.sh --check-baseline` — a
GATE since 2026-09-02 [USER]), the pristine-oracle lane (row 10, widened
2026-09-16, + its chvalid row 12) and the harness plant batteries
(`test_hang_plant.sh`, `test_kill_plant.sh`; `test_renumber_plants.sh`
rides `test_unit.sh`); Tier C are the committed reporting
instruments (`test_ci_sweep.sh`, the csmith full pass, fuzz). Probe
corpora that are neither gates nor scoreboards (`tests/parity-probes`,
`tests/mem-scale-probes`,
`tests/csmith_findings`) are enumerated in LADDER.md as instruments.
`scripts/release.py` reads executable membership from `scripts/LADDER.md`:
`--mode fast` selects Tier A, and `--mode full` selects A+B. It records source,
artifact and external-input identities, complete lane logs and completion.
A selected subset is not a complete release. Each command runs in a fresh,
owned cgroup v2 subtree; nested caps stay inside it. Timeout, interruption,
surviving descendants or missing final artifacts prevent certification. A
pipe guardian cleans the subtree after supervisor death. This requires a
writable delegated cgroup v2 parent with memory enabled and `cgroup.kill`;
unavailable containment fails before dispatch. The repaired candidate's
[fresh document review](docs/2026-09-06_validation-foundations-document-review.md)
is complete; its corrections require a renewed landing decision because
the user's merge authorization was conditional on no major findings.

## 9. What this does and does not establish

Differential testing samples behaviour; it never proves equivalence.
The claims this validation surface supports are exactly:

1. The measured MATCH/UB_MATCH rows agree under each lane's documented
   observation comparison. The shared decoder covers the former value-only
   batch extractors; narrower reference/model projections remain explicit
   in its matrix. Baseline stability additionally checks recorded exclusions,
   inherited failures, known differences and open bugs. Those categories,
   including UB_DIFF, refusal, fuel and timeout, never count as agreement.
   The [delivery record](docs/2026-09-06_validation-foundations-delivery.md)
   identifies the historical measurements; the repair record identifies the
   candidate's reruns. No csmith campaign was run by this charter.
2. The artifact you tested is the artifact you built: sync,
   lem-sync, staging, and fork-drift gates close the
   "verified-vs-loaded" gaps.
3. The execution path is total, effect-honest, and axiom-clean as a
   Lean artifact (§6) — properties of this port, checked by the
   build, independent of the oracle.
4. **The customer contract (effect retirement, universal form) is
   MET, with the §6 gate as its standing enforcement**: every
   constant elaborated from this repository and from LemLib has axiom
   cone ⊆ `[propext, Classical.choice, Quot.sound]`. This is derived,
   not sampled — zero `axiom` declarations exist anywhere on the
   scanned surface (hand-written, generated, and the LemLib package,
   recursively), and the standing bans exclude the tactic-introduced
   axioms — with the exec-entry probes as end-to-end spot checks.
   `runEffectful` does not exist under any name; reintroducing
   `declare {lean} effectful` is a lem generation-time refusal.
   (Charter: `docs/2026-08-31_effect-retirement-design.md` §1.3.)
5. Fuel is a quantified parameter (§7). Wrapper equations, measured
   sufficiency lemmas and zero-case lemmas establish their stated local
   contracts; the ND runners and `nd_bind`/`liftND`/`liftAction` carry
   kernel-checked completed-observation STABILITY theorems (§7). General
   completion, driver-level propagation and whole-interpreter stability
   remain obligations under explicit hypotheses; these local results do not
   establish universal agreement with oracle-terminating runs.

Sampling has blind spots, and they are closed by dated records, never
quietly: literal-level adversarial inputs (long hexadecimal mantissas, raw
high bytes in string literals and character constants) were untested before
2026-09-11 — `docs/2026-09-11_semantics-audit-repairs-record.md` (findings
3/4 of the whole-project semantics audit; the corpora had one 21-character
hexadecimal literal and no executed non-ASCII literal).

What remains on the trust boundary: the OCaml oracle itself (and
upstream's correctness — the tray is the log of where we believe it is
wrong), the C parser (shared, upstream), the Lem compiler and its Lean
backend (attacked structurally by the shared model + the mirror
discipline + these differentials), the Lean toolchain, and the RUNTIME
seams — not axioms, enumerated and machine-pinned
(`scripts/unsafebaseio_allowlist.txt`, gate-enforced both directions),
each with its ruled classification [USER 2026-08-31] (`CerbGlobal`
left the list 2026-09-05, see below):

- the FRONTEND digest boundary (`CerberusFresh.digest`/`forceIO`/`md5Hex`) —
  the run's minting digest is explicit run-state data since D-S 2026-09-22
  (`core_run_state.sym_digest`, seeded from the last program TU; empty
  without one). Frontend `Symbol.fresh*` reads and the const-expr mini-run
  seed remain this seam: kernel-checked opaques with native `@[implemented_by]`/`@[extern]`
  bindings (the C2 conversion; nothing postulated, no proof can
  unfold them);
- (`CerbMem.beqMemValueSafe` — LEFT the boundary 2026-09-19, seam-hygiene
  H3: `BEq MemValue` is the structural, kernel-transparent
  `CerbMem.beqMemValue`; the retired unsafe impl's agreement with it was
  witnessed on 23 pinned pairs (`docs/2026-09-18_seam-hygiene-record.md`
  §5.3), so the supported profile's VF-3 correspondence obligation for this
  row is CLOSED — the row is history;)
- (`CerbGlobal` config/switch surface — LEFT the boundary 2026-09-05:
  the refs were never written, so the eleven reads are now plain `def`s
  of the driver's default configuration, kernel-transparent, with `rfl`
  lemmas (`docs/2026-09-05_cerbglobal-defs-record.md`); the switch
  FEATURE stays class (c) — flags refused, plumbing not wanted ([USER
  2026-09-03] Q7, §3). Step 2 — the configuration as a reader-lifted
  parameter — is a separate slice; `using_concurrency`'s step 2 belongs
  to the concurrency feature branch;)
- `CerberusImpl`'s enum registry — LEFT the boundary 2026-09-20
  (program-data parameters E-A, `docs/2026-09-20_program-data-parameters-
  EA-DA-record.md`): the enum's compatible type is program data (the lem
  reader `enum_definitions`); no registry, no opaque, no `implemented_by`
  remains in `CerberusImpl.lean`. The FRONTEND digest seam stays on this
  list; execution minting uses the explicit D-S run-state digest;
- `CerbUtils.boundedIntegerImpl` stub — LEFT the boundary 2026-09-28
  (contract enforcement, served-surface audit P3-1): it returned `lo`;
  `bounded_integer` is now a plain def failing loudly (the live stepper
  fails `any_bounded_int` in both engines). The timing/log refs became
  transparent value identities at seam-hygiene H3 (2026-09-19);
- LemLib's `failwithIImpl`/`fuelExhaustedWithImpl` panic bindings
  (runtime behavior of the axiom-free failure/fuel constants);
- LemLib's `lemSeqImpl` — TEMPORARY (added 2026-09-30 with the lem re-pin to
  `77ad4fa`, `docs/2026-09-30_lem-repin-77ad4fa-record.md`). It is the native
  body of the TRANSPARENT `lemSeq a b := b ()` that lem emits for
  `let _ = e1 in e2` and unused `let`s (B15/B15b): the kernel and every proof
  see `b ()`; at run time `a ()` is forced first, mirroring OCaml's strict
  `let`. A failure or non-termination in the discarded `a` is therefore
  visible at run time and invisible to the logic. Of Cerberus's 268 generated sites,
  all but one are debug `print_debug_pure`/`warn` calls (no-op twins); the exception is `driver2`'s `_non_blocked_th_sts` (`Driver.lean:433`, `driver.lem:1379`), which runs `step_ctx` (four failure sites of UNKNOWN reach) on every driver iteration. Lean's compiler used to drop that work; it now runs as in OCaml (no lane moved; pre-merge audit F1). Ruling D1 [USER 2026-09-30] agreed (D1(a): temporary, not
  permanent; relayed in lem-lean `doc/lean-backend/2026-09-28_linksem-findings.md`
  "Native seams"); named mover: lem-lean TODO item 24, the failure-monad
  translation, which deletes it. (D1(b) removed LemLib's `@[extern]`
  `lemSetExitOnPanic`; it never reached this list.)

Separately from the runtime seams, the boundary-opaque census (the axiom
gate's exactly-once population, 10 rows at `e9f9d049f`, derived 2026-09-24) carries two PURE
value-carrying opaques with no native binding: `CerbFuel.fuelExhaustedLoc`
(§7) and `CerbFail.modelFailStopLoc` (C-TF1: the kill location of the seven
memory-model fail-stops; proofs are uniform in the atom, no inequality between
the two atoms is claimed — a transparent `def` alternative is a TODO item).

The separate [Core quotation instrument boundary](#core-quotation-instrument-boundary)
in §3 covers the printer and test machinery outside the exec cone. There is no
other declared boundary. The debug no-op stubs (`CerbDebug`,
`CerbUtils`) are off every differential path (the oracle's debug level
is 0 in matched mode); `CerbFS` and concurrency are class (c) as stated
in §3; the fuel bound is class (b)/fuel with its parameter. Known
limitations with owners are in §3 and [TODO.md](TODO.md).


## Provisioning the fork-drift oracle

Public prerequisite recipe, documented 2026-09-25 against gate implementation
`bb487dda7c56981e76d67f53ae16e874cfe5ed61` (follow-up changes and
executed commands are recorded in `docs/2026-09-25_public-readiness-followup.md`).
Row 1 needs both the pinned upstream Git ref and an independently generated
upstream OCaml tree. The gate no longer guesses a container-specific path.
Use a new directory and the same installed fork Lem pin as the fork build:

```bash
# From this fork's repository root, after the README installation:
fork_root=$PWD
# Add this remote only if it does not already exist; verify its URL otherwise.
git remote add upstream https://github.com/rems-project/cerberus.git
git fetch upstream master:refs/remotes/upstream/master
upstream_pin=$(sed -n 's/^merge-base=//p' scripts/fork_drift_manifest.txt)
mkdir -p .validation-foundations
upstream_source="$fork_root/.validation-foundations/fork-drift-upstream"
git clone https://github.com/rems-project/cerberus.git "$upstream_source"
git -C "$upstream_source" checkout --detach "$upstream_pin"
opam exec --switch="$fork_root" -- make -C "$upstream_source" prelude-src
export CERB_UPSTREAM_TREE="$upstream_source/ocaml_frontend/generated"
opam exec --switch=. -- ./scripts/check_fork_drift.sh
opam exec --switch=. -- ./scripts/test_unit.sh
```

The gate compares the fork against the PINNED merge-base commit (`merge-base=` in
`scripts/fork_drift_manifest.txt`), which `upstream/master` only serves to locate and
validate; fetching a newer upstream master is therefore not drift (fresh-clone finding,
2026-09-25: the gate previously diffed against the ref itself). The generated-tree
comparison is different from the pristine executable
manifest needed by LADDER Tier B row 10. That row documents
`ensure_independent_oracle.py` and its independently built runtime.
Neither `release.py` nor a green newcomer smoke check supplies all external
corpora or oracle manifests. Use `CERB_UPSTREAM_TREE` for the explicit
generated-tree path; absence is a gate failure. `CERB_FORK_DRIFT_DEV_SKIP=1`
is a labelled development escape hatch and is explicitly unset by row 1.
The totality gate enforces by default; `ENFORCE=0` is labelled report-only
and row 1 overrides it to enforce. No custom global Git config is required.
