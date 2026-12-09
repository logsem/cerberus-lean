# Record: quotation accepts a `..` label that stays under the project root (2026-12-08)

Branch `fix/portable-label-dotdot`, from `3d07098b8`. Driver code only
(`lean_frontend/Main.lean`); no semantics, no generated file, no OCaml.

## 1. The defect

Core quotation (`--quote-core`, `--quote-libc`) refuses an input unless every
source and lexing label is portable. Quotation hygiene Q2 ([USER 2026-10-21],
ruling C; `docs/2026-10-26_quotation-hygiene-record.md`) states the rule as
"relative and under the project root". `portableLabel` implemented the second
half as "no `..` component", which is stricter than the rule.

A consumer met the difference. Cirilline quotes the drivers of the CN
tutorial's examples; the tutorial's queue and doubly-linked-list files say
`#include "../list/c_types.h"`, and cpp records the header under the path as
written:

```
.tmp/cirilline/tutorial/queue/./../list/c_types.h
.tmp/cirilline/tutorial/dllist/./../list/./c_types.h
```

Both are relative and resolve to `tutorial/list/…`, under the root, and they
are the same on every machine; quotation refused them ("escapes the project
root through a `..` component"). Six drivers were affected. Execution
(`--batch`) was not: it never checks labels.

## 2. The change

The user asked for the check to be made exact, in this repository, followed
by a re-pin in the consumer [USER 2026-12-08].

`climbsAboveRoot` reads a relative path's components from left to right:
`..` steps up from the depth reached so far, `.` and empty components stay,
any other component steps down. The path climbs above the root iff a `..`
is met at depth 0. `portableLabel` now refuses an absolute path, or a path
that climbs above the root, with the same two messages as before.

| Label | Before | After |
|---|---|---|
| `/abs/x.c` | refused (absolute) | refused (absolute) |
| `../up.c` | refused (`..`) | refused (`..`) |
| `a/../../up.c` | refused (`..`) | refused (`..`) |
| `t/queue/./../list/c_types.h` | refused (`..`) | accepted |
| `./_build/…/builtins.h`, `x.c` | accepted | accepted |

[AGENT 2026-12-08] decisions:

- **Labels are not rewritten.** An accepted label is emitted as cpp spelt it,
  so the quoted literal stays the image of the export. Resolving the label
  would make the literal differ from what the oracle reports for the same
  input.
- **Textual resolution, not the file system's.** The label is a string in the
  literal; the check is about that string, which is what portability
  concerns. A symbolic link inside the project could make `a/..` name a
  different directory on disk, but the label is still the same string on
  every checkout of the same tree.
- **No consumer note.** The change only shrinks the set of refused inputs;
  every input quoted before is quoted byte for byte as before (§3). No
  consumer listed in `lean_frontend/CLAUDE.md` §3 reads the refusal.

## 3. Evidence

On this branch's uncommitted tree, in a worktree primed by hand from a build
of `3d07098b8` (its `lean_frontend/.lake`, `generated/`, `native/*.o`,
`_build`), with only `Main` rebuilt (`lake build cerberus-lean`; this
machine has no delegated cgroup, so `scripts/capped` ran uncapped with its
warning). OCaml from the opam switch `5.2.0`.

- `scripts/check_runtime_resolution.sh --selftest`: three new witnesses
  after the `#line` lexing-label case. A `../` include that stays under the
  root is quoted (exit 0, silent) and the module carries the label as cpp
  spelt it; `#line 1 "../up.c"` and `#line 1 "a/../../up.c"` are refused
  naming the label. Output:

  ```
  check_runtime_resolution: selftest plant 'ignore-runtime' caught: 40 failing witness(es)
  check_runtime_resolution: selftest plant 'refuse-all' caught: 51 failing witness(es)
  check_runtime_resolution: OK (38 witnesses: …)
  ```

- The new acceptance witness against the driver of `3d07098b8`
  (`CERB_LEAN_BIN_OVERRIDE`): it fails, and it is the only one that does.

  ```
  check_runtime_resolution: FAIL — quotation of an input whose .. label stays under the root: expected exit 0, silent, a module starting with 'import Core_run_aux'; got rc=2:  cerberus-lean stop ["1","REFUSAL","runtime","--runtime","Refused: cerberus-lean: refused — runtime: Core quotation (--quote-core/--quote-libc) requires portable source and lexing labels, but the input /workspace/projects/c
  check_runtime_resolution: 1 of 38 witnesses FAILED
  ```

- `scripts/test_unit.sh core-quote-test`: **not run to a verdict here.** It
  stops at its first quotation, `Fixture0-quote` (exit 0, empty stdout),
  because a successful quotation must be silent and its stderr held only
  the host's messages:

  ```
  bash: warning: setlocale: LC_ALL: cannot change locale (en_US.UTF-8)
  capped: WARNING — systemd-run NOT FOUND; running UNCAPPED
  capped: WARNING — the D7 memory-cap rule is NOT enforced here
  ```

  The row needs a machine with the cap (§4), like the ladder; it is
  outstanding.

- The consumer's inputs (Cirilline's `examples/c/quote.sh`): the six refused
  drivers quote; four that quoted before (`read`, `list_length`,
  `slf_sized_stack`, `runway`) give byte-identical modules under the driver
  of `3d07098b8` and this one.

## 4. Not run: the ladder

The landing rule requires Tier A + Tier B on the exact commit. This machine
cannot run them: `scripts/preflight.sh` reports no delegated cgroup v2, no
`upstream/master` ref or pristine generated tree, no independent oracle, and
none of the three external corpora (14 prerequisites missing). Rows run
above are a subset and are not a certification. Outstanding before a
landing: the full ladder on the commit (or the user's explicit waiver for
this landing), the pre-merge audit ask, the user's sign-off for the ff-merge,
and authorization for the push.

## 5. How the consumer takes it meanwhile

This is not a landing on `mdd/cerberus-lean`. The user chose to have the
branch committed as it is, with the rows above as its evidence; the user
pushes it to another fork, `logsem/cerberus-lean`, from which Cirilline pins
it [USER 2026-12-09]. The library Cirilline imports (`CerberusLean`, the
modules of `generated/`) is the same as at `3d07098b8`; only the
`cerberus-lean` executable, which writes the quotes, changes. Landing on this
repository's mainline remains open, with §4's gates.
