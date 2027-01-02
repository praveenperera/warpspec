READY: 737e3e2e8fd59fa02fb6dade63152cf737161d2d
Mode:       1 "permissionMode":"auto"

This tip can be merged now. It closes three of the six rules and one wrong answer that default checks gave. Work goes on with R10, the 32-bit `IsFiniteSet` cases and R22.

## What it closes

| Commit | Closes |
| --- | --- |
| Read Java operators' operands from one table; Word failed Java operand checks as TLC does | R09: one table (`crates/sema/src/overrides/call.rs`) gives operand order, checks and errors to the interpreter and the compiler. 7 of 10 rows |
| Compile powers known only at run time | `DyadicMsgs` (R09) |
| Answer specs whose Next has no action | R20: all 4 rows, every storage option, `--simulate`, `--skip-liveness` |
| Walk \A in an action in TLC's order | R67: `SearchOrder`, and the wrong answer below |
| Assign where no path to an equation has | A loss found beside R67: `(c => x' = 1) /\ x' = 2` stopped forced `jit`; v0.4.0 answered |

**Wrong answer, in the base and in default checks.** `\A i \in S : IF i = 3 THEN <<TRUE>>[i] ELSE i # 2` in an action, with `S = {1, 2, 3}` known only at run time: TLC takes member 1, then 3, and exits 75. The compiled loop went 1, 2, stopped at the false member and reported "No error". `jit` and `auto` were both wrong; v0.4.0 was right. Compiled loops now walk in TLC's order. Where that order is not known, they test every member and stop on an error.

## Rows

Compared: exit, generated, distinct, depth where TLC prints it, and trace, on `jit`, `interp`, `auto`, `--compact` and `--spill`. `interp` and `auto` agree with TLC on all 26.

| Rule | Agree on every mode | Still stop on `jit`, `--compact`, `--spill` |
| --- | --- | --- |
| R09 | DyadicMsgs, LcpSeq, SetToSeqStrings, CcOk, CcBad, Components, Dyadic | SortSeqRuntime, Effects, ViewSnapshot |
| R10 | none | all 6, in work |
| R20 | all 4 | none |
| R22 | none | all 3, in work |
| R38 | none | both, answered by `cloud/enabled-in-instances` |
| R67 | SearchOrder | none |

## Decisions

- **R38 is left to `cloud/enabled-in-instances`.** Its READY commit compiles captured arguments and names both rows (`FairScopeArgs`, `PropIgnoreArg`).
- **R20 runs in the interpreter on every CPU engine.** No successor is ever generated, so there is nothing to compile and no storage to choose. `--gpu` still refuses such a spec, as it does specs without variables; there is no GPU here to test it. `--recover` also keeps its old path.
- **Under `--skip-liveness` a skipped property still needs a Next** (exit 151), as in TLC.
- **SortSeqRuntime:** `SortSeq` itself is right now. The spec's own recursive `Ref` passes the limit of 250,000 expanded nodes. The limit is not raised; it needs its own fix.
- **Effects:** an invariant that writes a file. Left to the branch for compiled prints and registers, as the brief says.
- **ViewSnapshot:** reads a file that an ASSUME wrote, inside a VIEW. Not done. `--compact` refuses every VIEW already.

## Checks

| Check | Result |
| --- | --- |
| The 26 rows, on seven engine and storage modes | as in the table above |
| 99 cases of `\A` in actions against TLC, on `jit` and partly `--compact`: sets, intervals, tuples, subsets, unions, several bounds, records, strings, 100-member sets, `ENABLED` and Next | agree, except two that stop (a set map of strings) and one where TLC overflows its Java stack (200 members, exit 255) and WarpSpec passes |
| 62 neighbours of R09 | 59 agree; BothWrong, HalfBad and LcpKinds stop |
| `tests/java_operators` (13), `tests/powers` (4), `tests/universal_actions` (4) | pass |
| `warpspec-gen --lib` | 85 pass |
| `soundness_audit startup_checks` | 14 pass, 1 fails: `a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`, prints on forced `jit`. Being run on the base to see whether it is older |
| `cargo fmt --check` | pass |
| Running now | `tests/tlc`, `tests/schema`, parts of `tests/check`, `warpspec-tlc-value`, `warpspec-sema`, `soundness_audit` `successor_order` and `assigned`, four integration suites of `warpspec-gen`, `xtask` fuzz templates |
| Not run yet | clippy, `check-arch`, `check-internal-ids`, the other `soundness_audit` modules the changes reach, compile time and memory against the base |

## For the merge

- `src/dispatch/plan.rs` conflicts slightly with `close-seams` and `one-owner`: `interpreter_route` now returns the route together with the permission to interpret.
- `crates/gen/src/pipeline/analysis/infer/step.rs` conflicts with `jit-composition`. Here `act` returns `Next` (shapes, and the variables only some paths assigned); there it returns `End`. Use `Next` as the type of `End::next`.
- `forall_loop` moved from `specialize/action.rs` to the new `specialize/universal.rs`. `known-sets` and `jit-representation` edit other parts of `action.rs`.
- New tests: `tests/java_operators.rs`, `tests/powers.rs`, `tests/universal_actions.rs`, one test in `soundness_audit/successor_order.rs` and one in `startup_checks.rs`. `results/release-inventory.json` needs them and new shard counts. It was not edited.
- `xtask/src/sentinel.rs:518` does not compile on Rust 1.100.1 in the base. Other branches fix it.

## Still missing

- R10, R22 and the 32-bit `IsFiniteSet` cases.
- Open items of R09: the three rows above; `HalfBad` (TLC's ClassCastException for a non-integer field of a dyadic record); `LcpKinds` (`jit` stops on set order).
- A variable no path assigns (`Next == (IF y > 1 THEN TRUE ELSE x' = 1) /\ y' = y`) still stops forced `jit`; TLC and v0.4.0 exit 75. Also named in the reports of `default-losses-b` and `graph-recording-c`. Not in this brief's rules.
- A later member of `\A` that assigns what the first did not is refused by `jit`.
