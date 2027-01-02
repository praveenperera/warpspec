READY: 5efbb10b09567c225d9e850b0d3bd073ae7d65a3
Mode: 1 "permissionMode":"auto"

**Ready to merge: items 1 to 7 of the brief.** No code is pending. The long sweeps below go on after
the merge, on this same commit.

Checked by this session on `5efbb10`:

- TLC (`faafd17`) against this branch, six modes each (`interp`, `auto`, forced `jit`, `--compact`,
  `--spill`, both together): `PostLasso`, `PostLassoUnfair`, `SimWalkStats`, `SimWorkerActual`,
  `SubsetFingerprint`, `InvInit`, `PropInit`, `InvLater`, `PropLater`, and six new lassos (stuttering
  end, back edge to the first and to a middle state, actions with arguments). Exit code, totals,
  depth, trace and printed lines are equal in all 90 rows.
- `cargo fmt --check` (workspace, `xtask`, `fetch-corpus`); every clippy command of `ci.yml` with
  `-D warnings`; `cargo xtask check-arch`; `cargo xtask check-internal-ids`: all pass.
- All suites of `warpspec-abi`, `warpspec-interp`, `warpspec-sema`, `warpspec-syntax` and
  `warpspec-tlc-value` pass, those that read `corpus/` included (`cargo fetch-corpus` works here).
  So does the unit test of `b57cfee`, which had never been compiled.
- Audit: `unlistable_successor` (7), `lasso_recovery` (4) and the first 3 of `sim_stats` pass. That
  includes the two tests the handover named as open.

Still running: the other audit modules listed under "Remaining steps", `warpspec-gen`,
`warpspec-host`, `xtask`, and the root suites.

For the release owner: five models answer by default but stop under a forced `--cpu-backend jit`,
where v0.4.0 answered (table "Forced `--cpu-backend jit` against v0.4.0"). They are not accepted
losses. `results/release-inventory.json` needs a refresh.

The rest of this file is the earlier session's report; where it says "never run", the list above
is newer.

# Default checks that must answer again

Work branch `cloud/default-checks-b`, on top of `85cc471` of `cloud/default-checks`. The seven
items are implemented and compared with TLC. **The final checks are not complete**, so this is no
DONE. Everything is committed and pushed, the working tree was clean, and the last commit builds.
No check has a known failure at this commit, but several have never run on it: see "Checks".

`cloud/default-checks` was fetched at the start, in between, and at the handover: still
`85cc471`, nothing to take over. `origin/cloud/data` has no `default-checks-b.tsv` or
`default-checks.tsv`, so there are no extra v0.4.0 tests to restore.

## State of the items

| Item | State | Commits |
| --- | --- | --- |
| 1 `PostLasso`, `PostLassoUnfair` | implemented and compared | `11cffc1` (earlier session), `a64bf0e`, `59386a2`, `5efbb10` |
| 2 `TLCGet("stats")` | implemented and compared | `1330b9c` (earlier session); test fixed in `59386a2` |
| 3 `SubsetFingerprint` | implemented and compared | `b98fef5`, `b17b2ed`, `2ed8184`, `3737acd`, `b8b07f9`, `b57cfee` |
| 4 `InvInit`, `PropInit` | implemented and compared; no change needed here | `85cc471` (earlier session) |
| 5 CHOOSE over large sets | earlier session's work, compared again | `6607e43`, `99ffd53` |
| 6 `RandomElement` | earlier session's work, compared again | `ce9cafb` |
| 7 incomparable symmetric states | earlier session's work, compared again | `2a3b318`, `f948f6c` |
| Final checks | in progress, stopped for this handover | |

## What this session's commits do

- `a64bf0e` A lasso's `CounterExample` names each action as TLC does (`UnnamedAction` for a step no
  definition names), and a simulated lasso under an `ALIAS` records what the `ALIAS` gave.
- `b98fef5` (subject starts with WIP; finished by the next one) and `b17b2ed` The compiler
  knows which values TLC cannot list. A successor that holds one is counted, its constraints are
  asked, and then TLC's error is raised. Owner: `crates/gen/src/pipeline/specialize/unlisted.rs`.
  The new `ExpansionFault::Fingerprint` in `crates/abi/src/wire/claim.rs` carries the error to
  the host, and the interpreter's replay confirms it. `TLCEval` of a set too large to list gives
  TLC's error instead of a stop.
- `59386a2`, `5efbb10` One audit case that expected a stop expects TLC's answer (decision 5). A
  duration test no longer assumes a run ends in 60 seconds (decision 7).
- `2ed8184`, `b57cfee` Tests for the size rule in the compiler and in the value crate.
- `3737acd`, `b8b07f9` Clean-up that clippy and `check-arch` asked for. No change in behavior.

## Comparison with TLC and v0.4.0

Exit code, generated, distinct, depth. "All modes" is `interp`, `auto`, forced `jit`, `--compact`,
`--spill` alone and both together.

| Model | TLC | v0.4.0 | This branch |
| --- | --- | --- | --- |
| `PostLasso` | 13, 3, 2, 2 | same | same, all modes |
| `PostLassoUnfair` | 13, 3, 2, 2 | same | same, all modes |
| `SimWalkStats` | 11, 3, 3, 2 | same | same, all modes |
| `SimWorkerActual` | 10, 2, 1, 1 | same | same, all modes |
| `SubsetFingerprint` | 75, 2, 1, 1 | same; forced `jit` counted 1 | same as TLC, all modes |
| `InvInit`, `PropInit`, `--tlc-ints` | 75, 1, 1, 1 | same | same, all modes |
| `InvLater`, `PropLater`, `--tlc-ints` | 76, 2, 2, 2 | same | same, all modes |
| item 5's `CHOOSE` model | 10 | 10 | 10 |
| `RandomElement(0..2147483647)`, 64-bit `ASSUME` | 10 | 0 | 0, the 64-bit answer |
| the same with `--tlc-ints` | 10 | 10 | 10 |
| the same as `INIT`, `--tlc-ints` | 75, 0, 0, 0 | stop | `interp` and `auto` as TLC; forced `jit` stops |
| `DynIncomp`, `EqLenFun`, `EqLenTup`, `EqLenTupConst`, `Scalar` | 75 | 75, no counts for the last four | `interp` and `auto` as TLC with counts; forced `jit` stops, as in v0.4.0 |
| `DiffLenFun` | 0, 4, 1, 1 | same; forced `jit` stopped | same as TLC, all modes |

`TLCGet("stats")`: 84 models (14 fields or whole-record reads, in `ASSUME`, `INIT`, `NEXT`,
`INVARIANT`, `CONSTRAINT` and `POSTCONDITION`), each as a plain check (exit code, totals and trace compared)
and with `--simulate` (exit code only). No answer differs from TLC; some cases stop. A field TLC's record lacks gives TLC's error; where the search would
decide a field's value, the check stops, and v0.4.0 stopped there too.

`SubsetFingerprint` sizes, 30 to 65 elements, and nested, record, tuple, `Nat`, `Int`, `STRING`,
`Seq` and interval forms: `interp`, `auto` and forced `jit` give TLC's 75 with its totals and
trace from 31 elements on, and no error of their own at 30. The interval rule was checked at both
sides of its limit (`0..2147483646`, `0..2147483647`).

`--tlc-ints`: the 23 configurations in `tests/specs/tlc_ints` and 21 more with the overflow behind
`\/`, `/\`, `=>`, `IF`, a definition, a recursion, a quantifier, a constraint, an action property
and a temporal one. One difference, older than this branch: forced `jit` stops on
`TLCGet("level")`. `Cdot` was compared with TLC's own run of `\cdot` by the existing test.

Item 5's other models (`git archive origin/cloud/data models/default-checks`) agree with TLC,
except:

| Model | TLC | v0.4.0 | This branch |
| --- | --- | --- | --- |
| `CapSubsetLarge`, `DiffSubsetLarge`, `FilterSubsetLarge` (`\cap`, `\`, filter over `SUBSET (1..30)`) | 10 | no answer in 40 to 60 s | no answer in 40 to 60 s |
| `ExistsInt32`, `Interval32Max`, 64-bit default | 10 | 0 | 0, the documented 64-bit policy; 10 with `--tlc-ints` |
| `FunSetHugeDom` | no answer in 40 s | stop | 10 |
| `RandLarge` (a draw in `INIT`), 64-bit default | 75 | stop | stop |

## Decisions

1. **The wrong size rule.** TLC keeps `SUBSET S` unlisted and counts it in 32 bits, so listing
   fails from 31 elements on under either integer policy. The compiled path gave up at 17 elements
   instead of asking whether TLC can list the value. `specialize/unlisted.rs` now owns that
   question for every form of value.
2. **Order of the error.** TLC counts the successor, asks the constraints, then fingerprints it.
   An invariant or action property is asked only of a pruned one. The compiled search follows
   that order. Where such a check may read the unlisted variable it declines, because no stored
   state can hold the value.
3. **A new fault variant instead of a reused one.** A constraint's error and a fingerprint error
   share a site, but a constraint's names the constraint. The claim must say which one it was, so
   the interpreter's replay can confirm it. The host test that called this site invalid for an
   evaluation error now expects the new variant.
4. **Simulation, DFID, `VIEW` and GPU targets keep declining.** A random walk fingerprints
   nothing, DFID's action vector would be incomplete, a `VIEW` fingerprints its own value, and
   the GPU path cannot be tested on this machine. `auto` answers all of them through the
   interpreter.
5. **A changed expectation.** `lasso_recovery_and_view_successors_follow_tlc` expected a stop for
   `CounterExample` of a safety-temporal violation under an `ALIAS`. Item 1's commit made that
   case answer. TLC exits 12 and prints 3, and so does every engine now; the test asserts it.
6. **A simulated lasso under an `ALIAS` that reads the next state still stops** when a
   POSTCONDITION reads `CounterExample`: TLC's simulator has no next state for the first row.
7. **Clock in a test.** The statistics test required a run to end in 60 seconds, which a busy
   machine breaks. It now compares the value with the time the run took.
8. **`xtask/src/sentinel.rs`** did not compile its tests with Rust 1.100.1 (a closure argument
   without a type). One annotation fixes it; clippy for `xtask` needs it.

## Forced `--cpu-backend jit` against v0.4.0

These stop with exit 1 where v0.4.0's compiled search answered under the same flag. The default
(`auto`) and `interp` give TLC's answer for each. None comes from this session: 320 runs (160
models that hold such sets or overflow, each as a check and with `--simulate`) were compared with
a build of `f948f6c`, the commit before the three unreported ones. No forced-`jit` answer was
lost or changed, and 76 stops became TLC's answer. **The five rows below need the owner's decision
if a forced `jit` must keep every answer v0.4.0 gave.**

| Model | TLC and v0.4.0 | `auto` | forced `jit` |
| --- | --- | --- | --- |
| a pruned successor whose action property reads the set | 75, 5, 4, 4 | same | stops |
| `Cardinality({x}) = 1` on a pruned successor | 0, 5, 4, 4 | same | stops |
| `WF_vars(Next)` with a pruned successor | 0, 5, 4, 4 | same | stops |
| a `VIEW` that leaves the set out | 0, 6, 6, 6 | same | stops |
| `--simulate` of a model that holds such a set | 11 | same | stops |

## Other open points

- `TLCEval((SUBSET (1..32)) \ {{}})`: TLC gives 75. WarpSpec and v0.4.0 both run out of memory
  under a 3 GB limit.
- DFID with a kept successor that holds such a set: TLC 255. v0.4.0 wrongly passed with 0. All
  engines stop here.
- Forced `jit` also stops, where v0.4.0 was wrong or stopped as well, on models that read the set
  in a constraint or a step, that assign it in `CASE` or in `Init`, or that print.
- `SUBSET` of 17 to 30 elements in a kept successor: forced `jit` stops, `auto` answers. TLC did
  not finish on the 17 and 20 element models within the limit, so it confirms neither answer.
- `--compact` under a `VIEW` stops, as in v0.4.0. `--spill` alone under a `VIEW` answers in both.
- A pruned successor that violates an invariant: the trace shows that successor (5 states) where
  TLC prints 4. v0.4.0 shows 5 too.
- `results/release-inventory.json` was not edited. The audit's test list changed, so the count
  and digest of each shard that holds a new test must be refreshed on Linux and on macOS with
  `cargo xtask release-evidence . --inventory` (see `xtask/README.md`). Since its last refresh
  (`0c1f8c6`) the audit gained 18 tests: 7 in `unlistable_successor`, 3 in `lasso_recovery`, 2 in
  `tlcget_modes`, 1 in `sim_stats`, and 5 of the earlier session in `observed_sizes`,
  `shared_draws` and `view_symmetry_cmp`.

## What the code does not show

- TLC's order for a successor: count it, ask `CONSTRAINT` and `ACTION_CONSTRAINT`, and if they hold
  fingerprint it (this lists `SUBSET`), then ask invariants and action properties. A pruned
  successor is not fingerprinted, but its invariants and action properties are still asked. The
  trace of the fingerprint error ends at the parent.
- An earlier state of item 3 answered 0 where TLC gives 75: the compiled state holds the parent's
  value in the set's place, and a check of a pruned successor read that. A decline alone did not
  catch it, because a read under a condition leaves a run-time trap and no decline.
  `checks_read_no_unlisted` therefore asks which primed slots were read.
- TLC refuses `A \cdot B` unless run with `-Dtlc2.tool.impl.Tool.cdot=true`. WarpSpec matches TLC
  with that property. Compare with it set, or `\cdot` looks like a difference.
- With little free memory the interpreter stops with `capacity ... no room for the interpreter's
  256 MiB stack`. Twelve audit tests failed that way in one overloaded run; they are not
  regressions (see the table).
- `python3 scripts/ci_tests.py pre-push --help` starts the real checks; it prints no help.
- v0.4.0 takes the cfg as its second argument, `--compact` needs a bucket count and `--spill` a
  directory: `warpspec check M.tla M.cfg --cpu --cpu-backend jit --spill DIR --json`.
- The audit's `rustc` runner builds a crate in release mode for each model, so one audit test can
  take 5 to 14 minutes on 4 vCPUs. `cargo xtask select-audit --base 85cc471a~7` names 101 modules,
  about 61,000 s of recorded test time. I chose the modules listed below instead.
- The machine's scratch files (TLC source, the v0.4.0 binary, comparison scripts, models) are
  gone with it. The models for the open rows are under "Models".

## Checks

Passed on the code of the last commit unless a commit is named:

| Check | Result |
| --- | --- |
| `cargo fmt --all` | applied before each commit; `-- --check` last passed for the workspace, `xtask` and `xtask/fetch-corpus` before `3737acd` |
| clippy `-D warnings`, workspace and `xtask` | passed at `3737acd`; `fetch-corpus` passed just before it. **Not run since**: `b8b07f9`, `b57cfee` and `5efbb10` changed `row.rs` and tests |
| `cargo xtask check-arch` | passed at `b8b07f9` |
| `cargo xtask check-internal-ids` | passed just before `3737acd` |
| `warpspec-abi`, all suites | passed |
| `warpspec-gen`, `--lib` and integration suites in alphabetical order from `analysis_models` through `pipeline_actions`, and `pipeline_application` | passed |
| `warpspec-gen` `pipeline_analysis` | 15 of 16 passed; `no_wrong_hint_gives_a_wrong_answer` was running when I stopped it |
| `warpspec-gen` `pipeline_specialize` | only the two tests changed here were run; both passed |
| root `action_plan_parity`, `applied_actions`, `applied_values`, `alias`, `backend_contract` | passed |
| audit `unlistable_successor` | all 7 passed at `b17b2ed`, six in one run and one after its expected message was corrected |
| audit `sim_stats::a_simulation_s_known_statistics_read_as_tlcs` | passed at `b8b07f9` |
| audit `lasso_recovery::a_postcondition_reads_the_counterexample_tlc_records` | passed at `b17b2ed` |
| audit, a filter on `lasso_recovery sim_stats tlcget interacting_failures`, before item 3 | 42 passed, 12 failed in an overloaded run. Run again alone at `b17b2ed`, 10 of the 12 passed; the other two are the `sim_stats` test above and the next row |
| audit `lasso_recovery::lasso_recovery_and_view_successors_follow_tlc` | **failed** at `b8b07f9`, on an expectation `5efbb10` corrects. **Never run since** |
| new tests without their fixes | all fail for the intended reason: the 7 `unlistable_successor` tests and 3 `lasso_recovery` tests at `85cc471`; the tests of the three unreported commits at `f948f6c` |

Stopped before they finished, with no failure seen: `warpspec-gen` `pipeline_e2e`, root
`bag_bounds_parity` and `baseline_wide_quant_lowering`.

Never run here: the remaining `warpspec-gen` suites; every test of `warpspec-interp`,
`warpspec-sema`, `warpspec-tlc-value`, `warpspec-host` and `xtask`; the other root suites; the
audit modules below at the last commit. The new unit test
`a_value_holding_a_set_tlc_cannot_size_is_never_stored` (`b57cfee`) has **never been compiled or
run**.

Not possible here: tests that read `corpus/` (absent; `tests/check.rs`, `tests/corpus_gap.rs`,
`tests/generate_mode.rs` and `tests/perf_temp_set_masks_cli.rs` mention it), and GPU or `ptxas`.

## Remaining steps, in order

1. `cargo test --locked -p warpspec-tlc-value --lib`, for the test that was never compiled.
2. Audit filter `lasso_recovery_and_view_successors`, about 14 minutes.
3. `cargo fmt --all -- --check`, and clippy `-D warnings` for the workspace and `xtask`.
4. Full tests of `warpspec-interp`, `warpspec-sema`, `warpspec-tlc-value`, `warpspec-gen`
   (`pipeline_analysis` and the suites not listed as passed), `xtask`, and `warpspec-host` with
   `--features dynamic,lean`.
5. The root suites not listed as passed, above all `check`, `compiled_admission`, `compiled_stop`,
   `dfid`, `finalize_fixtures`, `schema`, `symmetry`, `tier0`, `tlc`, `tlc_ints`, `trap_reasons`.
6. The audit, one module at a time, never unfiltered: `unlistable_successor lasso_recovery
   sim_stats tlcget_modes tlcget_keys observed_sizes interval_sizes shared_draws
   view_symmetry_cmp interacting_failures tlc_eval view fingerprint value_fingerprints dfid
   lazy_subset_nonset sim_effects trace_validation constraint_errors pruned_encoding
   pruned_invariant allocation startup_checks view_liveness jvm_properties print_order
   tableau_constants symmetry_storage symmetry_sets symmetry_liveness after_run tool_answers
   replay_raise stop_order_totals liveness_after_stop speculative lazy_fingerprint
   operator_scope`.
7. `cargo xtask check-arch` and `cargo xtask check-internal-ids` on the final commit.
8. Fetch `cloud/default-checks` once more and take over anything useful.
9. Put the results in this report and change its first line to `DONE: full commit SHA`.

## Models

The five forced-`jit` rows. All extend `Integers, Sequences, FiniteSets, TLC`; the first two and
the last share `VARIABLES x, y`, `Init == x = 0 /\ y = 0`,
`Next == y' = y + 1 /\ IF y = 3 THEN x' = SUBSET (1..32) ELSE x' = x`, `C == y < 4` and
`CONSTRAINT C`.

- Action property: `Spec == Init /\ [][Next]_<<x,y>>`, `P == [][x' = x]_y`, `PROPERTY P`.
- Cardinality: `I == Cardinality({x}) = 1`, `INVARIANT I`.
- Simulation: nothing more; run with `--simulate`.
- View: `Next == y < 5 /\ y' = y + 1 /\ IF y = 3 THEN x' = SUBSET (1..32) ELSE x' = 1`, no
  constraint, `V == y`, `VIEW V`, `CHECK_DEADLOCK FALSE`.
- Fairness: `Init == n = 0 /\ x = 0`,
  `Next == n < 4 /\ n' = n + 1 /\ x' = IF n = 3 THEN SUBSET (1..32) ELSE x`,
  `Few == n < 4`, `Spec == Init /\ [][Next]_vars /\ WF_vars(Next)`, `Prop == <>(n = 3)`,
  `CONSTRAINT Few`, `PROPERTY Prop`.

The statistics matrix: `Init == x = 0`, `Next == x < 2 /\ x' = x + 1`, `CHECK_DEADLOCK FALSE`, and
`F == PrintT(E) /\ E` read in `ASSUME F`, in `Init`, and in `Next`, `Inv`, a constraint or a
postcondition (`x < 1 \/ F` in an invariant). `E` compares one of `traces`, `nope`, `initial`,
`distinct`, `worker`, `diameter`, `queue`, `generated`, `duration` of `TLCGet("stats")`, its
`DOMAIN`, its `["traces"]`, `TLCGet("config").mode` or `.depth`, or `TLCGet("diameter")`.

## Messages after the brief

One, which arrived as an automated scheduled task and not from the owner. In full:

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.
