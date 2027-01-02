READY: ce562e2211ebe36df64d81e6167697a315f0b697
Mode:  1 "permissionMode":"auto" 

# For the integration owner
- **Closes:** both failing tests; the seven cases, equal to v0.4.0 in kind and name; the site number in the JIT, the LIR interpreter and the PTX simulator, with MSL and CUDA C++ compiled for the
  host, all from one fixture; the code size that stopped `lm_n4c3`.
- **Holds another branch:** `83fb49959` merged `cloud/default-losses-b` up to `91f62232` before this request. Nothing else was merged.
- **New since the first READY (`cbdcdeae`):** `f3cb1c83`. Where one action updates a function at a key only the run knows, as in `\E i \in S : f' = [f EXCEPT ![i] = Append(@, Len(@))]`, the stop
  said "a value in f". It now gives the limit found inside the entry or element, `seq_len` of `Append`, as v0.4.0 does. Four new cases in `trap_reasons` fail without it, and the backend fixture has such a variable.
- **Checks that ran:** see "Checks so far". On `f3cb1c83`: `trap_reasons`, `warpspec-gen --lib`, the fixture in the JIT, the LIR interpreter, host-compiled MSL and CUDA C++ and the PTX simulator, `cranelift` `models`,
  `cargo fmt`, and clippy of the four crates changed. The long suites ran on `fee4afb15`.
- **Red tests, unchanged in what they expect:** two in `soundness_audit::startup_checks` and one in `upgrade`. None comes from this work. See "Left open".
- **Stopped at the owner's request.** Part of the brief is open, so this is READY and not DONE. What is missing and what did not run is under "Left open".
- **Conflicts:** `cloud/jit-representation` touches the same code. Use "How to merge" below. That merge also answers four of the ten configs v0.4.0 answers and this branch does not.
- **No wrong answer is known.** Every lost answer listed below is lost on the base as well.

# Left open
Commit `ce562e2211ebe36df64d81e6167697a315f0b697`. No row here is approved as a loss. Counts are generated/distinct/depth.

## Answers of v0.4.0 that this branch does not give
All with forced `--cpu-backend jit`, and all stop the same way on the base `7e32ce302`.

| Model | TLC | v0.4.0 | This branch | Where the answer is |
|---|---|---|---|---|
| Paxos/MCPaxos | ok 82/25/9 | ok 82/25/9 | stop: set size may exceed `-maxSetSize` | `cloud/jit-representation`, 82/25/9 in my trial merge |
| chang_roberts/MCChangRoberts | ok 227/137/10 | ok 227/137/10 | the same stop | the same, 227/137/10 |
| glowingRaccoon/product | ok 376/305/23 | ok 376/305/23 | stop: a set temporary of 94208 is too large | the same, 376/305/23 |
| locks_auxiliary_vars/LockHS | ok 41/28/10 | ok 41/28/10 | stop: a value in `pc` | the same, 41/28/10 |
| LeastCircularSubstring/MCLeastCircularSubstringSmall | ok 8681/8554/95 | ok 8681/8554/95 | stop: over 250000 nodes | `cloud/corpus-budget`, by its report |
| SDP_Verification/SDP_Attack_Spec | safety failure, no counts on record | `DataAccessSafeLaw` violated, 1103/526/11 | stop: over 250000 nodes | `cloud/corpus-budget` with `cloud/jit-representation`, by its report |
| SDP_Verification/SDP_Attack_New_Solution_Spec | ok 6826/2881/21 | ok 6826/2881/21 | stop: over 250000 nodes | the same |
| LeastCircularSubstring/MCLeastCircularSubstringMedium | ok 1017073/1007232/131 | ok 1017073/1007232/131 | stop: 9841 members too large | nobody that I found |
| LoopInvariance/MCBinarySearch | ok 34383/27953/6 | ok 34383/27953/6 | stop: identity-sensitive constant | nobody that I found |
| echo/MCEcho | ok 116/75/16 | ok 116/75/16 | stop: "the compilation is granted no effects" | the effects work |
| `Init <- P`, `P == x = 1 /\ PrintT("p")` | ok 2/1, prints "p" | ok 2/1, prints "p" | the same stop | the effects work |
| `Init <- P`, `P == x = 1 /\ TLCSet(1, 7)` | ok 2/1 | ok 2/1 | the same stop | the effects work |
| invariant `Good <- P`, `P == x < 7 /\ PrintT("p")` | ok 2/1, prints "p" | ok 2/1, prints "p" | the same stop | the effects work |

The last three are the models of `a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`. Without a forced backend this branch answers all three as TLC.

## Red tests
| Test | TLC | v0.4.0 | This branch |
|---|---|---|---|
| `soundness_audit::startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used` | the three rows above | the three rows above | fails at forced `jit`, on the base too |
| `soundness_audit::startup_checks::only_a_writer_that_runs_makes_a_replacement_that_reads_its_file_refuse` | ok 2/1 | forced `jit` stops, the interpreter and the default say ok 2/1 | fails at its forced `jit` row: `JsonDeserialize` is not compiled. The interpreter and the default say ok 2/1. The test was added on this branch by `a5e17e1d` and never passed: it wrote a module inside a module, which `ce562e22` mends. The operator belongs to `cloud/jit-library` |
| `upgrade::release_without_a_working_binary_is_refused` | not about TLC | not run | fails, on the base too |
| `cranelift` `compile_fail` | not about TLC | not run | fails, on the base too: the expected text is of another rustc |

## Stops that carry another name than in v0.4.0
TLC has no such limit, so it has no answer to compare. Both versions stop; what differs is `error.cause`. The seven cases of the brief are equal.

| Probe | v0.4.0 | This branch |
|---|---|---|
| `IF` of `Append` and `\o` into one variable (AppIfConcat) | `seq_len` `Append` | `seq_len` `\o` |
| `LET` of an `Append` used in a store (AppLet) | `seq_len` `Append` | `seq_len` `q` |
| a set over its cap (SetFree) | `value` `s` | `set_cap` `s` |
| a set of sequences over its cap (SetOfSeq) | `seq_len` `q` | `set_cap` `s` |
| a set of an open integer (SetOpen) | `int` `n` | `set_cap` `s` |
| a VIEW's value (ViewApp) | `int` `n` | `int` `VIEW` |
| a VIEW's value (ViewMis) | `unknown` | `limit` `capacity` |

## Parts of the brief that are not finished
- **The second search with more room** is not on this branch. My trial merge with `cloud/jit-representation` at `74d736470` shows it works with the named cause, and "How to merge" says how. That trial predates
  `f3cb1c83`, whose `state/room.rs` differs from what the trial merged: take this branch's `Limits` and give it that branch's `Slots`, `Keys` and `fixed`.
- **Real hardware.** On a Mac `cargo test -p warpspec-metal`. On NVIDIA `cargo test -p warpspec-ptx --test ptxas --test migrated_packed`, `cargo test -p warpspec-cuda --test nvrtc --test live` and root
  `cuda_matrix`, without `WARPSPEC_NO_GPU`. No Metal test lists `numbered_misfit` yet.
- **`bcastFolklore` on a quiet machine.** Both versions answer with the same counts, 73.5 s against 66.1 s under load.
- **The corpus without a forced backend** was stopped after 57 of 191 configs, with no lost answer among them. The forced `jit` sweep is complete, but ran on `fee4afb15`.
- **TLC was not run** on my probes BndInt, BndTen and RecInt, which this branch answers and v0.4.0 stopped on.
- **`results/release-inventory.json`** needs its audit lists refreshed on Linux and on macOS, since the branch adds five `soundness_audit` tests. I did not edit it.

## Checks that did not run
- Root suites, not finished or not started: `cross_product`, `compiled_admission`, `generate_mode`, `display_matrix`, `view_identity`, `check`, `tlc`, `action_plan_parity`, `alias`, `applied_actions`, `applied_values`, `backend_contract`, `bag_bounds_parity`, `baseline_wide_quant_lowering`, `bitwise_jit`, `cache_doctor`, `cache_eviction`, `cli_surface`, `code_cache`, `codegen_budget`, `cold_selection`, `compiler_growth`, `composite_lazy_eq_parity`, `conform`, `corpus_gap`, `cuda_package`, `device_capabilities`, `device_capacity_mock`, `device_emission`, `device_result`, `device_walks`, `dfid`, `duplicate_init`, `effect_grants`, `emission_order`, `finalize_fixtures`, `fixture_startup`, `forced_backends`, `fp128`, `function_domain_error_parity`, `fv_parallel_interp_liveness`, `fv_speculation_adoption`, `gen_outputs`, `gpu_report`, `handles`, `init_constraint`, `integer_policy`, `invariant_startup`, `lazy_product_read_ahead`, `live_spill`, `metal_package`, `metamorphic`, `native_package`, `nested_temporal`, `parallel_cdot_count_parity`, `parallel_search`, `parity_modes_and_determinism`, `pcal`, `perf_interp_scaling`, `perf_temp_set_masks_cli`, `pre_freeze_soundness`, `print_order`, `protocol_models`, `pruned_init`, `pruned_sim_and_rep_join`, `rereadable_inputs`, `runner_wire`, `rustc_package`, `seq_errors`, `shape_union_soundness`, `single_binary`, `symmetry_generated`, `symmetry`, `syntax_pcal_lowering`, `v050_boundary_parity`.
- Root, left out for want of hardware: `cuda_matrix`, `metal_matrix`.
- `soundness_audit`, filters I had chosen and did not reach: `intern_order`, `widths`, `effect_order`, `multiplicity`, `operator_scope`, `evaluation_order`; in `interval_set_rep` the four tests on overflow;
  `invariant_order::a_successor_whose_view_was_seen_neither_fails_nor_stops_its_level`, `lazy_apply::a_lazy_sequence_argument_reaches_append_in_a_successor_invariant`,
  `liveness_atoms::a_fairness_witness_over_an_interned_set_compares_the_subscript`, `op_error_class::select_seq_takes_an_empty_sequence_and_no_empty_string`, and the two `startup_scope` tests on redrawing a startup value.
- All suites of `cachefile`, `gpu`, `intern`, `interp`, `modules`, `pcal`, `sema`, `store`, `syntax`, `tableau`, `tlc-value`, `value`, and of `crates/host` and `xtask`. My own commits change none of them; earlier commits of the branch do.
- `warpspec-gen` `perf_builtins::predicates_on_every_cpu_backend_and_storage`: cut at 25 minutes, no result.
- On `f3cb1c83` or later: `perf_builtins`, `perf_cdot_mccrdt`, `perf_fast_symmetry`, `perf_small_shapes`, `pipeline_analysis`, `pipeline_e2e`, the whole `ptx` `lib`, and every root suite but `trap_reasons`. But for the cut test they
  passed on `fee4afb15`, where they ran at all.
- Workspace clippy, `check-arch` and `check-internal-ids` ran on `cbdcdeae`. Later commits had clippy on `gen`, `cranelift`, `lir` and `ptx` only.

# The work between the simplified modules

Second session, continuing `0082eb865`..`c9d3f3b6` (the first session's work; its handover is `8b180744` on this branch).

## Setup
Clone, push, Rust 1.100.1, TLC (built from `faafd1753`, Ant 1.10.15, Java 21), CommunityModules and the v0.4.0 binary all work. 60 GB free on the disk.
`cargo check --locked -p warpspec --tests` took 55.5 s cold in the first session.

## What changed (on `cloud/close-seams`)
| Commit | Rule |
|---|---|
| `59676d47d` | A part of a value is named by its place in what holds it. Makes `c9d3f3b6` build |
| `83fb49959` | Merge of `cloud/default-losses-b` up to `91f62232`, whose `5e91914d` restores v0.4.0's rule that a proven bound keeps its room under `--no-auto-widen` |
| `3923fc729` | `internal_failures_cannot_enter_the_retry_policy`: the test's stop carried number 1 while its table lists no sites. It carries `NO_SITE` now, and a new assertion says that an unknown number is a fault |
| `5dd6de663` | The value of an `IF` is named by what either arm makes (`Append` under `IF` was named by its variable, v0.4.0 names `Append`) |
| `8a959af25` | More cases in `trap_reasons` and `warpspec-gen` |
| `7d45e48e1`, `fee4afb15` | Which limit a value is past is told in one function per kind of stored part, not at every store (see "Code size") |
| `f3cb1c83` | `Limits` looks inside a function's entries and a sequence's elements, with a loop in the shared function |
| `bbed3d3b1` | The fixture has a value with two limits, read by every backend |
| `Document who names...` | `docs/architecture.md`, `docs/cli.md` |

## The seven cases
Forced `jit`, `--seq-words 1 --no-auto-widen`, tier 0 off. Kind and name equal v0.4.0 in all seven. Limits may differ, since the layouts do.

| Case | v0.4.0 | this branch |
|---|---|---|
| SeqAppend | `seq_len` `Append` | same |
| SeqAppendTwo | `seq_len` `q` | same |
| SeqConcat | `seq_len` `\o` | same |
| SeqInRec | `seq_len` `r` | same |
| SeqFun | `seq_len` `Append` | same |
| SetGrow | `value` `s` | same |
| SeqBig | `int` `n` | same, with an `n` no fact bounds. With the old body `n` has a proven bound, which now has room, so the stop is the sequence's: kept as `SeqOfBounded` |

Seven other stops have another name than in v0.4.0. They are open for the owner, see "Left open".

## Code size
`lm_n4c3` (`MC_n4_c3`) did not compile in the fixtures of `cranelift` and `lir`: "expansion needs 250001 nodes", limit 250000. The tests that tell a value's limits
apart were written out at every store. Nodes: 245025 without them, over 250000 with them, 245751 with the shared functions.

## Site number in every backend
`crates/ptx/fixtures/NumberedMisfit.tla` is the one fixture. Its readers: the JIT (`crates/cranelift/tests/traced.rs`), the LIR interpreter and the emitted MSL and
CUDA C++ compiled for the host (`crates/lir/tests/diff_fuzz/traces.rs`), the PTX text on the simulator (`crates/ptx/src/tests/trace_sim.rs`), and the packed list
`ptxas.rs` and `migrated_packed.rs` read. All four variables' stops have TLC-side meaning only as "no answer", so what is compared is number, name and kind.

To run on real hardware: on a Mac `cargo test -p warpspec-metal`; on NVIDIA `cargo test -p warpspec-ptx --test ptxas --test migrated_packed`,
`cargo test -p warpspec-cuda --test nvrtc --test live` and root `cuda_matrix`, each without `WARPSPEC_NO_GPU`.

## How to merge with `cloud/jit-representation` (tried at `74d736470`, not pushed)
`SeqFunLengths` in `trap_reasons` gives `Append` on the merge too, with no change. It compiles and runs. With it a check that may widen does so, and the name only shows in a stop that stands. Its `tests/widen.rs` was run on the merge: 21 tests passed,
none failed but the one below, and the rest (`rustc` rows) were stopped for time.
- **Number.** Drop its `site_of`, `guard_store` and the lookup of a number in `Guesses::at`. `Widening::search_again` asks `model.places().misfit(site)` for
  `stored`, the variable's index, and takes that variable's `Guess`. Without a number or a `stored` it takes `guesses.all()`, as its design does.
- **`ROW_SITE`** stays, only in `batch_stop`, beside `l.unsited`.
- **`schema::repr::admit`, `EncodingLimit`, `LimitSource`, `locks_capacity`** go: a proven bound always keeps its room now.
- **`guard_fail(.., None)`** in its `graph.rs`, `coerce.rs`, `construct.rs`, `unary.rs` become `At::Room(Room::Forms)`, or `Room::Members(size)` for a set.
- **`state/room.rs`**: `Check::Keys` holds the key table and places, tested with `u.present(k).is(..)`; `Check::Elements` gets `fixed` from `Length::Fixed`; `Slots` instead of slices.
- **`walk/made.rs`**: `CoreExpr::Put` holds `base` (`Step::Same`) and `value` (`Step::Entry`) and is "a function".
- **`src/report/draft.rs`**: keep this branch's cause; `Widened::stopped_on` is then unused.
- **Tests.** `SeqFun` names `f`: with a width for each slot the elements of one slot are constant and take no bits, and v0.4.0 too names the variable then. Widen the spec
  (`\E i, v \in 1..2 : .. Append(@, v)`) rather than the rule. `an_open_bound_has_the_room_of_its_own_flag` must use `may_widen`, and expect TLC's answer without `--no-auto-widen`.
  In `tier0.rs` the kind under `--no-auto-widen` is `encoding`, not `declined`.

## Corpus against v0.4.0
Release build of this branch (`cargo build --release`, 20 min 50 s) and the released v0.4.0 binary, 191 configs of `corpus/examples`, forced `--cpu --cpu-backend jit --no-cache`, 120 s each, two at a
time on a loaded machine with 4 cores.

| | answered | stopped | over 120 s |
|---|---|---|---|
| v0.4.0 | 150 | 19 | 22 |
| this branch | 145 | 38 | 8 |

Every success that `results/examples-oracle.tsv` records for TLC and this branch answers has TLC's generated and distinct counts (127 configs).

**`bcastFolklore`** answers as v0.4.0: ok, 9718336 generated, 501552 distinct, depth 9. 73.5 s here, 66.1 s on v0.4.0, one after the other. In the sweep v0.4.0 took 110 s and this branch went over 120 s
by the load, so the sweep alone would call it lost.

**Configs v0.4.0 answers within 120 s and this branch does not.** All ten stop in the same way on the base `7e32ce302`, so none comes from this work.

| Config | v0.4.0 | This branch | Who has it |
|---|---|---|---|
| Paxos/MCPaxos | ok 82/25/9 | set size may exceed `-maxSetSize` | `jit-representation`: my trial merge with it answers 82/25/9 |
| chang_roberts/MCChangRoberts | ok 227/137/10 | the same | the same: 227/137/10 |
| glowingRaccoon/product | ok 376/305/23 | a set temporary of 94208 is too large | the same: 376/305/23 |
| locks_auxiliary_vars/LockHS | ok 41/28/10 | a value in `pc` | the same: 41/28/10 |
| LeastCircularSubstring/...Small | ok 8681/8554/95 | over 250000 nodes | `corpus-budget` reports that it answers |
| SDP_Verification/SDP_Attack_Spec | `DataAccessSafeLaw` 1103/526/11 | over 250000 nodes | `corpus-budget` with `jit-representation`, by its report |
| SDP_Verification/SDP_Attack_New_Solution_Spec | ok 6826/2881/21 | over 250000 nodes | the same |
| LeastCircularSubstring/...Medium | ok 1017073/1007232/131 | 9841 members too large | open. `corpus-budget` says "another branch" |
| LoopInvariance/MCBinarySearch | ok 34383/27953/6 (94 s) | identity-sensitive constant | open. `corpus-budget` left it to others |
| echo/MCEcho | ok 116/75/16 | "the compilation is granted no effects" | open. It prints in an action, which needs the effects work |

Answered here and not by v0.4.0: MCBakery, MCKVSSafetyMedium, MCReachabilityTestAllGraphs (over 120 s there), MCCheckpointCoordinationFailure, MCReachabilityTestRandomGraphs, MCReachable (stopped there).
MCDieHardest: v0.4.0 calls an assumption false (10), this branch finds the violation (12). SpanTreeRandom draws at random, so its counts differ.

## Checks so far
| Suite (debug) | Commit | Result |
|---|---|---|
| root `trap_reasons` | `f3cb1c83` | 7 passed |
| `warpspec-gen --lib` | `7d45e48e1` | 89 passed |
| `warpspec` unit tests | `fee4afb15` | 194 passed |
| all of `warpspec-lir`, `-abi`, `-trace` | `fee4afb15` | pass |
| `warpspec-ptx` `ptxas`, `migrated_packed`; `warpspec-cuda`; `warpspec-metal` | `fee4afb15` | pass, but without a GPU or a Mac the device parts do nothing |
| `warpspec-cranelift` `traced`, `models`, `differential` | `fee4afb15` | 9, 16, 24 passed |
| the other `warpspec-cranelift` suites | `bbed3d3b1` | pass, but for `compile_fail` below |
| `warpspec-ptx --lib`, with the fixture on the simulator | `fee4afb15` | 69 passed |
| `warpspec-gen`, all suites but the next line | `fee4afb15` | pass |
| `warpspec-gen` `perf_builtins` | `fee4afb15` | 2 passed; `predicates_on_every_cpu_backend_and_storage` was cut at 25 minutes under load |
| root `schema` 26, `eval_errors` 11, `compiled_stop` 1, `dispatch_soundness` 11, `widen` 9, `sparse_limits` 9, `dispatch_faults` 4, `tool_frames` 72, `tier0_io` 16 | `fee4afb15` | all pass |
| root `tier0` | `fee4afb15` | 41 pass. `a_search_past_the_memory_it_may_hold_stops_with_a_report` failed under load, where the machine allowed 886 MiB, and passed alone |
| `soundness_audit` `same_level` 6, `full_table` 3 | `fee4afb15` | all pass |
| `soundness_audit` `startup_checks` | `fee4afb15` | 15 passed, 2 failed, see "Left open" |
| root `tlc_ints`, `tier0_liveness`, `warm_traced_cache`, `varying_maps`, `instance` | `fee4afb15` | all pass |
| `warpspec-cranelift`, all but `compile_fail` | `f3cb1c83` | all pass |
| `warpspec-lir`, all | `f3cb1c83` | all pass |
| `warpspec-gen`, all but the long suites named under "Left open" | `f3cb1c83` | all pass |
| root `everystate_cli_parity` 11, `claim_decode_and_view_replay` 17, `sany` 11, `progress` 20, `perf_packed_queues_cli` 3 | `fee4afb15` | all pass |
| root `upgrade` | `fee4afb15` | 21 passed, 1 failed, on the base too |
| `soundness_audit` `startup_effects` 38, `enabled_overflow` 2 | `fee4afb15` | all pass |
| clippy `-D warnings`, workspace, all targets | `cbdcdeae` | clean |
| clippy `xtask`, library and binaries; `check-arch`; `check-internal-ids` | `cbdcdeae` | clean |
| clippy and tests of `xtask`, all targets | `cbdcdeae` | do not compile: `xtask/src/sentinel.rs:518` needs a type with rustc 1.100.1. This branch does not touch `xtask` |
| cranelift `compile_fail` | base `7e32ce302` and here | fails on both: the expected compiler text is of another rustc |

Installed for `diff_fuzz`: `libclang-rt-18-dev` (the sanitizer runtime).
