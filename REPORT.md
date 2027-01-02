READY: 2928a67301413a54a1264096bf25a0de13e04342
Mode: 1 "permissionMode":"auto"

# Ready to merge

`2928a67301413a54a1264096bf25a0de13e04342` is pushed and nothing is half written. I stopped here as asked. It is `READY`, not `DONE`, because lost answers and checks are open. Both are listed under "Left open". I know of no wrong answer and no failing test that the branch's own commits cause.

**What the branch closes**

| Lost or wrong answer | State |
| --- | --- |
| `-lncheck off` with `VIEW`, `SYMMETRY` and a temporal property | answers as TLC and v0.4.0 |
| A safety part such as `~<>P` under `SYMMETRY`, with and without `-lncheck off` | a wrong pass on the branch and a stop are both gone |
| A hidden counter that grows (`CountedLogs`) | answers on `interp`, `jit`, `rustc`, `auto` |
| Forced `jit` on `GrowingLogs` and `CountedLogs` | answers, exact and `--spill` |
| A follower that reads `a[Len(b) + 1]` from a growing log | **new**, `9626c70d`, see below |
| Forced `jit` with a hidden counter kept at a key failed with `a temporal counterexample leaves the model` | **new**, a fault of this branch, fixed in `720e5cf8` |
| A hidden counter at a key or in a record field, the last entry `a[Len(a)]` and `i \in DOMAIN a` of a growing log | **new**, `2928a673`, see below |
| A single `IOExec(..) = [..]` | answers as TLC and v0.4.0 |
| `warpspec tlc -metadir` alone, `CSVRead`, proven bounds under `--no-auto-widen`, the last level under `--slots`, `MCDistributedReplicatedLog` | answers, from the first session |

**For the merge**

- Three commits are from this session. `9626c70d` and `2928a673` change `crates/interp/src/live/shift.rs`, `docs/cli.md` and `tests/soundness_audit/view_liveness.rs` only.
- `720e5cf8` is the only one in `crates/host` and stands alone. It changes `crates/host/src/trace/walk.rs` only, not `unreduced.rs` or `ordered.rs`. None of the three touches `liveness_step.rs`.
- `crates/interp/src/check/liveness_step.rs` and `crates/host/src/search/{unreduced,ordered}.rs` do change on this branch, in `d228ac37` (both parts), `98eb5b38` (`ordered.rs`) and `66e7e285` and `ffabdf15` (`liveness_step.rs`). These were pushed before the message that asked for commits of their own, and I may not rewrite them. `fix/remaining-lost-answers` will meet them there.
- Where both branches answer a stop under `SYMMETRY` with a temporal property, the tests `symmetry_liveness::a_safety_part_under_symmetry_is_checked_on_every_state` and `everystate_cli_parity::lncheck_off_answers_temporal_properties_under_symmetry_and_view` say what must hold after the merge. TLC is wrong on two of their models (`MissedPath`, `SpuriousPath` in `docs/tlc-compatibility.md`).
- The claim version is 11 here. If the other branch raised it too, take the next number.

# New: a read past the shared log

I checked the headline answers again on models of my own and found one more lost answer. With the follower written as `b' = Append(b, a[Len(b) + 1])`, TLC and v0.4.0 (`interp`, `jit`, `auto`) exit 13 with 3 generated, 2 distinct, depth 2. This branch stopped on every engine, as the proof knew `SubSeq` past the shared prefix but not one entry there.

`9626c70d` adds that case to `shift.rs`. A position that is proven to lie past the prefix is as far past it on every trip, so it reads the same entry. Any other position in a growing log still proves nothing.

| Model | TLC | v0.4.0 | Before | Now |
| --- | --- | --- | --- | --- |
| `ReadNext`: the copy above | 13, 3/2/2 | same | stop | same as TLC |
| `ReadTest`: the entry is compared in an `IF` | 13, 3/2/2 | same | stop | same as TLC |
| `ReadAsked`: the property reads the entry | 13, 3/2/2 | same | stop | same as TLC |
| `ReadFew`: 6 entries, no `VIEW` | 0, 9/9/9 | same | same | same |
| `ReadBehind`: reads at a count that starts behind the end, and meets another entry on trip 90 | 13, 3/2/2, **wrong** | the same wrong 13 on `interp` and `auto`; `jit` stops | stop | stop |

Test: `view_liveness::an_entry_past_the_shared_prefix_is_the_same_on_every_trip`. The build before the commit stops on the first three models, so the test fails without it.

# New: counts at a key, and last entries

Each model hides the growing value behind a `VIEW`. TLC and v0.4.0 exit 13 on all of them. The branch stopped, or forced `jit` failed. Now `interp`, `jit`, `jit --spill` and `auto` exit 13 with TLC's counts.

| Model | Generated / distinct / depth |
| --- | --- |
| `CountKey`, `CountCall`, `CountFollow`: a count at a key of a function | 4/2/2 |
| `CountEach`, `CountField`: counts at every key, a count in a record field | 3/2/2 |
| `ReadDomain`, `ReadLast`, `ReadEnd`: `\in DOMAIN a` and `a[Len(a)]` on a growing log | 3/2/2 |

- On `ReadLast` and `ReadEnd` the trace shows the second trip as the cycle, where TLC shows the first. Both are valid.
- `CappedKey`, `CrossedKeys`, `NamedKey` and `CappedLast` still stop. TLC and v0.4.0 report a cycle there that does not exist. `FewKeys`, without a `VIEW`, exits 0 with 51/41/11 on every engine.
- Test: `view_liveness::hidden_counts_at_a_key_repeat_only_where_nothing_reads_their_size`.
- I compared the proof with an independent simulation of 400 trips on random models: 6000 on `interp` and 600 on `jit`, with no false cycle and no fault. v0.4.0 reports 15 false cycles in 1200 such models. This ran on a build just before a last readability change to `shift.rs`, not on the final commit.

# Left open

## Lost answers

No row is accepted. Each needs a fix or the owner's approval by name. In all rows with `VIEW` the hidden value grows without end. "3/2" is generated/distinct.

| Model | TLC | v0.4.0 | This branch |
| --- | --- | --- | --- |
| `VIEW`, guard `n \in Nat` | 13, 3/2 | 13, 3/2 on `interp`, `jit`, `auto` | stop |
| `VIEW`, guard `n >= 0` | 13, 3/2 | same | stop |
| `VIEW`, `n' \in {n + 1}` | 13, 3/2 | same | stop |
| `VIEW`, guard `n % 2 = 0` that always holds, with `n' = n + 2` | 13, 3/2 | same | stop |
| `VIEW`, `m' = m + n` | 13, 3/2 | same | stop |
| `VIEW`, `n' = 2 * n + 1` | 13, 3/2 | same | stop (on `interp` with an integer outside the signed 64-bit range) |
| `VIEW`, a counter in a record inside a function, `![1].t = @ + 1` | 13, 3/2 | same | stop |
| `VIEW`, `[n EXCEPT ![m] = @ + 1]`, where the key is a variable | 13, 3/2 | same | stop |
| Forced `jit`, an action leaves a variable unassigned. No `VIEW`, older than this branch, and the tests `composition` and `pruned_encoding` require the stop | 75, 3/2 | `jit`: the error, as TLC | `jit`: stop, `missing unassigned successor evidence`. `auto` and `interp` answer |
| Forced `jit` on `OpenIntLimit` without `--no-auto-widen`. Another session is restoring it | 12, 51/51/51 | 12 | `jit`: stop, `a value left the JIT runner's encoding`. `auto` answers |
| `check::a_model_value_key_on_an_initial_tuple_is_tlcs_error`. Being fixed elsewhere | 75 | 75 | `auto` stops |
| `check::random_walks_check_several_temporal_properties`. Being fixed elsewhere | not run by me | 0 | `auto` stops |
| `ViewPass`, `ViewMixedAtoms`, `ViewMixedAtomsRecurring`. TLC is **wrong**, and the brief requires the stop | 0 with 3/2, 2/1, 2/1 | the same wrong 0 | stop |

Smaller differences from the earlier sessions: TLC's warning 2279 is missing, and the overflow message does not name the variable. `results/tlc-suite/baseline.tsv` still lists `MCDistributedReplicatedLog`, which now answers.

## Checks that did not run on `2928a673`

| Check | State |
| --- | --- |
| `soundness_audit`: `symmetry_liveness`, `intern_order` | complete on `9626c70d` (7 and 18 pass), stopped part way on the final commit with no failure |
| `soundness_audit`: `trace_rebuild`, `tableau_constants` | not run. Two tests of `trace_rebuild` pass on `682b93c8` |
| root `v050_boundary_parity`, `everystate_cli_parity`, `nested_temporal`, `claim_decode_and_view_replay`, `tlc_ints`, `upgrade`, `widen` | not run in this session |
| `tier0::a_search_past_the_memory_it_may_hold_stops_with_a_report` | not run |
| root `tool_frames`, `view_identity`, `tlc` | run on `9626c70d` only, see below. 15 tests of `view_identity` and 16 of `tlc` never ran |
| root `check`, filters `view`, `liveness`, `symmetry`, `temporal` | four of the twelve open tests pass on `682b93c8`, the rest did not run |
| `crates/host`, `auto` | three of 7 tests did not finish: `zero_threads_run_one_worker`, `symmetry_keeps_its_counts_past_the_budget` (stopped after 17 minutes), `violations_past_the_spill_point_match_the_fixed_table` |
| clippy for `xtask` and `xtask/fetch-corpus`, and the rest of the workspace | clean on `9626c70d`, not repeated |
| `upgrade::release_without_a_working_binary_is_refused`, `perf_interp_scaling::workers_stop_a_temporal_check_at_the_first_failure` (flaky) | not run |
| Everything that needs a GPU, `native_package`, `rustc_package`, the unfiltered `soundness_audit`, the corpus comparison, differential fuzzing, benchmarks | not run, not planned here |

## `results/release-inventory.json`

Besides the list further down it needs these new tests:

- `soundness_audit`: `view_liveness::an_entry_past_the_shared_prefix_is_the_same_on_every_trip` and `view_liveness::hidden_counts_at_a_key_repeat_only_where_nothing_reads_their_size`
- `warpspec-interp`: `a_trip_moves_the_value_at_each_key_by_an_amount_of_its_own` and `a_prefix_has_ended_once_it_ends_in_the_last_entry_put_behind_it`

# Checks that ran

| Check on `2928a673`, the final commit | Result |
| --- | --- |
| fmt: root, `crates/host` | clean |
| clippy `-D warnings`, all targets: `warpspec-interp`, `warpspec`, `crates/host` | clean |
| `cargo xtask check-arch`, `cargo xtask check-internal-ids` | clean |
| `warpspec-interp`, all 624 tests | pass |
| `crates/host` | 320 pass, none failed, 3 not finished (above) |
| `soundness_audit` `view_liveness` and `view`, 21 tests with `rustc` rows | pass |
| `view_identity::jit::repeats_before_a_failure`, run alone | pass |
| `xtask` `trace_validate`, the 33 ignored tests that need TLC, with this build as the binary | pass |

| Check on `9626c70d` | Result |
| --- | --- |
| fmt and clippy `-D warnings`, all targets: workspace, `xtask`, `xtask/fetch-corpus`, `crates/host` | clean |
| `xtask` | unit tests: 521 pass, 4 ignored. Integration: 204 pass, and the 33 above are ignored by default |
| root `tool_frames`, 72 tests | pass |
| root `view_identity` | 29 pass, 15 not run. `jit::repeats_before_a_failure` failed for lack of free memory while other suites ran, and passes alone (above) |
| root `tlc` | 110 of 126 pass, 16 not run |
| `soundness_audit` `intern_order` (18) and `symmetry_liveness` (7) | pass |
| Every `VIEW` model with a temporal property in `specs/`, `tests/` and `MCDistributedReplicatedLog`, against v0.4.0 | the only v0.4.0 answers missing are the three wrong ones above. Ten models v0.4.0 stopped on now give TLC's answer. `EWD998ChanID` was not compared |

`review::promotion_deadline_bounds_large_set_construction` failed once on `9626c70d` under load. It measures time, and passes alone.

**This VM:** 4 CPUs, 16 GB, rustc 1.100.1, TLC built from `faafd175` with Java 21, the pinned CommunityModules jar, v0.4.0 from the release, `corpus/examples` at `286420be1`. The cold `cargo check --locked -p warpspec --tests` took 62 s.

---

The rest is the report of the second and the first session, without their work lists.

# Checks of the second session, on older commits

"Copy" means a checkout of `2f6f1b44` in which the root tests had the backend `"rustc"` replaced by `"jit"`, so that they finish in reasonable time. Nothing of that was committed. Each test ran in its own process.

| Check | On commit | Result |
| --- | --- | --- |
| fmt (root, `xtask`, `crates/host`), `check-arch`, `check-internal-ids` | `def40d09` | clean |
| clippy `-D warnings`, all targets: workspace, `xtask` | `def40d09` | clean |
| clippy `-D warnings`, all targets: `crates/host` | `2f6f1b44` | clean (failed before it: a match in a host test lacked the new case) |
| `warpspec-abi --features wire`, `warpspec-tableau`, `warpspec-tlc-value`, lib and integration | `2f6f1b44` | all pass (168, 49, 202) |
| `warpspec-interp`, lib and integration | `66e7e285` | all pass but one timing test, below |
| `crates/host` | `2f6f1b44` | 293 pass, none failed, then stopped. Complete: the unit tests (230), `auto`, `chaos`, `checkpoint`, `fp128`, `model_abi`, `perf_worker_liveness`, `spill`. `stops` was under way |
| `xtask` | `682b93c8` | 573 pass, 4 ignored, then stopped. 521 unit tests and three of the integration targets are complete |
| `tier0_io` 16/16, `tier0_liveness` 7/7, `everystate_cli_parity` 12/12, 28 tests of `tier0`, with `rustc` rows | `2f6f1b44` | all pass |
| root `check`, 227 tests | copy | 225 pass, the two known failures below remain |
| root `check`, filters `view liveness symmetry temporal`, 31 tests, with `rustc` rows | `682b93c8` | 18 pass, 1 known failure, 12 not finished |
| root suites, listed below | copy | all pass |
| `soundness_audit`, 34 complete modules, listed below | copy | all pass |
| `soundness_audit::trace_rebuild` | copy | 37 of 39 pass, two unconfirmed |
| `soundness_audit::intern_order` 18/18, with `rustc` rows | `4884b20e` | all pass |
| `soundness_audit::view_liveness` 17/17 with `rustc` rows | `98eb5b38` | all pass |
| `soundness_audit::symmetry_liveness` 8/8 with `rustc` rows | `d228ac37` | all pass |

**Root suites that pass on the copy:** `alias`, `claim_decode_and_view_replay`, `compiled_admission`, `compiled_stop`, `cross_product`, `device_result`, `dispatch_faults`, `dispatch_soundness`, `eval_errors`, `finalize_fixtures`, `forced_backends`, `fv_parallel_interp_liveness`, `generate_mode`, `invariant_startup`, `live_spill`, `metamorphic`, `nested_temporal`, `parity_modes_and_determinism`, `pre_freeze_soundness`, `print_order`, `protocol_models`, `schema`, `sparse_limits`, `symmetry`, `symmetry_generated`, and 40 of 41 in `tier0`.

**`soundness_audit` modules that pass on the copy:** `after_run`, `cbor`, `effect_order`, `evaluation_order` (212), `fuzztla`, `interacting_failures`, `intern_order`, `invariant_replay`, `lasso_recovery`, `lazy_fingerprint`, `lazy_state_text`, `liveness_after_stop`, `liveness_atoms`, `liveness_schedule`, `made_strings`, `print_order`, `property_instances`, `property_names`, `record_order`, `replay_raise`, `runtime_effects`, `skipped_liveness`, `sorted_domains`, `speculative`, `startup_effects`, `symmetry_liveness`, `symmetry_sets`, `symmetry_storage`, `tableau_constants`, `temporal_shape`, `tool_answers`, `value_order`, `view`, `view_liveness`, `view_symmetry_cmp`.

**Tests that failed on the copy** were run again from the committed files and passed there, as they need a real `rustc` runner or two rows then share a directory. `tableau_constants::identity_view_tests_each_regenerated_successor_as_tlc_does` was a real failure. `66e7e285` fixes it, and it passes on `682b93c8` with the `rustc` row. So does `check::view_edges_witness_order_and_subscripts_match_tlc`.

**Unconfirmed:**

- `trace_rebuild::continue_checks_every_trace_tlc_recovers_past_a_pruned_state`: on the copy it found no `rustc` runner. Its rerun was stopped after 5 minutes without a result.
- `trace_rebuild::max_set_size_bounds_the_trace_s_recovery`: on the copy it failed at the assertion at line 114, where a dump file must not exist. I think the second `jit` row met the file the first one wrote, as the name holds the backend. The printed text was as expected. The rerun was stopped after 100 seconds.
- `xtask`'s `both_adapters_classify_real_backend_and_finalizer_refusals` printed `FAILED` just as I killed every `warpspec` process. That proves nothing either way.
- `promotion_deadline_bounds_large_set_construction` allows a 5 ms budget to overrun only so far, and took 123 to 142 ms on a machine with a load of 8 to 10. Alone but still under load it passed once and failed twice. The changes here do not touch what it measures.

**Known failures, not caused here:** `check::a_model_value_key_on_an_initial_tuple_is_tlcs_error` and `check::random_walks_check_several_temporal_properties`. The task says they are being fixed elsewhere. The earlier session also names `upgrade::release_without_a_working_binary_is_refused` and the flaky `perf_interp_scaling::workers_stop_a_temporal_check_at_the_first_failure`. I did not run those two.

**The 12 `check` tests not finished on `682b93c8`:** `cpu_backends_agree_on_liveness` (stopped after 7 minutes), `symmetry_copies_of_visited_states_pass_unchecked_after_a_spill`, `symmetry_keeps_inits_first_state_of_an_orbit_on_any_thread_count`, `symmetry_nested_values_and_liveness_match_tlc`, `symmetry_over_sparse_sets_and_wide_sequences_matches_tlc`, `two_frontier_states_with_a_shared_view_fail_as_tlc`, `two_frontier_states_with_a_shared_view_match_tlc`, `view_collapses_states_with_one_view`, `view_error_on_an_initial_state_exits_75`, `view_liveness_finds_tlcs_counterexample`, `view_liveness_runs_on_every_cpu_backend`, `view_specs_match_tlc_on_every_backend`. They pass on the copy.

**Not run, and not planned:** anything that needs a GPU (`cuda_package`, `cuda_matrix`, `metal_package`, `metal_matrix` and the device rows), `native_package`, `rustc_package`, the other `soundness_audit` modules (the unfiltered run is forbidden), the other root suites, tests that read `corpus/`, the corpus comparison, fuzzing and benchmarks.

# What the code does not show

- **Setup.** `export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=3 CUDA_VISIBLE_DEVICES= WARPSPEC_NO_GPU=1`. `tools/` needs `tla2tools.jar` and `CommunityModules-deps.jar` (ignored by Git). The v0.4.0 binary comes from this repository's release. Scratch files, probe scripts and comparison binaries were in this VM only and are not needed for the remaining steps.
- **Unset `JAVA_TOOL_OPTIONS` and `_JAVA_OPTIONS`** for the `xtask` tests. This VM sets them, and three `tlc_cache` tests then fail.
- **`warpspec-abi`'s claim tests** need `--features wire`.
- **If every `rustc` row fails, look at `/dev/null` first.** In this VM it had become a regular file, and restoring the device fixed them all. The cause is not known.
- **Each `rustc` row builds the runtime for 20 seconds to some minutes.** `cross_product::sparse_on_rustc` took 455 s. In `crates/host`, `symmetry_keeps_its_counts_past_the_budget` took half an hour in a debug build. Run one process per test, two or three at a time.
- **TLC under `VIEW`** closes a cycle in the view only. WarpSpec needs a repeated state or the proof in `crates/interp/src/live/shift.rs`.
- **`-lncheck off` always runs on the interpreter.** Compiled engines have no such mode.
- **TLC's `PrintT` sorts records it reaches for good**, as its set copy returns the set itself.
- **`SYMMETRY` with a temporal property and listed history** stays refused on the compiled engines. `auto` answers through the interpreter.
- **`TLCGet("level")` in a `VIEW` with a temporal property** is refused here and in v0.4.0, though TLC answers. Likewise `IOExec` in Init or Next. Neither is a loss.

# What changed in the second session

The branch started at `0fa0f783`, the last commit of `cloud/default-losses`, which gained nothing since.

| Commit | What it does |
| --- | --- |
| `99b90656` | item 2: a hidden counter that grows is reported (`CountedLogs`) |
| `98eb5b38` | item 3: forced `jit` and `rustc` follow a growing cycle of views |
| `d228ac37` | item 1: a soundness bug in `-lncheck off`, and a lost answer next to it |
| `86439471` | the exception to `-lncheck off` in `AGENTS.md` |
| `b578d26c` | a print leaves the members of a set sorted, as in TLC |
| `4884b20e`, `def40d09` | `IOExec(..) = [..]` answers again |
| `2f6f1b44`, `c9ea3c1c` | two tests brought up to date |
| `66e7e285` | `ffabdf15` no longer refuses a path that merges nothing |
| `682b93c8` | the changelog names the exception to the refusal of `VIEW` with `SYMMETRY` |

# Item 1: `-lncheck off` with `VIEW` and `SYMMETRY`

Your example is right: exit 0, 7 generated, 4 distinct, depth 4 in TLC, v0.4.0 and here. I ran ten properties with and without the `VIEW`, on `interp`, `jit` and `auto`: violated Init and action properties, an action property that raises, asymmetric ones, and temporal ones. Exit, counts, depth, trace and error equal TLC's in every row but `NoB` below.

**Action properties have no soundness problem of their own.** Under both options they are checked on the states TLC keeps, which the documentation already states as the user's claim, the same as for an invariant. They stay answered.

**The commit had a soundness bug elsewhere.** A temporal property can have a safety part, such as `~<>P` beside `<>[]Q`. TLC checks that part during the search, so `-lncheck off` still gives a verdict on it. The commit also moved `SYMMETRY` *alone* with `-lncheck off` from the full graph to the reduced one. For a part that names one of the symmetric values:

| `-lncheck off`, `SYMMETRY` alone | TLC | TLC without `SYMMETRY` | v0.4.0 (`jit`, `auto`) | `0fa0f783` | Now |
| --- | --- | --- | --- | --- | --- |
| `BB`: never `x = {b}` and later `y = {b}` | passes, 6/3, **wrong** | 12 | 12, 6/3 | **passed, wrong** | 12, 6/3 |
| `NoB`: never `x = {b}` and later `y = {a}` | 12, **wrong** | passes, 10/7 | 0, 6/3 | stopped | 0, 6/3 |

With the `VIEW` too, `BB` also passed wrongly. It and `NoB` now stop there, and nothing else does: dropping the `SYMMETRY` beside a `VIEW` does not give the full graph.

**The same loss existed without `-lncheck off`.** v0.4.0's `jit` and `auto` answer such a violation (12, 6/3, depth 3, a path through `{b}`). This branch stopped, on every engine. Now `interp`, `jit`, `rustc` and `auto` give v0.4.0's answer and trace, in exact, `--spill` and `--compact`, with `ALIAS` and `POSTCONDITION`. The compiled engines claim the path and the interpreter verifies it.

Tests: `a_safety_part_under_symmetry_is_checked_on_every_state` (new) and `lncheck_off_answers_temporal_properties_under_symmetry_and_view`. The old binary fails both, as the table shows. TLC's two wrong answers are recorded as `MissedPath` and `SpuriousPath`.

# The three smaller commits

Each was run on TLC, v0.4.0, a build from just before the commit, and now.

| Commit | What it does | Proof |
| --- | --- | --- |
| `0932bed0` | When the trace of a violation under a `VIEW` is recovered, states are compared by value. They were compared by form, and `{a} \cup {b}` held unlisted differed from the same set listed. | `HiddenCount` with model values: TLC and v0.4.0 12, 5/5, three states. Before: stop. Now: TLC's answer on `interp` and `jit`. With `{1, 2, 3}` and strings it always answered. |
| `ffabdf15` | Under a `VIEW`, a path to a violated safety part must really violate the property, or the check stops. | `CrossedPath`: TLC exits 12 with a path that violates nothing. Without the `VIEW` TLC finds no such path (7/5). v0.4.0 stops. Before: TLC's wrong 12. Now: stop. The neighbor `RealPath` gives TLC's 12, 5/3 and trace. **It stopped too much, and I narrowed it**, see below. |
| `47cdbe7c` | One test only. A forced `jit` or `rustc` must stop on `OpenIntLimit` under `--no-auto-widen`, and no longer without the flag. | See open problems: without the flag v0.4.0's forced `jit` answers, and this branch still stops. |

**The fault in `ffabdf15`.** It broke a test that the branch passed before, `identity_view_preserves_the_first_safety_trace_and_checks_representation`, and its author did not report that. With `VIEW` equal to the state, `x = {2}`, `x' = 2..2` and `[][](ToString(x) = "{2}")`, TLC exits 12 with 2/1 and one state. The branch gave that answer before `ffabdf15` and stopped after it (v0.4.0 refuses). The `VIEW` merges nothing there, only the written form of the value differs. `66e7e285` now keeps TLC's path if every state merged into it equals the one kept. `CrossedPath` still stops.

# Item 2: `CountedLogs`

Exit 13, 3 generated, 2 distinct, depth 2, as TLC, on every engine. The rule in `shift.rs` now also covers integers: each trip moves each number by an amount of its own, and nothing that Next or the property reads may depend on the number itself, only on differences that the trips leave alone. A cap, a comparison with a fixed number and `%` on the counter still stop, as TLC's answer is wrong there.

Comparisons the proof allows: two counters with the same step (`n - m < 200`, `n = m`), a counter that gains one per trip and the length of a log that gains one entry, and `2 * n` with an `m` that moves twice as fast. Two that move by different amounts may pass each other on a later trip, so comparing them stops.

An overflow of TLC's 32-bit integers on a later trip does not matter. Neither checker runs that trip: both report the first one, and the behavior is one of the model, whose integers have no end. Only the proof's own arithmetic must fit, and if it does not, the check stops.

Neighbors that still stop, each in `a_hidden_count_repeats_only_where_nothing_reads_its_size`: a guard `n < 200`, an atom `n > 200`, `n % 2`, and two counters with different steps that are compared.

# Item 3: forced `jit`

`GrowingLogs` and `CountedLogs` answer 13, 3/2, depth 2 with the interpreter's trace, in exact, `--spill` and `--no-trace`, and on `rustc`. There is no second proof. The compiled replay reports the trip it found, and the interpreter walks it, asks `shift.rs` and verifies the trace. A wrong claim is a fault, not an answer. `CappedLogs`, `AskedLogs`, `PrunedLogs` and the capped counters stay stops on `jit`.

**`--compact`:** v0.4.0 and this branch both refuse it for liveness under any `VIEW`, with the same message, so there is nothing to restore.

`ViewPrunedInitAct` was an expected stop on the compiled engines in `a_view_lasso_replays_through_states_the_constraints_prune`. TLC and v0.4.0 answer it (13, 4/2/2), and now so does `jit`, so I changed the expectation.

# `IOExec(..) = [..]`

**There was such a form, and it is restored: a single result.** All `IOExec`, `Serialize` and `Deserialize` results share one Java array of field names. TLC's first sort orders it with that result's values, which is right. Only other results end up with their values under the wrong names. So with `stderr` named first:

| Form | TLC | v0.4.0 | Before | Now |
| --- | --- | --- | --- | --- |
| `ASSUME IOExec(c) = [..]`, either side, also in a set, tuple, `LET`, `\in` or function | 0, 2/1 | same | stop | 0, 2/1 |
| `ASSUME IOExec(c).exitValue = 4`, then `ASSUME IOExec(c) = [..]` | 0, 2/1 | same | stop | 0, 2/1 |
| `ASSUME IOExec(c) = [..]` twice | 10 | 0 | stop | stop |
| `ASSUME IOExec(c) = [..]`, then `IOExec(d).exitValue = 5` | 10 | 0 | stop | stop |
| `ASSUME IOExec(c) = IOExec(c)` | 10 | 0 | stop | stop |

Your second example is in the group that stays a stop. About 110 forms over four orders of the names were compared.

`b578d26c` came out of this. In TLC, `PrintT({r})` sorts the record `r` itself, so a later `ToString(r)` prints it sorted. This branch printed the written order, for any record. 25 forms now print as TLC.

# Decisions

- **One expected stop became an answer** in the interpreter's `view_aliases_preserve_temporal_atoms_and_close_at_a_concrete_entry`: `ViewLive` with `n' = n + 1`. TLC and v0.4.0 answer 13, 3/2, and so do we since item 2. The test now asserts the cycle, and a new case where TLC's cycle is false (`<>(n >= 5)`) stays a stop.
- **One expected stop became an answer** in `check::view_edges_witness_order_and_subscripts_match_tlc`: forced `jit` and `rustc` on `ViewLiveFail` stopped there, as their replay was one trip long. Item 3 makes them answer 13, 3/2 with the interpreter's cycle. The test now requires it of every engine.
- **Two expected stops became answers** in `records_sharing_their_names_stop_only_where_tlc_sorts_them`: `r = r` and `PrintT({r})` for a single `IOExec` result. TLC answers both. Five cases with two results replace them as stops.
- **`BB` and `NoB` with both `VIEW` and `SYMMETRY` stop.** TLC's answers are wrong, and v0.4.0 refused them.
- **Claim version is now 11**, since a lasso carries the trip through the views.

# Open problems of the second session

- **Forced `--cpu-backend jit` on `OpenIntLimit` without `--no-auto-widen`** stops here. v0.4.0 searched again with more room and gave TLC's answer (12, 51/51/51). `auto` answers. The task says another session is restoring that, and `47cdbe7c` only stops this branch's test from demanding the stop.
- **Hidden counters in other forms** stop although TLC and v0.4.0 are right: a guard `n \in Nat`, `n' \in {n + 1}`, a guard with `%` that always holds, `m' = m + n`, `n' = 2 * n + 1`, and counters inside a function or record. The brief asked for a narrow rule. The owner has to approve these or ask for more.
- **`/dev/null` in this VM was replaced by a regular file** during the run, which made every `rustc` row fail. I restored it and it stayed a device. The cause is not known. A WarpSpec output written to `/dev/null` by a rename is possible, but I have no evidence for it.
- From the earlier session and unchanged: two root tests fail that v0.4.0 answered (`check::a_model_value_key_on_an_initial_tuple_is_tlcs_error`, `check::random_walks_check_several_temporal_properties`), TLC's warning 2279 is not printed, an overflow message no longer names the variable, and `results/tlc-suite/baseline.tsv` lists `MCDistributedReplicatedLog` as unsupported.

# What `results/release-inventory.json` needs

A refresh on each platform (`docs/releasing.md`). New tests since the earlier report:

- root `everystate_cli_parity`: `lncheck_off_answers_temporal_properties_under_symmetry_and_view`
- `soundness_audit`: `symmetry_liveness::a_safety_part_under_symmetry_is_checked_on_every_state`, `intern_order::a_print_leaves_the_members_of_a_set_sorted`, `view::a_trace_through_unlisted_sets_is_recovered_under_a_view`, `view_liveness::a_hidden_count_repeats_only_where_nothing_reads_its_size`, `view_liveness::a_path_of_views_that_violates_nothing_is_no_counterexample`
- `warpspec-abi`: `a_walk_of_views_gives_whole_turns_and_its_arrival`. `warpspec-interp`: `a_trip_moves_each_integer_by_an_amount_of_its_own`, `a_claimed_walk_of_views_closes_only_where_a_later_turn_repeats`. `warpspec-host`: `a_walk_shares_a_path_state_among_consecutive_nodes_of_a_view`

I did not edit it.

# Result (first session, at `0fa0f783`)

All four lost behaviors are back, and so is `MCDistributedReplicatedLog`. `ViewPass`, `ViewMixedAtoms` and `ViewMixedAtomsRecurring` still stop. TLC and v0.4.0 pass all three without grounds: `ViewPass` has a violation, and in the other two the property has no value in a state the view hides.

| Commit | What it does |
| --- | --- |
| `776bee98` | `warpspec tlc -metadir DIR` alone and `-lncheck off` answer |
| `d6d8455e` | `CSVRead` (and `IOExec` results) stop only where TLC sorts a shared row |
| `5e91914d` | a proven bound keeps its room under `--no-auto-widen` and the capacity flags |
| `91f62232` | a test for that: its bound had become proven, so it no longer overflowed |
| `332a2591`, `daa7696c` | a search that passes `--slots` finishes its level first |
| `11508bd7` | one type annotation, without which the xtask tests do not compile on rustc 1.100.1 |
| `cb2e61bf` | the release record no longer accepts the loss of `MCDistributedReplicatedLog` |
| `32a64d59` | the interpreter reports a cycle of views that grows for ever |
| `6349b1f7` | a test for the proven bound: `PrunedTruncatedWide` now answers as TLC does in every mode |

# Decisions (first session, at `0fa0f783`)

**Options of `warpspec tlc`.** `-metadir` alone is accepted silently and creates no directory. `-lncheck off` skips the temporal part and keeps Init and action properties. Three combinations stay refused:

- `VIEW` with `SYMMETRY` and a temporal property, even with `-lncheck off`. v0.4.0's interpreter answered it (12 generated, 3 distinct), but `AGENTS.md` demands the refusal. **This one needs the owner's word if it counts as a loss.**
- `-dfid` with liveness, as TLC refuses it.
- `-continue -lncheck off` with a temporal property, as in v0.4.0. TLC answers it.

**`CSVRead`.** In about 70 probes every answer equals TLC's, and every stop is a case v0.4.0 got wrong.

**`--no-auto-widen`.** A selected capacity limits open bounds only. A value past an open bound stops a compiled run, and `auto` then takes the interpreter's answer.

**`--slots`.** In v0.4.0 the number counted physical table slots, and a full table still finished its level, so a failure in that level was reported. This branch counted states and stopped at state N+1. Now the number counts the states kept: over the whole search, per level with `--compact`, and per state's successors with `--compact --spill`. It is settled at the end of the level. A failure in the level is TLC's first, with TLC's totals. Without one, the check stops with `table full` and no answer. One level can therefore use memory past N. This is documented.

**Tests whose expectation changed.** `a_full_table_ends_the_search_before_a_later_deadlock` in `crates/host/tests/stops.rs` asserted the lost behavior. It has v0.4.0's name and answer again (`deadlock_outranks_a_full_table_in_the_same_level`), now on exact, `--compact` and `--spill` with 1 and 4 threads, and still asserts the stop without a deadlock. The `--slots` tests in `tests/check.rs` and in the `full_table`, `fixed_table` and `init_order` modules changed the same way, to TLC's answers. `unbounded_sequences_under_a_view_require_concrete_closure` asserted the stop on `MCDistributedReplicatedLog`. `logs_that_grow_behind_a_view_violate_as_tlc_reports` replaces it, and `a_growing_log_repeats_only_where_nothing_reads_its_length` protects the stop.

**Release record.** `73656c6d` listed the stop on `MCDistributedReplicatedLog` as a reviewed refusal. With the answer back, that entry would hide a new loss, and it was the only one. The list and its five tests are gone. `a_refusal_in_place_of_a_growing_views_lasso_is_a_lost_answer` now requires that loss to fail.

# Liveness under VIEW (first session, at `0fa0f783`)

**What TLC does.** `LiveCheck` stores one node per view and tableau node, and evaluates the predicates on the state that found it. `LiveWorker.printTrace` rebuilds the prefix by running Init and Next and taking the first state with the wanted view fingerprint. It walks the cycle once the same way and prints “Back to state N” when the view repeats. The assertion that the real states match is turned off under `VIEW` (tlaplus#1045). So TLC's cycle closes in the view only.

**When that is right.** When the states a view merges agree on every temporal predicate and can take the same steps. It is wrong when merged states differ in what they can do next, for example when a guard reads something the view hides.

**The refusals.** Two rules stop a check:

- No violation found: every merged state that stays in a check must agree with the state kept for its view on all temporal predicates (`ViewAgreement` in `crates/tableau/src/product.rs`).
- Violation found: the cycle must return to a state it visited, within 64 trips (`replay_view`).

| Spec | TLC with VIEW | TLC without VIEW | Can the answer be proven? |
| --- | --- | --- | --- |
| `ViewPass` | passes, 3/2 | violated, exit 13 | No, it is wrong. x goes 0, 1, 2 and stays at 2. `x % 2` merges 0 and 2, and `x = 0` holds in only one of them. |
| `ViewMixedAtoms` | passes, 2/1 | exit 255, division by zero at x = 1 | No. The predicate has no value in a state the view hides. |
| `ViewMixedAtomsRecurring` | passes, 2/1 | exit 255, the same | No, for the same reason. |
| `MCDistributedReplicatedLog` | InSync violated, 271/37, depth 4 | infinite | Yes, by the rule below. |

For the first three the missing piece is a proof that merged states agree on the temporal predicates. There is none, because they do not agree. So they keep stopping, and v0.4.0's answers to them were not correct ones.

**The new rule** (`crates/interp/src/live/shift.rs`). A trip that returns to the same view is accepted without a repeated state when all of these hold:

1. The trip only put the same entries behind one prefix that all the logs it changed share.
2. No CONSTRAINT or ACTION_CONSTRAINT is active, since TLC's replay ignores them.
3. Next's actions and every atom of the checks are proven not to depend on that prefix. `Len(a) < Len(b)`, `Len(a) - Len(b)`, `SubSeq(a, Len(b) + 1, Len(a))`, `IsPrefix(a, b)` and appends qualify. `Len(a) < 300`, `a = <<>>`, `DOMAIN a` and anything unknown do not.

By induction the same trip then follows for ever with the same predicates, so the violation is real. The trace is the first trip, as TLC prints it.

**Neighbours**, each run on TLC. All of them exit 13 there with 3 generated, 2 distinct, depth 2:

| Spec | WarpSpec | Why |
| --- | --- | --- |
| `GrowingLogs`: a leader appends, a follower copies | 13, 3/2/2, TLC's trace | nothing reads the length |
| `CappedLogs`: the leader stops at 200 entries | stops | TLC is wrong. With a cap of 5 and no VIEW, TLC itself passes: 11/11/11 |
| `AskedLogs`: the property asks for more than 200 entries | stops | TLC is wrong, the logs pass 200 and stay there |
| `PrunedLogs`: a CONSTRAINT keeps the logs under 200 | stops | the replay leaves the constrained graph |
| `CountedLogs`: another variable counts | stops | not proven, see open problems |

Eleven more variants that measure the prefix indirectly (a recursive sum, `%`, `DOMAIN`, `Cardinality`, a LET, an operator) give no violation either, and five harmless ones are answered.

# Comparison (first session, at `0fa0f783`)

Numbers are generated/distinct/depth.

| Model | TLC | v0.4.0 | Before | Now |
| --- | --- | --- | --- | --- |
| `MCDistributedReplicatedLog`, `interp` and `auto` | 13 InSync, 271/37/4 | same | stop | 13 InSync, 271/37/4, v0.4.0's trace |
| bound 0..100, `--no-auto-widen` (also `--compact`, `--int-bits 5`) | 0, 102/101/101 | same | stop | same |
| `SparseOverflowBounded`, `--no-auto-widen` | 131072/131072/18 | same | stop | same |
| `PrunedTruncatedWide`, `--no-auto-widen` | 0, 2/1 | stop | stop | 0, 2/1 |
| `LaterSpan`, 2 slots (exact, `--compact 4096`, with `--spill`) and 4 slots (exact), `jit` and `auto` | violation | same | `table_full` | same |
| `FullInitPruned`, 2 slots (exact, `--compact 4096`), `jit` and `auto` | violation | same | `table_full` | same |

TLC reports another cycle of `MCDistributedReplicatedLog` on each run, as its fingerprint seed is random. The trace is checked as a real witness in the test. TLC names both properties as violated, WarpSpec names `InSync` as v0.4.0 did.

All 32 rows for small `--slots` (`LaterSpan`, `FullInitPruned`, `FullSpan`, `LaterKept` over storage modes and backends) equal v0.4.0. Five more cases that v0.4.0 stopped on now give TLC's answer.

# Tests of v0.4.0 listed for this session (first session, at `0fa0f783`)

| Test | State |
| --- | --- |
| `java_fixtures_reach_tlcs_exit_code_under_auto` | restored in `d6d8455e`. Its extra check on `StartupEffects` (tier 0 declined or speculative) is about a probe that no longer exists |
| `lncheck_off_skips_temporal_liveness_and_preserves_init_and_action_properties` | restored in `776bee98` |
| `each_cause_widens_its_own_flag_to_its_limit` | `an_open_bound_has_the_room_of_its_own_flag` and `a_proven_bound_keeps_its_room_under_every_selected_limit` in `tests/widen.rs` fail if it breaks |

# Checks (first session, at `0fa0f783`)

Run on `32a64d59`. The last commit changes one test, which was run on it, as were clippy, fmt and both `xtask` checks.

| Check | Result |
| --- | --- |
| `cargo fmt --all -- --check`, also in `xtask` and `crates/host` | clean |
| clippy with `-D warnings`: workspace, `xtask`, `crates/host`, all targets | clean |
| `cargo xtask check-arch`, `cargo xtask check-internal-ids` | clean |
| `--lib` and integration tests of `abi`, `sema`, `tlc-value`, `tableau`, `interp`, `gen` | all pass |
| `crates/host`, all tests | all pass, `stops` after the corrected expectation described above |
| `xtask`, all tests | pass. Three `tlc_cache` tests need `JAVA_TOOL_OPTIONS` and `_JAVA_OPTIONS` unset, which this VM sets, and one needs to run through `cargo test` |
| root suites | pass but for the four tests below |
| `soundness_audit`, 49 filters that the changes reach | all pass |

**Root tests that fail.** All four fail on the starting commit `7e32ce30` too:

- `check::a_model_value_key_on_an_initial_tuple_is_tlcs_error`: default `auto` stops. v0.4.0 answers as TLC (exit 75).
- `check::random_walks_check_several_temporal_properties`: default `auto` stops on `--simulate` with several temporal properties. v0.4.0 exits 0.
- `upgrade::release_without_a_working_binary_is_refused`: the refusal has another message than the test wants.
- `perf_interp_scaling::workers_stop_a_temporal_check_at_the_first_failure`: fails now and then, when too few workers join in time.

**The first two are lost answers of v0.4.0 that were not on my list.** I left them alone.

**How the root suites ran.** In the root test files I replaced the backend `"rustc"` with `"jit"` for the run, since each rustc row builds the runtime for minutes and the task asks for `interp`, `jit` and `auto` only. Nothing of that is committed. Tests that break when `jit` runs twice were rerun from the committed files and pass.

**Not run.**

- The rustc rows of the root suites and `soundness_audit`. The change in `crates/host` also serves that backend, and there it is tested only by the tests of `crates/host`.
- `cuda_package`, `cuda_matrix`, `metal_package`, `metal_matrix`, `native_package` and `rustc_package`, and everything else that needs a GPU.
- The other `soundness_audit` modules, the corpus comparison, fuzzing and the benchmarks.

# Open problems (first session, at `0fa0f783`)

Two losses against v0.4.0 remain in what I worked on. The owner has to approve them or ask to restore them:

- **Forced `--cpu-backend jit` stops on a growing cycle of views.** The compiled replay has no such proof. `auto` answers through the interpreter. v0.4.0's forced JIT answered `GrowingLogs` as TLC does, and also gave the wrong answer on `CappedLogs`. On `MCDistributedReplicatedLog` it timed out.
- **A hidden counter that grows** (`CountedLogs`) stops on every backend. v0.4.0 answered it, here rightly. The rule covers logs only, as the task asked for the narrowest one. It could be extended to an integer that each trip raises by the same amount and that nothing compares with a fixed number.

The rest:

- `VIEW` with `SYMMETRY` under `-lncheck off`, as above.
- `IOExec(..) = [..]` still stops when `stderr` was named before `exitValue` in the module. It did so at the start of this branch. TLC and v0.4.0 answer it.
- TLC's warning 2279 (liveness under SYMMETRY) is not printed. This is older than this task.
- An overflow message at run time no longer names the variable and its limit. This is older than this task too.
- `results/tlc-suite/baseline.tsv` still lists `MCDistributedReplicatedLog` as `expected_unsupported`. The suite reports the answer as a change, not a failure. The row should be refreshed with the next full suite run.

# What `results/release-inventory.json` needs (first session, at `0fa0f783`)

A refresh on each platform (see `docs/releasing.md`): this branch adds, renames and removes tests in the root suites, `soundness_audit`, `warpspec-interp`, `warpspec-host` and `xtask`. I did not edit it.
