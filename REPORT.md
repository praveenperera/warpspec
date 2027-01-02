WORKING

# State of this session

The branch starts at `0fa0f783`, the last commit of `cloud/default-losses`. The report of that session follows below and stays true unless this section says otherwise.

| Task | State |
| --- | --- |
| Item 1: `-lncheck off` with `VIEW` and `SYMMETRY` (`0fa0f783`) | checked against TLC and v0.4.0. Found a soundness bug: a safety part of a temporal property that names a symmetric value got a false pass. Fixed locally on interp and jit, tests running |
| `0932bed0` Recover a VIEW's trace through unlisted sets | pushed, being checked here |
| `47cdbe7c` Require a forced overflow stop only when fixed | pushed, being checked here |
| `ffabdf15` Refuse a safety path that violates nothing | pushed, being checked here |
| Item 2: a hidden counter that grows (`CountedLogs`) | done in `99b90656`: exit 13, 3 generated, 2 distinct, as TLC |
| Item 3: forced `jit` on `GrowingLogs` and `CountedLogs` | done in `98eb5b38`, exact and `--spill`. Both versions refuse `--compact` under any VIEW |
| `IOExec(..) = [..]` | open |
| Final checks on the whole branch | open |

## Machine

| What | Result |
| --- | --- |
| clone, push | work |
| Rust | 1.100.1, preinstalled |
| TLC | built from `faafd175` with Java 21, CommunityModules jar with the pinned hash |
| WarpSpec v0.4.0 | release binary, checksum matches, runs |
| `corpus/examples` | cloned at `286420be1` |
| `cargo check --locked -p warpspec --tests` | 71 s from an empty target directory |
| free disk | 59 GB at the start |

# Report of the earlier session


# Result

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

# Decisions

**Options of `warpspec tlc`.** `-metadir` alone is accepted silently and creates no directory. `-lncheck off` skips the temporal part and keeps Init and action properties. Three combinations stay refused:

- `VIEW` with `SYMMETRY` and a temporal property, even with `-lncheck off`. v0.4.0's interpreter answered it (12 generated, 3 distinct), but `AGENTS.md` demands the refusal. **This one needs the owner's word if it counts as a loss.**
- `-dfid` with liveness, as TLC refuses it.
- `-continue -lncheck off` with a temporal property, as in v0.4.0. TLC answers it.

**`CSVRead`.** In about 70 probes every answer equals TLC's, and every stop is a case v0.4.0 got wrong.

**`--no-auto-widen`.** A selected capacity limits open bounds only. A value past an open bound stops a compiled run, and `auto` then takes the interpreter's answer.

**`--slots`.** In v0.4.0 the number counted physical table slots, and a full table still finished its level, so a failure in that level was reported. This branch counted states and stopped at state N+1. Now the number counts the states kept: over the whole search, per level with `--compact`, and per state's successors with `--compact --spill`. It is settled at the end of the level. A failure in the level is TLC's first, with TLC's totals. Without one, the check stops with `table full` and no answer. One level can therefore use memory past N. This is documented.

**Tests whose expectation changed.** `a_full_table_ends_the_search_before_a_later_deadlock` in `crates/host/tests/stops.rs` asserted the lost behavior. It has v0.4.0's name and answer again (`deadlock_outranks_a_full_table_in_the_same_level`), now on exact, `--compact` and `--spill` with 1 and 4 threads, and still asserts the stop without a deadlock. The `--slots` tests in `tests/check.rs` and in the `full_table`, `fixed_table` and `init_order` modules changed the same way, to TLC's answers. `unbounded_sequences_under_a_view_require_concrete_closure` asserted the stop on `MCDistributedReplicatedLog`. `logs_that_grow_behind_a_view_violate_as_tlc_reports` replaces it, and `a_growing_log_repeats_only_where_nothing_reads_its_length` protects the stop.

**Release record.** `73656c6d` listed the stop on `MCDistributedReplicatedLog` as a reviewed refusal. With the answer back, that entry would hide a new loss, and it was the only one. The list and its five tests are gone. `a_refusal_in_place_of_a_growing_views_lasso_is_a_lost_answer` now requires that loss to fail.

# Liveness under VIEW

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

# Comparison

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

# Tests of v0.4.0 listed for this session

| Test | State |
| --- | --- |
| `java_fixtures_reach_tlcs_exit_code_under_auto` | restored in `d6d8455e`. Its extra check on `StartupEffects` (tier 0 declined or speculative) is about a probe that no longer exists |
| `lncheck_off_skips_temporal_liveness_and_preserves_init_and_action_properties` | restored in `776bee98` |
| `each_cause_widens_its_own_flag_to_its_limit` | `an_open_bound_has_the_room_of_its_own_flag` and `a_proven_bound_keeps_its_room_under_every_selected_limit` in `tests/widen.rs` fail if it breaks |

# Checks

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

# Open problems

Two losses against v0.4.0 remain in what I worked on. The owner has to approve them or ask to restore them:

- **Forced `--cpu-backend jit` stops on a growing cycle of views.** The compiled replay has no such proof. `auto` answers through the interpreter. v0.4.0's forced JIT answered `GrowingLogs` as TLC does, and also gave the wrong answer on `CappedLogs`. On `MCDistributedReplicatedLog` it timed out.
- **A hidden counter that grows** (`CountedLogs`) stops on every backend. v0.4.0 answered it, here rightly. The rule covers logs only, as the task asked for the narrowest one. It could be extended to an integer that each trip raises by the same amount and that nothing compares with a fixed number.

The rest:

- `VIEW` with `SYMMETRY` under `-lncheck off`, as above.
- `IOExec(..) = [..]` still stops when `stderr` was named before `exitValue` in the module. It did so at the start of this branch. TLC and v0.4.0 answer it.
- TLC's warning 2279 (liveness under SYMMETRY) is not printed. This is older than this task.
- An overflow message at run time no longer names the variable and its limit. This is older than this task too.
- `results/tlc-suite/baseline.tsv` still lists `MCDistributedReplicatedLog` as `expected_unsupported`. The suite reports the answer as a change, not a failure. The row should be refreshed with the next full suite run.

# What `results/release-inventory.json` needs

A refresh on each platform (see `docs/releasing.md`): this branch adds, renames and removes tests in the root suites, `soundness_audit`, `warpspec-interp`, `warpspec-host` and `xtask`. I did not edit it.
