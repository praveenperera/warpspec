WORKING
Mode: 1 "permissionMode":"auto"

## State of the second session

A new session continues from the handover below, which it has read. Everything it needs works here:

| Item | Result |
| --- | --- |
| Clone, fetch and push | work |
| Rust | 1.100.1 stable; `cargo check --locked -p warpspec --tests` took 42 s |
| TLC | built from tlaplus `faafd1753` with Java 21, with CommunityModules 202612012002 (checksum matches) |
| 0.4.0 | release binary, checksum matches |
| Free disk | 60 GB |

**State at 15:15 UTC:** both parts are written and pushed, up to `cb2a152`. `warpspec-interp`, `warpspec-sema` and `warpspec-tlc-value` pass there, but for the 8 tests that need the example corpus. The IOUtils check gives no WRONG and no loss, from `FROM=0` and from `FROM=400` (400 specs each):

| Engine | Seeds | same as TLC, where 0.4.0 was: same / WRONG / stop | WRONG | stop, where 0.4.0 was: same / WRONG / stop |
| --- | --- | --- | --- | --- |
| default | 0 to 399 | 105 / 91 / 53 | 0 | 0 / 54 / 97 |
| `jit` | 0 to 399 | 105 / 91 / 2 | 0 | 0 / 54 / 148 |
| `interp` | 0 to 399 | 174 / 0 / 75 | 0 | 0 / 0 / 151 |
| default | 400 to 799 | 113 / 79 / 44 | 0 | 0 / 42 / 122 |
| `jit` | 400 to 799 | 113 / 79 / 1 | 0 | 0 / 42 / 165 |
| `interp` | 400 to 799 | 173 / 0 / 63 | 0 | 0 / 0 / 164 |

Now running on `cb2a152`: the `soundness_audit` modules, the root suites and the tests of `warpspec-gen`.

Message 6 of the owner has arrived (its text is at the end of "Messages received after the brief"). Order of work: the invariant that is no Boolean, then the four IOUtils record cases of message 6.

# CLI losses

## Where things stand

- The brief, the `conform` task, the two smaller items, the retired interfaces and the lost-tests table are **finished, checked and pushed** up to `5e7762be`. The owner checked those 18 commits and found no wrong answer.
- **In progress:** part 1 of message 5 below, the invariant that is no Boolean. The code is pushed as two WIP commits, `3dd23834` and `9b8426f2`. They build, and the probe below finds no difference. The tests are not written and the suites have not been run on them.
- **Waiting:** part 2 of message 5. The owner may send IOUtils record specs where 0.4.0 answered as TLC does and this branch stops. None has arrived. Do not wait for them.
- The working tree was clean and nothing was running when this was written.

## In progress: an invariant that is no Boolean

### What was wrong

With `Inv == IF x = 2 THEN 5 ELSE TRUE` or `Inv == x + 1`, a forced `--cpu-backend jit` stopped with exit 1, in `conform` and also in `check`. TLC and 0.4.0 give an evaluation error: `check` exits 75 on an initial state and 76 on a kept successor, and `conform` exits 22 on a matched state.

The same work showed a second loss, in `check` on **every** engine, the default one included. With such an invariant on a successor that a `CONSTRAINT` or `ACTION_CONSTRAINT` prunes, TLC exits 75, and so did 0.4.0 on `jit` and `auto` (on `interp` it stopped). The branch exited 1. No other session's report named it.

### What the two commits do

- `9b8426f2`, `crates/gen/src/pipeline/specialize/`: removes `Demand::Invariant`, `invariant_truth` and `invariant_boolean`. An invariant is now lowered with `truth(.., "an invariant")`, as a guard or an IF condition is. The removed rule declined, or trapped as "unsupported construct", because "the packed invariant error bit cannot claim `NotBoolean` during replay". That reason was out of date: `CheckRaised::claimed` already gives `Core` for `NotBoolean`.
- `3dd23834`, `crates/interp/src/check/`: `CheckRaised::kind` had no class for `NotBoolean`, so `recovery/step.rs` refused ("whose exit TLC takes from its Java class"). It now gives `RaisedKind::Core` and always has an answer.

### Why the answer is proven

- In the pinned jar, `javap -c -p tlc2.tool.impl.Tool` shows that `isValid(Action, TLCState, TLCState)` calls `Assert.fail(2215, ..)` for a value that is no `BoolValue`. That throws `Assert$TLCDetailedRuntimeException`, a `TLCRuntimeException`, as the evaluator's own errors are. The branch already used `Core` for a `CONSTRAINT` that is no Boolean in the same replay.
- TLC's `check` raises the error on each such invariant, so 0.4.0's 22 on a matched state is right. A state the `CONSTRAINT` prunes, or that no line matches, is on no behavior of the log, so the invariant says nothing there.

### Results so far

`probe2.py` (appendix) has 19 invariants, `Init` or `Next` giving the bad state, with and without the `CONSTRAINT`. It gives 76 models.

| Comparison, on `interp`, `jit` and `auto` | Result |
| --- | --- |
| `check` with TLC: exit, and the counts where a run reports them | 76 of 76 on each engine. Before `3dd23834`, 12 stopped on each |
| `conform` with 0.4.0's `interp`: exit, kind, line, hidden, trace, frontier, matched lines. Four logs (good, bad, no such state, any state), with and without `--hidden 1` | 608 of 608 on each engine |

`probe3.py` (appendix) compares `warpspec tlc` with TLC on exit, counts and printed trace. **Only half of it has run** (`0 2`): `bfs` and `-dfid` without a liveness property, and `-continue` with one. Of 216 models on each engine:

- 108 are the same.
- 24 differ only in the trace's label: `<Next>` here, `<Next line 5, col 9 to ..>` in TLC. Exit, counts and states are equal. I did not find out why, nor whether 0.4.0 prints the same label on all of them. On the rows I read it does.
- 84 stop, and 0.4.0 did not give TLC's answer on any of them: `-continue` with a liveness or action property, and `-dfid` with an invariant that is never a Boolean.

**Not run:** `probe3.py 1 2`, which holds plain `-continue` and the runs with a liveness property. The comparison counts a label difference as WRONG, so strip the locations first.

## Remaining steps, in order

1. Run `probe3.py 1 2` and look at each row that is not the same. Plain `-continue` matters most: `expand.rs` uses the class of the error there.
2. Correct the existing tests that expect the old refusal:
   - `crates/gen/tests/pipeline_parity.rs`, `raising_and_non_boolean_invariants_match_tlc`: fails now. `NonBooleanInvStatic` should use `.compiles(invariant_error("Inv"), (1, 1, 1))` and `NonBooleanInvConditional` `.compiles(invariant_error("Inv"), (2, 2, 2))`. Correct its comment too.
   - `tests/soundness_audit/startup.rs`, `check_non_boolean_invariant`: expects a decline on the forced backends. Every backend should give the answer its `else` arm asserts. Its callers are `cfg_names_keep_their_written_bodies_past_scoped_overrides` and `substituted_invariant_definition_evaluates_on_states`. Found by reading, not run.
   - `tests/soundness_audit/interval_set_rep.rs`, case `pruned` of `mixed_boolean_value_is_tlc_error_only_where_reached`: its last field says the interpreter refuses. TLC's answer is already in the case (75, trace of 2). Then `interp_refuses` has no use left. Found by reading, not run.
   - Anything else that `grep -rn "non-boolean\|unsupported construct in compiled model" tests crates/*/tests` finds.
3. Add the tests the owner asked for, each on `interp`, `jit` and `auto`:
   - `tests/conform.rs`: an invariant that is no Boolean on a matched state (22, kind `invariant evaluation error`), on a state the `CONSTRAINT` prunes, and on a state no line matches. `checks_count_only_on_the_states_a_log_can_pass` already has this table for other checks, so two more rows (`IF x = BAD THEN 5 ELSE TRUE`, and one with a string) cover it for `Init` and `Next`. Add `Inv == x + 1` too, which the compiler used to decline before it read the log. With `Init == x \in 0..1` it gives 22 on a line that matches, and 20 on a state the `CONSTRAINT` prunes and on `{"x":9}`.
   - `tests/check.rs` or `soundness_audit`: the pruned successor (75, 3 generated, 2 distinct, trace `0`, `2`).
4. Show each new test failing on `5e7762be`. The owner wants each case to fail without the fix. With an IF, only the matched state and the log line `{}` fail there. With `x + 1`, the pruned and the unmatched state fail too, so those two cases need it.
5. Run the checks the brief asks for: `cargo fmt --all -- --check`; clippy with `-D warnings` for the workspace, `xtask` and `crates/host`; all tests of `warpspec-gen` and `warpspec-interp`; `conform`, `check`, `tlc`, `tool_frames`, `dfid`, `eval_errors`, `tier0`; the `soundness_audit` modules `startup`, `interval_set_rep`, `conformance`, `tier0_values`, `tool_answers`, `exit_codes`, `interacting_failures`, `after_run` and `gen_error_class`; `cargo xtask check-arch` and `check-internal-ids`.
6. Decide whether `CHANGELOG.md` needs a line. I think not for `conform`, which is back to 0.4.0. `check --cpu-backend interp` on the pruned successor is new: 0.4.0 stopped there.
7. The WIP subjects are on the branch and a force-push is forbidden, so they stay. Put the tests in commits of their own.
8. Write the new report with `DONE: <sha>` as its first line.

## What the code does not show

- **Working rules from the brief.** Push only to `cloud/cli-losses` and `cloud/cli-losses-report`, never with force, and open no pull request. Commit subjects have at most 50 characters, with no trailers, no AI credit and no planning labels, and use the author of `git log -1`. Do not edit `crates/tlc-value/src/formats/csv.rs` or `results/release-inventory.json`, and never merge `cloud/data`. Never run the unfiltered `soundness_audit`.
- **The brief itself is not repeated here.** The messages after it are, at the end.
- **The scratch directory does not move.** It held the 0.4.0 release binary, a build cache and the probes. `tools/` is ignored by git, so a new machine also needs `tools/tla2tools.jar` and `tools/CommunityModules-deps.jar`.
- **Running TLC:** `java -XX:+UseParallelGC -cp tools/tla2tools.jar:tools/CommunityModules-deps.jar tlc2.TLC ..`, with `JAVA_TOOL_OPTIONS` unset.
- **Environment used for cargo:** `CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=3 CUDA_VISIBLE_DEVICES= WARPSPEC_NO_GPU=1`.
- **Slow suites.** `view_identity` and the rustc cases of `check` build a runner per case. `specs/regress/TraceValues.tla` on rustc was still compiling after 12 minutes and blocks every other rustc build, because they share a lock. Leave `cpu_backends_agree_on_liveness` and `cpu_backends_agree_with_each_other_and_tlc` out, and give the rest a time limit.
- **TLC picks a random fingerprint polynomial.** Pass `-fp 0` where the order of a comparison matters.
- **The "undecidable check" note of `conform`** has other words than in 0.4.0. That came with `d3ccc043`, before this branch's work.
- **Other sessions** change `src/tlc.rs`, `tests/everystate_cli_parity.rs`, `--slots` and `--no-auto-widen`, and remove the rustc backend. Keep edits there small.

## What changed

Branch `cloud/cli-losses`, from `7e32ce302`. TLC is tlaplus `faafd1753` with CommunityModules 202612012002. "0.4.0" is its release binary.

| Commit | What it does |
| --- | --- |
| `d0418e65`, `b49ecdfd` | Item 1: `-continue` ends with the postcondition that does not hold |
| `42ed06c1` | Names a closure parameter's type in an xtask test. Clippy for xtask failed on it before my first change |
| `ce6f916c`, `7ef27a88` | Items 2 and 3: a trace that TLC's printer cannot finish keeps its verdict |
| `ed377c22` | Item 4: whole IOUtils result records |
| `1b0d2218` | Item 5 and the settings: one typed parse, a note, then the default. `WARPSPEC_ISOLATE_RUNNER` gives a note |
| `96356f44` | `warpspec conform` exits as 0.4.0 did |
| `3852c60d` | A negative exponent has message code 2169 again. 2180 stays for `0^0` |
| `ee405cd9` | `check` and `gen` read their limits from one owner |
| `5c9127a1` | `--unsafe-symmetry-liveness` explains itself. `--sound-symmetry-liveness` is accepted |
| `c68d074a` | `Finished in 01min 02s` again past one second, and milliseconds under `-tool` |
| `6b3988d8` | Changelog and documents for the retired interfaces |
| `e20fe111` | Restored tests of TLC's option parsing |
| `5dfeaaf8`, `6203e728` | `-dumpTrace` and `-difftrace` with `-continue`, `-simulate` and `-generate` |
| `b10b4859`, `5e7762be` | Moves the sorting of walked states to its owner, and removes blank lines |
| `3dd23834` (WIP) | `check`: a check that is no Boolean is placed in TLC's replay, instead of stopping |
| `9b8426f2` (WIP) | The compiler lowers an invariant that is no Boolean to TLC's evaluation error, for `conform` and `check` |

## Comparison with TLC and 0.4.0

"Before" is this branch at `7e32ce302`. Each "now" was run on `interp`, `jit` and `auto` unless the row says otherwise.

| Case | TLC | 0.4.0 | Before | Now |
| --- | --- | --- | --- | --- |
| 1. `-continue`, `-postCondition` false | violations, then the failed postcondition | same exit | exit 1 | 0.4.0's exit and TLC's lines |
| 2. `-view`, the `VIEW` fails on a printed state | states before it, then the exception | 12 | exit 1 | 12, TLC's lines |
| 3. `ALIAS` with a `_format` Java rejects | states before it, then the exception | 12 | exit 1 | 12, TLC's lines |
| 4. `ExecShapeBuilt` | 0 | 0 | exit 1 | 0 (`auto` and `interp`) |
| 5. `WARPSPEC_LIVE_SPILL_RAM` on an interpreter-only temporal check | no such setting | answers | exit 1 | 0.4.0's answer and a note |
| `conform`, log `{"x":1}` on the brief's spec | no such command | 0 | exit 1 | 0 |
| `-continue -dumpTrace`, deadlock | 11, both files | 11, both files | exit 1 | 11, files equal byte for byte |
| `-continue -difftrace`, two violations | 0, both traces diffed | 0, only the first trace | exit 1 | 0, both traces as TLC prints them |
| `-simulate -dumpTrace -difftrace`, invariant / deadlock / lasso | 12 / 11 / 13 | same | exit 1 | same exits, lines and JSON |
| `-simulate`, initial state holds `{1, "a"}` | 255 | 0 (wrong) | 0 (wrong) | 255 |

Exit codes that differ from TLC, as in 0.4.0: where TLC's printer throws, items 2 and 3 keep the violation's own code. TLC exits 75 on an initial state, 1 on a lasso and 255 in a simulation.

## Decisions and reasons

- **Items 2 and 3.** The violation is established before the printer fails, so the verdict and its exit stand. The failure goes to `alias.error` or to TLC's text. A `VIEW` that fails on a violating *initial* state still stops, as in 0.4.0. `_format` widths over 1,048,576 print the variables with a warning.
- **Item 4.** Taken whole, a result record prints in the order Java built it until TLC sorts it. WarpSpec refuses only when a record is sorted while another, unsorted one is still held, or when an operator runs after the sort. 0.4.0 answered those cases wrongly. `IOExec(TLCEval(<<..>>))` is one: TLC exits 10 and 0.4.0 exited 0.
- **What item 4 shares with the `CSVRead` rule.** In both, TLC gives several records one array of field names, and sorting one record sorts the names of all of them while the other values stay put. `IOExec` shares the array between calls, and `CSVRead` shares it between the rows of one read. `SharedNames` and `Order::written_sharing` in `crates/tlc-value/src/order.rs` could serve both. I did not edit `csv.rs`.
- **Item 5.** The variable never bars the interpreter, whose graph stays in memory. `--spill-ram` and `--spill` behave as in 0.4.0. An unreadable value stops a temporal check that needs the limit, and is a note elsewhere.
- **Settings.** An unreadable `WARPSPEC_TIER0*`, `WARPSPEC_COMPILE_MAX_MS`, `WARPSPEC_PROGRESS_INTERVAL` or cache size (`5Q`) gives a note with the name and the value, then the default. `cache prune` and `doctor` stay strict, since they act on the limit itself.
- **conform.** An error on a state the `CONSTRAINT` prunes says nothing of the log, so matching goes on. An error on a matched state is exit 22.
- **Run time.** TLC prints `00s` below one second; 0.4.0 printed `205ms`. I kept 0.4.0's text.
- **Field order in walks.** A simulated trace now sorts the fields of its records, as TLC and 0.4.0 do. An `ALIAS` still sees the order the value was built in, as in TLC.
- **The invariant that is no Boolean.** Fixed in the compiler's one rule for Boolean uses, not in `conform`, so `check` is repaired with it and no second rule remains.
- **The pruned successor in `check`.** It goes beyond the words of message 5, which asks about `conform`. I fixed it because 0.4.0 answered as TLC does by default, and because the repaired JIT reaches the same refusal.

## Losses for the owner to approve or reject

Only number 4 is fixed here, and none has approval.

1. `check --compact`, `--compact --spill` and `--frontier`, and a forced `jit`, on a safety spec that reads `TLCGet("level")`: 0.4.0 exit 0, now exit 1. The default run answers.
2. Forced `--cpu-backend jit` walks with a `PROPERTY`, or with `tlc -seed` on a runtime draw: 0.4.0 answered, now exit 1. `auto` and `interp` answer. The test `forced_walks_never_use_the_interpreter_for_tlc_draws_or_properties` expects the stop.
3. conform: a mismatch after an action raised stops with exit 1. 0.4.0 gave 21 on `jit` and `auto`, and 1 on `interp`. The step that raised could be the one the log took, so 21 is not established.
4. conform on a forced `jit` with an invariant that is no Boolean. The owner asked for it back. Restored in `9b8426f2`, tests still to write (see "In progress").
5. `warpspec-gen` options with no equivalent in `warpspec gen`: `--no-assigned-shortcut`, `--no-generate-spec-te`, `--meta-out`, `--lib-first`, `--postcondition`, `--parse-module`, `--all-init`, `--max-set-size`, `--emitted-init`, `--seed`, `--picked-seed`, `--fp`, `--simulate-num`, `--simulate-depth`, `--dfid`, `--workers`, `--no-deadlock`, `--io-dir`, `--no-effects`, `--io-record`, `--io-replay`, `--ioenv`, `--jvm-property`, `--jvm-profile`, `--eval-alias`, `--explain-error`, `--eval-postcondition`, `--inline`. `--gpu-eligibility` is `check --gpu-report`.
6. `warpspec-gen --max-code-mb` defaulted to a retry past 16 MB and a refusal past 64 MB. `gen` has no default limit.
7. The `alternatives` field and the stderr note naming `--skip-liveness` that came with orbit checking are gone with it.

## Lost-tests table

| Name | State |
| --- | --- |
| `a_format_java_rejects_prints_the_variables` | restored |
| `a_spilled_lasso_without_its_trace_and_in_tlcs_output` | restored |
| `conform_keeps_init_past_a_pruned_invariant_error` | restored |
| `continue_exits_as_its_postconditions` | restored |
| `java_fixtures_reach_tlcs_exit_code_under_auto` | `ExecShapeBuilt` restored. CommunityIO belongs to the `CSVRead` session |
| `view_printing_stops_at_a_state_whose_view_fails` | restored |
| `the_generator_record_settles_the_mode` | retired with the flag. Protected by `a_temporal_check_under_symmetry_searches_every_state_and_says_so` and `the_retired_orbit_liveness_option_can_be_dropped` |
| `unsafe_symmetry_liveness_checks_orbits_as_tlc_does` | its specs stay, in `symmetry_nested_values_and_liveness_match_tlc` and the two tests above, against TLC without `SYMMETRY` |
| `an_overflow_in_an_action_constraint_is_tlcs_error`, `tool_frames_the_overflow_as_tlc_does` | restored in `tests/tlc_ints.rs` |
| `bounds_the_numbers_of_ignored_options_as_tlc` | now `bounds_numbers_as_tlc` |
| `parses_generate_options_and_conflicts` | now `walks_take_tlcs_counts` |
| `refuses_what_it_cannot_run_by_name` | now `refuses_by_name_what_it_cannot_run` |
| `takes_tlcs_options` | now `dumps_take_tlcs_formats_and_extensions`, `options_a_search_does_not_use_are_named`, `every_name_of_no_spec_te_is_read` |
| `continued_and_simulated_traces_are_aliased` | `a_continued_violation_is_aliased_as_tlc_aliases_it` and `simulated_traces_are_aliased`, extended with the primed name |
| `coverage_emits_code_2777_after_five_minutes` | now `coverage_ends_with_tlcs_note_after_five_minutes` |
| `diffs_a_trace_as_tlc_difftrace_does` | now `a_walk_dumps_and_diffs_its_trace_as_tlc`, `a_continued_check_diffs_every_trace_as_tlc` and `a_trace_dump_holds_every_value_as_tlcs_json` |
| `reads_values_as_tlc_prints_them_into_tlcs_json` | now `a_trace_dump_holds_every_value_as_tlcs_json` |
| `exit_codes_follow_tlcs_search_mode` | now `error_exits_follow_the_search_mode`, end to end |
| `prints_times_as_tlc` | now `prints_run_times_as_tlc` and `utc_dates_follow_the_calendar` |

Other tests that went:

- `a_continued_stream_refuses_what_it_cannot_show`, `a_view_that_fails_on_a_printed_state_keeps_internal_faults` and `conform_stops_on_a_pruned_invariant_error_unless_disabled` expected stops the brief names as losses. The restored tests above protect what they covered.
- The three tests in `tests/soundness_audit/conformance.rs` that expected conform to stop now assert 0.4.0's answers, under names that say so.

## Open problems

- `PrintT(CounterExample)` prints `action` before `state` under `-noTE -dumpTrace` and `-continue -dumpTrace`. 0.4.0 did the same.
- `-continue` still lacks TLC's fingerprint-probability lines.
- `_POSSIBLE` with `-continue` is refused, as in 0.4.0. So is an `ALIAS` that reads `TLCGet("action")`, and one that reads counters on a violation shown again.
- `check --continue` exits 11 for a deadlock after violations, as documented. 0.4.0 exited 12.
- `-checkpoint 1 -dfid 3` is refused, as in 0.4.0. TLC answers.
- `WARPSPEC_CACHE_MAX=unlimited warpspec cache prune` removes nothing and exits 0. 0.4.0 exited 1 and asked for `--max-bytes` or `--max-age`. I did not change it.
- Differences that change no answer: TLC prints variables in its own hash order, wraps long values, and drops stuttering steps from simulated traces.

`results/release-inventory.json` needs its lists refreshed on each platform: `soundness_audit` gained, lost and renamed tests in `conformance`, `init_order`, `intern_order`, `interacting_failures` and `sim_order`. I did not edit it.

## Checks of the finished work

All at `5e7762be`, unless a row says otherwise. **None of these has been repeated on the two WIP commits.**

| Check | Result |
| --- | --- |
| Clippy with `-D warnings`: workspace, `xtask`, `xtask/fetch-corpus` | clean |
| Clippy with `-D warnings`: `crates/host` | clean at `5dfeaaf8`. Only blank lines changed there since |
| `cargo fmt --all -- --check`, also for `xtask` | clean |
| `cargo xtask check-arch`, `cargo xtask check-internal-ids` | clean |
| `scripts` unit tests | 68 passed |
| `crates/host`, `--lib` | 230 passed |
| `tlc` 130, `tool_frames` 72, `cli_surface` 45, `alias` 19, `tlc_ints` 10 | passed |
| `gen_outputs`, `codegen_budget`, `cache_doctor`, `live_spill`, `--bins` (204) | passed |
| `conform` 46, `generate_mode` 28, `parity_modes_and_determinism`, `print_order`, `pruned_sim_and_rep_join` | passed. The last four at `5dfeaaf8` |
| `tier0`, `tier0_io`, `progress`, `dfid`, `finalize_fixtures`, `schema`, `cache_eviction`, `code_cache`, `emission_order`, `eval_errors`, `dispatch_faults`, `dispatch_soundness` | passed |
| `soundness_audit` modules `conformance`, `init_order`, `intern_order`, `interacting_failures`, `sim_*`, `after_run`, `exit_codes`, `generator_record`, `trace_rebuild` | 198 passed |
| `single_binary_without_cargo_or_path_checks_all_modes` | flaky, and was before my changes. It expects the interpreter to finish a cold check before the JIT is ready. Over 300 runs here the JIT won 23 times on `7e32ce302` and 29 times now, always with the same verdict |
| interp, value, tlc-value, abi, trace, intern and lir crates | passed but for the tests in the next two rows |
| 8 interp tests in `community`, `parity` and `scoped_corpus` | fail: the example corpus is not on this machine |
| 9 lir tests in `diff_fuzz` | fail: clang's AddressSanitizer library is not on this machine. My change in that crate is one message |
| `view_identity` | 43 of 45 passed when I stopped it. It builds a rustc runner for each case |
| `check`, 228 tests | 222 passed and 4 failed. I did not finish `cpu_backends_agree_on_liveness` and `cpu_backends_agree_with_each_other_and_tlc`, which build the rustc runner for `specs/regress/TraceValues.tla`. It was still compiling after 12 minutes. WarpSpec writes the same Rust for it, byte for byte, on `7e32ce302` |

The four failures in `check` are the same on `7e32ce302`:

- `dump_dot_and_coverage_match_tlc` and `interned_corpus_models_check_without_a_rust_toolchain` need the example corpus.
- `a_model_value_key_on_an_initial_tuple_is_tlcs_error` (0.4.0 and TLC exit 75, now 1) and `random_walks_check_several_temporal_properties` (0.4.0 exits 0, now 1) are losses that `cloud/default-losses-report` lists. I left them to that session.

The new tests, run against the source of `7e32ce302`, fail as they should. The exceptions restore coverage of behavior that was not lost: `error_exits_follow_the_search_mode`, `a_trace_dump_holds_every_value_as_tlcs_json`, `an_overflow_in_an_action_constraint_is_tlcs_error`, `a_temporal_check_under_symmetry_searches_every_state_and_says_so`.

Not run: the unfiltered `soundness_audit` (the brief forbids it), the other root suites, `just pre-push` as one command (its parts ran by hand, without the lir and corpus tests above), anything on a GPU or on macOS, and `crates/host` with `--release`. Its `chaos` and `perf_worker_liveness` tests passed in a debug build.

Checks of the two WIP commits: `cargo fmt --all -- --check` is clean, the workspace's `warpspec` binary builds, and the probes above ran. `raising_and_non_boolean_invariants_match_tlc` fails, as step 2 says. Nothing else has been run.

## Messages received after the brief

In order and in full. I was also told once that the worker process had restarted and to carry on, and messages 2 and 3 were delivered a second time.

### 1. Extra task, conform (it came a second time, with "(Ignore this if you already received it.)" in front)

> One more task after item 5 of your brief, in its own commits: `warpspec conform`. Spec: EXTENDS Naturals, VARIABLE x, Init == x \in 0..1, Next == UNCHANGED x, Keep == x # 0, Inv == IF x = 0 THEN 1 \div x = 0 ELSE TRUE. Config: INIT Init, NEXT Next, CONSTRAINT Keep, INVARIANT Inv, CHECK_DEADLOCK FALSE. Log: one line {"x":1}. v0.4.0 exits 0 (the log conforms). This branch exits 1 with "Init evaluation failed", because it evaluates the invariant on x = 0, a state the log never visits. TLC has no such command, so v0.4.0 and its documentation decide. Compare both versions for initial states that are pruned or kept, that match the first observation or not, and for invariants that are false or raise an error. Restore v0.4.0's exits (0, 20, 21, 22). Do not change what `check` does: there TLC evaluates invariants on pruned initial states.

### 2. Resumed, with two more rules, two smaller items and four retired interfaces

> You are resumed: an earlier limit or pause is over. Continue from your pushed state. Two additions to your rules:
> 1. Tests of v0.4.0 without a full replacement are listed per session: `git fetch origin cloud/data`, then `git show origin/cloud/data:NAME.tsv`, with the name of your branch after `cloud/`. If the file exists, each listed test is yours: bring its assertion back, or name the current test that would fail if the behavior broke. Report every name. The table comes from reading and is wrong in places. Never merge that branch.
> 2. The project's owner puts compatibility of old interfaces (a flag, an environment variable, a program name, a C or Rust interface) behind correctness, simplicity, one typed owner and ease of reasoning. What the checker can do, its speed and its test coverage are never given up that way.
> Your brief has these additional sections:
> **Added: two smaller items, after the ones above.**
> - `warpspec tlc --sound-symmetry-liveness` is an unknown option now. v0.4.0 documented it. `warpspec tlc` checks every state under `SYMMETRY` today, which is what the option asked for: accept it, and restore its documentation and tests (`git show v0.4.0:src/symmetry_liveness.rs`).
> - Invalid values of `WARPSPEC_TIER0`, `WARPSPEC_TIER0_MAX_MS`, `WARPSPEC_TIER0_MAX_STATES`, `WARPSPEC_COMPILE_MAX_MS` and `WARPSPEC_PROGRESS_INTERVAL` are ignored without a word. Parse each once into a typed setting, keep running with the default as v0.4.0 did, and print a note that names the setting and the value. `warpspec gen` repeats the limit options of `check` (`src/request/limits.rs` and `src/commands/gen.rs`) without the upper bound of `--max-code-mb`: give them one owner. Add a test that parses `-noGenerateSpecTE`, `-noTE`, `-noGenerateSpecTEBin` and `-noTEBin`.
>
> **Added: four old interfaces are retired for good.** The project's owner decided this. Do not bring them back; make leaving them easy.
> - `--unsafe-symmetry-liveness`: stays a usage error. Its message says that temporal checks under `SYMMETRY` now use the full state graph, so the flag can be dropped, with the exit code of other usage errors. Both rows of your table about `SYMMETRY` keep their specs and check today's sound result against TLC run without `SYMMETRY`.
> - `WARPSPEC_ISOLATE_RUNNER`: when it is set to any value, `check` and `tlc` run as usual and print one note that it has no effect any more, because searches run inside the program. Give it the same typed parsing as the settings above.
> - The separate program `warpspec-gen`: compare every option of v0.4.0's `warpspec-gen` with today's `warpspec gen`. An option without an equivalent goes into the report as a LOSS. Keep the tests of its behavior, run through `warpspec gen`.
> - Rust and C interfaces: the C interface of `warpspec-intern` is gone, and the public Rust interfaces of `abi`, `cachefile`, `cranelift`, `gen`, `gpu`, `interp`, `lir`, `ptx`, `sema`, `syntax`, `tableau` and `value` changed.
>
> Put each in the changelog's upgrade section, with what to use instead, and correct every other document that still describes the old one.

### 3. One more ignored setting

> One more case for your item about ignored settings: `WARPSPEC_CODE_CACHE_MAX=5Q warpspec check ...` exits 1 today, while v0.4.0 ran the check and exited 0. Treat it like the other settings: one typed parse, a note that names the setting and the value, then the default. Check the other byte-size settings for the same change.

### 4. Status check

> Status check: your branch has had no push for over 90 minutes, so from outside I cannot tell work from a stall. Please do this first, before you continue:
> 1. Commit what you have, unfinished parts included (subject starts with WIP if it does not build), and push it to your branch.
> 2. Push REPORT.md to your report branch, first line WORKING, with: what is done, what you are doing now, what is left, and anything that blocks or slows you (a command that hangs, a missing file, memory, disk).
> Then go on with your task. From now on push both at least every 45 minutes, also in the middle of a long test run. Start a command that takes longer than 10 minutes in the background with a time limit, and do not wait on one that gives no output.

### 5. The check of the 18 commits, and two things left

> Your 18 commits at 5e7762be3 pass my check: 13 command cases and 400 random IOUtils record specs against TLC, no wrong answer. Two things are left, both on branch cloud/cli-losses, continuing from 5e7762be3.
>
> 1. Open loss 4 of your report is a loss and must be restored: `warpspec conform` with `--cpu-backend jit` and an invariant that is no Boolean exits 1, where 0.4.0 gave 22 (or 0) and `auto` still gives 0.4.0's answer. Restore it on the forced JIT with the same rule `auto` uses, for an invariant that is no Boolean on a matched state (22), on a state the CONSTRAINT prunes, and on a state no log line matches. First check that 0.4.0's answer is right by what TLC says of the same invariant in `check`; never give an answer that cannot be proven. Add a test for each case on interp, jit and auto that fails without the fix.
>
> 2. I am measuring, for the 400 random record specs, where 0.4.0 answered as TLC does and your commit stops (your report says 0.4.0 was wrong in every case you refuse). You will get the cases if there are any. Do not wait for them.
>
> Push each commit at once to cloud/cli-losses. When 1 is done, push a new REPORT.md to cloud/cli-losses-report whose first line starts with DONE, with the commit, the tests run and their results. A stall costs hours here: if something blocks you, push a report whose first line starts with BLOCKED.

### 6. This handover

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

### 7. Message 6 of the owner: part 2 of message 5

> From the owner: part 2 of message 5 has arrived. These are IOUtils record specs that 0.4.0 answered as TLC does and `5e7762be` stops on.
>
> Over 400 random specs your branch gave no wrong answer, and it is right on 91 (default) and 90 (`jit`) that 0.4.0 got wrong. Four cases are lost:
>
> 1. Default engine and `--cpu-backend jit`, seed 140: "normalizing one of several records whose field names TLC's Java holds in one array, which sorts the names of t...". 2. `--cpu-backend jit`, two specs: "a register holds a result record of IOUtils, which shares its field names with the others in one machine".
>
> The check is `iorecords.sh` on branch `cloud/data` (COUNT=400 FROM=0 gives these numbers).
>
> Please restore all four with TLC's own rule for the shared names array: which operations sort it, when, and which records see it. Do not special-case these specs. If TLC's answer cannot be known for one of them, prove that from the Java code, and keep the stop. Afterwards run the check from FROM=0 and FROM=400, with no WRONG and nothing lost, and put the table in the report.
>
> Order: finish the invariant that is no Boolean first, then this. The base `origin/simplify/local-reasoning` has moved and conflicts with this branch in 8 files: do NOT merge it yet.

## Appendix: the probes

Set `S` to a scratch directory with `v040/warpspec` (the 0.4.0 release), `chk2/debug/warpspec` (this branch) and `tlc.sh` (the TLC command above, ending in `"$@"`). Both print only rows that differ, then totals. `probe2.py` takes about a minute, and so does each half of `probe3.py`.

`nb/probe2.py`:

```python
import subprocess,os,json,sys,re,collections
from concurrent.futures import ThreadPoolExecutor as T
S='/path/to/scratch'
invs={
 'int':'Inv == IF x = BAD THEN 5 ELSE TRUE','intx':'Inv == IF x = BAD THEN x ELSE TRUE','str':'Inv == IF x = BAD THEN "s" ELSE TRUE',
 'set':'Inv == IF x = BAD THEN {x} ELSE TRUE','tup':'Inv == IF x = BAD THEN <<x>> ELSE TRUE','rec':'Inv == IF x = BAD THEN [a |-> x] ELSE TRUE',
 'case':'Inv == CASE x = BAD -> 5 [] OTHER -> TRUE','let':'Inv == LET y == x IN IF y = BAD THEN y ELSE y # 77',
 'always':'Inv == x + 1','const':'Inv == 5','fun':'f == [i \\in 0..3 |-> IF i = BAD THEN 7 ELSE TRUE]\nInv == f[x]',
 'orr':'Inv == x # BAD \\/ 5','andd':'Inv == TRUE /\\ (IF x = BAD THEN 5 ELSE TRUE)','both':'Inv == IF x = BAD THEN 5 ELSE x = 50',
}
bases={'init':('EXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x',0,1),
'step':("EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ x' \\in 1..2",2,1)}
invs.update({'quant':'Inv == \\A y \\in {x} : IF y = BAD THEN 5 ELSE TRUE','op':'P(y) == IF y = BAD THEN "no" ELSE TRUE\nInv == P(x)',
 'choose':'Inv == CHOOSE y \\in {IF x = BAD THEN 5 ELSE TRUE} : TRUE','var':'Inv == IF x = BAD THEN {} ELSE TRUE','eq':'Inv == (IF x = BAD THEN 5 ELSE TRUE) <=> TRUE'})
bins={'v040':S+'/v040/warpspec','now':S+'/chk2/debug/warpspec'}
engines=('interp','jit','auto')
def one(a):
  bn,iname,pruned=a; base,bad,good=bases[bn]
  d=f'{S}/nb/w2/{bn}_{iname}_{pruned}';os.makedirs(d,exist_ok=True)
  body=f'{base}\nKeep == x # {bad}\n'+invs[iname].replace('BAD',str(bad))
  open(d+'/M.tla','w').write(f'---- MODULE M ----\n{body}\n====\n')
  open(d+'/M.cfg','w').write('INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n'+('CONSTRAINT Keep\n' if pruned else ''))
  out=[]
  t=subprocess.run(['bash',S+'/tlc.sh','-workers','1','-metadir',d+'/md','M'],cwd=d,capture_output=True,text=True)
  m=re.findall(r'^(\d+) states generated, (\d+) distinct',t.stdout,re.M); want=(t.returncode,)+(tuple(map(int,m[-1])) if m else ())
  trace=len(re.findall(r'^State \d+:',t.stdout,re.M)) or None
  def run(p,*args):
    q=subprocess.run([p,*args,'--json','--no-cache'],cwd=d,capture_output=True,text=True)
    try:return q.returncode,json.loads(q.stdout)
    except Exception:return q.returncode,{'raw':q.stderr[:200]}
  for c in engines:
    for b in bins:
      rc,v=run(bins[b],'check','M.tla','--cpu','--cpu-backend',c)
      st=v.get('stats') or v.get('stopped_bfs') or {}
      got=(rc,)+((st['generated'],st['distinct']) if 'generated' in st else ())
      out.append((a,'check',c,b,got[0]==want[0] and (len(got)<2 or got==want),got,want,len(v.get('trace') or []),trace,str(v.get('error'))[:150]))
  for ln,obs in (('good',good),('bad',bad),('none',9),('any',None)):
    o='{}' if obs is None else '{"x":%d}'%obs
    open(f'{d}/l{ln}','w').write((('{"x":0}\n') if bn=='step' else '')+o+'\n')
    for h in ((),('--hidden','1')):
      def sig(b,c):
        rc,v=run(bins[b],'conform','M.tla','M.cfg','l'+ln,'--no-stutter','--cpu-backend',c,*h); w=v.get('violation') or {}
        return (rc,w.get('kind'),w.get('line'),w.get('hidden'),json.dumps(w.get('trace')),v.get('frontier'),v.get('matched'),sum('undecid' in n for n in v.get('notes',[]))),str(v.get('error'))[:140]
      ref,_=sig('v040','interp')
      for c in engines:
        g,e=sig('now',c); out.append((a,'conform '+ln+str(h),c,'now',g==ref,g[:6],ref[:6],e))
  return out
jobs=[(b,i,p) for b in bases for i in invs for p in (0,1)]
if len(sys.argv)>1: jobs=[j for j in jobs if j[1] in sys.argv[1].split(',')]
n=collections.Counter()
with T(4) as ex:
  for r in ex.map(one,jobs):
    for x in r:
      n[(x[1].split()[0],x[2],x[3],x[4])]+=1
      if not x[4]: print(*x)
for k in sorted(n): print(k,n[k])
```

`nb/probe3.py`, run as `probe3.py 1 2` for the half that is left:

```python
import subprocess,os,re,collections,itertools
from concurrent.futures import ThreadPoolExecutor as T
S='/path/to/scratch'
bins={'v040':S+'/v040/warpspec','now':S+'/chk2/debug/warpspec'}
head="EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n"
nexts={'two':"Next == x = 0 /\\ x' \\in 1..2",'seen':"Next == x' \\in 0..2",'chain':"Next == x < 4 /\\ x' \\in {x+1, 2}",'acts':"A == x < 2 /\\ x' = x+1\nB == x = 1 /\\ x' = 0\nNext == A \\/ B"}
checks={'inv':('Inv == IF x = 2 THEN 5 ELSE TRUE','INVARIANT Inv'),'always':('Inv == x + 1','INVARIANT Inv'),
 'later':('Inv == IF x = 2 THEN "s" ELSE TRUE\nI0 == x < 9','INVARIANT I0 Inv'),
 'act':("P == [][IF x' = 2 THEN 5 ELSE TRUE]_x",'PROPERTY P'),'falsefirst':('Inv == x # 1\nI2 == IF x = 2 THEN 5 ELSE TRUE','INVARIANT Inv I2'),
 'errfirst':('Inv == IF x = 2 THEN 5 ELSE TRUE\nI2 == x # 2','INVARIANT Inv I2')}
cons={'none':'','con':'CONSTRAINT Keep','ac':'ACTION_CONSTRAINT KeepA'}
live={'':'','live':'PROPERTY L'}
modes={'bfs':(),'continue':('-continue',),'dfid':('-dfid','4')}
def sig(t):
  m=re.findall(r'^(\d+) states generated.*?, (\d+) distinct',t.stdout,re.M)
  return (t.returncode,m[-1] if m else None,tuple(re.findall(r'^State \d+:.*$|^/\\ .*$|^x = .*$|^Error: .*violated.*$|^Error: Evaluating.*$',t.stdout,re.M)))
def one(a):
  n,c,k,l,m=a; d=S+'/nb/w3/'+'_'.join(a);os.makedirs(d,exist_ok=True)
  open(d+'/M.tla','w').write(f"---- MODULE M ----\n{head}{nexts[n]}\nKeep == x # 2\nKeepA == x' # 2\nL == <>(x = 0)\nSpec == Init /\\ [][Next]_x\n{checks[c][0]}\n====\n")
  open(d+'/M.cfg','w').write(f"SPECIFICATION Spec\n{checks[c][1]}\n{cons[k]}\n{live[l]}\nCHECK_DEADLOCK FALSE\n")
  run=lambda *x:subprocess.run(x,cwd=d,capture_output=True,text=True)
  w=sig(run('bash',S+'/tlc.sh',*modes[m],'-workers','1','-metadir',d+'/md','M')); out=[]
  for b in bins:
    e=dict(os.environ)
    for cpu in ('interp','jit','auto'):
      r=subprocess.run([bins[b],'tlc',*modes[m],'M'],cwd=d,capture_output=True,text=True,env={**e,'WARPSPEC_CPU_BACKEND':cpu,'WARPSPEC_TIER0':'off'})
      g=sig(r); s='same' if g==w else 'stop' if g[0]==1 and not g[2] else 'WRONG'
      out.append((a,b,cpu,s,g if s=='WRONG' else re.sub(r'\s+',' ',(r.stderr or r.stdout))[-200:],w))
  return out
import sys
jobs=[j for j in itertools.product(nexts,checks,cons,live,modes)]
if len(sys.argv)>1: jobs=jobs[int(sys.argv[1])::int(sys.argv[2])]
n=collections.Counter();rows=collections.defaultdict(dict)
with T(4) as ex:
  for r in ex.map(one,jobs):
    for x in r: n[x[1:4]]+=1; rows[x[0]][x[1:3]]=x[3:]
for a,r in rows.items():
  for cpu in ('interp','jit','auto'):
    o,g=r[('v040',cpu)],r[('now',cpu)]
    if g[0]!='same': print(a,cpu,'v040',o[0],'now',g)
for k in sorted(n): print(k,n[k])
```
