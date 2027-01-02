WORKING

# CLI losses: report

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

## Losses for the owner to approve or reject

None of these is fixed here, and none has approval.

1. `check --compact`, `--compact --spill` and `--frontier`, and a forced `jit`, on a safety spec that reads `TLCGet("level")`: 0.4.0 exit 0, now exit 1. The default run answers.
2. Forced `--cpu-backend jit` walks with a `PROPERTY`, or with `tlc -seed` on a runtime draw: 0.4.0 answered, now exit 1. `auto` and `interp` answer. The test `forced_walks_never_use_the_interpreter_for_tlc_draws_or_properties` expects the stop.
3. conform: a mismatch after an action raised stops with exit 1. 0.4.0 gave 21 on `jit` and `auto`, and 1 on `interp`. The step that raised could be the one the log took, so 21 is not established.
4. conform on a forced `jit` with an invariant that is no Boolean: exit 1, where 0.4.0 gave 22 or 0. `auto` gives 0.4.0's answer.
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

## Status

- **Done:** all tasks in the brief are committed and pushed, at `5e7762be`.
- **Now:** the last 59 tests of `check` are running, with a limit of 45 minutes.
- **Left:** their result and the final report.
- **Slowed it down:** the rustc runner for `specs/regress/TraceValues.tla` was still compiling after 12 minutes, while the other tests waited for its lock. The Rust that WarpSpec writes for it is the same byte for byte on `7e32ce302`, so this is not new.

## Checks

All at `5e7762be`, unless a row says otherwise.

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
| `check`, 228 tests | 163 passed, 4 failed and 59 are running. I did not finish `cpu_backends_agree_on_liveness` and `cpu_backends_agree_with_each_other_and_tlc`, which build the slow runner above |

The four failures in `check` are the same on `7e32ce302`:

- `dump_dot_and_coverage_match_tlc` and `interned_corpus_models_check_without_a_rust_toolchain` need the example corpus.
- `a_model_value_key_on_an_initial_tuple_is_tlcs_error` (0.4.0 and TLC exit 75, now 1) and `random_walks_check_several_temporal_properties` (0.4.0 exits 0, now 1) are losses that `cloud/default-losses-report` lists. I left them to that session.

The new tests, run against the source of `7e32ce302`, fail as they should. The exceptions restore coverage of behavior that was not lost: `error_exits_follow_the_search_mode`, `a_trace_dump_holds_every_value_as_tlcs_json`, `an_overflow_in_an_action_constraint_is_tlcs_error`, `a_temporal_check_under_symmetry_searches_every_state_and_says_so`.

Not run: the unfiltered `soundness_audit` (the brief forbids it), the other root suites, `just pre-push` as one command (its parts ran by hand, without the lir and corpus tests above), anything on a GPU or on macOS, and `crates/host` with `--release`. Its `chaos` and `perf_worker_liveness` tests passed in a debug build.
