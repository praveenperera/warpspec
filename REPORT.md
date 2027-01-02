READY: e6b703844677cf2bb57e48227daf5ae5f51bab35
Mode: 1 "permissionMode":"auto"

# Status (2027-01-02, 16:55Z). Stopped on request, to save usage

Every change the brief and the later messages ask for is committed and pushed. Nothing is half done, and no failure or wrong answer of this branch's own commits is known. The first line is READY and not DONE because two lost answers and the checks under "Left open" remain. I have not merged the base or any other branch.

**What it closes:** outputs never overwrite inputs, `doctor`, `cache status`, cache ownership, the restored v0.4.0 tests, `--gpu-report` for specs with no behavior, `stats.seconds` as the search alone, and the warning for a cache that cannot be used.

**New since `a3636831`:**

- `a25a8d3d` fixes a fault in the run times that a fresh review of the diff found. On a warm run, a compile that waited for another compile added the same time again, so `build_s` could come out too large and `seconds` too small. The time now counts once. The new unit test `compile_time_counts_once_for_workers_that_wait_or_nest` fails on the old code (451 ms counted in 51 ms).
- `e6b70384` only moves a comment back to the function it describes.

**For the merge:** `cloud/cranelift-only` will conflict in `src/cache/**`, `src/cache.rs`, `src/dispatch.rs`, `doctor` and their tests.

## Left open

### Lost answers

Run again today with TLC `faafd175`, the v0.4.0 release binary and this branch. The base commit stops in the same way, so this branch did not cause them. They are losses, nobody has accepted them, and their tests in `tests/check.rs` stay red.

| Case | TLC | v0.4.0 | This branch | Test |
|---|---|---|---|---|
| `specs/regress/RuntimeTupleModelKey` | Exit 75, "Attempted to access tuple at a non integral index: A" on the initial state `k = A, s = <<0>>`; 2 generated, 1 distinct, 1 on queue, depth 1 | Exit 75, `error`, automatic and JIT | Exit 1, `stopped`. Automatic: an error checking an initial state on a value whose source the interpreter does not track. JIT: "an EXCEPT whose key's kind depends on the function's form" | `a_model_value_key_on_an_initial_tuple_is_tlcs_error` |
| `LiveCounter`, `Fair`, four temporal properties, 200 walks of depth 40, seed 1 | Exit 0, 8001 states, 200 traces | Exit 0, `ok`, with `--simulate` and `--generate`, automatic and JIT | Exit 1, `stopped`: "simulation with multiple temporal properties needs TLC's joint violation report" | `random_walks_check_several_temporal_properties` |
| the same, `Unfair` | Exit 13, a counterexample, 41 states, 1 trace (`-simulate`) | Exit 13, `violation`, with `--simulate` and `--generate`, automatic and JIT | Exit 1, `stopped`, the same reason | the same |

TLC was run with `-simulate` only, not with `-generate`.

### Other open points

- `symlinked_release_in_stamped_target_dir_is_refused_before_cargo` of v0.4.0 has no replacement. It guards the rustc backend's build directory, and matters only if that backend stays.
- `a_clean_that_found_no_layout_never_deletes_one_made_after`: the race itself has no test. The table at the end says what protects the behavior.
- The size limit never counts NVRTC, and counts cargo build directories only under a limit the user sets, as documented. So these can grow without a limit.

### Checks that did not run, or did not finish

- **`tests/check.rs`**, at `e6b70384`: 45 of 227 pass, 1 fails (the first row above), 181 were not run. Earlier, at `a3636831`, 96 passed before a stop. The last whole run was at `4f22e5a1`: 225 pass, and only the two tests above fail. Run it whole.
- **`soundness_audit`**: 52 of the 60 tests that were left still have to run. The list is below.
- **Root suites** never run on this branch's second round: `compiled_admission`, `dispatch_soundness`, `dispatch_faults`, `tlc_ints`. At `e6b70384` these were not repeated, but passed at `e845bfc3` or `a3636831`: `runner_wire`, `rustc_package`, `cache_eviction`, `progress`, `tier0` and the others in "Checks of the second round".
- **`crates/host`**, at `e6b70384`: `forced_spills_keep_tlc_counts` did not finish. Its process was killed by a signal in the second in which I stopped the runs, so its "FAILED" says nothing. It passed at `03ded9ea`, and only a comment in that crate changed since. The test files that come after `spill` did not run either.
- A release build, to compare run times with v0.4.0 directly.
- Anything on macOS, Windows, Metal or an NVIDIA GPU, and the release-only checks (`cross_product`, the completion panel, the unfiltered audit).

`soundness_audit` tests still to run, with `cargo test --locked -p warpspec --test soundness_audit -- --exact MODULE::TEST ...`:

- `stop_counts` (8): `a_stopped_search_reports_tlcs_totals_at_the_failure`, `an_init_stop_with_no_state_kept_reports_tlcs_totals`, `an_ordered_search_reports_tlcs_totals_at_the_failure`, `expansion_atom_error_preserves_init_progress_counts`, `repeated_action_preserves_stop_queue_and_depth_in_json_and_tlc_tool`, `safety_stop_selects_tlcs_first_failure_and_counts_in_all_storage_modes`, `tlc_closes_a_stopped_search_with_its_totals_at_the_failure`, `worker_counts_measure_shared_batches_not_requested_threads`
- `stop_totals` (5): `a_later_invariant_tlc_meets_first_stops_the_run_before_dumps_or_postconditions`, `a_plain_search_stops_with_tlc_s_totals_and_trace`, `a_register_writer_s_stop_is_placed`, `placing_the_stop_again_repeats_no_print`, `plain_bfs_action_property_stops_report_tlc_totals`
- `tier0_race` (3): `either_side_of_the_race_gives_tlcs_counts`, `tier0_answers_the_race_when_the_generator_refuses_the_spec`, `tier0_reports_a_print_from_the_race_once`
- `tlcget_keys` (4): `a_key_that_prints_is_evaluated_once`, `an_invalid_key_fails_a_postcondition`, `an_invalid_key_raises_tlcs_error_at_every_site`, `tlcget_config_nonexistent_field_and_postcondition_tlcset`
- `tlcget_modes` (2): `tlcget_counters_in_assume_match_tlc_under_dfid_and_simulate`, `tlcget_stats_initial_counts_duplicate_init_emissions`
- `tool_answers` (29): `a_function_on_a_named_set_reports_its_body`, `a_replacement_that_writes_a_file_writes_twice`, `an_error_on_an_initial_state_counts_by_what_raised_it`, `dfid_passes_over_init_twice`, `except_keys_of_another_kind::a_function_on_an_interval`, `except_keys_of_another_kind::a_record`, `except_keys_of_another_kind::a_tuple`, `except_outside_the_domain_changes_nothing`, `infinite_sets::a_function_set`, `infinite_sets::a_listed_set_and_nat`, `infinite_sets::a_member_of_a_set_of_them`, `infinite_sets::a_powerset_and_nat`, `infinite_sets::a_record_and_nat`, `infinite_sets::nat_and_an_interval`, `properties_that_are_no_boolean::a_conjunct`, `properties_that_are_no_boolean::a_conjunct_naming_one`, `properties_that_are_no_boolean::a_definition`, `properties_that_are_no_boolean::a_let`, `properties_that_are_no_boolean::a_sum`, `properties_that_are_no_boolean::an_application`, `properties_that_are_no_boolean::an_if`, `properties_that_are_no_boolean::beside_a_temporal_one`, `sets_of_sequences_compare_by_their_elements`, `simulated_postconditions::a_step_that_fails`, `simulated_postconditions::a_violated_initial_state`, `simulated_postconditions::a_violated_invariant`, `simulated_postconditions::an_alias_leaves_its_states`, `simulated_postconditions::an_initial_state_that_fails`, `simulated_postconditions::an_invariant_that_fails`
- `warm_cache` (1): `only_the_cached_image_proves_a_warm_check`

## Checks at `e6b70384`

| Check | Result |
|---|---|
| `cargo fmt --check` (workspace, `xtask`, `crates/host`) | pass |
| clippy `-D warnings` (workspace, `xtask`, `crates/host` with `lean` and with `dynamic,lean`) | pass |
| `check-arch`, `check-internal-ids` | pass |
| `warpspec` unit tests | 206 pass |
| `search_time` 7, `warm_traced_cache` 7, `code_cache` 18, `cold_selection` 5, `cache_warning` 7, `schema` 28, `output_safety` 10, `cache_doctor` 16, `gpu_report` 15, `cli_surface` 44 | pass |
| `crates/host`, `--features dynamic,lean` | every test up to `spill` passes, then see above |
| `soundness_audit`: `liveness_after_stop` 1, `stop_cause` 6, `stop_counts` 1 | pass |

By hand, with both binaries: 12 `check` runs whose output names the spec, the cfg or a module, directly or through a link. v0.4.0 replaced an input in 6 of them, this branch refuses all 12 and names the option and the file. `gen` with `--manifest` or `OUT` on the spec is refused, a new `Naturals.tla` is refused, and writing an old output again works.

Everything below was written for `a3636831` and earlier.

# State of `cloud/cli-reports` at `a3636831`

Written for a reader with no memory of the session that did the work. Everything is committed and pushed: `a3636831` is the head, the tree is clean, and no code is half done. **All product work of every task given so far is finished. Only checks are left.** No check is running any more.

- The first six items ended at `4f22e5a1`, which the owner accepted.
- The three later tasks (GPU report, search time, cache warning) are implemented, tested and documented in the ten commits after it.

| Commit | What it does |
|---|---|
| `dfb6793c` | Report on the GPU for specs with no behavior |
| `412c089e` | Time the search alone again |
| `931020c0` | Read a device run's build time by a method |
| `5cc320b4` | Warn once when the cache cannot be used |
| `cadf3166` | Leave code compiled in the search out of its time |
| `e845bfc3` | Say where code compiled on demand counts |
| `03ded9ea` | Name the owner of the search time |
| `711a40ed`, `563154ea`, `a3636831` | Tests only: compare claims without their measured time, and expect compiled trace code in `build_s` |

## What the code does not show

**Where things are decided**

- The engine that searches measures itself once and stamps the time on its claim (`ExitClaim::with_elapsed`, read by `seconds()`). Reports, checkpoints and recovery read it there. `Machine.began` serves only time limits and `TLCGet("duration")`.
- `SearchClock` in `crates/host/src/search.rs` subtracts what the JIT compiled on demand during the search. `run()` in `src/dispatch.rs` adds that time to `timings.build_s`.
- `Keeping` in `src/cache/health.rs` decides whether a cache can be used. `Output::keep_in` and `warn_of_cache` in `src/report.rs` print the one line.
- Because claims carry a measured time, two runs never give equal bytes. A new test that compares encoded claims must leave out `nanoseconds`.
- `cache` in a report with `hit` false does not prove that the entry was kept, so only a hit silences the warning.
- `tlc` runs with a quiet `Output`, so `--quiet` alone must not silence its warning.

**Building and testing**

- `crates/host` is outside the workspace: use `--manifest-path crates/host/Cargo.toml --features dynamic,lean` (CI uses `lean`). `xtask` needs `--manifest-path xtask/Cargo.toml`. `-p warpspec` has no library: use `--bins`.
- Tests that use the rustc backend build a small Rust project each, often for one to three minutes. Two heavy test runs at once on 4 cores slow each other down badly, and two builds at once can starve a test of memory. Run one at a time. `tlc` took 18 minutes beside another run, and the first round's nine audit modules took 78.
- `soundness_audit` filters match any part of a test's name. `sim_`, `dfid` and `hostile_text` pull in many tests of other modules; prefer `MODULE::` or `--exact`.
- Three audit tests need `third_party/CommunityModules`, and three `warpspec-syntax` tests need submodules that were not fetched, because the brief does not name those repositories.
- Four `xtask` tests need `JAVA_TOOL_OPTIONS` unset or a UTF-8 locale.
- This machine runs as root, so a read-only directory does not block writes here. Tests put a file where a directory belongs instead.
- `cloud/cli-losses` changed how `src/report/render/tlc.rs` prints run times (`c68d074a`). Those lines are not edited here and must not be.

**On the old machine only, not in Git:** `tools/tla2tools.jar`, `tools/CommunityModules-deps.jar`, `tools/tlapm-lib`, the v0.4.0 release binary and the corpus at `286420be1`. A new machine must fetch them again as the brief says. Rust was 1.100.1, Java 21.

# Second round: GPU report, search time, cache warning

On top of the accepted `4f22e5a1`, in these commits: `dfb6793c` (report), `412c089e`, `931020c0`, `cadf3166`, `e845bfc3`, `03ded9ea` and the test commits `711a40ed`, `563154ea`, `a3636831` (times), `5cc320b4` (cache). The sections after this one are the first round's, with the accepted differences marked.

## What changed

1. **`--gpu-report` on a spec with no behavior.** Such a spec passes at startup, and the report took that answer for its own. It now gives the report, in text and as `"kind":"gpu_report"`, exit 0. With `--simulate`, where a check stops because there is no state to start from, it gives the report too. That stop has its own type, `Stop::NoBehavior`, so the report does not read its text. Nothing is printed, written or run; a spec whose `ASSUME` runs a process is still refused, as `docs/cli.md` says.
2. **`stats.seconds` is the search alone.** So are `simulation.seconds`, `timings.search_s` and the rates. The engine that searches measures itself once, and a compiled search puts its time on its claim; reports, checkpoints and recovery read it there. `docs/architecture.md` ("Run times") names the owners.
   - Compile time uses the fields that were already there: `timings.generate_s` (spec to model) and `timings.build_s` (model to machine code or kernels). They now have descriptions in the schema and a table in `docs/cli.md`.
   - The JIT compiles some code only once the search calls for it. MCWriteThroughCache spent 2.6 s there in the middle of its search. That time moved to `build_s`.
   - Four existing tests changed for it. Three in `crates/host/tests/stops.rs` and `tests/rustc_package.rs` compared the encoded claims of two runs byte for byte; they now compare every byte but the measured time. `tight_code_cache_budget_preserves_original_pair_when_traced_pair_exceeds_limit` expected `build_s` 0 from a warm run whose cache limit had kept the trace code out. That run did compile it, inside its search, so the test now expects `build_s` above 0, and still a cache hit with `generate_s` 0.
   - The lines of `src/report/render/tlc.rs` that print run times are not edited.
3. **A cache that cannot be used** gives one `warning:` line with the reason on stderr, for `check` and `tlc`. Answer, exit code and stdout are those of a good cache. `--json`, `--quiet` and `--no-cache` print none. `src/cache/health.rs` decides, for `doctor` and the checks alike.
   - Found on the way: **a user with no home directory got `fault: no cache directory` and no answer from every check, where v0.4.0 answered.** The check now goes on and warns.

## Decisions

- **Startup is not search time.** v0.4.0's interpreter and its compiled runs differed there. Now `ASSUME`s are outside `seconds` in every engine. `TLCGet("duration")` and time limits still count from the start of the run.
- A stopped check has no totals, so `search_s` is 0, as in v0.4.0. Its compile times stay.
- v0.4.0 in fact stopped a `--cpu-backend jit` check whose cache could not be used (exit 1, usage error). The automatic choice and `tlc` said nothing. My first report had this wrong. I followed your description: name the problem and go on.
- The warning also comes when the interpreter answers, which needs no cache. One rule for every check is easier to rely on than one that depends on which engine won.
- No warning when the compiled model came from the cache, so a read-only shared cache that serves the check stays silent.
- A forced `--cpu-backend rustc` still stops when its cache cannot be used, as in v0.4.0, after the warning. That backend is leaving, so I did not change it. `--no-cache` works.
- The claim's wire version and `HOST_VERSION` went up by one, because the claim carries the time. Cached models are compiled once more after the upgrade.

## Comparison with v0.4.0

Times are in seconds. v0.4.0 is its release build, this branch a debug build, so compare cold with warm in one row and not the two versions. TLC has no counterpart to these fields.

| Case | v0.4.0 cold | v0.4.0 warm | `5cc320b4`, before the last fix, cold | Now cold | Now warm |
|---|---|---|---|---|---|
| MCWriteThroughCache, `seconds` (5,196 distinct, 28,170 generated in all) | 0.0171 | 0.0183 | 2.73 | 0.0882 | 0.0880 |
| the same, `build_s` | 0.348 | 0.017 | 4.75 | 6.65 | 0 |
| InternShapes, JIT, `seconds` (107 distinct, 152 generated) | 0.00027 | 0.00030 | 0.00045 | 0.00045 | 0.00039 |
| InternShapes, 50 walks on the JIT, `seconds` | 0.00075 | 0.00097 | 0.00106 | 0.00106 | 0.00109 |

| Case | v0.4.0 | `4f22e5a1` | Now |
|---|---|---|---|
| `--gpu-report` on PrintValues and SimpleMath | The report, exit 0 | "No error has been found.", no `kind` | The report, exit 0 |
| `--gpu-report --json` on the 206 corpus configs | | | None that had the report lost it |
| Cache path is a file, automatic choice | Answer, silent | Answer, silent | Answer and one warning |
| the same, forced JIT | Exit 1, usage error | Answer, silent | Answer and one warning |
| No home directory, automatic choice | Answer | `fault`, exit 1 | Answer and one warning |

In the corpus sweep, 21 configs that v0.4.0 called eligible are now reported as not eligible, each with its blocker, and one (`SlidingPuzzles`) the other way. That is what the new compiler admits, not the report, and I did not change it. Examples: `GameOfLife`, `MCWriteThroughCache`, `MCFlashWithMutex`, `MCbtree`.

## Checks of the second round

Product code last changed in `03ded9ea`. The three commits after it change only test files, so a product result from `03ded9ea` holds for `a3636831`.

| Check | At | Result |
|---|---|---|
| `cargo fmt --check` (workspace, `xtask`), clippy `-D warnings` (workspace, `xtask`), `check-arch`, `check-internal-ids`, `xtask` tests filtered by `bench` | `03ded9ea` | pass |
| `crates/host` clippy, features `lean` and `dynamic,lean` | `03ded9ea` | pass |
| `crates/host` tests, `--features dynamic,lean` | `03ded9ea` | pass but 5 of the 27 in `stops`, which compared measured times |
| `crates/host` `--test stops`, after the test fix | `711a40ed` | 27 pass |
| `warpspec-abi` and `warpspec-interp`, all tests | `e845bfc3` | pass |
| `warpspec` unit tests (`--bins`) | `e845bfc3` | 205 pass |
| `cargo check --target aarch64-apple-darwin -p warpspec --bins` | `a3636831` | pass. Types only: nothing was linked or run, and test code was not checked |
| `tests/check.rs` | `a3636831` | **Stopped at 97 of 227**: 96 pass, 1 fails as on the base commit (`a_model_value_key_on_an_initial_tuple_is_tlcs_error`) |
| `soundness_audit`, modules this change reaches | `a3636831` | **Stopped**: none failed. Of the 80 tests chosen, 20 pass and 60 were not run (listed under "What is left"). 70 tests of other modules passed besides |

Root suites at `e845bfc3`, all pass: `backend_contract` 19, `cache_doctor` 16, `cache_eviction` 43, `cache_warning` 7, `cli_surface` 44, `code_cache` 18, `cold_selection` 5, `compiled_stop` 1, `conform` 44, `device_result` 29, `device_walks` 19, `dfid` 41, `finalize_fixtures` 8, `forced_backends` 2, `fv_speculation_adoption` 8, `generate_mode` 28, `gpu_report` 15, `native_package` 21, `output_safety` 10, `parity_modes_and_determinism` 8, `progress` 20, `runner_wire` 17, `schema` 28, `search_time` 7, `single_binary` 2, `tier0` 41, `tier0_io` 16, `tier0_liveness` 7.

Three root suites had one failure each in that run:

- `claim_decode_and_view_replay`, 16 of 17: `a_graph_dump_holds_the_steps_before_a_view_raised` had no memory for a 256 MiB stack while two builds ran. It passes alone at `711a40ed`.
- `rustc_package`, 15 of 16: compared measured times. 16 of 16 at `a3636831`.
- `warm_traced_cache`, 6 of 7: expected `build_s` 0. 7 of 7 at `563154ea`.

Root suites at `a3636831`, all pass: `fp128` 17, `handles` 4, `live_spill` 4, `parallel_search` 7, `print_order` 15, `rustc_package` 16, `symmetry_generated` 10, `tlc` 126, `tool_frames` 72, `trap_reasons` 4.

New tests, run against `4f22e5a1`: `tests/search_time.rs` 6 of 7 fail, `tests/cache_warning.rs` 5 of 7, and the new one of `tests/gpu_report.rs` fails. The other three state what must not change: a stopped check keeps its compile times, `--json`, `--quiet` and `--no-cache` do not warn, and looking for the problem leaves no file.

Corpus sweep of `--gpu-report --json`, both versions, 206 configs, made with the debug build of `dfb6793c`. Three reports did not fit its 40 s limit: `EWD998ChanID_export` and `EWD998ChanID_shiviz` need about 205 s, and `CarTalkPuzzle` Model_3 was stopped after 300 s. v0.4.0 gave a generation error for all three. Two configs end without a report, as they should: `Hanoi` Model_1 has a Java override and `SmokeEWD998_SC` would run a process.

## Not run in the second round

- Anything on a GPU. The time a device run spends on its kernels (`src/device/`) is compiled and linted for CUDA. The Metal part (`src/device/metal.rs`) is only type-checked from Linux. Please build and run it on macOS before a release.
- macOS and Windows, for the cache warning too. A read-only directory was not tried, because this machine runs as root; the tests put files where directories belong.
- A release build of this branch, so its times against v0.4.0's are not compared.
- The unfiltered `soundness_audit`, `cross_product`, the completion panel and the other release-only checks.
- `results/release-inventory.json` needs nothing: no test it lists was added, renamed or removed.
- `cloud/cranelift-only` is not merged, as you asked. It will conflict in `src/dispatch.rs`, `src/cache.rs`, `src/cache/health.rs` and their tests.


# First round, accepted at `4f22e5a1`

## Output safety, `doctor`, `cache status` and cache ownership

Branch `cloud/cli-reports`, base `7e32ce302792ae7a87953215552dada455f66dd8`.

## What changed

1. **Outputs never overwrite inputs.** One rule, `Outputs` in `crates/interp/src/load/outputs.rs`, serves `gen`, `check` and `warpspec tlc`. Every path a command will write is compared, as the file it leads to, with every file it reads and every other output, before anything is written. It covers links, hard links, letter case, the default manifest beside an output, TLC's numbered simulation files, and a new `.tla` file that would hide a module. The error names the option and the file. An existing plain `OUT` is replaced, as in v0.4.0.
2. **`warpspec doctor`** has v0.4.0's report and JSON names again, with a hint per problem and a last line that says whether the machine is ready. `cache.corrupt`, `cache.other_target` and `cache.legacy_bytes` are kept or added.
3. **`warpspec cache status`** prints a summary by area. JSON has v0.4.0's fields and the list of single entries. `clean` and `prune` have v0.4.0's names for what they report.
4. **The cache never deletes or replaces a file WarpSpec did not write.** `src/cache/entry.rs` is the one owner of "did WarpSpec write this": the file's header, or a directory's marker plus the absence of any unknown file. Removing and publishing both ask it.
5. **Marked directories** with an unknown file are kept whole. Symbolic links are never followed or removed.
6. **Old tests** are restored; see the table at the end.

Also fixed on the way:

- CUDA kernels' staged files were never counted or removed, so they could grow without limit. They are now.
- A check's weekly sweep of old releases' files read their ages before taking those releases' locks, so it could delete one rewritten in between. It reads them again under the locks.
- On Windows the default cache had moved from `%LOCALAPPDATA%\warpspec` to `~/.cache/warpspec`, while the spill directory had not. It is back. Tested as a function on Linux only.
- `warpspec tlc` marks a stop of the compiler with its hint line again.
- `cache prune --max-age -3` names the option again.
- `xtask`'s tests did not compile with rustc 1.100.1 (`xtask/src/sentinel.rs`, one missing type).

## Differences from v0.4.0, accepted by the owner

| Difference | v0.4.0 | This branch | Why it stands |
|---|---|---|---|
| `just_written_entry_survives_when_larger_than_cap_and_zero_cap` | An entry larger than the limit stayed, so the next check was warm | The limit is strict: the next check compiles again | Task 3 asks that the cap hold for everything. Answers are equal; only speed under a limit smaller than one model differs |
| `missing_runtime_fails_the_doctor` | Exit 1, and `check` refused too | Reported, exit 0 | Only `--cpu-backend rustc` reads these sources, and that backend is leaving |
| `a_running_check_keeps_its_cache` | `cache clean` was refused while any check ran | It is refused only while a check reads or publishes | The check has what it needs by then; a test cleans beside a running check |
| `gen` with an `OUT` that does not exist and has no extension | Wrote a file | Makes a directory | Already a tested contract of this branch (`tests/gen_outputs.rs`) |
| `legacy` build directory `runner/` at the cache root | Did not exist | Shown as `other`, kept | It has no marker, so nothing proves who wrote it |

## Decisions

- The task names this branch and forbids trailers, so I followed it over the session's default branch name and commit footer.
- `doctor` fails only for the cache: an unusable directory, layout, area or lock, an invalid limit, or a damaged image. No GPU, no Rust or a CPU without JIT never fails it.
- Names whose meaning changed got new ones. The list of entries is `entry_list`, because `entries` was a count in v0.4.0. The branch's own `jit`, `runtime.available`, `rust.optional`, `cache.cache_dir`, `removed_entries`, `removed_bytes`, `remaining_entries` and `leased_entries` are gone in favor of v0.4.0's names or their pattern.
- `cache.corrupt` lists only files with WarpSpec's header. A file without it is somebody else's, and shown as `other`.
- Under the default limit, cargo build directories are outside the cap, as the docs already said. A limit the user sets includes them. NVRTC is never counted.
- v0.4.0's `v1/tmp`, `v1/spill` and `v1/target-oxide`, and headerless records of release 0.2, are shown as `other` and kept, since nothing in them proves who wrote them.
- Files a model writes itself (`IOUtils`), and the `--checkpoint` and `--spill` directories, are outside the output rule.
- `--install-nvrtc` is not part of this branch, and NVRTC libraries in the cache are recognized and cleaned but not used.
- The planted runner's file name is one constant in `tests/support/cache.rs`. Written inline, `check-arch` took the planted files for a test that looks up its own binary.

## Comparison with TLC and v0.4.0

| Case | TLC | v0.4.0 | Base of this branch | Now |
|---|---|---|---|---|
| An output that names the spec, cfg or a module: 48 cases over `gen`, `check` and `tlc`, also through links | n/a | `gen` refused; `check --dump-dot` replaced the spec | Replaced inputs, exit 0 | 48 of 48 refused or harmless, every input unchanged |
| `specs` lock model, 20 distinct, 49 generated, with foreign files at the cache's names | not run | Answered, kept them | Answered, deleted and replaced them | Answered, kept them |
| `GenStop` (`-dfid 3`) | Error while computing initial states: set `{1}` compared with `1` | Stopped, generator limit | Same error as TLC | Same error as TLC |
| `EWD998PCal`, N = 2, default check | 13,840 generated, 2,360 distinct, depth 24, no error | ok, 13,840 generated, 2,360 distinct, depth 24 | not run | the same, through the interpreter |
| `EWD998PCal`, N = 2, forced JIT | n/a | Refused, exit 1 | not run | Refused, exit 1 |
| `EWD998PCal`, N = 3 as shipped, forced JIT | n/a | Refused, exit 1 | not run | Refused, exit 1 |
| `InternShapes`, JIT, `--cache-max 1`, twice | not run | 107 distinct, second run warm | not run | 107 distinct, second run cold |

TLC read `TLAPS` from `crates/modules/tlapm`. The changelog's claim that the JIT runs this model is corrected.

## Checks

Commits after `84151cbe` change only tests (`git diff --stat 84151cbe HEAD`), so product results from that commit hold for the last one, `4f22e5a1`.

| Check | At | Result |
|---|---|---|
| `cargo fmt --check` (workspace, `xtask`), clippy `-D warnings` (workspace, `xtask`), `check-arch`, `check-internal-ids` | `4f22e5a1` | pass |
| `warpspec` unit tests 205, `cache_eviction` 43, `cache_doctor` 16, `output_safety` 10, `schema` 28, `cli_surface` 44, `code_cache` 18, `gen_outputs` 6, `single_binary` 2 | `4f22e5a1` | pass |
| `tests/tlc.rs` | `8a707f9a` | 126 pass |
| `tests/check.rs`, whole | `4f22e5a1` | 225 pass, 2 fail as on the base commit, below |
| `tests/tier0.rs`, whole | `4f22e5a1` | 41 pass |
| `soundness_audit`, modules `shadowing`, `hostile_text`, `gen_error_class`, `stop_cause`, `tool_answers`, `emitted_stop`, `warm_cache`, `generator_record`, `speculative` | `84151cbe` | 133 pass, 3 failed for want of `third_party/CommunityModules`; those 3 pass with the repository's own copy put there |
| `warpspec-tlc-value` and `warpspec-interp` `--lib`, `community` | `84151cbe` | pass |
| `warpspec-cuda`, all tests that need no GPU | `84151cbe` | pass |
| `warpspec-abi`, `warpspec-cachefile`, `warpspec-cranelift` | `8a707f9a` | pass but one, below |
| `warpspec-syntax` | `8a707f9a` | pass but three, below |
| `xtask` | `84151cbe` | pass but four; those four pass with `JAVA_TOOL_OPTIONS` unset or a UTF-8 locale, which this machine lacks |

Tests that still fail here:

- `a_probe_cannot_reach_a_verdict` (`warpspec-cranelift`): one of its nine compile-fail cases differs in the compiler's wording. It fails the same way on the base commit with rustc 1.100.1. I did not rewrite the expected text.
- `periodic_section`, `every_accepted_spec_lowers` and `huang_levels_recursion_and_sources` (`warpspec-syntax`): they read submodules of `tlaplus/Examples`, CommunityModules' tests and the full TLAPS library, which are not on this machine. I did not fetch repositories the task does not name. Every rejected spec in the second one is a missing file.
- `a_model_value_key_on_an_initial_tuple_is_tlcs_error` and `random_walks_check_several_temporal_properties` (`tests/check.rs`): **v0.4.0 answered both (exit 75; exit 0 and 13), and the base commit already stops.** The binary of the base gives the same stops, so this work did not cause them. They are losses for whoever owns those areas.

New tests shown failing without their fix: the output rule (the base build replaced the inputs), foreign files (the base build deleted and replaced them) and the second reading of ages.

## Not run

- The unfiltered `soundness_audit`, `cross_product`, the completion panel, the corpus comparison and the release-only checks.
- Anything on macOS, Windows, Metal or an NVIDIA GPU. So the doctor's Metal and NVIDIA lines, the Windows cache directory and letter case on real case-insensitive disks are tested only as functions.
- The root suites this change does not reach.

## `results/release-inventory.json`

Not edited, and it needs nothing from this work: it lists `cross_product` and audit tests, and none of those were added, renamed or removed.

## Open problems

- The size limit does not cover cargo build directories by default, nor NVRTC ever, so only these can grow without a limit. Both are as documented, and build directories go with the rustc backend.
- The two lost answers above.
- `symlinked_release_in_stamped_target_dir_is_refused_before_cargo` of v0.4.0 has no replacement. It guards the rustc backend's build directory, and matters only if that backend stays.

## v0.4.0's tests

All 91 rows of `cli-reports.tsv`. Every current test named here exists in the tree.

| v0.4.0 test | Where it is protected now, or why not |
|---|---|
| `a_checked_model_dir_is_stamped_and_a_copy_under_another_key_is_foreign` | `a_directory_under_another_key_or_without_its_marker_is_foreign` (`src/cache/inventory/tests.rs`) |
| `a_clean_that_found_no_layout_never_deletes_one_made_after` | `a_missing_or_empty_cache_is_reported_and_not_created` (`tests/cache_doctor/status.rs`); `nothing_is_removed_while_a_process_uses_the_cache` (`tests/cache_eviction/older.rs`). The race itself has no test: a clean that saw nothing removes nothing, and any other scans again once it holds the layout |
| `a_finished_tree_holding_anything_else_or_edited_is_refused` | `a_listed_tree_holds_exactly_what_its_manifest_says` (`src/cache/inventory/tests.rs`). Refusing such a tree before a build belongs to the leaving rustc backend |
| `a_foreign_file_at_the_next_ptx_key_is_never_replaced` | `a_foreign_file_at_a_kernel_name_is_never_read_or_replaced`, `a_ptx_name_holding_no_ptx_is_compiled_around_and_kept` (`crates/cuda/src/compile.rs`) |
| `a_foreign_file_at_the_next_write_key_is_never_replaced` | `a_check_never_replaces_a_foreign_file_it_needs_the_name_of` (`tests/cache_eviction/ownership.rs`) |
| `a_mixed_legacy_target_is_foreign_to_trim_prune_and_clean` | `a_directory_with_an_unknown_file_is_kept_until_the_file_is_gone`, `another_projects_build_directory_is_never_taken` (`tests/cache_eviction/ownership.rs`) |
| `a_module_in_a_mixed_legacy_target_is_the_one_a_check_loads` | `a_module_in_an_old_build_directory_is_the_one_a_check_loads` (`tests/cache_eviction/ownership.rs`) |
| `a_symlinked_code_area_is_skipped_by_status_prune_clean_and_trim` | `symlinks_are_never_followed_or_removed` (`tests/cache_eviction/ownership.rs`); `symlinked_areas_never_contribute_entries_or_lose_files` (`tests/cache_eviction.rs`) |
| `a_warm_check_maps_its_file_and_leaves_the_rest_of_the_directory` | `warm_use_preserves_the_image_and_zero_budget_bypasses_it` (`tests/code_cache.rs`); `a_warm_check_and_one_without_a_cache_evict_nothing` (`tests/cache_eviction/limit.rs`) |
| `cargo_1_100_nested_build_units_are_the_runner_s` | `nested_build_units_are_the_runners` (`src/cache/inventory/tests.rs`) |
| `clean_all_keeps_foreign_files_in_scratch_spill_and_nvrtc_entries` | `only_nvrtc_installs_their_manifest_describes_are_cleaned`, `files_named_as_entries_without_their_headers_are_never_removed` (`tests/cache_eviction/ownership.rs`). Scratch and spill are no longer in the cache; what v0.4.0 left there is kept as `other` |
| `clean_and_prune_delete_only_what_warpspec_wrote` | `files_named_as_entries_without_their_headers_are_never_removed`, `a_directory_with_an_unknown_file_is_kept_until_the_file_is_gone` (`tests/cache_eviction/ownership.rs`) |
| `code_budget_keeps_foreign_wscode_named_file_missing_magic` | `files_named_as_entries_without_their_headers_are_never_removed` (`tests/cache_eviction/ownership.rs`), whose check trims to one byte |
| `foreign_build_without_marker_or_with_foreign_out_file_survives_trim_prune_and_clean` | `a_build_directory_holds_only_what_cargo_and_rustc_write` (`src/cache/inventory/tests.rs`); `a_directory_with_an_unknown_file_is_kept_until_the_file_is_gone` (`tests/cache_eviction/ownership.rs`) |
| `foreign_cargo_target_is_never_deleted_and_legacy_target_is_atomic` | `another_projects_build_directory_is_never_taken` (`tests/cache_eviction/ownership.rs`); `older_locks_keep_only_what_older_releases_wrote` (`tests/cache_eviction/older.rs`) |
| `foreign_files_inside_hex_named_cache_trees_are_other_and_never_deleted` | `a_directory_with_an_unknown_file_is_kept_until_the_file_is_gone` (`tests/cache_eviction/ownership.rs`) |
| `foreign_json_and_unheaded_files_across_areas_survive_check_prune_clean_and_eviction` | `files_named_as_entries_without_their_headers_are_never_removed` (`tests/cache_eviction/ownership.rs`) |
| `foreign_ptx_out_and_scratch_files_survive_prune_and_clean` | `files_named_as_entries_without_their_headers_are_never_removed` (`tests/cache_eviction/ownership.rs`) |
| `foreign_tree_in_targets_and_other_cache_areas_survives_trim_prune_and_clean` | `a_directory_with_an_unknown_file_is_kept_until_the_file_is_gone` (`tests/cache_eviction/ownership.rs`) |
| `incomplete_bundled_or_runtime_with_foreign_file_is_refused_and_preserved` | `a_directory_with_an_unknown_file_is_kept_until_the_file_is_gone` (`tests/cache_eviction/ownership.rs`). Checks no longer write `bundled/` |
| `only_nvrtc_installs_with_their_manifest_are_cleaned` | `only_nvrtc_installs_their_manifest_describes_are_cleaned` (`tests/cache_eviction/ownership.rs`) |
| `symlinked_code_dir_never_reads_touches_writes_or_removes_external_files` | `symlinks_are_never_followed_or_removed` (`tests/cache_eviction/ownership.rs`); `symlinks_at_the_leaf_parent_or_intermediate_ancestor_are_refused_and_left_untouched` (`crates/cachefile/src/tests.rs`) |
| `symlinked_models_dir_never_deletes_external_lock_files` | `symlinks_are_never_followed_or_removed` (`tests/cache_eviction/ownership.rs`) |
| `symlinked_release_in_stamped_target_dir_is_refused_before_cargo` | **Not protected.** A rule of the rustc backend's build step, which another session removes. Cleanup of such a tree: `symlinks_are_never_followed_or_removed` (`tests/cache_eviction/ownership.rs`) |
| `symlinks_are_never_followed_or_deleted_by_eviction_or_prune` | `symlinks_are_never_followed_or_removed` (`tests/cache_eviction/ownership.rs`) |
| `unexpected_files_and_same_length_edits_make_trees_unowned` | `a_listed_tree_holds_exactly_what_its_manifest_says` (`src/cache/inventory/tests.rs`) |
| `unexpected_user_files_in_runtime_bundled_models_and_targets_survive_clean_prune_and_eviction` | `a_directory_with_an_unknown_file_is_kept_until_the_file_is_gone` (`tests/cache_eviction/ownership.rs`) |
| `unstamped_model_dirs_and_foreign_format_files_are_never_counted_or_deleted` | `files_named_as_entries_without_their_headers_are_never_removed` (`tests/cache_eviction/ownership.rs`); `a_directory_under_another_key_or_without_its_marker_is_foreign` (`src/cache/inventory/tests.rs`) |
| `warm_hits_never_touch_files_outside_the_cache_through_symlinks` | `symlinks_at_the_leaf_parent_or_intermediate_ancestor_are_refused_and_left_untouched` (`crates/cachefile/src/tests.rs`); `symlinked_ptx_cache_dir_never_reads_touches_or_writes_outside` (`crates/cuda/src/compile.rs`) |
| `a_file_larger_than_any_the_cache_writes_is_a_miss_and_is_replaced` | `an_image_larger_than_any_written_is_replaced` (`tests/cache_eviction/limit.rs`) |
| `a_protected_build_directory_over_the_cap_crowds_out_no_runner` | `a_build_directory_crowds_out_no_runner` (`tests/cache_eviction/limit.rs`) |
| `a_speculative_lookup_refreshes_nothing_until_it_is_adopted` | No longer applies: no CPU generation runs beside a pending GPU probe, and the probe gate is gone |
| `a_write_removes_other_builds_and_evicts_the_least_recently_used_past_the_budget` | `images_go_least_recently_used_first`, `what_no_check_reads_goes_at_any_limit` (`tests/cache_eviction/limit.rs`) |
| `an_unprotected_build_directory_over_the_cap_goes_before_runners_that_fit` | `an_entry_over_the_limit_crowds_out_none_that_fit`, `a_build_directory_crowds_out_no_runner` (`tests/cache_eviction/limit.rs`) |
| `concurrent_checks_under_tight_cap_all_succeed` | `concurrent_checks_under_a_tight_limit_answer_and_keep_to_it` (`tests/cache_eviction/limit.rs`) |
| `concurrent_writes_keep_the_newest_files_within_the_budget` | `concurrent_checks_under_a_tight_limit_answer_and_keep_to_it` (`tests/cache_eviction/limit.rs`) |
| `default_128_mib_cap_evicts_excess_managed_entries_and_protects_nvrtc` | `the_default_limit_holds_for_what_a_check_leaves_and_spares_nvrtc` (`tests/cache_eviction/limit.rs`) |
| `default_cap_is_128_mib_and_limits_parse` | `sizes_and_limits_parse` (`src/request.rs`); `status_shows_the_limits_in_force` (`tests/cache_doctor/status.rs`) |
| `just_written_entry_survives_when_larger_than_cap_and_zero_cap` | **Behavior differs, for the owner** (see Differences): the limit is strict. What holds now: `a_tight_limit_empties_every_area_but_nvrtc` (`tests/cache_eviction/limit.rs`); `a_zero_cache_limit_keeps_no_jit_code` (`tests/cache_eviction.rs`) |
| `no_cache_never_evicts_what_earlier_checks_cached` | `a_warm_check_and_one_without_a_cache_evict_nothing` (`tests/cache_eviction/limit.rs`) |
| `nothing_is_evicted_until_the_session_that_wrote_ends` | `a_clean_beside_a_running_check_changes_no_answer` (`tests/cache_eviction/older.rs`); `a_leased_runner_outlives_cleanup_and_its_unleased_neighbor_does_not` (`tests/cache_eviction.rs`). A check no longer holds the lock while it runs, and needs nothing from the cache by then |
| `ptx_warm_hit_refreshes_stale_mtime_for_lru_pruning` | `ptx_cache_hits_refresh_stale_mtimes_hourly_and_report_actual_writes` (`crates/cuda/src/compile.rs`); `prune_takes_the_oldest_across_areas` (`tests/cache_eviction/limit.rs`) |
| `recent_other_build_code_survives_tight_code_cache_budget` | No longer applies: the budget is enforced only under the exclusive lock, so no other build's check is using a file. `nothing_is_removed_while_a_process_uses_the_cache` (`tests/cache_eviction/older.rs`) |
| `speculative_generation_does_not_evict_while_gpu_probe_is_pending` | No longer applies, as `a_speculative_lookup_refreshes_nothing_until_it_is_adopted` |
| `stale_build_directories_go_whatever_the_cap` | `what_no_check_reads_goes_at_any_limit` (`tests/cache_eviction/limit.rs`) |
| `unlimited_disables_eviction_and_invalid_cap_fails_explicitly` | `an_unlimited_cache_loses_nothing`, `prune_takes_its_limit_from_the_environment` (`tests/cache_eviction/limit.rs`); `status_shows_the_limits_in_force` (`tests/cache_doctor/status.rs`); `environment_whitespace_is_unset_and_valid_values_are_typed` (`src/request.rs`) |
| `warm_hit_never_evicts_even_when_cache_exceeds_cap` | `a_warm_check_and_one_without_a_cache_evict_nothing` (`tests/cache_eviction/limit.rs`) |
| `write_time_eviction_covers_all_managed_areas_and_stale_versions_first` | `what_no_check_reads_goes_at_any_limit`, `a_tight_limit_empties_every_area_but_nvrtc` (`tests/cache_eviction/limit.rs`) |
| `a_cache_dir_that_is_a_file_is_refused` | `a_cache_directory_that_is_no_directory_is_refused` (`tests/cache_doctor/status.rs`) |
| `a_cache_dir_that_is_not_utf8_is_reported` | `a_cache_directory_that_is_not_utf8_is_reported` (`tests/cache_doctor/status.rs`) |
| `a_zero_budget_turns_the_code_cache_off_and_clean_empties_it` | `warm_use_preserves_the_image_and_zero_budget_bypasses_it` (`tests/code_cache.rs`); `a_clean_beside_a_running_check_changes_no_answer` (`tests/cache_eviction/older.rs`) |
| `byte_counts_and_days_parse` | `sizes_and_limits_parse` (`src/request.rs`); `prune_refuses_ages_and_sizes_it_cannot_read` (`tests/cache_eviction/limit.rs`); `byte_counts_print_in_the_unit_that_fits` (`src/commands/cache/report.rs`) |
| `cache_prune_uses_configured_cap_and_covers_all_managed_areas` | `prune_takes_its_limit_from_the_environment`, `a_tight_limit_empties_every_area_but_nvrtc` (`tests/cache_eviction/limit.rs`) |
| `clean_keeps_nvrtc_locks_and_foreign_files_by_default` | `only_nvrtc_installs_their_manifest_describes_are_cleaned`, `files_named_as_entries_without_their_headers_are_never_removed` (`tests/cache_eviction/ownership.rs`); `an_nvrtc_install_in_progress_keeps_only_nvrtc` (`tests/cache_eviction/older.rs`) |
| `clean_keeps_nvrtc_unless_asked` | `only_nvrtc_installs_their_manifest_describes_are_cleaned` (`tests/cache_eviction/ownership.rs`) |
| `clean_picks_areas_and_tolerates_a_missing_cache` | `areas_require_ownership_and_clean_respects_the_layout_lock`, `age_size_and_scope_preserve_unmanaged_files` (`tests/cache_eviction.rs`); `a_missing_or_empty_cache_is_reported_and_not_created` (`tests/cache_doctor/status.rs`) |
| `clean_without_a_layout_touches_neither_v1_nor_nvrtc_unlocked` | `a_missing_or_empty_cache_is_reported_and_not_created` (`tests/cache_doctor/status.rs`) (no layout is made); `an_nvrtc_install_in_progress_keeps_only_nvrtc` (`tests/cache_eviction/older.rs`) (with a layout) |
| `prune_below_its_limit_still_sweeps_partial_files_dead_writers_left` | `prune_below_its_limit_still_removes_staged_files` (`tests/cache_eviction/limit.rs`) |
| `prune_by_age_evicts_managed_entries_unused_that_long` | `prune_takes_the_oldest_across_areas` (`tests/cache_eviction/limit.rs`) |
| `prune_by_bytes_evicts_stale_and_least_recently_used_managed_entries` | `prune_takes_the_oldest_across_areas` (`tests/cache_eviction/limit.rs`) |
| `prune_refuses_an_age_that_overflows` | `prune_refuses_ages_and_sizes_it_cannot_read` (`tests/cache_eviction/limit.rs`) |
| `status_reports_a_populated_cache_by_area` | `status_sums_each_area_and_names_every_entry` (`tests/cache_doctor/status.rs`) |
| `status_reports_an_empty_or_missing_cache` | `a_missing_or_empty_cache_is_reported_and_not_created` (`tests/cache_doctor/status.rs`) |
| `times_print_as_utc` | `times_print_as_utc` (`src/commands/cache/report.rs`) |
| `unreadable_layout_and_area_fail_prune_and_clean` | `an_unreadable_layout_or_area_is_an_error` (`tests/cache_doctor/status.rs`) |
| `a_cache_lock_holder_defers_the_trim` | `nothing_is_removed_while_a_process_uses_the_cache` (`tests/cache_eviction/older.rs`) |
| `a_check_sweeps_legacy_entries_unchanged_for_the_grace_period` | `a_check_sweeps_old_entries_after_a_week` (`tests/cache_eviction/older.rs`) |
| `a_running_check_keeps_its_cache` | `a_clean_beside_a_running_check_changes_no_answer` (`tests/cache_eviction/older.rs`). A clean is no longer refused for the whole run; the check's answer does not change |
| `a_whole_legacy_target_is_build_data` | `status_sums_each_area_and_names_every_entry` (`tests/cache_doctor/status.rs`) |
| `clean_and_prune_wait_for_processes_using_the_cache` | `nothing_is_removed_while_a_process_uses_the_cache`, `an_nvrtc_install_in_progress_keeps_only_nvrtc` (`tests/cache_eviction/older.rs`) |
| `legacy_entries_outside_the_layout_are_never_trimmed_or_pruned` | `prune_and_a_checks_trim_leave_fresh_old_entries` (`tests/cache_eviction/older.rs`) |
| `legacy_locks_keep_only_legacy_entries_from_clean` | `older_locks_keep_only_what_older_releases_wrote` (`tests/cache_eviction/older.rs`) |
| `the_legacy_sweep_rereads_ages_under_the_locks` | `an_old_entry_written_after_the_scan_is_kept` (`src/cache/tests.rs`). The branch had lost the rule; restored |
| `an_nvrtc_without_the_gpu_s_target_does_not_fit` | `a_library_without_the_gpus_target_does_not_fit` (`crates/cuda/src/nvrtc.rs`) |
| `doctor_fails_when_a_layout_area_or_lock_is_not_what_a_check_uses` | `a_layout_part_of_the_wrong_kind_fails_the_doctor` (`tests/cache_doctor/doctor.rs`) |
| `doctor_fails_when_a_layout_lock_is_read_only` | `a_read_only_layout_part_fails_the_doctor_until_it_is_writable` (`tests/cache_doctor/doctor.rs`) |
| `doctor_fails_when_an_existing_layout_area_is_read_only` | `a_read_only_layout_part_fails_the_doctor_until_it_is_writable` (`tests/cache_doctor/doctor.rs`) |
| `doctor_fails_when_v1_layout_is_file_symlink_or_non_regular_lock` | `a_layout_part_of_the_wrong_kind_fails_the_doctor` (`tests/cache_doctor/doctor.rs`) |
| `doctor_fails_with_a_cache_that_cannot_be_written` | `a_cache_that_cannot_exist_fails_the_doctor` (`tests/cache_doctor/doctor.rs`) |
| `doctor_fails_with_invalid_cache_cap_env` | `an_invalid_limit_fails_the_doctor_and_names_the_variable` (`tests/cache_doctor/doctor.rs`) |
| `doctor_finds_the_metal_gpu_on_apple_silicon` | `doctor_finds_the_metal_gpu_on_apple_silicon` (`tests/cache_doctor/doctor.rs`); compiled only on macOS, so not run here |
| `doctor_reports_a_ready_machine` | `a_ready_machine_is_described_in_full` (`tests/cache_doctor/doctor.rs`) |
| `generator_reports_builtin` | `a_ready_machine_is_described_in_full` (`tests/cache_doctor/doctor.rs`) |
| `missing_runtime_fails_the_doctor` | **Behavior differs, for the owner** (see Differences): missing runtime sources are reported and do not fail the doctor, as only the rustc backend reads them. No test builds without them |
| `a_meta_record_never_overwrites_a_module_after_a_missing_import` | `a_module_after_a_missing_import_is_not_replaced` (`tests/output_safety.rs`) |
| `a_meta_record_never_overwrites_an_input_or_the_model` | `no_output_replaces_the_spec_the_cfg_or_an_imported_module`, `an_input_is_found_behind_every_other_name_for_it`, `a_file_written_beside_an_output_replaces_no_input` (`tests/output_safety.rs`) |
| `emit_lir_requires_the_lir_extension` | `emit_lir_requires_the_lir_extension` (`tests/output_safety.rs`) |
| `meta_out_refuses_new_file_shadowing_imported_module` | `a_new_file_hides_no_module` (`tests/output_safety.rs`) |
| `refuses_meta_out_over_imported_module` | `no_output_replaces_the_spec_the_cfg_or_an_imported_module` (`tests/output_safety.rs`) |
| `refuses_outputs_that_name_one_file` | `two_outputs_never_share_a_file` (`tests/output_safety.rs`) |
| `a_generation_stop_carries_its_hint` | `max_set_size_reaches_every_listing_and_leaves_intervals_walkable` (`tests/tlc.rs`). The old test's own spec now gets TLC's answer |

# Every task and answer received

Verbatim, in order. Times are UTC.

### The brief (2027-01-02T01:11Z)

> You work alone in a cloud VM on WarpSpec, a Rust TLA+ model checker, on branch `cloud/cli-reports`. Read `AGENTS.md` first: it is binding. WarpSpec must give TLC's verdict, counts and trace, or stop with an error, and v0.5.0 must still answer everything v0.4.0 answered correctly. Quality matters more than speed. Nobody can answer questions: decide from these rules, and write down what you decided and why.
>
> ## Machine
> 4 vCPUs, 16 GB RAM, 30 GB disk, no GPU and no `ptxas`. Before building: `export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=3 CUDA_VISIBLE_DEVICES= WARPSPEC_NO_GPU=1`. Use stable Rust through rustup if the preinstalled one is older than the workspace needs. Run long commands in the background with a log file, never several cargo commands at once in one checkout, and watch `df -h`.
>
> References to install outside the checkout:
> - TLC: build `tla2tools.jar` from tlaplus commit `faafd1753ce53f89ea378419a697cfd2c905f3b7`, the way `.github/workflows/fuzztla-nightly.yml` does, with Java 21, and download the CommunityModules jar that workflow pins. Put both in `tools/` of the checkout (Git ignores them). If the source cannot be fetched, use the jar of the tlaplus v1.8.0 release and say so in the report.
> - WarpSpec v0.4.0: `warpspec-v0.4.0-x86_64-unknown-linux-gnu.tar.gz` from this repository's v0.4.0 GitHub release.
> - Example specs, if you need them: `https://github.com/tlaplus/Examples` at `286420be1` in `corpus/examples`.
>
> ## Rules
> - TLC decides what is right, v0.4.0 decides what must still be answered. Compare exit code, generated, distinct, depth, violated property or error, trace and printed lines, never only "no error".
> - Anything that worked in v0.4.0 and would stop working is a loss, and only the owner of the project approves a loss, by name. Never turn an expected answer into an expected stop, delete a test or weaken an assertion to get green, unless this brief names it. If a test has to go, name the test that protects the behavior now.
> - Fix the rule in its one owner, not the single case. Show each new test failing without the fix. Never run the unfiltered `soundness_audit`.
> - Before you finish: `cargo fmt --all -- --check`, clippy with `-D warnings` for the workspace and for `xtask`, the full `--lib` and integration tests of each crate you changed, the root suites and filtered `soundness_audit` modules your change reaches, `cargo xtask check-arch` and `cargo xtask check-internal-ids`. Say exactly what you did not run.
> - Commits: small, subject of at most 50 characters, the same author and committer as `git log -1 --format='%an <%ae>'` on this branch, no AI credit, no `Claude-Session` or other trailers, no planning labels. Update the documentation and changelog lines your change makes wrong.
> - Push only to `cloud/cli-reports` and `cloud/cli-reports-report`. Never force-push, never open a pull request, never start or change GitHub workflow runs, never touch other branches, issues or releases.
> - Do not edit `results/release-inventory.json`. Say what it needs.
>
> ## Keep work safe
> Push your first commit or report within about 15 minutes, and then at least every 30 minutes, work in progress included. A usage limit can pause you at any time: continue from the pushed state when you are resumed.
>
> Keep `REPORT.md` on the separate branch `cloud/cli-reports-report`, which holds only that file (`git worktree add --orphan`). First line: `WORKING`, `BLOCKED: reason` or `DONE: full commit SHA`. Then: what changed, decisions with reasons, the comparison table with TLC and v0.4.0, checks with their results, what was not run, and open problems. First push it within 15 minutes with: whether the clone, the push, the toolchain, TLC and the v0.4.0 binary work, free disk, and the time `cargo check --locked -p warpspec --tests` took.
>
> # Your task
> **Fix one data loss and restore two status commands.** Work in this order, one or more commits each, and push each when it is finished.
>
> **1. Outputs must never overwrite inputs.** `warpspec gen SPEC CFG OUT --manifest F` replaces F without a word and exits 0 when F is the spec, the cfg or an imported module. So do `--emit-lir`, `--emit-wscode`, `--emit-msl` and `--emit-cuda`. v0.4.0 refused any output that named an input or another output (`distinct_outputs`, `refuse_shared_meta` and `with_outputs` in `git show v0.4.0:crates/gen/src/lib.rs`), with tests `a_meta_record_never_overwrites_an_input_or_the_model` and `refuses_outputs_that_name_one_file`. Both tests were deleted.
> - Write one rule with one owner: every path the command will write is checked against every path it read or will read (spec, cfg, imported modules, and for a new `.tla` file also the places where it would hide a module) and against every other output. Files written beside an output count too, such as the default manifest.
> - Compare files, not spelling: relative paths, symbolic links, hard links, and letter case on file systems that ignore it. Check before anything is written, and name the option and the file in the error.
> - `warpspec check` has the same hole in both versions: `--dump-dot D.tla` replaces the spec. Use the same rule there, for `--dump-dot`, `--dump-states`, `--dump-trace-json`, `--dump-trace-tla` and the matching `warpspec tlc` options. Writing to an old output file again must still work.
> - `OUT` itself now fails with "File exists (os error 17)", where v0.4.0 said which input it was. Bring a clear message back, and check whether v0.4.0 replaced an existing plain `OUT` file. If it did, so must this branch.
>
> **2. `warpspec doctor`, text and `--json`.** Compare both binaries. v0.4.0 documented and printed: version and path, cores and whether Cranelift compiles for this CPU, the GPU (Metal, or the NVIDIA driver and NVRTC) or why there is none, `cargo` and `rustc`, the cache with its size and whether it is writable, a hint for each problem, and a last line that says whether the machine is ready. This branch prints Cranelift's internal settings and says nothing about the GPU. Restore the report and v0.4.0's JSON field names, and keep the useful new fields, such as corrupt cache entries. What no longer exists may go: cuda-oxide fields, and everything about the rustc backend, which another session is removing. If a name's meaning changed, choose a new name instead of reusing it.
>
> **3. `warpspec cache status`, text and `--json`.** v0.4.0 documented: total size, managed size against the cap (`WARPSPEC_CACHE_MAX`), size outside the cap, each area with size and entries, oldest and newest entry, and the legacy fields. This branch lists every file, one line each, which is thousands of lines. Restore the summary and the JSON fields as far as the cache still has those parts, and describe the new layout's areas in the same form. Keep the list of single entries in the JSON. Also check that the size cap still holds for everything the cache writes, and report it if an area grows without limit.
>
> Add tests on typed JSON fields, not on prose, and a schema for both reports if the repository's schema test can hold them. Update `docs/cli.md` and `CHANGELOG.md`. In the changelog, also correct the claim that `EWD998PCal` runs on the JIT: v0.4.0's JIT and this one both refuse it, and the default check answers it through the interpreter. First confirm that on this branch.
>
> Other sessions edit `src/dispatch/**`, `src/request.rs`, `src/cache/**` and `doctor` (removal of the rustc backend) and `src/tlc.rs`. Keep your edits there small and in separate commits. Use temporary cache directories in every test and every manual run.

### First message after it (2027-01-02T01:21Z)

> Three more items for you, after your three. Product code first, tests with it.
> 4. The cache must never delete or replace a file WarpSpec did not write. Today `scan_images` in src/cache/eviction.rs trusts the name: a user's file named with 64 hex characters and .wscode is deleted by `cache clean`, and src/cache/lease.rs replaces it (Replace::Any) when a check needs that key. v0.4.0 read the file's header and kept it; the check then ran without the cache. Restore that, with one owner for the question "did WarpSpec write this". `age_size_and_scope_preserve_unmanaged_files` in tests/cache_eviction.rs writes "1234" into such names and expects their deletion: give it real images, and add the foreign file that must stay. Corrupt images that do carry the header may still be rebuilt.
> 5. Marked directories: v0.4.0 kept a tree that held a file it did not know. Now the marker alone lets the whole tree go. The runner and target trees leave with the rustc backend, so restore this only for trees that remain, and for old releases' trees that `clean --old` removes. Symbolic links are never followed.
> 6. Restore v0.4.0's tests for these rules, for the size limit, for status, prune and clean, for locks, and for doctor, as far as the cache still has the parts: `git show v0.4.0:tests/cache_eviction.rs`, `tests/cache_doctor.rs`, `tests/code_cache.rs`, `src/cache.rs`, `src/cache_cmd.rs`, `src/runtime.rs`. Look for each behavior in today's tests first. End with a table: old test name, where it is protected now, or why it no longer applies.

### Second message (2027-01-02T06:03Z)

> You are resumed: an earlier limit or pause is over. Continue from your pushed state. Two additions to your rules:
> 1. Tests of v0.4.0 without a full replacement are listed per session: `git fetch origin cloud/data`, then `git show origin/cloud/data:NAME.tsv`, with the name of your branch after `cloud/`. If the file exists, each listed test is yours: bring its assertion back, or name the current test that would fail if the behavior broke. Report every name. The table comes from reading and is wrong in places. Never merge that branch.
> 2. The project's owner puts compatibility of old interfaces (a flag, an environment variable, a program name, a C or Rust interface) behind correctness, simplicity, one typed owner and ease of reasoning. What the checker can do, its speed and its test coverage are never given up that way.

### Third message (2027-01-02T10:30Z)

> Your report 4f22e5a1 is accepted: the output rule, doctor, cache status and ownership are good work. Two tasks never reached you, and one of your listed differences has to go. Same branch, same rules, one or more commits each. When all are done, write a new REPORT.md section and DONE with the new commit.
>
> 1. `check --gpu-report` on a spec that has only ASSUMEs (no behavior) prints an ordinary check result, and `--json` has no `"kind":"gpu_report"`. v0.4.0 printed the report. Examples: the corpus models PrintValues and SimpleMath; about 11 configs are affected. The option promises a report and no check, so every spec that loads gets the report, its process exits as documented, and nothing of the spec is evaluated, printed or written beyond what docs/cli.md allows for the report. Test text and JSON against docs/schema/gpu-report-v1.json.
>
> 2. `stats.seconds` and the rates made from it changed meaning. On a cold cache they now include compilation; v0.4.0 counted the search alone (corpus model MCWriteThroughCache, cold: 0.62 s here against 0.015 s; warm the same in both). Restore v0.4.0's meaning: seconds is the search, and distinct_per_s and generated_per_s follow from it. Give the compile time in a field of its own, documented and in the schema (use an existing one if it already says exactly that). Cover the JIT cold and warm, the interpreter, simulation, and a run that stopped. Read every other use of the same number (progress lines, TLC-style output, checkpoint and recovery) so that one owner measures it. Branch cloud/cli-losses changed how src/report/render/tlc.rs prints run times (c68d074a): do not edit those lines.
>
> 3. A cache directory that cannot be used: v0.4.0 named the problem on stderr and went on, this branch says nothing. Bring the warning back, once per run, for check and tlc, in text on stderr only, with no change of the answer, the exit code or stdout. Not when --no-cache is given.
>
> Accepted as you propose: the strict size limit, missing runtime sources in doctor, when cache clean is refused, the `runner/` directory shown as other, `gen` with an OUT that does not exist. EWD998PCal with N = 3 is no loss: on a faster machine this branch's base answers it in 13 s with TLC's totals, v0.4.0 in 12 s.
>
> Afterwards, not now: branch cloud/cranelift-only removes the rustc runner and its cache areas and conflicts with yours in src/cache/**, doctor and their tests. When it is finished I will ask you to merge it into your branch, since you own the ownership rules.

### Handover message (2027-01-02, about 13:35Z)

Sent by a script or another session, marked as an automated scheduled task:

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.
