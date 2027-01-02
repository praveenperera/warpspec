WORKING

# Second round: GPU report, search time, cache warning

On top of the accepted `4f22e5a1`, in these commits: `dfb6793c` (report), `412c089e`, `931020c0`, `cadf3166`, `e845bfc3`, `03ded9ea` and three test commits after it (times), `5cc320b4` (cache). The sections after this one are the first round's, with the accepted differences marked.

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

# Output safety, `doctor`, `cache status` and cache ownership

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
