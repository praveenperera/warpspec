WORKING

# Removal of the production rustc CPU backend

## Machine and references
- Clone: works. Base is `7e32ce302792ae7a87953215552dada455f66dd8` (`cloud/cranelift-only`).
- Push: works (this file).
- Toolchain: rustc and cargo 1.100.1 stable, preinstalled.
- TLC: `tla2tools.jar` built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Java 21 and Ant 1.10.15 (checksum matches the workflow). CommunityModules 202612012002 (checksum matches).
- WarpSpec v0.4.0 x86_64 Linux binary: downloaded, checksum matches, runs (`warpspec 0.4.0`).
- Free disk: 60 GB.
- `cargo check --locked -p warpspec --tests` from an empty target: 42.9 s.

## Gap table (base `7e32ce302`, nothing removed yet)

### 1. Ways a user reaches rustc today
| Way | Where | Plan |
|---|---|---|
| `check --cpu-backend rustc`, `tlc --cpu-backend rustc`, `conform --cpu-backend rustc` | `src/request.rs`, `src/tlc.rs`, `src/conform.rs` | usage error naming `jit`, `interp`, `auto` |
| `WARPSPEC_CPU_BACKEND=rustc` and `=rust` in the same three commands | `src/request.rs` | same error |
| `--build-only` with either (builds a runner, needs the cache) | `src/dispatch/build.rs` | same error; `--build-only` stays for the JIT image |
| `gen --target rust` | `src/gen.rs` | stays (emits source, compiles nothing) |
| `doctor` lines and JSON `runtime`, `cargo`, `rustc` | `src/commands/doctor.rs` | removed with the runtime tree |
| Cache: `v1/models/<key>` runners, `v1/targets/<hash>` build directories (outside the default limit) | `src/cache/` | never written; old ones counted and evicted |
| Checkpoints made by a runner | host driver | the same format as the JIT's |
| Report `cpu_backend: "rustc"`, `runner`, `runner_log`; progress name `rustc runner`; no-cargo stop | `src/report*`, `src/progress.rs` | `rustc` value, progress name and no-cargo stop go; the schema keeps `rustc` in its enum beside `c`, for reports of older releases |
| Hints that recommend it | `crates/lir/src/cpu.rs`, `crates/lir/src/gpu.rs` | reworded |

Only rustc supports: no model or option found.

### 2. States wider than 512 words (issue 202, first blocker)
Measured on a loaded shared VM, so times are rough.

| Model | TLC | v0.4.0 jit | v0.4.0 auto | v0.4.0 rustc | base jit | base auto | base rustc |
|---|---|---|---|---|---|---|---|
| Width, `--int-bits 32` (515 words, 516 on base) | 3/3/3 | stops, hint recommends `--cpu-backend rustc` | 3/3/3 by the interpreter, 0.01 s | 3/3/3, 64.5 s with the build | stops: layout limit | 3/3/3 by the interpreter, 0.01 s | stops: layout limit |
| WideBits (551 words) | 3001/3001/3001 | stops, same hint | right, interpreter, search 0.215 s | right, 223.8 s with the build, search 0.045 s | stops: layout limit | right, interpreter, search 0.194 s | stops: layout limit |

The base already lost this for rustc: the limit is now in `crates/gen/src/pipeline/schema.rs`, before any backend. Against v0.4.0 the explicit compiled route is gone and `auto` answers on the interpreter, about 4 to 5 times slower in search time on WideBits and much faster overall, as no build runs.

### 3. `specs/regress` in seven modes
Done on the base binary, 913 configs against TLC run fresh with the same options. Compared: exit code, generated, distinct, depth, trace length, violated name. Not compared: printed lines and the trace's values. rustc ran only where neither `jit` nor `auto` gave TLC's answer.

| Mode | `jit` or `auto` gives TLC's answer | No engine does | Only rustc does |
|---|---|---|---|
| plain | 849 | 57 | 0 |
| `--compact` | 593 | 313 | 0 |
| `--compact --spill` | 596 | 310 | 0 |
| `--checkpoint`, then `--recover` | 443 | 463 | 0 |
| `--dfid` | 647 | 259 | 0 |
| `--continue` | 501 | 404 | 0 |
| `--simulate` | 762 | 143 | 0 |

There is also no row where rustc agrees with TLC in any single compared field that both `jit` and `auto` miss. The counts leave out the four `*Trace.cfg` configs that run another spec's module; they are run apart.

"No engine does" is not this task's loss: the same row fails on all three engines of the base. They are stops (temporal properties with checkpoints, `--dfid`, VIEW or compaction, and similar) and, in plain mode, 28 answers that differ from TLC on purpose or by a documented TLC bug: `\cdot`, which TLC cannot run (exit 75), the 64-bit integer policy, and liveness under SYMMETRY. In 12 `--continue` rows and 1 `--simulate` row TLC itself did not end within 60 s on an infinite model, so they prove nothing.

### 4. Search speed, rustc against the JIT
Base binary, 2 threads, median of three warm runs on a shared VM with other work running, so only the ratio means anything.

| Model | Distinct states | rustc search | `jit` search | JIT / rustc | rustc build |
|---|---|---|---|---|---|
| `MCKVSSafetySmall` | 3,409,605 | 1.96 s | 2.20 s | 1.1 | 41 s |
| `EWD998_N3_safety` | 1,520,618 | 0.48 s | 0.57 s | 1.2 | 8 s |
| `PaxosCommit` | 1,321,761 | 0.72 s | 0.99 s | 1.4 | 12 s |
| `Grid` | 1,874,161 | 0.05 s | 0.06 s | about 1.2 | 6 s |

Totals agree on every run. A user loses 10 to 40 % of search speed on a model already built, and saves the build.

## Findings checked
- The base's runner cache key leaves out cargo configuration (`src/runner/rustc.rs` removes `RUSTFLAGS` and similar variables, but rustflags in a cargo config file reach the build and not the key). v0.4.0 digested them. The reference build's key will cover them.
- The unpacked runtime tree is only used by the rustc runners, so it and its lost repair leave the product together.

## What changed
- `crates/reference` builds `warpspec-reference`, unpublished and in no product dependency (`check-arch` enforces it). It mounts the product's `src/` and swaps one module, `src/engine.rs`, for one that compiles the verified package with rustc and decodes the same typed claim. All test binaries and the fuzzer share its runners under `target/reference`; the key covers the package, the runner crates' sources, `rustc -vV` and the cargo configuration that reaches the build.
- The product has `Cpu::{Auto, Jit, Interp}` only. No rustc or cargo code, embedded runtime sources, hidden flag or dead variant is left in `src/`.
- `--cpu-backend rustc` and `rust` (any case) and `WARPSPEC_CPU_BACKEND=rustc` and `=rust` exit 1 before any work in `check`, `tlc` and `conform`, naming `jit`, `interp` and `auto`.
- Runners, build directories and runtime trees 0.4.0 left in the cache are counted in the default limit and evicted first.
- The fuzzer, `verify-conformance --backend rustc` and the TLC suite run the reference from beside `--warpspec`. `package-smoke` checks on the JIT.
- `xtask select-audit`, which CI and `just pre-push` use, stopped on any change under `crates/reference` ("unmapped audit path"). It now maps that crate and `src/engine.rs` to the audits of the CPU runners.
- Docs, schema descriptions, changelog, AGENTS.md, skill, npm README, install scripts and the workflows that are mine are updated.
- The "check it with the rustc runner" hints now name `--cpu-backend interp` or the JIT.

- Release binary (x86_64 Linux, same profile): 47,192,296 bytes before, 43,005,400 after, 8.9 % smaller. v0.4.0's was 97,502,552.

## Decisions
- **Refusal exit code**: 1, as every other refused value of that flag.
- **Runtime tree repair** (v0.4.0 rewrote a damaged tree, the base stopped): the tree left the product with the rustc runners, so the repair has nothing left to act on.
- **Old cache directories count in the default limit**, which used to leave build directories out. They are dead weight now, so the next trim removes them. `v1/bundled`, `digests` and `inputs` of 0.4.0 were not counted before and still are not.
- **Schema**: `cpu_backend` keeps `rustc` as it keeps `c`, described as a value of older releases, so schema v1 still accepts their reports.
- **A signal during a child's start**: v0.4.0 covered this only for rustc builds. `proc::Group` now holds the signals while any child (an `IOExec` command) starts, so none outlives `warpspec`.
- **Capacity hints**: v0.4.0 named the flag to raise for a full compact set or frontier; the base had lost both hints. They are back in one place, `Output::capacity_stop`.

## v0.4.0 tests on my list (`cranelift-only.tsv`)
| v0.4.0 test | Now |
|---|---|
| `a_runners_leftover_spill_directory_goes_and_others_stay` | `check::a_spilling_check_in_process_killed_by_a_signal_leaves_no_spill_directory` now also asserts that another process's directory, and one of its own holding a foreign file, stay. The symlink case has no counterpart: the product no longer searches for directories, it removes only those on its own list |
| `a_signal_held_before_a_spawn_kills_it` | restored, `src/proc.rs`, with the signal taken by the spawning thread and by another one |
| `a_signal_kills_the_running_groups` | restored, `src/proc.rs`: grandchildren on SIGTERM, SIGINT, SIGHUP and SIGQUIT |
| `a_stop_resumes_a_blocked_call` | restored, `src/proc.rs` |
| `dropping_a_group_kills_its_grandchildren` | restored, `src/proc.rs` |
| `output_matches_command_output` | restored, `src/proc.rs` |
| `runner_reports_parse_by_status` | no runner process is left in the product. `tests/conform.rs` covers the statuses; for the reference, `rustc::child::what_a_runner_logs_is_never_read_as_its_answer` covers a runner that dies and its stderr |
| `typed_runner_stops_classify_without_stderr_parsing` | the same reference test for hostile stderr; new `compiled_stop::a_full_store_names_the_flag_that_sized_it` for the hints (cold JIT, cached JIT, rustc) |

Each restored process test was shown to fail with its behavior removed (six mutations of `src/proc.rs`, each caught).

## Tests that went, and what covers the behavior now
| Test | Covered by |
|---|---|
| `rustc_package::the_runtime_extracts_outside_the_checkout_and_refuses_a_changed_tree`, `check::a_pruned_runtime_tree_is_rewritten` | nothing: the unpacked runtime tree is gone |
| `dispatch_faults::a_failed_runner_build_is_not_a_refusal` | the product builds nothing; `engine::tests::a_probe_offered_as_a_runner_is_a_failure_and_no_decline`, `dispatch::tests::internal_failures_cannot_enter_the_retry_policy` |
| `cache_eviction::a_zero_cache_limit_keeps_no_rustc_build_or_runner` | `a_zero_cache_limit_keeps_no_jit_code` |
| `cache_eviction::racing_cold_rustc_checks_share_one_runner_and_a_damaged_one_is_rebuilt` | the reference store's unit tests; the JIT damage cases in `code_cache` |
| `cache_eviction::the_default_automatic_limit_leaves_shared_builds_out_of_the_image_budget`, `cache::tests::only_a_limit_the_user_set_counts_shared_build_directories` | the rule changed (see Decisions): `the_default_automatic_limit_removes_an_old_shared_build_and_keeps_the_image`, `the_default_limit_removes_what_old_releases_built_before_any_image` |
| `cache::runner` unit tests: `a_created_model_stays_while_another_check_holds_the_cache`, `a_failed_publication_leaves_no_entry_and_never_takes_a_foreign_directory`, `a_runner_is_complete_only_while_its_stamp_names_its_bytes`, `eviction_skips_a_leased_runner_and_reclaims_it_once_released` | the product writes no runner. Leases of older releases: `cleaning_removes_what_old_releases_built_except_a_runner_in_use`. The reference's own store tests cover its runners |
| `code_cache::failed_rustc_builds_keep_a_managed_target_at_most_and_no_model_entry` | `code_cache::what_removed_rustc_runners_left_is_counted_and_evicted` |
| `check::a_build_with_the_cache_off_never_claims_a_rustc_runner` | `a_build_with_the_cache_off_compiles_the_model` |
| `check::cargo_build_target_config_still_runs_this_spec` | `a_cargo_build_target_still_runs_this_spec_on_the_reference` |
| `conform::rustc_runners_follow_the_cache_policy` | `compiled_matchers_follow_the_cache_policy` |
| `handles::signals_pause_rustc_runner_and_recover_uninterrupted_result` | `signals_pause_a_compiled_search_and_recover_the_uninterrupted_result`: pauses a JIT and a rustc search by SIGTERM and SIGINT and resumes each on the JIT to TLC's totals (11316239 generated, 3796416 distinct, depth 466) |
| `xtask` `a_run_owns_only_a_model_it_created` and its neighbor | the fuzzer no longer cleans up product runners; the reference store trims itself |

`every_spelling_of_the_flag_...`, `every_spelling_of_the_variable_...` and `the_named_replacements_answer_...` in `tests/removed_cpu_backend.rs` test the removal.

## Changes needed in files I was told not to edit
- **`results/release-inventory.json`**: nothing. It names `*_on_rustc` cross-product tests, which keep their names and run on the reference.
- **`.github/workflows/ci.yml`**: `SKIP_SLOW: --skip real_rustc` and its comment skip nothing: no test has that name, and none had on the base. Remove both with the check in `scripts/ci_tests.py:216,593` and the cases in `scripts/test_ci_tests.py`. Jobs that run rustc comparisons build `warpspec-reference` from the checkout themselves, so they need cargo, as before, and no new step.
- **`scripts/ci_tests.py`**: the comments at lines 106 and 144 speak of tests that spawn rustc builds; they now mean the shared reference.
- **`soundness-audit.yml`, `nightly-soundness.yml`, `docs/fast-feedback.md`**: nothing.

## Checks
| Check | Result |
|---|---|
| `cargo clippy --locked --workspace --all-targets -- -D warnings`, the same for `xtask` | passed (to be repeated on the final commit) |
| `cargo xtask check-arch`, `check-internal-ids`, `package-check`, `scripts/ci_tests.py validate`, `scripts/test_*.py` | passed |
| `warpspec` unit tests | 193 passed |
| `check` | 226 tests: 219 passed at first, 3 more after I fixed my own edits to them, 4 fail (below) |
| `removed_cpu_backend` 3, `cache_eviction` 14, `code_cache` 18, `cache_doctor` 3, `cli_surface` 44, `handles` 4, `schema` 26, `compiled_stop` 2, `action_plan_parity` 3, `backend_contract` 25, `baseline_wide_quant_lowering` 7, `compiler_growth` 2, `conform` 44, `dfid` 42, `progress` 20, `tier0` 41, `tlc` 126, `trap_reasons` 4, `varying_maps` 19, `runner_wire` 23, `rustc_package` 22, `effect_grants` 4, `dispatch_faults` 3 | passed |
| `upgrade` | 20 of 21 passed, 1 fails (below) |
| `single_binary` | 2 passed, one of them not on every run (below) |
| `warpspec-lir` with `diff_fuzz`, `warpspec-gen --lib`, `warpspec-reference`, and the intern, value, abi, store, tableau, trace and modules crates | passed |
| `tool_frames` | 71 of 72 passed; the one failure was a call I had not moved to the reference, fixed, rerun queued |
| `warpspec-gen` `finite_domains` 13, `io_replay` 6, `perf_builtins` 3, `perf_cdot_mccrdt` 8, `perf_fast_symmetry` 4, `perf_small_shapes` 16, `pipeline_e2e` 18 | passed |
| `crates/host`: clippy and 229 unit tests, as CI runs them | passed |
| `xtask --lib` 526 | passed with `_JAVA_OPTIONS` unset; this machine sets it, and then 3 `tlc_cache` tests fail |
| `xtask` integration: `cli` 6, `completion_gate` 4, `package_check` 9, `process` 4, `release_corpus` 3, `soundness_oracles` 10, `tlc_bench` 6, `verdicts` 11, `workflows` 6, `fuzz` 5, `fuzz_soundness_templates` 3, `bench_cli` 41, `trace_validate` 50 | passed |
| `xtask` `fuzz_diff` | 13 of 19 passed. Five failed because their fake `warpspec` had no fake reference beside it (fixed, rerun in progress); I am looking at the sixth, `every_template_checks_fixed_inputs_without_sampling_until_agreement` |
| `cross_product` | 22 passed: every representation, feature and storage mode on the interpreter, the JIT and the reference |
| `crates/host` chaos 8, worker liveness 1 | passed |

Tests that fail here:
- `check::a_model_value_key_on_an_initial_tuple_is_tlcs_error` and `check::random_walks_check_several_temporal_properties`: the base stops on both inputs where v0.4.0 gives TLC's answer. `666dc3ab`, already on the branch, expects the answers so that these losses show. They have nothing to do with rustc; see Open points.
- `check::dump_dot_and_coverage_match_tlc`, `check::interned_corpus_models_check_without_a_rust_toolchain` and the 8 tests of `corpus_gap`: they need `corpus/`, which `cargo fetch-corpus` takes from other repositories. My access is limited to this one, so they are **not verified**.
- `upgrade::release_without_a_working_binary_is_refused`: `tar` on this machine unpacks a link to `/bin/true` as a plain file, so the test never gets its link. **Not verified** here; the code it tests is unchanged, and the unit test `non_file_archive_entries_are_refused` passes.
- `single_binary::single_binary_without_cargo_or_path_checks_all_modes`: failed 2 of 14 runs here and 2 of 14 runs of the unchanged base, side by side under load, when the JIT answers a four-state model before tier 0 does. Both answers are right; the test was already unstable.

Running now: the remaining root suites and the 62 `soundness_audit` modules `select-audit` names. The rustc builds of these tests run one at a time, which is what takes the time. Nothing blocks me.

## Left
Those results, final fmt, clippy and architecture check, last review of the diff.

## Open points
- **Losses against v0.4.0 already in the base, for their owner:** `specs/regress/RuntimeTupleModelKey` (v0.4.0 and TLC: exit 75; base: stops, "a value whose source the interpreter does not track") and `--simulate` or `--generate` with several temporal properties (`LiveCounter` with `ReachesN InfOftenZero ZeroLeadsToN Steps`; v0.4.0: ok; base: stops, "needs TLC's joint violation report").
- `check --frontier N` with the JIT and no `--cpu`: v0.4.0 ignored a small `N` on the CPU and passed a 10,000-state model with `--frontier 4`; the base stops with `frontier_full`. Not caused by this task and not changed here.
- `xtask` unit tests did not compile with rustc 1.100.1 before this task (an uninferred closure argument in `xtask/src/sentinel.rs`); fixed in a commit of its own.
- The container restarted twice and sat idle for about two hours each time. No data was lost.
