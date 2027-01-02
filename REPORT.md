DONE

Model: Gemini Neon

## Machine

Pre-install command output (`rustc --version; cargo --version; just --version; java -version; ls -d /workspace/target tools/tla2tools.jar; nproc; free -g`):

```text
rustc 1.83.0 (90b35a623 2024-11-26)
cargo 1.83.0 (5ffbef321 2024-10-29)
--: line 1: just: command not found
openjdk version "21.0.13.1" 2026-11-17
OpenJDK Runtime Environment (build 21.0.13.1+2-1-24.04.1-Ubuntu)
OpenJDK 64-Bit Server VM (build 21.0.13.1+2-1-24.04.1-Ubuntu, mixed mode, sharing)
ls: cannot access '/workspace/target': No such file or directory
ls: cannot access 'tools/tla2tools.jar': No such file or directory
4
               total        used        free      shared  buff/cache   available
Mem:              15          10           3           0           1           4
Swap:              0           0           0
```

Setup time: 28 s (`17:17:42` to `17:18:10` UTC). Installed Rust `1.101.0` with `rustfmt` and `clippy` through `rustup`, and built TLC from `github.com/tlaplus/tlaplus` revision `faafd1753ce53f89ea378419a697cfd2c905f3b7` outside the repository at `/tmp/tlc-tools/tla2tools.jar`. Checked out `tlaplus/Examples` revision `286420be198d38e1b61c5d55b6d7a912b6386642` outside the repository at `/tmp/tlaplus-examples` for `TransitiveClosure`. All WarpSpec runs used `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`. All TLC runs used `-workers 1 -noGenerateSpecTE -metadir <temporary folder>`.

## What Was Wrong and Why

### How `v0.4.0` kept ASSUME-only checks

In tag `v0.4.0`, ASSUME-only modules went through the code generator and the generated-model cache:

- `crates/gen/src/compile.rs:453-457` and `crates/gen/src/startup.rs:1531` evaluated `ASSUME`s via `check_assumes_only` during codegen and emitted an empty 0-state model.
- `src/check.rs:2625-2633` saved the generated output under `v1/inputs/<key>.json` alongside `v1/models/<key>/` whenever `generated.effects.is_empty()`.
- On the second run, `src/check.rs:2533-2579` hit `cache.recorded(...)` before codegen and returned without re-evaluating the `ASSUME`s (~0.01 s on `TransitiveClosure`).

### Why `0.5.0` (base `3e8b7dff9`) did not keep them

After startup moved into `warpspec-interp` and pre-startup warm caching moved to `v1/warm/*.wswarm`:

1. When a spec has no `Init` and `prog.plan.next.is_none()`, `crates/interp/src/startup.rs:681-700` evaluates `ASSUME`s and returns `Begun::Settled { verdict: Verdict::Passed, under_symmetry }`.
2. `crates/interp/src/run.rs:492-502` turns that into `StartupOutcome::Settled(StartupReport { .. })`.
3. `src/dispatch.rs:185-201` returned `Ok(report::Completion::settled(done))` directly, never reaching `Candidate::of` / `Candidate::keep` (`src/dispatch/warm/keep.rs`) and writing no cache entry.
4. `src/cache/frame.rs` (`Frame::Warm(&code_key)`) and `src/cache/startup.rs` (`load_warm_startup`) only supported `.wswarm` entries paired with a compiled `.wscode` image (`Role::WarmOf(Key)` in `src/cache/eviction.rs`), so a startup-settled check with no compiled image could neither be stored nor loaded cleanly.

## Decisions Made

1. **Failed and erroring assumptions are recomputed, not cached.** This matches the existing `plain_pass` rule in `src/dispatch/warm/keep.rs` for compiled warm runs: only a clean `Verdict::Passed` with empty prints, no effects, no run-config observation, and plain `CheckMessages` is stored. Failed (`ASSUME 1 = 2`, exit 10) and erroring (`ASSUME (1 \div 0) = 0`, exit 10) assumptions leave no entry in `v1/warm/` and always re-evaluate with their exact error message, prints, and exit code.
2. **Purity reuses existing single owners with no second effect list.**
   - Extracted `Machine::startup_had_effects(&self)` in `crates/interp/src/eval/startup.rs` from the existing snapshot purity predicate in `crates/interp/src/snapshot.rs` (prints, `pending_writes`, `registers.values`, `registers.writes`, `changed_world`, `io_utils_initialized()`, `draw_position()`, and `random.draws`).
   - Surfaced `StartupReport::had_effects()`, `StartupReport::observed_run_config()` (populated by `Machine::config_field` in `crates/interp/src/builtins/tlc_get.rs` for all `TLCGet("config").*` reads including `mode` and `worker`), and `StartupReport::source_deps()`.
   - Combined those in `keep_settled` (`src/dispatch/warm/keep.rs`) with `CheckEffects::is_unclaimed()` (`src/dispatch/effects.rs`).
3. **Standalone warm frame and eviction role.** Added `Frame::Settled` (`WSSETT\0\n`, format 1, checksum domain `b"warpspec-warm-settled-v1"`, no paired code key) stored in `v1/warm/<key>.wswarm`. `src/cache/eviction.rs` recognizes `is_settled_header` as standalone `Role::Whole` in `Area::Code`, so settled entries are never treated as orphans, are evicted LRU under `--cache-max`, are included in `cache status` / `cache clean`, and are ignored by `warpspec doctor` (which inspects compiled images).
4. **Eligibility and keying.** `settled_eligible` in `src/dispatch/warm.rs` is the single owner checked on both read (`try_run`) and write (`dispatch.rs`), excluding `Mode::Walk(_)`, explicit `Backend::Gpu { .. }`, `CompareBoth` (via `race_policy.admits(Alone::Startup)`), graph dumps, command checks, and checkpoints. `settled_startup_key` hashes domain, spec path and bytes, cfg path and bytes, `feed_source_options(opts)` (which includes `integers`, `lib_first`, `libs`, `max_set_size`, `dfid`, `fp`, `seed`, `continue_search`, `simulate_mode`, and `jvm` `-D` properties), `format!("{backend:?}")`, `CARGO_PKG_VERSION`, and `CODE_BUILD`. Load verifies every reached non-root module by SHA-256 and every `absent_shadows` path via `NotFound` before hitting, and honors `--no-cache`, `--cache-dir`, and `--cache-max 0`.

## What Changed

Commits on `cloud/warm-assumptions` (base `3e8b7dff909f0c08246f46cb02288e08b295520c`):

- `6194c4178` — `Expose startup purity facts on StartupReport`
  - `crates/interp/src/eval/startup.rs`: added `Machine::startup_had_effects(&self)`.
  - `crates/interp/src/snapshot.rs`: delegated `had_effects` to `m.startup_had_effects()`.
  - `crates/interp/src/run.rs`: added `had_effects`, `observed_run_config`, and `source_deps` to `StartupReport` (captured before taking prints) plus `StartupReport::cached_pass(...)`.
- `032dfea8b` — `Cache pure startup-settled assumption checks`
  - `src/cache/frame.rs`: added `Frame::Settled` (`WSSETT\0\n`, format 1) and `is_settled_header`.
  - `src/cache/eviction.rs`: classified settled `.wswarm` files as `Role::Whole` in `paired_role`.
  - `src/cache/key.rs`: added `settled_startup_key`, `settled_startup_key_from_bytes`, and `settled_startup_key_for_build`.
  - `src/cache/startup.rs` and `src/cache.rs`: added `WarmSettledMeta`, shared `sources_are_unchanged` / `deps_manifest` / `rereadable_sources` / `publish_warm`, and added `Store::write_warm_settled` and `load_warm_settled`.
  - `src/dispatch/warm/keep.rs`: added `keep_settled` and `plain_settled_messages`.
  - `src/dispatch/warm.rs`: added `settled_eligible`, `finish_settled`, and settled probe in `try_run`.
  - `src/dispatch.rs`: recorded `may_keep_settled` and `backend` before startup and called `warm::keep::keep_settled` on `StartupOutcome::Settled`.
- `e4fe6e7ba` — `Add warm assumption cache tests`
  - `src/cache/frame.rs`: extended framing and header offset unit tests to `Frame::Settled` and `is_settled_header`.
  - `src/cache/key.rs`: added `settled_startup_key_varies_with_every_input_dimension`.
  - `tests/warm_assumptions.rs`: 17 end-to-end integration tests covering warm hit JSON parity, `warpspec tlc`, every invalidation in requirement 4, failed/erroring assumptions, and every effect in requirement 2.
- `c57238706` — `Simplify boolean assertion in warm tests`
  - `tests/warm_assumptions.rs`: replaced `assert_eq!(..., true)` with `assert!(...)` for `clippy::bool-assert-comparison`.

## Spec Results (TLC, Before, After)

### Correctness Parity Table

All TLC runs used `/tmp/tlc-tools/tla2tools.jar` with `-workers 1 -noGenerateSpecTE -metadir <tmp>`.

| Spec / Variant | TLC Exit / Verdict | Before (`3e8b7dff9`) | After (`c57238706`) | Warm Cache Behavior |
|---|---|---|---|---|
| `TransitiveClosure` | `0` (0 gen / 0 dist / depth 0) | `0`, ok (cold 4.29s, warm 4.27s) | `0`, ok (cold 4.36s, warm 0.0029s) | Cached & hit |
| `PrintAssume` (`PrintT("done")`) | `0`, prints `"done"` | `0`, ok, prints `"done"` | `0`, ok, prints `"done"` | Not cached; recomputes |
| `PureAssume` (`SUBSET (1..10)`) | `0` (0/0/0) | `0`, ok (0 warm entries) | `0`, ok (1 `WSSETT` entry; identical JSON minus timings) | Cached & hit |
| `PureTlc` (`warpspec tlc`) | `0` (0/0/0) | `0` (0 warm entries) | `0` (1 `WSSETT` entry) | Cached & hit |
| `RootEdit` (pass -> `1+1=3`) | `0` -> `10` | `0` -> `10` | `0` -> `10` | Invalidated on edit |
| `MainExt` (`HelperExt` `1` -> `2`) | `0` -> `10` | `0` -> `10` | `0` -> `10` | Invalidated on edit |
| `MainInst` (`HelperInst` `1` -> `2`) | `0` -> `10` | `0` -> `10` | `0` -> `10` | Invalidated on edit |
| `ShadowCheck` (+ local `Naturals.tla`) | `0` -> `150` | `0` -> `150` | `0` -> `150` | Invalidated on shadow |
| `CfgEdit` (`N=1` -> `N=2`) | `0` -> `10` | `0` -> `10` | `0` -> `10` | Invalidated on cfg edit |
| `OptInts` (64-bit -> `--tlc-ints`) | `10` (32-bit TLC) | `0` -> `10` | `0` -> `10` | Distinct key |
| `OptMaxSet` (default -> `-maxSetSize 10`) | `0` -> `10` | `0` -> `10` | `0` -> `10` | Distinct key |
| `OptDfid` (BFS -> `-dfid 5`) | `0` -> `10` | `0` -> `10` | `0` -> `10` | Distinct key |
| `OptProp` (`-Dws.flag=ok` -> `bad`) | `0` -> `10` | `0` -> `10` | `0` -> `10` | Hits same `-D`, misses changed `-D` |
| `FailAssume` (`ASSUME 1 = 2`) | `10` | `10` | `10` | Not cached; recomputes |
| `ErrorAssume` (`1 \div 0`) | `10` | `10` | `10` | Not cached; recomputes |
| `AssumePrint` (`PrintT("hello")`) | `0`, prints `"hello"` | `0`, prints `"hello"` | `0`, prints `"hello"` | Not cached; prints every run |
| `AssumeTlcSet` / `AssumeTlcSetNamed` | `0` | `0` | `0` | Not cached; recomputes |
| `AssumeJsonWrite` (`JsonSerialize`) | `0`, writes `{"a":42}` | `0`, writes file | `0`, writes file every run | Not cached; writes every run |
| `AssumeIoExec` (`IOExec`) | N/A (CommunityModules) | `0`, runs cmd | `0`, runs cmd every run | Not cached; runs every run |
| `AssumeJsonRead` (`42` -> `99`) | `0` -> `10` | `0` -> `10` | `0` -> `10` | Not cached; sees updated file |
| `AssumeTime` (`JavaTime >= 0`) | `0` | `0` | `0` | Not cached; recomputes |
| `AssumeRandom` (`RandomElement`) | `0` | `0` | `0` | Not cached; recomputes |
| `AssumeRandomSubset` (`RandomSubset`) | `0` | `0` | `0` | Not cached; recomputes |
| `AssumeEnv` (`IOEnv`, `"yes"` -> `"no"`) | N/A (CommunityModules) | `0` -> `10` | `0` -> `10` | Not cached; sees changed env |
| `AssumeMode` (`TLCGet("config").mode`) | `0` | `0` | `0` | Not cached; recomputes |
| `AssumeWorker` (`--threads 1` -> `2`) | `0` (1 worker) | `0` -> `10` | `0` -> `10` | Not cached; sees `--threads` |

### Release Build Alternating Benchmarks (5 Cold + 5 Warm)

Release binaries: `before` = `3e8b7dff9` (`/tmp/warpspec-before`), `after` = `e4fe6e7ba` (`/tmp/warpspec-after`). Each iteration ran `before` cold -> `before` warm -> `after` cold -> `after` warm against fresh per-iteration cache directories.

#### `TransitiveClosure` (TLC wall: `1.1856 s`, exit `0`)

| Iter | Before Cold (wall / `total_s`) | Before Warm (wall / `total_s`) | After Cold (wall / `total_s`) | After Warm (wall / `total_s`) |
|---|---|---|---|---|
| 1 | 4.3981 s / 4.3944 s | 4.6634 s / 4.6586 s | 4.4917 s / 4.4875 s | 0.0034 s / 0.0004 s |
| 2 | 4.6284 s / 4.6251 s | 4.2217 s / 4.2168 s | 4.3139 s / 4.3084 s | 0.0027 s / 0.0004 s |
| 3 | 4.2516 s / 4.2472 s | 4.2923 s / 4.2887 s | 4.3641 s / 4.3605 s | 0.0031 s / 0.0005 s |
| 4 | 4.2300 s / 4.2262 s | 4.2736 s / 4.2700 s | 4.3822 s / 4.3781 s | 0.0029 s / 0.0004 s |
| 5 | 4.2938 s / 4.2901 s | 4.2266 s / 4.2228 s | 4.3455 s / 4.3417 s | 0.0027 s / 0.0004 s |
| **Median** | **4.2938 s / 4.2901 s** | **4.2736 s / 4.2700 s** | **4.3641 s / 4.3605 s** | **0.0029 s / 0.0004 s** |
| **Mean** | **4.3604 s** | **4.3355 s** | **4.3795 s** | **0.0030 s** |

#### `PrintAssume` (ASSUME-only with `PrintT("done")`; TLC wall: `0.5419 s`, exit `0`, prints `"done"`)

| Iter | Before Cold (wall / `total_s`) | Before Warm (wall / `total_s`) | After Cold (wall / `total_s`) | After Warm (wall / `total_s`) | Prints |
|---|---|---|---|---|---|
| 1 | 0.0111 s / 0.0084 s | 0.0103 s / 0.0080 s | 0.0112 s / 0.0083 s | 0.0107 s / 0.0079 s | `["\"done\""]` |
| 2 | 0.0108 s / 0.0078 s | 0.0101 s / 0.0077 s | 0.0106 s / 0.0082 s | 0.0103 s / 0.0076 s | `["\"done\""]` |
| 3 | 0.0103 s / 0.0078 s | 0.0100 s / 0.0074 s | 0.0101 s / 0.0076 s | 0.0094 s / 0.0074 s | `["\"done\""]` |
| 4 | 0.0098 s / 0.0075 s | 0.0099 s / 0.0077 s | 0.0101 s / 0.0075 s | 0.0104 s / 0.0080 s | `["\"done\""]` |
| 5 | 0.0098 s / 0.0073 s | 0.0103 s / 0.0078 s | 0.0105 s / 0.0081 s | 0.0102 s / 0.0075 s | `["\"done\""]` |
| **Median** | **0.0103 s / 0.0078 s** | **0.0101 s / 0.0077 s** | **0.0105 s / 0.0081 s** | **0.0103 s / 0.0076 s** | `["\"done\""]` |
| **Mean** | **0.0104 s** | **0.0101 s** | **0.0105 s** | **0.0102 s** | `["\"done\""]` |

## Tests and Results

### Static and Architecture Gates

- `cargo fmt --all -- --check`: passed
- `cargo clippy --locked --workspace --all-targets -- -D warnings`: passed (0 warnings)
- `cargo xtask check-arch`: passed (`check-arch: no violations`)
- `cargo xtask check-internal-ids`: passed
- `python3 scripts/ci_tests.py validate`: passed

### Touched Crates (`warpspec` and `warpspec-interp`)

- `cargo test --bin warpspec`: 200 passed, 0 failed
- `cargo test --test warm_assumptions`: 17 passed, 0 failed
- `cargo test --test code_cache`: 18 passed, 0 failed
- `cargo test --test cache_doctor`: 3 passed, 0 failed
- `cargo test --test warm_traced_cache`: 7 passed, 0 failed
- `cargo test --test cache_eviction`: 16 passed, 0 failed
- `cargo test -p warpspec-interp --lib`: 149 passed, 0 failed
- `cargo test -p warpspec-interp --tests`: 26 integration binaries passed 100% (including `application_order` 38/38, `baseline_interp_core` 10/10, `eval_parity` 11/11, `finalize` 41/41, `grants` 9/9, `lazy_filter_effects` 10/10, `manifest` 1/1, `parallel_search` 4/4, `review` 133/133, `snapshot` 21/21, `startup` 16/16, `startup_reachability` 4/4, `startup_schedule` 5/5, `temporal_schedule` 35/35). Eight untouched corpus tests failed identically on both base `3e8b7dff9` and this branch because `/workspace/corpus/examples` is not checked out:
  - `community`: 17 passed, 1 failed (`trace_n_and_vector_clocks_use_the_log_read_at_startup`, `crates/interp/tests/community.rs:678`, `No such file or directory`) — same on base `3e8b7dff9` (17 passed, 1 failed).
  - `parity`: 51 passed, 3 failed (`lazy_subset_and_funset_membership_and_filtered_iteration`, `mc_inner_serial_matches_tlc_counts_and_verdict`, `parallel_bfs_matches_single_worker_deterministically`, missing `corpus/examples/...`) — same on base `3e8b7dff9` (51 passed, 3 failed).
  - `scoped_corpus`: 18 passed, 4 failed (missing `corpus/examples/...`) — same on base `3e8b7dff9` (18 passed, 4 failed).

### Filtered `soundness_audit` Modules (`-- --skip _on_rustc`)

- `warm_cache::`: 1 passed, 0 failed
- `startup_effects::`: 38 passed, 0 failed
- `startup_errors::`: 4 passed, 0 failed
- `runtime_effects::`: 14 passed, 0 failed
- `startup_checks::`: 13 passed, 1 failed (`a_state_level_replacement_outside_the_root_runs_only_where_it_is_used` at `tests/soundness_audit/startup_checks.rs:359` on `jit exact`, `"unsupported effect: the compilation is granted no effects"`) — reproduced identically on base `3e8b7dff9` (0 passed, 1 failed at the same line).
- `shadowing::`: 13 passed, 3 failed (`comment_only_local_copies_check_as_the_built_in_modules`, `java_module_with_changed_imports_or_modified_dependency_is_refused`, `local_copies_of_java_modules_keep_tlcs_operators`, missing external `CommunityModules' Functions`) — reproduced identically on base `3e8b7dff9` (13 passed, 3 failed at the same lines).

### Planted-Fault Verification (All Undone Afterwards)

1. **Without our change (base binary `/tmp/warpspec-before`)**: both `pure_assume_only_hits_warm_cache_with_identical_json_report` and `pure_assume_only_tlc_subcommand_hits_warm_cache` failed (`left: 0, right: 1` — zero warm entries written).
2. **Each invalidation and effect guard individually removed** (each verified to fail its matching test at runtime, then restored cleanly with `git checkout -- .`):
   - `spec_bytes` omitted from `settled_startup_key_for_build` -> `changed_root_module_recomputes` FAILED (returned stale exit `0` instead of `10`).
   - `modules` SHA-256 loop skipped in `sources_are_unchanged` -> `changed_extended_module_recomputes` FAILED and `changed_instanced_module_recomputes` FAILED (returned stale exit `0` instead of `10`).
   - `absent_shadows` check skipped in `sources_are_unchanged` -> `appearing_shadow_module_recomputes` FAILED (returned stale exit `0` instead of `150`).
   - `cfg_bytes` omitted from `settled_startup_key_for_build` -> `changed_cfg_recomputes` FAILED (returned stale exit `0` instead of `10`).
   - `version` omitted from `settled_startup_key_for_build` -> `cache::key::tests::settled_startup_key_varies_with_every_input_dimension` FAILED (`package version must change key`).
   - Header verification bypassed in `Frame::payload` -> `tampered_or_other_version_frame_recomputes` FAILED.
   - `backend` omitted from key and `!matches!(r.backend, Backend::Gpu { .. })` removed -> `changed_backend_never_reuses_entry` FAILED (`--gpu` returned stale exit `0` instead of `1`).
   - `feed_source_options` omitted from `settled_startup_key_for_build` -> `changed_options_recompute` FAILED (`--tlc-ints` returned stale exit `0` instead of `10`).
   - `CachePolicy::Bypass` disabled in `src/request.rs` -> `no_cache_reads_and_writes_none_and_cache_dir_is_followed` FAILED.
   - `matches!(verdict, Verdict::Passed)` bypassed in `keep_settled` -> `failed_and_erroring_assumptions_are_not_cached` FAILED.
   - Prints guard (`prints.is_empty()` + `effects.is_unclaimed()` + `startup_had_effects` prints check) removed -> `prints_recompute_every_run` FAILED.
   - Register guard (`registers` in `startup_had_effects` + `effects.is_unclaimed()`) removed -> `tlc_set_recomputes` FAILED.
   - World/IO guard (`pending_writes`, `changed_world`, `io_utils_initialized`, `effects.is_unclaimed()`) removed -> `file_write_io_exec_and_file_read_recompute` FAILED.
   - Clock/RNG/Env guard (`io_utils_initialized`, `draw_position`, `random.draws`, `effects.is_unclaimed()`) removed -> `time_random_and_environment_reads_recompute` FAILED.
   - `done.observed_run_config()` removed from `keep_settled` -> `run_mode_and_worker_count_reads_recompute` FAILED.

## Not Run

- Unfiltered `tests/soundness_audit.rs` (40+ minute release gate; per `AGENTS.md` only filtered affected modules were run).
- Other `soundness_audit` modules outside the six filtered modules listed above.
- Other root integration test binaries unrelated to caching/warm startup (such as `check`, `tlc`, `cli`, `cross_product`, `upgrade`, `dfid`, `conform`, `metamorphic`).
- `WARPSPEC_TEST_RUSTC=1` rustc-backend test variants.
- GPU / CUDA / Metal backends and tests (this machine has no GPU; `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`).
- Untouched workspace crates' test suites and `xtask` / `xtask/fetch-corpus` `fmt`/`clippy` (neither crate was modified).
- Full corpus comparison and differential fuzzing (`cargo xtask fuzz diff`).

## What Stays Open

Nothing remains open for the warm assumption-caching task. Unrelated pre-existing failures observed identically on base `3e8b7dff9` remain unchanged (`soundness_audit::startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used` on `jit exact`, and the corpus/CommunityModules tests that require external checkouts not present on this VM).
