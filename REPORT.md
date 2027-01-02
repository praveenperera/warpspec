DONE

Model: Gemini Neon

## Machine

Initial state recorded before installing anything:

```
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

- Setup time: **105s**
- Installed: Rust `1.101.0 (4fe83d837 2026-12-22)` via `rustup` with `rustfmt` and `clippy`; TLC built from `github.com/tlaplus/tlaplus` commit `faafd1753ce53f89ea378419a697cfd2c905f3b7` outside the repository at `/tmp/tlc-tools/tla2tools.jar` using the build step from `.github/workflows/fuzztla-nightly.yml`.
- Execution environment: `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`. Every TLC invocation used `-workers 1 -noGenerateSpecTE -metadir <temporary folder>`.

## What was wrong and why

Base commit: `3e8b7dff909f0c08246f46cb02288e08b295520c`.

1. **No single owner for run-constant `TLCGet` keys and values**:
   - `TLCGet("-D<property>")` and `TLCGet("config")` resolution lived only in the interpreter (`crates/interp/src/builtins/tlc_get.rs` and `crates/interp/src/eval/node.rs:428,587`).
   - `direct_tlc_get_key` (`crates/interp/src/eval/node.rs:587`) only recognized literal `"config"`, so even the interpreter stopped with exit 1 on operator-argument keys (`ReadMode(k) == TLCGet(k).mode`) and `\o`-concatenated keys (`TLCGet("con" \o "fig")["mode"]`, `DOMAIN TLCGet("con" \o "fig")`).
   - `CheckerOptions` (`crates/sema/src/startup.rs:241`) did not carry simulation/generation walk settings (`kind`, `traces`, `depth`, `seed`), so the compiler could not resolve simulation fields of `TLCGet("config")`.

2. **The compiler classified every named `TLCGet` as an unsupported runtime effect**:
   - `CallFacts` (`crates/sema/src/builtin/reach.rs:58`) and `crates/gen/src/pipeline/analysis/effects.rs:40` marked all `TLCGet` calls as `CompilerEffect::ReadRegister`, and `observes_runtime` (`crates/interp/src/reach.rs:108`) treated every `TLCGet` call as runtime-observing, causing `--simulate` on forced `jit` to decline with `this walk requires the interpreter for TLC runtime operations`.
   - `crates/gen/src/pipeline/specialize/builtin/effects.rs:202` declined every string `TLCGet` key with `unsupported effect: the named TLC register "..."`.
   - Constant folding (`crates/gen/src/pipeline/analysis/infer/eval.rs`) and specialization (`crates/gen/src/pipeline/specialize/value/access.rs`, `builtin/effects.rs`) did not evaluate `TLCGet("-D...")`, `TLCGet("config").<field>`, `TLCGet("config")["<field>"]`, or `DOMAIN TLCGet("config")`.
   - `func_kind` (`crates/gen/src/pipeline/analysis/forms/kinds.rs:160`) left `TLCGet("config")` as `FuncKind::Unknown`, causing set membership on `DOMAIN TLCGet("config")` (`"mode" \in DOMAIN TLCGet("con" \o "fig")`) to fall into `SetVal::Opaque` and decline as identity-sensitive.

3. **Compiled-model caches did not key on search-read run constants**:
   - `feed_compiler_input` (`crates/gen/src/pipeline/input_key.rs:23`) hashed `cache_config` (which normalized `workers` to `1` and omitted walk settings) and only hashed `jvm.cdot_disabled().is_some()`, rather than the search-read `-D` values or `TLCGet("config")` options.
   - `JitMeta` (`src/cache/meta.rs:39`), `WarmStartupMeta` (`src/cache/startup.rs:29`), and `warm::try_run` (`src/dispatch/warm.rs:53`) did not store or validate the run constants read by a compiled model, so cached `.wscode` artifacts and warm-startup entries could be reused across runs with different `-D` values, modes (`bfs`, `--dfid`, `--simulate`), worker counts, or `--seed` values.

4. **Simulation startup did not intern the mode string as TLC's `Simulator.createConfig()` does**:
   - `configure` (`crates/interp/src/startup.rs:394`) only interned `"bfs"` when `!prog.simulate_mode`, omitting `"simulate"` / `"generate"` even though TLC's `Simulator.<init>` calls `Simulator.createConfig()` before `checkAssumptions()` and interns `new StringValue("simulate")` (or `"generate"`). When a `--simulate` model read both `TLCGet("config").mode` and `TLCGet("-D...")` into the same variable, `NameTable::made_strings()` saw two unranked runtime-made strings compared against each other and declined compiled `jit` with `identity-sensitive: compared strings first made during search`.

## What changed

Commits on branch `cloud/jit-run-constants` (from `3e8b7dff9`):

1. `2bf9f9873` — **Share TLCGet run constants in sema and interp**
   - Added single owner `crates/sema/src/run_constants.rs` (`classify_tlc_get_key`, `ConfigField`, `RunConstant`, `RunConstantValue`, `RunConstantError`, `RunConstants`, `static_string_expr`, `expr_is_static_run_constant_tlc_get`, `roots_observe_runtime`, `scan_run_constants`), `JvmProperties::profile()` in `crates/sema/src/jvm.rs`, and `WalkKind` / `WalkOptions` / `CheckerOptions.walk` in `crates/sema/src/startup.rs`.
   - Updated `crates/interp/src/builtins/tlc_get.rs`, `builtins.rs`, `eval/node.rs`, `eval/lazy.rs`, `snapshot.rs`, and `reach.rs` to read through `RunConstants`, resolve static string keys through operator arguments, `\o`, `LET`, bracket indexing `["field"]`, and `DOMAIN`, and exclude pure static run-constant `TLCGet` calls from `observes_runtime`.
2. `199776600` — **Fold TLCGet run constants in the compiler**
   - Added `RunConstantOutcome`, `RunConstants::resolve_outcome`, and shared `expr_targets_tlc_get` in `crates/sema/src/run_constants.rs`, and `CallFacts::in_search_in` in `crates/sema/src/builtin/reach.rs`.
   - Updated `crates/gen/src/pipeline/` (`analysis/effects.rs`, `analysis.rs`, `analysis/infer/eval.rs`, `specialize.rs`, `specialize/expansion.rs`, `specialize/builtin.rs`, `specialize/builtin/effects.rs`, `specialize/value/access.rs`, `core_ir.rs`, `core_ir/verify.rs`, `lower.rs`, `package.rs`) to fold `TLCGet("-D...")`, `TLCGet("config").<field>`, `TLCGet("config")["<field>"]`, and `DOMAIN TLCGet("config")` into compile-time constants (or their exact TLC evaluation faults such as exit 75 for `TLCGet("-D")` or nonexistent `config` fields), while recording every read `(RunConstant, RunConstantOutcome)` in `CoreProgram` and `CompiledPackage`.
   - Kept existing behavior for all dynamic keys (`"level"`, `"distinct"`, `"generated"`, `"diameter"`, `"queue"`, `"duration"`, `"stats"`, `"all"`, integer registers) and runtime-only keys.
3. `38014ef61` — **Key compiled caches on read TLCGet run constants**
   - Re-exported run-constant types in `crates/gen/src/pipeline/types.rs`.
   - Updated `crates/gen/src/pipeline/input_key.rs` to scan all search roots (including `let_groups` and temporal atoms) and hash each read `-D` outcome plus the full `CheckerOptions` (workers, seed, fp, deadlock, walk options) when the spec reads `TLCGet("config")`, preserving worker-count cache sharing for plain specs that do not read `"config"`.
   - Persisted `run_constants` (`StoredRunConstant`) in `JitMeta`, `CachedModel`, `package_key`, and `WarmStartupMeta` (`src/cache/{meta.rs,model.rs,key.rs,startup.rs}`, `src/cache.rs`, `src/dispatch.rs`, `src/dispatch/warm.rs`, `src/dispatch/warm/keep.rs`), and validated `warm.run_constants_match(&r.options, walk_plan)` in `warm::try_run`.
   - Added unit tests in `crates/sema/src/run_constants.rs` and `src/cache/key.rs`.
4. `11f74a011` — **Classify TLCGet config as a record in set forms**
   - Updated `crates/gen/src/pipeline/analysis/forms/kinds.rs` so static `TLCGet("config")` has `FuncKind::Record` and `TLCGet("-D...")` has `FuncKind::NotFunction`, enabling `DOMAIN TLCGet("config")` membership and enumeration in compiled models.
5. `f2873eaf2` — **Add run-constant TLCGet soundness audit tests**
   - Added `tests/soundness_audit/run_constants.rs` (registered in `tests/soundness_audit.rs`).
   - Updated 4 existing soundness-audit tests that previously asserted forced compiled backends declined `TLCGet("config")` or `TLCGet("-D...")` (`tests/soundness_audit/after_run.rs`, `jvm_properties.rs`, `pruned_invariant.rs`) so they now assert compiled parity with TLC.
6. `9edd09a0a` — **Clean up clippy lints in run-constant code**
   - Fixed clippy `-D warnings` lints in `crates/sema/src/run_constants.rs`, `crates/gen/src/pipeline/analysis/infer/eval.rs`, `crates/gen/src/pipeline/package.rs`, and `crates/gen/src/pipeline/specialize/builtin/effects.rs`.
7. `ff1630dfa` — **Intern Simulator mode string at startup**
   - Added `RunConstants::mode_name()` in `crates/sema/src/run_constants.rs` and updated `configure()` in `crates/interp/src/startup.rs` to intern `mode_name()` (`"bfs"`, `"simulate"`, or `"generate"`), matching both `AbstractChecker.createConfig()` and `Simulator.createConfig()`. Added a `--simulate` test reading both `TLCGet("config").mode` and `TLCGet("-D...")` in `tests/soundness_audit/run_constants.rs`.

### Decisions made & values TLC reports differently because it is another program

All values follow what the interpreter answers today, centralized in `crates/sema/src/run_constants.rs`:

- **`TLCGet("config").worker`**: Reports WarpSpec's configured worker count (`--threads` / `-workers`, defaulting to core count on `warpspec check` and `1` on `--dfid`), whereas TLC reports its own `-workers` count.
- **`TLCGet("config").install`**: Refused with exit 1 (`unsupported`), because WarpSpec is not a TLC installation and has no TLC install directory.
- **`TLCGet("config").seed` without `--seed` / `-seed`**: Refused with exit 1 (`unsupported`), because TLC draws a random default seed.
- **`TLCGet("config").fingerprint` without `-fp`**: Refused with exit 1 (`unsupported`), because TLC chooses a random irreducible polynomial.
- **`TLCGet("-Dtlc2.tool.impl.Tool.cdot")` on native `warpspec check` / `warpspec tlc`**: Returns `"true"` under WarpSpec's native profile (matching `tlaplus/Examples`), whereas plain `java -cp tla2tools.jar tlc2.TLC` without `-D` returns `"-Dtlc2.tool.impl.Tool.cdot"`; `warpspec java` matches plain `java` when `-D` is omitted and obeys explicit `-Dname=value` overrides.
- **JVM-owned system properties** (e.g. `java.version`, `os.name`, `user.dir`): Refused with exit 1 (`unsupported`) rather than fabricating JVM host values.
- **Whole `TLCGet("config")` record without field selection or `DOMAIN`**: Refused with exit 1 (`unsupported`) because the record includes unmodeled fields (`install`, and unseeded `seed` / `fingerprint`).
- **Cache key granularity**: Plain specs that do not read `TLCGet("config")` keep sharing compiled artifacts across `--threads` changes; specs that read `TLCGet("config")` hash the full `CheckerOptions` (workers, seed, fp, deadlock, walk options) and persist read `RunConstant` outcomes in both `JitMeta` and `WarmStartupMeta` so neither `.wscode` nor warm startup can ever serve stale values.

## Results: TLC vs Before (`3e8b7dff9`) vs After (`ff1630dfa`)

All TLC runs used `/tmp/tlc-tools/tla2tools.jar` with `-Dtlc2.tool.impl.Tool.cdot=true -workers 1 -noGenerateSpecTE -metadir <tmp>`. WarpSpec runs used `--threads 1 --no-cache` (plus `--dfid 3` for DFID and `--simulate --num-traces 2 --depth 3 --seed 7` for Simulate). Notation: `g` = generated states, `d` = distinct states, `dep` = depth, `t` = traces.

| Spec | Mode | TLC | Before (`3e8b7dff9`) | After (`ff1630dfa`) |
|---|---|---|---|---|
| `CdotInit` (`Init == x = TLCGet("-Dtlc2.tool.impl.Tool.cdot")`) | BFS | `exit=0 (2g, 1d, dep 1)` | `interp`/`auto`: `exit=0 (2g, 1d, dep 1)`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` (`unsupported effect: the named TLC register "-Dtlc2.tool.impl.Tool.cdot"`) | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=0 (2g, 1d, dep 1)` |
| `CdotInit` | DFID 3 | `exit=0 (2g, 1d)` | `interp`/`auto`: `exit=0 (2g, 1d)`; `jit`: `exit=1` (`unsupported effect`) | `interp`, `auto`, `jit`: `exit=0 (2g, 1d)` |
| `CdotInit` | Simulate (2t, d=3, s=7) | `exit=0 (7g)` | `interp`/`auto`: `exit=0 (7g, 2t)`; `jit`: `exit=1` (`this walk requires the interpreter`) | `interp`, `auto`, `jit`: `exit=0 (7g, 2t)` |
| `ConfigModeInit` (`Init == x = TLCGet("config").mode`) | BFS | `exit=0 (2g, 1d, dep 1)` | `interp`/`auto`: `exit=0 (2g, 1d, dep 1)`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` (`unsupported effect: the named TLC register "config"`) | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=0 (2g, 1d, dep 1)` |
| `ConfigModeInit` | DFID 3 | `exit=0 (2g, 1d)` | `interp`/`auto`: `exit=0 (2g, 1d)`; `jit`: `exit=1` (`unsupported effect`) | `interp`, `auto`, `jit`: `exit=0 (2g, 1d)` |
| `ConfigModeInit` | Simulate (2t, d=3, s=7) | `exit=0 (7g)` | `interp`/`auto`: `exit=0 (7g, 2t)`; `jit`: `exit=1` (`this walk requires the interpreter`) | `interp`, `auto`, `jit`: `exit=0 (7g, 2t)` |
| `PosNext` (`Next` reads `config.mode` and `-D...cdot`) | BFS | `exit=0 (4g, 3d, dep 3)` | `interp`/`auto`: `exit=0 (4g, 3d, dep 3)`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=0 (4g, 3d, dep 3)` |
| `PosNext` | DFID 3 | `exit=0 (4g, 3d)` | `interp`/`auto`: `exit=0 (4g, 3d)`; `jit`: `exit=1` | `interp`, `auto`, `jit`: `exit=0 (4g, 3d)` |
| `PosNext` | Simulate (2t, d=3, s=7) | `exit=0 (7g)` | `interp`/`auto`: `exit=0 (7g, 2t)`; `jit`: `exit=1` (`this walk requires the interpreter`) | `interp`, `auto`, `jit`: `exit=0 (7g, 2t)` |
| `PosInv` (Invariant reads `config.mode` and `-D...cdot`) | BFS | `exit=0 (3g, 2d, dep 2)` | `interp`/`auto`: `exit=0 (3g, 2d, dep 2)`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=0 (3g, 2d, dep 2)` |
| `PosInvSim` (Invariant reads `config.mode = "simulate"` and `config.seed = "7"`) | Simulate (2t, d=3, s=7) | `exit=0 (7g)` | `interp`/`auto`: `exit=0 (7g, 2t)`; `jit`: `exit=1` (`this walk requires the interpreter`) | `interp`, `auto`, `jit`: `exit=0 (7g, 2t)` |
| `PosConstraint` (`CONSTRAINT` reads `config.mode` and `-D...cdot`) | BFS | `exit=0 (3g, 2d, dep 2)` | `interp`/`auto`: `exit=0 (3g, 2d, dep 2)`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=0 (3g, 2d, dep 2)` |
| `PosConstraint` | DFID 3 | `exit=0 (4g, 2d)` | `interp`/`auto`: `exit=0 (4g, 2d)`; `jit`: `exit=1` | `interp`, `auto`, `jit`: `exit=0 (4g, 2d)` |
| `PosOpArg` (operator argument `ReadMode(k) == TLCGet(k).mode`, `ReadKey(k) == TLCGet(k)`) | BFS | `exit=0 (3g, 2d, dep 2)` | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=1` (`TLCGet("config")` / `unsupported effect`) | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=0 (3g, 2d, dep 2)` |
| `PosConcat` (`\o` concatenation, `["mode"]`, `DOMAIN TLCGet("con" \o "fig")`) | BFS | `exit=0 (3g, 2d, dep 2)` | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=1` (`TLCGet("config")` / `unsupported effect`) | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=0 (3g, 2d, dep 2)` |
| `PosAssumePrint` (`ASSUME PrintT(<<config.mode, -D...cdot>>)`) | BFS | `exit=0 (2g, 1d, dep 1)`, prints `<<"bfs", "true">>` | `interp`/`auto`: `exit=0 (2g, 1d, dep 1)`, prints `<<"bfs", "true">>`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=0 (2g, 1d, dep 1)`, prints `<<"bfs", "true">>` |
| `PosRuntimeKey` (runtime-computed key `TLCGet(x)`) | BFS | `exit=0 (4g, 2d, dep 1)` | `interp`/`auto`: `exit=0 (4g, 2d, dep 1)`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` (`unsupported effect`) | `interp`/`auto`: `exit=0 (4g, 2d, dep 1)`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` (`unsupported`) — unchanged |
| `EmptyD` (`TLCGet("-D")`) | BFS | `exit=75` (`key can't be empty`) | `interp`/`auto`: `exit=75`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` (`unsupported effect`) | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=75` (`key can't be empty`) |
| `BadField` (`TLCGet("config").sched` in BFS) | BFS | `exit=75` (nonexistent field `"sched"`) | `interp`/`auto`: `exit=75`; `jit`, `jit --compact 64`, `jit --spill`: `exit=1` (`unsupported effect`) | `interp`, `auto`, `jit`, `jit --compact 64`, `jit --spill`: `exit=75` (nonexistent field `"sched"`) |

## Tests and results

All commands ran with `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`:

- `cargo fmt --all -- --check`: **PASS**
- `cargo clippy --locked --workspace --all-targets -- -D warnings`: **PASS** (0 warnings)
- `cargo xtask check-arch`: **PASS** (`check-arch: no violations`)
- `cargo xtask check-internal-ids`: **PASS**
- `cargo test -p warpspec-sema --lib --tests`: **PASS** (`--lib`: 93 passed, 0 failed; all integration tests passed, including `run_constants::tests::*`)
- `cargo test -p warpspec --bin warpspec`: **PASS** (201 passed, 0 failed, including `cache::key::tests::input_key_isolates_search_run_constants` and `cache::key::tests::warm_startup_meta_rejects_mismatched_run_constants`)
- `cargo test -p warpspec-interp --lib --tests --no-fail-fast`:
  - `--lib`: **PASS** (149 passed, 0 failed)
  - Non-corpus integration suites: **PASS** (`application_order` 38, `baseline_interp_core` 10, `baseline_recovery_order` 2, `eval_parity` 11, `finalize` 41, `finalize_fixtures` 2, `grants` 9, `instance_cfg_bindings` 1, `lazy_filter_effects` 10, `manifest` 1, `mem_evidence` 9, `metamorphic_laws` 4, `parallel_search` 4, `perf` 4, `perf_interp_retention` 3, `perf_view_retention` 1, `review` 133, `selectors` 2, `sim_conform_level` 12, `snapshot` 21, `startup` 16, `startup_reachability` 4, `startup_schedule` 5, `temporal_schedule` 35, `view_symmetry_order` 3)
  - Missing-corpus integration tests (8 failed across 3 files because `/workspace/corpus/` is not checked out on this VM): `community` (1/18: `trace_n_and_vector_clocks_use_the_log_read_at_startup`), `parity` (3/54: `lazy_subset_and_funset_membership_and_filtered_iteration`, `mc_inner_serial_matches_tlc_counts_and_verdict`, `parallel_bfs_matches_single_worker_deterministically`), `scoped_corpus` (4/22: `least_circular_substring_*` x2, `paxos_*` x2).
- `cargo test -p warpspec-gen --lib --tests --no-fail-fast`:
  - `--lib`: **PASS** (83 passed, 0 failed)
  - All integration suites **PASS** (`analysis_models`, `checkpoint_coordination`, `context_matrix`, `corpus_coverage`, `finite_domains`, `gpu_eligibility_ratchet`, `hostile_text`, `jit_perf_parity`, `layout_register_forms`, `let_provenance`, `maps`, `perf_*`, `pipeline_*`, `set_vectors`, `stack_budget`, `step_parity_planted_faults`, `symmetry` 14/14) **except** untouched `steps_regress`:
    - **On branch (`9edd09a0a`)**: `FAILED` — `steps_regress: compared 227 of 428 candidates ... not recorded as skipped: ScopedValue: the interpreter stops: semantic error in module Probe at line 3, col 18 to line 3, col 21: Unknown operator: 'none'.`
    - **On base (`3e8b7dff9`)**: `FAILED` with the exact same failure — `steps_regress: compared 227 of 428 candidates (1744 state-engine steps, 2208 kept, 54 rejected, 110 violated, 30 faults, 18 withheld) ... not recorded as skipped: ScopedValue: the interpreter stops: semantic error in module Probe at line 3, col 18 to line 3, col 21: Unknown operator: 'none'.`
- Filtered `tests/soundness_audit` modules:
  - `run_constants` (`-- --skip _on_rustc`): **PASS** (4/4)
  - `run_constants` (`WARPSPEC_TEST_RUSTC=1`, covering `rustc` backend too, on `ff1630dfa`): **PASS** (4/4)
  - `after_run` (`-- --skip _on_rustc`): **PASS** (19/19)
  - `jvm_properties` (`-- --skip _on_rustc`): **PASS** (8/8)
  - `pruned_invariant` (`-- --skip _on_rustc`): **PASS** (9/9)
  - `tlcget_keys` (`-- --skip _on_rustc`): **PASS** (4/4)
  - `tlcget_modes` (`-- --skip _on_rustc`): **PASS** (2/2)
  - `config_props` (`-- --skip _on_rustc`): **PASS** (14/14)
  - `warm_cache` (`-- --skip _on_rustc`): **PASS**

## Not run

- Unfiltered `tests/soundness_audit` (release-gate suite taking 40+ minutes; per `AGENTS.md`, filtered modules were run instead).
- Unrelated `tests/soundness_audit` modules outside `run_constants`, `after_run`, `jvm_properties`, `pruned_invariant`, `tlcget_keys`, `tlcget_modes`, `config_props`, and `warm_cache`.
- GPU backend tests (`warpspec-gpu`, `warpspec-cuda`, `warpspec-metal`, `warpspec-ptx` execution on hardware) — this VM has no GPU (`CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`).
- `tests/cross_product.rs`, `cargo xtask verify kept-answers check`, differential fuzzing (`cargo xtask fuzz diff`), and `corpus/` benchmarks (corpus checkout is absent on this VM).
- `just pre-push` (`just` is not installed on this VM; its underlying gates — `cargo fmt`, `cargo clippy`, `cargo xtask check-arch`, `cargo xtask check-internal-ids`, touched crate `--lib` / `--tests`, and affected `soundness_audit` modules — were run directly).

## What stays open

- `PrintT` inside state expressions (`Init`/`Next`/`Inv`) continues to decline on compiled backends because compiled models run with `EffectGrant::Denied`, while startup `ASSUME PrintT(...)` runs and prints identically across all backends and storage modes.
- Runtime-computed `TLCGet` keys (keys depending on state variables rather than static constant expressions) continue to stop with exit 1 (`unsupported: a register key known only at run time`) on compiled backends while `interp` and `auto` evaluate them.
- `crates/gen/tests/steps_regress.rs` has a pre-existing failure on `ScopedValue` present identically on base commit `3e8b7dff9`.
