READY: a2413b173273f53fe1329eac5baff2d26339e256
Mode: 11 "permissionMode":"auto"

# Removal of the production rustc CPU backend

<!--ready-->
## Ready to merge
**Closes:** all code the brief asks for; checks are left, see "Left open". The product has no rustc CPU backend; rustc is a test reference in `crates/reference`; old requests stop by name in `check`, `tlc` and `conform`; what v0.4.0 left in a cache is counted and evicted; docs, schema, changelog, tools and workflows say so. No code is half done.

**Replaces `72747061`:** there `package-check`, which CI runs, `package-smoke` and `publish` refused the unpublished `warpspec-reference`. `a2413b17` leaves it out of a release by name; any other crate marked unpublished still stops one.

**Checks at this commit:** `cargo fmt`, `check-arch`, `check-internal-ids`, `package-check`, `package-smoke` (36 distinct, 85 generated, depth 9 on the JIT, as TLC), clippy `-D warnings` for the workspace and `xtask`, and all 528 unit tests of `xtask`. All root suites and the integration suites of `crates/gen` passed, except what "Fail here" lists, which this branch did not cause. `soundness_audit`: 59 of the 62 modules `select-audit` names for this branch (6 of them at `bfcec8f5`). One test fails, `startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`, and it fails in the same way on the unchanged base: see "Fail here".

**Still missing:** see "Left open" below; I stopped there on request. No known defect of this branch is open.

**For whoever merges:**
- A test from another branch that starts `warpspec` itself with `rustc` fails loudly after the merge with "`--cpu-backend rustc` was removed in 0.5.0". It is never a silently weaker check. Route it: `.cpu_backend_env(backend)` for `.env("WARPSPEC_CPU_BACKEND", backend)`, `.cpu_backend_arg(backend)` or `.args_on(args)` for `--cpu-backend` (trait `SelectCpu` in `tests/support/harness.rs`), or `harness::program(backend)` in place of `env!("CARGO_BIN_EXE_warpspec")`. `harness::warpspec` already routes.
- A conflict in `src/dispatch*` or `src/conform.rs`: what was `Engine::Jit` and `Prepared::Jit` lives in `src/engine.rs`; drop every `Rustc` arm. A new function the dispatch needs from the engine also goes into `crates/reference/src/engine.rs`, or the reference stops compiling. A new module of `src/main.rs` also goes into the list in `crates/reference/src/main.rs`.
- A new dependency of the root package that `src/` uses also goes into `crates/reference/Cargo.toml`, and its edge into `xtask/src/arch/rules.rs`.
- After the merge: `cargo clippy --locked --workspace --all-targets`, `cargo xtask check-arch`, `cargo test --test removed_cpu_backend`.
<!--/ready-->

**A third session continues this work** (January 2, 2027). Machine: 4 vCPU, 15 GB, 60 GB disk free, Rust 1.100.1. Clone and push work. TLC `faafd175` built from source with Java 21 and runs, CommunityModules checksum matches, the v0.4.0 binary runs (checksum matches its release). `cargo check --locked -p warpspec --tests` took 53 s. `libclang-rt-18-dev` and the corpus (`cargo fetch-corpus`, Examples at `286420be1`) are now installed, so tests the last session could not run can run here. Step 1 is fixed in `6b13db2` (test run going on), step 5 is done in `c3d611e`. Running: the 3 root suites, then the 56 audit modules, each by its own filter, and clippy of the workspace. At `c3d611e` passed so far: `warm_traced_cache` 7, `widen` 8, `cargo fmt` twice, clippy of `xtask`, `check-arch`, `check-internal-ids`.

## Left open
No failure or wrong answer caused by a commit of this branch is known. The first line says READY and not DONE because checks of the brief did not run. No row below is an accepted loss.

### Answers
Every answer except the two wide-state rows and the regression rows was measured again on January 2 with TLC `faafd175`, the v0.4.0 release binary and this branch. Counts are generated / distinct.

| Input | TLC | v0.4.0 | This branch | Since |
|---|---|---|---|---|
| `Init <- P`, `P == x = 1 /\ PrintT("p")`, `Init` from an extended module (`startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`) | exit 0, 2/1, prints `"p"` | `jit`, `auto`: same as TLC | `jit`, reference: stop, "the compilation is granted no effects"; `auto`: same as TLC | base |
| The same with `P == x = 1 /\ TLCSet(1, 7)` | exit 0, 2/1 | `jit`, `auto`: same as TLC | `jit`, reference: the same stop; `auto`: same as TLC | base |
| `Good <- P` as INVARIANT, `P == x < 7 /\ PrintT("p")` | exit 0, 2/1, prints `"p"` | `jit`, `auto`: same as TLC | `jit`, reference: the same stop; `auto`: same as TLC | base |
| `specs/regress/RuntimeTupleModelKey` (`check::a_model_value_key_on_an_initial_tuple_is_tlcs_error`) | exit 75, "Attempted to access tuple at a non integral index: A" | `jit`, `auto`: exit 75; `interp`: stop | `jit`, `interp`, `auto`: stop, exit 1 | base |
| `LiveCounter`, `Fair`, four properties, 200 walks of depth 40, seed 1, `--simulate` and `--generate` (`check::random_walks_check_several_temporal_properties`) | exit 0, 8001 states | `jit`, `auto`: ok, 8001 | `jit`, `auto`: stop, "needs TLC's joint violation report" | base |
| The same with `Unfair` | exit 13; `ReachesN`, `InfOftenZero` and `ZeroLeadsToN` violated, 41 states | `jit`, `auto`: exit 13, 41 states | `jit`, `auto`: the same stop | base |
| A grid of 100 × 100 states, `--cpu-backend jit --frontier 4` without `--cpu` | exit 0, 19801/10000 (TLC has no such option) | ok, 19801/10000 | stop, `frontier_full` | base |
| Width, `--int-bits 32`, a state of more than 512 words, by an explicit compiled backend | exit 0, 3/3 | `rustc`: 3/3; `jit`: stop; `auto`: 3/3 by the interpreter | `rustc` is gone; `jit`: stop, layout limit; `auto`: 3/3 by the interpreter | base, for `rustc` too |
| WideBits, 551 words, the same | exit 0, 3001/3001 | `rustc`: 3001/3001; `jit`: stop; `auto`: 3001/3001 by the interpreter | `rustc` is gone; `jit`: stop, layout limit; `auto`: 3001/3001 by the interpreter | base, for `rustc` too |

"Base" is `7e32ce302`, before any commit of this branch. The prints and `TLCSet` rows come from the generator both compiled backends share.

**Regression rows with no right answer from any engine.** In section 3 of the gap table these are 57 plain, 313 `--compact`, 310 `--compact --spill`, 463 checkpoint, 259 `--dfid`, 404 `--continue` and 143 `--simulate`. They are the same on the base. I have only the counts: the names of the rows stayed on an earlier machine, and v0.4.0 was not run on them. So I can't give v0.4.0's answer per row; whoever closes these must compare the three again.

**Speed.** On a model already built, the JIT searches 10 to 40 % slower than rustc did (section 4).

### Checks that did not run
- 3 of the 62 selected `soundness_audit` modules: `tlcget_modes`, `tool_answers`, `trace_rebuild`. Run these first.
- 40 further modules that `select-audit` does not name: `action_split`, `allocation`, `assigned`, `composition`, `constraint_errors`, `dfid`, `domain_forms`, `filtered_init`, `fingerprint`, `first_failure`, `fixed_table`, `fresh_constants`, `fuzztla`, `init_check_order`, `init_order`, `init_tlc_order`, `interp_recursion_ops`, `interval_set_rep`, `invariant_replay`, `jvm_properties`, `lazy_apply`, `lazy_sets`, `let_instance_java`, `liveness_atoms`, `made_strings`, `maps`, `multiplicity`, `observed_sizes`, `primed_split`, `property_instances`, `property_names`, `same_level`, `shadowing`, `sorted_domains`, `startup_scope`, `successor_order`, `symmetry_sets`, `table_growth_order`, `union_staging`, `view_liveness`.
- The corpus tests: `corpus_gap` (8), `check::dump_dot_and_coverage_match_tlc`, `check::interned_corpus_models_check_without_a_rust_toolchain`. They need `cargo fetch-corpus` first.
- `upgrade::release_without_a_working_binary_is_refused`: it can't pass on this machine (see "Fail here"), so CI must show it.
- GPU tests (`cuda_matrix` 27, `metal_matrix` 1, `device_walks` 5 and `cuda_package` 1 ignored): no GPU and no `ptxas`.
- Windows and macOS. The `pub(in super::super)` edits in `src/upgrade/platform/windows.rs` were never compiled.
- The ignored tests of `trace_validate` (33) and `xtask --lib` (4), and the release-only checks of `AGENTS.md`.
- Most suites ran at `72747061` or earlier and were not repeated at `a2413b17`, which changes only `xtask`, two crate READMEs and `docs/releasing.md`.

### Small leftovers
- `crates/abi/src/stop.rs`: the comment "Compiling the runner or GPU kernels failed." is out of date; only GPU kernels are left. Changing it rebuilds every stored runner, so I left it.
- The edits under "Changes needed in files I was told not to edit".

### Changed on the test machine
The Rust toolchain that came with it was damaged by the defect `72747061` fixes. I removed it, installed 1.100.1 and made that the default. I also installed `libclang-rt-18-dev`.

## Found and fixed in this session
- **The release tools refused the new crate** (`a2413b17`). An earlier report listed `package-check` as passed; that was wrong, it failed since `crates/reference` exists. Two new tests cover it, one over this checkout's own crates, and the first fails without the fix.
- **The shared build of the reference could change the machine's Rust toolchain** (`7274706`). `tests/support/reference.rs` started `env!("CARGO")`, a toolchain's own cargo. In a test binary that is run directly, as `scripts/ci_tests.py` runs its shards, nothing then sets `RUSTUP_TOOLCHAIN`. rustup's `rustc` proxy picks a toolchain in each dependency's directory, and `proc-macro2`, `quote` and `sharded-slab` ship a `rust-toolchain.toml`. Here it replaced Rust 1.100.1 with a partial 1.101.0 in the middle of the runs. It now starts `cargo` as the user has it, like the reference's own builds. Shown in two copies of one toolchain: the old way fails while it downloads `rust-src`, the new way builds and changes nothing. Every run that failed from that moment is discarded and repeated on Rust 1.100.1, which I installed again and made the default. Eight test files of `crates/gen` start `env!("CARGO")` the same way; they did so on the base, and run under `cargo test`, which sets the variable, so I left them.
- **A stale name**: `ArtifactLease` left the product but not `docs/architecture.md` and one `check-arch` fixture (`3257b10`).
- **A cache written by the v0.4.0 binary itself** (a real rustc build, 183 MB): `cache status` counts its runner, build directory and runtime tree, one JIT check evicts the build directory and the tree, `cache clean` removes all three, `doctor` reports no problem.

<!--run-->
## Runs of this session
| Suite or audit module | Commit | Result | Time |
|---|---|---|---|
| `warm_traced_cache` | aebaa75 | 7 passed, 0 failed, 0 ignored | 6s |
| `widen` | c3d611e | 8 passed, 0 failed, 0 ignored | 324s |
| `generate_mode` | c3d611e | 29 passed, 0 failed, 0 ignored | 659s |
| `soundness_audit.after_run` | c3d611e | 18 passed, 0 failed, 0 ignored | 520s |
| `soundness_audit.check_order` | 3257b10 | 20 passed, 0 failed, 0 ignored | 379s |
| `soundness_audit.bag_dispatch` | 3257b10 | 15 passed, 0 failed, 0 ignored | 1048s |
| `soundness_audit.chi_square_boundary` | 3257b10 | 1 passed, 0 failed, 0 ignored | 61s |
| `soundness_audit.check_order_table` | 3257b10 | 26 passed, 0 failed, 0 ignored | 729s |
| `soundness_audit.conformance` | 7274706 | 12 passed, 0 failed, 0 ignored | 215s |
| `soundness_audit.config_props` | 7274706 | 14 passed, 0 failed, 0 ignored | 233s |
| `soundness_audit.connected_components` | 7274706 | 10 passed, 0 failed, 0 ignored | 104s |
| `soundness_audit.effect_order` | 7274706 | 8 passed, 0 failed, 0 ignored | 56s |
| `view_identity` | 7274706 | 45 passed, 0 failed, 0 ignored | 502s |
| `soundness_audit.emitted_stop` | 7274706 | 1 passed, 0 failed, 0 ignored | 162s |
| `soundness_audit.continue_invariants` | 7274706 | 9 passed, 0 failed, 0 ignored | 312s |
| `soundness_audit.full_table` | 7274706 | 3 passed, 0 failed, 0 ignored | 134s |
| `soundness_audit.exit_codes` | 7274706 | 29 passed, 0 failed, 0 ignored | 307s |
| `soundness_audit.first_stop` | 7274706 | 17 passed, 0 failed, 0 ignored | 438s |
| `soundness_audit.generator_record` | 7274706 | 4 passed, 0 failed, 0 ignored | 178s |
| `soundness_audit.hostile_text` | 7274706 | 28 passed, 0 failed, 0 ignored | 229s |
| `soundness_audit.init_effects` | 7274706 | 17 passed, 0 failed, 0 ignored | 231s |
| `soundness_audit.gen_error_class` | 7274706 | 46 passed, 0 failed, 0 ignored | 1220s |
| `soundness_audit.intern_order` | 7274706 | 16 passed, 0 failed, 0 ignored | 698s |
| `soundness_audit.interacting_failures` | 7274706 | 30 passed, 0 failed, 0 ignored | 890s |
| `soundness_audit.let_effects` | 7274706 | 3 passed, 0 failed, 0 ignored | 40s |
| `soundness_audit.liveness_schedule` | 7274706 | 4 passed, 0 failed, 0 ignored | 2s |
| `soundness_audit.java_folds` | 7274706 | 8 passed, 0 failed, 0 ignored | 273s |
| `soundness_audit.invariant_order` | 7274706 | 5 passed, 0 failed, 0 ignored | 295s |
| `soundness_audit.possible_dump` | 7274706 | 4 passed, 0 failed, 0 ignored | 1s |
| `soundness_audit.print_order` | 7274706 | 10 passed, 0 failed, 0 ignored | 40s |
| `soundness_audit.property_setup` | 7274706 | 3 passed, 0 failed, 0 ignored | 221s |
| `soundness_audit.membership_kinds` | 7274706 | 4 passed, 0 failed, 0 ignored | 583s |
| `soundness_audit.pruned_invariant` | 7274706 | 6 passed, 0 failed, 0 ignored | 580s |
| `soundness_audit.record_order` | 7274706 | 15 passed, 0 failed, 0 ignored | 1008s |
| `soundness_audit.replay_raise` | 727470614 | 17 passed, 0 failed, 0 ignored | 1771s |
| `soundness_audit.runtime_effects` | 727470614 | 14 passed, 0 failed, 0 ignored | 66s |
| `soundness_audit.runtime_class_sets` | 727470614 | 12 passed, 0 failed, 0 ignored | 1135s |
| `soundness_audit.speculative` | 727470614 | 3 passed, 0 failed, 0 ignored | 3s |
| `soundness_audit.skipped_liveness` | 727470614 | 1 passed, 0 failed, 0 ignored | 61s |
| `soundness_audit.standard_replacement` | 727470614 | 2 passed, 0 failed, 0 ignored | 260s |
| `soundness_audit.membership` | a2413b173 | 31 passed, 0 failed, 0 ignored | 3264s |
| `soundness_audit.startup_checks` | a2413b173 | 13 passed, 1 failed, 0 ignored | 445s |
| `soundness_audit.startup_errors` | a2413b173 | 4 passed, 0 failed, 0 ignored | 241s |
| `soundness_audit.stop_cause` | a2413b173 | 8 passed, 0 failed, 0 ignored | 386s |
| `soundness_audit.startup_effects` | a2413b173 | 38 passed, 0 failed, 0 ignored | 906s |
| `soundness_audit.startup` | a2413b173 | 52 passed, 0 failed, 0 ignored | 1423s |
| `soundness_audit.stop_order_totals` | a2413b173 | 6 passed, 0 failed, 0 ignored | 211s |
| `soundness_audit.stop_totals` | a2413b173 | 5 passed, 0 failed, 0 ignored | 217s |
| `soundness_audit.stop_counts` | a2413b173 | 9 passed, 0 failed, 0 ignored | 493s |
| `soundness_audit.symmetry_storage` | a2413b173 | 7 passed, 0 failed, 0 ignored | 510s |
| `soundness_audit.symmetry_liveness` | a2413b173 | 7 passed, 0 failed, 0 ignored | 577s |
| `soundness_audit.tier0_race` | a2413b173 | 3 passed, 0 failed, 0 ignored | 0s |
| `soundness_audit.tableau_constants` | a2413b173 | 5 passed, 0 failed, 0 ignored | 923s |
| `soundness_audit.tlc_seed` | a2413b173 | 3 passed, 0 failed, 0 ignored | 42s |
| `soundness_audit.tier0_values` | a2413b173 | 15 passed, 0 failed, 0 ignored | 1068s |
| `soundness_audit.temporal_shape` | a2413b173 | 22 passed, 0 failed, 0 ignored | 1172s |
| `soundness_audit.tlcget_keys` | a2413b173 | 4 passed, 0 failed, 0 ignored | 558s |
<!--/run-->

## Commits (base `7e32ce302792ae7a87953215552dada455f66dd8`)
| Commit | What |
|---|---|
| `b4ce5525` Add the rustc reference checker | `crates/reference`, unpublished, builds `warpspec-reference` |
| `6e3834cf` Run rustc comparisons on the reference | test routing in `tests/support/harness.rs` and `tests/support/reference.rs` |
| `076c5b86` Remove the rustc backend from the product | types, runner, runtime tree, cache writer, report and doctor fields; `src/engine.rs` is the seam |
| `e3c9ef87` Test the removal of the rustc backend | `tests/removed_cpu_backend.rs`, old cache entries |
| `52a599ef` Run the fuzzer's rustc checks on the reference | `xtask/src/fuzz` |
| `3189ab19` Annotate a closure the new rustc cannot infer | `xtask/src/sentinel.rs`, did not compile before this task |
| `625c336b` WIP: move tools and workflows off product rustc | it builds; finished by the next commits |
| `adb45507` Document the removal of the rustc backend | docs, schemas, changelog, AGENTS.md |
| `6fdbd3b4` Track a child before a signal can miss it | `src/proc.rs` and its restored tests |
| `93126a04` Name the flag a full store needs raised | `Output::capacity_stop` |
| `7631743b` Expect a warm build from the JIT alone | `tests/compiled_stop.rs` |
| `8b56ce1b` Select the audits a runner change reaches | `xtask/src/audit.rs` |
| `ef09855e` Fix three check tests the move broke | `tests/check.rs` |
| `b732d92c` Name the rustc reference in two comments | comments only |
| `bfcec8f5` Run a tool frame test's rustc half on the reference | `tests/tool_frames.rs` |
| `aebaa757` Stand in for the reference in fuzz report tests | `xtask/tests/fuzz_diff.rs` |
| `6b13db2b` Run simulation checks on the rustc reference | `tests/generate_mode.rs` |
| `c3d611ef` Rewrap a build script's comment | comment only |
| `3257b10a` Drop the removed lease type from docs and tests | `docs/architecture.md`, `check-arch` fixture |
| `72747061` Build the reference on the suite's own toolchain | `tests/support/reference.rs` |
| `a2413b17` Leave the reference out of a release's crates | `xtask/src/publish.rs`, `docs/releasing.md`, two crate READMEs |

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
- **Engine seam:** the reference mounts the product's own `src/` by `#[path]` and replaces only `src/engine.rs`, so a rustc comparison goes through the product's dispatch and report. The alternative, a second copy of dispatch, would have drifted. This is why some `pub(in crate::...)` became `pub(in super::super)`.
- **The reference refuses `jit`** and calls its engine `rustc`, so a test cannot compare an engine with itself by mistake.
- **`conform` reads the backend choice before the log**, so a refused engine stops before any work.
- **`crates/host/src/search/evidence.rs` lines 274 and 292 still say "rustc runners"**: other branches change that area, and it stays true of the reference.
- **`scripts/ci_test_timings.json` left alone**: it was already stale on the base.

## Findings checked
- The base's runner cache key leaves out cargo configuration (`src/runner/rustc.rs` removes `RUSTFLAGS` and similar variables, but rustflags in a cargo config file reach the build and not the key). v0.4.0 digested them. The reference build's key will cover them.
- The unpacked runtime tree is only used by the rustc runners, so it and its lost repair leave the product together.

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
### Passed
| Check | Result |
|---|---|
| `cargo fmt --check` | workspace at `bfcec8f5`, `xtask` at `aebaa757` |
| clippy `-D warnings`, workspace and `xtask` | passed (this session, see "Ready to merge") |
| `check-arch`, `check-internal-ids`, `scripts/ci_tests.py validate`, `scripts/test_*.py` | passed; the first two again at `a2413b17` |
| `warpspec` unit tests | 193 |
| Root suites, first part | `removed_cpu_backend` 3, `cache_eviction` 14, `code_cache` 18, `cache_doctor` 3, `cli_surface` 44, `handles` 4, `schema` 26, `compiled_stop` 2, `action_plan_parity` 3, `backend_contract` 25, `baseline_wide_quant_lowering` 7, `compiler_growth` 2, `conform` 44, `dfid` 42, `integer_policy`, `perf_temp_set_masks_cli`, `progress` 20, `tier0` 41, `tlc` 126, `trap_reasons` 4, `varying_maps` 19, `runner_wire` 23, `rustc_package` 22, `effect_grants` 4, `dispatch_faults` 3 |
| `cross_product` | 22: every representation, feature and storage mode on the interpreter, the JIT and the reference |
| Root suites, second part | `alias` 15, `applied_actions` 4, `applied_values` 5, `bag_bounds_parity` 12, `bitwise_jit` 9, `claim_decode_and_view_replay` 18, `codegen_budget` 4, `cold_selection` 5, `compiled_admission` 28, `composite_lazy_eq_parity` 8, `device_capabilities` 9, `device_capacity_mock` 7, `device_emission` 4, `device_result` 29, `dispatch_soundness` 11, `display_matrix` 12, `duplicate_init` 18, `emission_order` 1, `eval_errors` 11, `everystate_cli_parity` 9, `finalize_fixtures` 8, `fixture_startup` 6, `forced_backends` 2, `fp128` 18, `function_domain_error_parity` 9, `fv_parallel_interp_liveness` 10, `fv_speculation_adoption` 8, `gen_outputs` 6, `gpu_report` 14, `init_constraint` 2, `instance` 4, `invariant_startup` 3, `lazy_product_read_ahead` 5, `live_spill` 4, `metal_package` 6, `metamorphic` 8, `native_package` 22, `nested_temporal` 4, `parallel_cdot_count_parity` 3, `parallel_search` 7, `parity_modes_and_determinism` 8, `pcal` 11, `perf_interp_scaling` 6, `perf_packed_queues_cli` 3, `pre_freeze_soundness` 6, `print_order` 15, `protocol_models` 9, `pruned_init` 11, `pruned_sim_and_rep_join` 2, `rereadable_inputs` 8, `sany` 11, `seq_errors` 7, `shape_union_soundness` 6, `sparse_limits` 9, `symmetry` 2, `symmetry_generated` 10, `syntax_pcal_lowering` 3, `tier0_io` 16, `tier0_liveness` 7, `tlc_ints` 8, `tool_frames` 72 (after its fix), `v050_boundary_parity` 9 |
| `soundness_audit`, 6 of 62 modules | `widths` 5, `warm_cache` 1, `view_symmetry_cmp` 17, `value_order` 21, `unfiltered_guard` 2, `trace_validation` 6 |
| Crates | `warpspec-lir` with `diff_fuzz` 17, `warpspec-gen --lib` 85, `warpspec-reference` 21, and intern, value, abi, store, tableau, trace and modules |
| `warpspec-gen` integration | `finite_domains` 13, `io_replay` 6, `perf_builtins` 3, `perf_cdot_mccrdt` 8, `perf_fast_symmetry` 4, `perf_small_shapes` 16, `pipeline_e2e` 18 |
| `crates/host`, as CI runs it | clippy, 229 unit tests, chaos 8, worker liveness 1 |
| `xtask --lib` | 526, with `_JAVA_OPTIONS` unset |
| `xtask` integration | `cli` 6, `completion_gate` 4, `package_check` 9, `process` 4, `release_corpus` 3, `soundness_oracles` 10, `tlc_bench` 6, `verdicts` 11, `workflows` 6, `fuzz` 5, `fuzz_diff` 19, `fuzz_soundness_templates` 3, `bench_cli` 41, `trace_validate` 50 |

`fuzz_diff`: the last whole run gave 18 of 19. `every_template_checks_fixed_inputs_without_sampling_until_agreement` failed there on `HostileText` because this machine has no locale set and Java then prints non-ASCII text wrongly. It passes alone with `LC_ALL=C.UTF-8`.

### Fail here
- `soundness_audit startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`: **an answer the base lost, not this branch.** With `Init <- P` from an extended module and `P == x = 1 /\ PrintT("p")`, TLC `faafd175` and v0.4.0's JIT finish with 2 generated, 1 distinct and print `"p"`. The JIT of the base `7e32ce302` and of this branch stops with "unsupported effect: the compilation is granted no effects". `interp` and `auto` answer right. I ran the test on a build of the unchanged base: same failure. Run by hand, the test's five inputs split the same way on the JIT and on the rustc reference: both stop on the printing `Init`, on the `Init` that sets a register and on the printing `INVARIANT`, and both answer the `[Z]` binding and the false `ASSUME` right. So the cause is in the generator they share (`crates/gen/src/pipeline/analysis.rs:915` holds the message), and the fix belongs to whoever owns effects in compiled checks.
- `node --test npm/scripts/npm.test.mjs`: 6 of 8 fail, the same 6 on the unchanged base ("Cargo.toml pins warpspec-intern at 0.2.1, not =0.2.1" in the test's own fixture). No workflow runs this file. The real command works with the new crate: `npm.mjs version 0.5.1` in a throwaway checkout moved every version and `cargo metadata --locked` accepted it.
- `check`: 222 of 226 pass. `a_model_value_key_on_an_initial_tuple_is_tlcs_error` and `random_walks_check_several_temporal_properties` fail because the base stops on both inputs where v0.4.0 gives TLC's answer. `666dc3ab`, already on the branch, expects the answers so that these losses show. They have nothing to do with rustc; see "Left open".
- `check::dump_dot_and_coverage_match_tlc`, `check::interned_corpus_models_check_without_a_rust_toolchain` and the 8 tests of `corpus_gap`: not run; see "Left open".
- `upgrade::release_without_a_working_binary_is_refused` (20 of 21 pass): `tar` on this machine unpacks a link to `/bin/true` as a plain file, so the test never gets its link. **Not verified.** The code it tests is unchanged, and the unit test `non_file_archive_entries_are_refused` passes.
- `single_binary::single_binary_without_cargo_or_path_checks_all_modes` is unstable: it failed 2 of 14 runs here and 2 of 14 runs of the unchanged base, side by side under load. The JIT sometimes answers a four-state model before tier 0. Both answers are right.

## What the code does not show
- **Setup.** Rust 1.100.1. `tla2tools.jar` built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Java 21 and Ant 1.10.15, put at `tools/tla2tools.jar` and named by `TLA2TOOLS_JAR`; CommunityModules 202612012002. Both checksums match the workflow. The v0.4.0 release binary and a build of the base served as references outside the checkout, so a new machine must fetch and build them again. The regression and speed rows need no rerun.
- **Environment for tests.** Besides the brief's variables: `LC_ALL=C.UTF-8`, and unset `_JAVA_OPTIONS` and `JAVA_TOOL_OPTIONS`. With `_JAVA_OPTIONS` set, 3 `tlc_cache` tests fail.
- **`diff_fuzz` needs the clang ASan runtime.** Without it 9 tests fail. CI installs it; here it was `apt-get install libclang-rt-18-dev`.
- **The runner store makes tests slow.** Runners are kept under `target/reference/runners` and built one at a time under `build.lock`, about 5 to 15 s each and minutes for the largest. A new checkout starts empty (this one held over 560). Editing the `src`, `Cargo.toml` or `build.rs` of abi, host, intern, store, tableau, trace or value, the root `Cargo.toml` or the host `Cargo.lock` invalidates all of them.
- **Quiet is not hung.** A suite can give no output for minutes while runners build. Look for a running `rustc --crate-name warpspec_host`.
- **Two checkouts can test at once** if each has its own `target`. Two cargo commands in one checkout block each other.
- **Host crate tests** compile only with CI's commands: `--release --features lean --lib`, and `--test chaos --test perf_worker_liveness`.
- **Finding a missed route.** Search the tests for `CARGO_BIN_EXE_warpspec` near `"rustc"`. `cpu_backend_env`, `cpu_backend_arg`, `args_on` and `harness::warpspec` route; plain `.args` does not. I read the audit modules that start the binary directly, and they all route by `cpu_backend_env`.
- **Last review.** I reread the whole diff of `src/` after the last product commit and found nothing to change. I also searched the release binary with `strings`, but looked only at the first 30 matches: the compiler's own version and library paths, nothing of ours. Tests, docs and `xtask` did not get that second full reading.
- The container restarted twice and sat idle for about two hours each time. No data was lost.

## Open points
See "Left open". `xtask` unit tests did not compile with rustc 1.100.1 before this task (an uninferred closure argument in `xtask/src/sentinel.rs`); that is fixed in a commit of its own.

## Messages after the brief, in full
The times are UTC on January 2, 2027. Messages that only said a tool was loaded are left out.

### 01:01
> Two corrections to your task.
> 1. Checkpoints: I was wrong that a checkpoint saved by v0.4.0 must still resume. This branch refuses every v0.4.0 checkpoint since commit 4a15ea2f5 (format version), on every engine, and that is decided elsewhere. Do not try to restore it, and do not edit crates/host/src/checkpoint.rs beyond what a rustc type forces. Your requirement is now: a checkpoint saved by this build resumes on the JIT to TLC's totals.
> 2. Gap table: add GitHub issue 202's first blocker. States wider than warpspec_abi::MAX_WORDS (512 words) cannot run on Cranelift, and v0.4.0's hint told users to pass --cpu-backend rustc for them. Measure with at least two models just above the limit what `auto` and `jit` do now and what v0.4.0 did, and make sure no message still recommends rustc. Report it even if `auto` answers through the interpreter, with the slowdown.
> Everything else stays. Continue.

### 01:08 (sent twice; the second copy only adds "Ignore this if you already received it")
> Two findings for your reference build of rustc. (1) A reader of the code reports that the runner's cache key no longer includes the cargo configuration, so changed rustflags could reuse an old runner (v0.4.0 included them). Check it, and make the key of the shared reference build include everything that changes its output. (2) v0.4.0 repaired an unpacked runtime tree with missing files; this branch stops ("holds other files than this warpspec embeds"). If that tree leaves the product with the rustc runners, say so in the report. If anything in the product still unpacks it, restore the repair with a test.

### 01:12
> A case for your gap table, item 2 of my last message: Width with --int-bits 32, a state of about 515 words (find Width.tla in the repository's fixtures). v0.4.0's rustc answered it, the JIT stops in both versions, and auto and interp give TLC's 3 generated, 3 distinct, depth 3. Another check over about 50 rewritten test expectations found no case where only rustc gave TLC's answer. That covers those cases only, so your own run over all specs/regress configurations is still needed.

### 09:01, after a restart
> This session's worker process was restarted. If your previous turn was already complete, take no action and wait for the next event. Otherwise, continue from where you left off.

### 09:01 (its first part, up to "given up that way", also came alone at 06:03)
> You are resumed: an earlier limit or pause is over. Continue from your pushed state. Two additions to your rules:
> 1. Tests of v0.4.0 without a full replacement are listed per session: `git fetch origin cloud/data`, then `git show origin/cloud/data:NAME.tsv`, with the name of your branch after `cloud/`. If the file exists, each listed test is yours: bring its assertion back, or name the current test that would fail if the behavior broke. Report every name. The table comes from reading and is wrong in places. Never merge that branch.
> 2. The project's owner puts compatibility of old interfaces (a flag, an environment variable, a program name, a C or Rust interface) behind correctness, simplicity, one typed owner and ease of reasoning. What the checker can do, its speed and its test coverage are never given up that way.
>
> Status check from the coordinator: nothing was pushed for two hours. Push what you have now, as a commit marked work in progress if it is unfinished, and add to REPORT.md what is done, what is running, and what blocks you, if anything. Then go on without waiting for an answer. If a long regression run is holding you up, split it into parts and push the finished rows; docs, schemas, xtask and workflows do not need to wait for it. Keep pushing at least once an hour. For the workflow part: another branch now rewrites .github/workflows/ci.yml, soundness-audit.yml, nightly-soundness.yml, scripts/ci_tests.py and docs/fast-feedback.md, so do not edit those five files. List the changes they need in REPORT.md instead.

### 11:00
> Status check: your branch has had no push for over 90 minutes, so from outside I cannot tell work from a stall. Please do this first, before you continue:
> 1. Commit what you have, unfinished parts included (subject starts with WIP if it does not build), and push it to your branch.
> 2. Push REPORT.md to your report branch, first line WORKING, with: what is done, what you are doing now, what is left, and anything that blocks or slows you (a command that hangs, a missing file, memory, disk).
> Then go on with your task. From now on push both at least every 45 minutes, also in the middle of a long test run. Start a command that takes longer than 10 minutes in the background with a time limit, and do not wait on one that gives no output.

### 13:44
> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

### January 2, 2027, the third session, two messages from the root (in short)
- Integration first: commit what is right, put `READY: <full sha>` on top of this file, wrong answers first, no dropped test and no accepted loss, last commits at 9:00 PM CT.
- Stop at the next clean point, start no new suites, list what is missing under "Left open", then end.

### How these were handled
- 01:01: `crates/host/src/checkpoint.rs` is unchanged. `handles` proves that checkpoints of this build resume on the JIT to TLC's totals. Wide states: gap table, part 2.
- 01:08 and 01:12: "Findings checked" and gap table, part 2.
- 06:03 and 09:01: the eight listed tests are in the table of v0.4.0 tests. The five files were not edited; what they need is listed above.
- 13:44: this report.
