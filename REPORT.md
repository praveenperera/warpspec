DONE

Model: Gemini Neon

## Machine

Pre-install snapshot (`rustc --version; cargo --version; just --version; java -version; ls -d /workspace/target tools/tla2tools.jar; nproc; free -g`):

```text
rustc 1.83.0 (90b35a623 2024-11-26)
cargo 1.83.0 (5ffbef321 2024-10-29)
--: line 2: just: command not found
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

Setup time: 19s total (17.9s parallel `rustup` install of Rust 1.101.0 with `rustfmt` and `clippy`, Apache Ant 1.10.15 + pinned `tlaplus` rev `faafd1753ce53f89ea378419a697cfd2c905f3b7` build into `/tmp/tlc-setup/tools/tla2tools.jar`, and `actionlint` 1.7.12 into `/tmp/bin/actionlint`; 0.7s download and SHA-256 verification of `/tmp/tlc-setup/tools/CommunityModules-deps.jar`). Java 21 was already present at `/usr/lib/jvm/java-21-openjdk-amd64`. All installed tools and TLC files were kept outside `/workspace`. All runs used `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`.

## What was wrong and why

- `.github/workflows/fuzztla-nightly.yml:119-126` (`prepare`) built and packaged only `fuzz_diff` from `xtask`'s TLC-backed integration tests, and no job in `.github/workflows/fuzztla-nightly.yml` ran `xtask/tests/trace_validate.rs` (83 tests, 33 marked `#[ignore = "requires pinned TLC"]`) or `formal/check-models.sh` (120 TLC receipt rows across `formal/`).
- `scripts/ci_skips.py:176-180` and `docs/fast-feedback.md:148-149` consequently listed both groups as CI holes.
- `scripts/ci_tests.py:575-580` (`validate`) did not check that `.github/workflows/fuzztla-nightly.yml` builds, packages, and runs `XTASK_NEEDS_TLC` (`fuzz_diff`, `trace_validate`) or `formal/check-models.sh` unconditionally, nor that `nightly-soundness.yml` calls `fuzztla-nightly.yml` nightly without `continue-on-error`.
- `formal/check-models.sh:5-6` and `formal/check-models.sh:38` did not explicitly check that `java` is on `PATH` before invoking `xargs`, nor did they fail when `receipts.tsv` contains only a header (0 model rows) and `formal/*.cfg` is empty (`diff` would compare two empty lists and print `0 TLC runs match receipts.tsv` with exit 0).
- `docs/architecture.md:1363`, `xtask/README.md:202`, `formal/README.md:64-65`, `docs/fuzzing.md:380-381`, and `scripts/ci_impact.py:48` still stated that no workflow runs `trace_validate` or `formal/check-models.sh`.

## Decisions made from the brief

1. **Packaging `trace_validate` in `prepare`:** The brief requires running both groups where the built TLC and programs already are without compiling TLC or the workspace a second time, and adding one new job beside the existing ones. In addition, `xtask/tests/workflows.rs` (`nightly_fuzzing_shares_one_build_across_every_campaign`) enforces that no downstream job in `fuzztla-nightly.yml` installs Rust or runs `cargo`. Extending `prepare`'s existing `cargo test --no-run` command to pass `--test fuzz_diff --test trace_validate` builds and packages `trace_validate` into `fuzz-tools.tar.gz` in the same compilation without touching any other job, trigger, permission, or Rust code.
2. **Job structure, runner, and timeout:** Added one new job `tlc-checks` beside `tlc-tests`, `random`, `random-cases`, and `adversarial`, on free runner `ubuntu-24.04`, with `needs: prepare` and `timeout-minutes: 6` (2.3x the measured 154.74s / 2.58m runtime of the job's steps).
3. **Temporary `tools` symlink in `Trace validation against TLC`:** Two tests in `xtask/tests/trace_validate/driver.rs:392,449` resolve `tla2tools.jar` via `tools_dir(&root(), None)` (`$REPO/tools`) rather than `TLA2TOOLS`. Because no Rust code may be changed, the `Trace validation against TLC` step symlinks `tools -> $TRACE_VALIDATE_TOOLS` for the duration of the step with `trap 'rm -f tools' EXIT`.
4. **Strict execution helper `scripts/ci_tests.py run-all`:** Added `run-all BIN [-- ARGS]` reusing `ci_tests.py`'s existing `libtest_results` parser so the `Trace validation against TLC` step fails on a missing/non-executable binary, `--list` failure, zero listed tests, missing/duplicate summary line, any ignored test, any filtered-out test, fewer tests run than listed, or nonzero exit status.
5. **Workflow summary / final job:** Inspected `.github/workflows/fuzztla-nightly.yml`, `.github/workflows/nightly-soundness.yml`, and `scripts/verify_release_runs.py`. Neither workflow has a summary or final job listing what `fuzztla-nightly.yml` ran; `tlc-checks` is a top-level job in `fuzztla-nightly.yml`, so any failure in `tlc-checks` directly fails `fuzztla-nightly.yml`, fails `nightly-soundness.yml`'s `fuzz` job, and is automatically checked by `scripts/verify_release_runs.py` (which inspects every `fuzz / *` job).

## What changed

Commits on `cloud/tlc-checks-nightly` (base `3e8b7dff909f0c08246f46cb02288e08b295520c`; zero `.rs` files modified):

- `c016df7c6` `formal/check-models.sh`: fail early when `java` is missing from `PATH`, when `receipts.tsv` lists zero models, or when zero TLC runs complete.
- `a8762b3a3` `scripts/ci_tests.py`, `scripts/test_ci_tests.py`: add `run-all BIN [-- ARGS]` subcommand and `RunAll` unit tests.
- `6cad99256` `.github/workflows/fuzztla-nightly.yml`: build and package `trace_validate` alongside `fuzz_diff` in `prepare`, and add the `tlc-checks` job running `trace_validate --include-ignored` via `scripts/ci_tests.py run-all` and `formal/check-models.sh`.
- `6b740a67a` `scripts/ci_tests.py`, `scripts/test_ci_tests.py`, `scripts/ci_skips.py`, `scripts/test_ci_skips.py`, `docs/fast-feedback.md`: add `validate_tlc_checks` to `ci_tests.py validate`, add `NightlyTlcChecks` tests (including planted-failure tests and validation mutations), move both checks from `HOLES` to `SKIPS` in `ci_skips.py`, regenerate `docs/fast-feedback.md`, and add a regression check in `test_ci_skips.py`.
- `e18ae2361` `docs/architecture.md`, `xtask/README.md`, `formal/README.md`, `docs/fuzzing.md`, `scripts/ci_impact.py`: update documentation and impact description to reflect that `fuzztla-nightly.yml` runs both checks nightly on `master`.
- `7ddca83e3` `scripts/test_ci_tests.py`: register `run_all` / `run-all` in `WorkflowCommands`.

## Specs and checks run (TLC, before, after)

Every `run:` block of `tlc-checks` (plus the updated `cargo test --no-run` + `jq` packaging + `tar` steps of `prepare`) was extracted verbatim from `.github/workflows/fuzztla-nightly.yml` and executed locally in a simulated runner environment (`RUNNER_TEMP`, `GITHUB_ENV`, `JAVA_HOME_21_X64=/usr/lib/jvm/java-21-openjdk-amd64`, pinned TLC rev `faafd1753ce53f89ea378419a697cfd2c905f3b7` built outside `/workspace`).

| Check / Spec group | TLC oracle (pinned rev `faafd17`) | Before (base `3e8b7dff9`) | After (`cloud/tlc-checks-nightly`) |
| --- | --- | --- | --- |
| `xtask/tests/trace_validate.rs` (83 tests, 33 `#[ignore]`) | All 83 TLC-backed trace validation tests pass | Passed locally (`83 passed; 0 failed; 0 ignored; 0 filtered`, 93.49s), ran in no workflow (listed in `HOLES`) | Runs in `fuzztla-nightly.yml` `tlc-checks` via `ci_tests.py run-all ... -- --include-ignored`; verbatim step passed (`83 passed; 0 failed; 0 ignored; 0 filtered`, 94.53s) |
| `formal/check-models.sh` (120 rows in `formal/receipts.tsv`) | All 120 TLC runs (`-workers 1 -noGenerateSpecTE -metadir ...`) match `formal/receipts.tsv` | Passed locally (`120 TLC runs match receipts.tsv`, 56s), ran in no workflow (listed in `HOLES`); did not reject empty `receipts.tsv` or check `java` upfront | Runs in `fuzztla-nightly.yml` `tlc-checks`; verbatim step passed (`120 TLC runs match receipts.tsv`, 58.82s) |
| `tlc-checks` / `Unpack the shared tools` | Verifies `java`, `javac`, `tla2tools.jar`, `trace_validate` | Did not exist | Verbatim step passed in 1.39s (total steps 3–5: 154.74s / 2.58m vs `timeout-minutes: 6`) |
| Planted: missing tool (`JAVA_HOME_21_X64/bin/java` missing in Unpack; `trace_validate` missing from archive; `java` missing in `formal/check-models.sh`) | N/A (harness guard) | `formal/check-models.sh` failed late inside `xargs` | All 3 planted cases failed with exit 1 (`java is not on PATH` for `check-models.sh`; `test -x` failure in Unpack) |
| Planted: skipped test (real `trace_validate` without `--include-ignored` -> 33 ignored; planted `trace_validate` printing `1 ignored` in verbatim step) | N/A (harness guard) | Running binary directly returned exit 0 with ignored tests | Both failed with exit 2 (`ci_tests.py: trace_validate: 33 ignored tests` and `ci_tests.py: trace_validate: 1 ignored tests`) |
| Planted: zero tests run (real `trace_validate` with `no_such_test_name` filter -> 83 filtered; planted 0-test binary in verbatim step) | N/A (harness guard) | Running binary directly returned exit 0 on 0 tests | Both failed with exit 2 (`ci_tests.py: trace_validate: 83 filtered out tests` and `ci_tests.py: trace_validate: no tests listed`) |
| Planted: empty list of models (header-only `formal/receipts.tsv` in verbatim Formal models step) | N/A (harness guard) | Empty `receipts.tsv` + empty `*.cfg` exited 0 (`0 TLC runs match receipts.tsv`) | Failed with exit 1 (`receipts.tsv lists no models`) |

## Tests and results

| Command | Result | Notes |
| --- | --- | --- |
| `actionlint .github/workflows/fuzztla-nightly.yml` | PASS (exit 0) | Clean, 0 diagnostics |
| `python3 scripts/ci_tests.py validate` | PASS (exit 0) | Includes new `validate_tlc_checks` |
| `python3 scripts/ci_skips.py` | PASS (exit 0) | Table matches regenerated `docs/fast-feedback.md` |
| `PYTHONPATH=scripts python3 -m unittest test_ci_skips test_ci_tests.RunAll test_ci_tests.NightlyTlcChecks test_ci_tests.WorkflowCommands` | PASS (11/11) | Includes planted-failure and validation-mutation tests |
| `PYTHONPATH=scripts python3 -m unittest discover -s scripts` | 236/240 PASS, 4 pre-existing VM-only errors | Identical 4 errors on base `3e8b7dff9`: 3 `FastLocal` tests strip `CARGO_*`/`RUST*` env vars so `cargo` looks in empty `/home/ubuntu/.rustup` instead of `/usr/local/rustup`; 1 `TimingWeightedShards` test (`test_every_job_unpacks_the_binaries_build_linux_packed`) requires `zstd`, which is not installed on this VM |
| `cargo run --locked --profile ci-test --manifest-path xtask/Cargo.toml -- check-arch` | PASS (exit 0) | `check-arch: no violations` |
| `cargo run --locked --profile ci-test --manifest-path xtask/Cargo.toml -- check-internal-ids` | PASS (exit 0) | Clean |
| `cargo run --locked --profile ci-test --manifest-path xtask/Cargo.toml -- verify workflows` | PASS (exit 0) | `workflows: 17 files, no violations` |
| `cargo test --locked --profile ci-test --manifest-path xtask/Cargo.toml --test workflows` | PASS (7/7, 3.12s) | Includes `nightly_fuzzing_shares_one_build_across_every_campaign` |
| `cargo fmt --all -- --check` + `xtask` + `xtask/fetch-corpus` | PASS (exit 0) | Clean |
| `cargo clippy --locked --workspace --all-targets -- -D warnings` + `xtask` + `xtask/fetch-corpus` | PASS (exit 0, 129.7s) | Clean, 0 warnings |
| Verbatim `prepare` test-build/package + `tlc-checks` steps 3–5 | PASS (exit 0, 154.74s) | `trace_validate` 83/83 (94.53s) + `formal/check-models.sh` 120/120 (58.82s) + unpack (1.39s) |
| Planted failure verification (missing tool, skipped test, 0 tests, empty models) | PASS (all 8 cases failed nonzero as expected) | Executed against verbatim workflow steps and `scripts/ci_tests.py run-all` |

## Not run

- Live GitHub Actions execution of `.github/workflows/fuzztla-nightly.yml` or `.github/workflows/nightly-soundness.yml` (workflows cannot be triggered from this VM).
- `prepare`'s `cargo build --locked --release -p warpspec` and `cargo build --locked --release --manifest-path xtask/Cargo.toml` steps (unchanged from base; only the modified `cargo test --no-run` + `jq` copy + `tar` packaging commands were executed locally).
- `tests/soundness_audit.rs` and workspace crate unit/integration suites (no Rust code was changed).
- `xtask --lib` unit tests (no Rust code in `xtask` was changed; `xtask/tests/workflows.rs` and `xtask/tests/trace_validate.rs` were run).
- `zstd`-dependent test `test_every_job_unpacks_the_binaries_build_linux_packed` (VM lacks `zstd`, pre-existing on base).

## What stays open

- Confirm the first scheduled or manual GitHub Actions run of `.github/workflows/fuzztla-nightly.yml` (`tlc-checks` job) on GitHub's hosted `ubuntu-24.04` runner to verify runner wall-clock time against `timeout-minutes: 6`.
- Note on `javac.*.args`: running `xtask/tests/trace_validate.rs` locally triggers `driver::changed_jar_bytes_are_not_a_cached_confirmation`, which deliberately corrupts a temporary jar and causes OpenJDK `javac` to write a `javac.<timestamp>.args` crash dump in the working directory; this is harmless on an ephemeral CI runner, and local runs should clean up that untracked file if not using a clean working tree.
- The four GPU-only holes in `docs/fast-feedback.md` (CUDA and Metal suites) remain out of scope because no free GitHub runner has a supported GPU.
