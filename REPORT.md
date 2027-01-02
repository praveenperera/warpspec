DONE

# Report

## Model
Gemini Neon

## Decisions and changes

1. **Single owner for starting xtask (`scripts/ci_tests.py`)**: Kept `xtask_command(*args: str, binary: Path | None = None) -> tuple[str, ...]` as the single function that decides how a `Check` starts `xtask`. When `binary` is `None` (the default), it preserves the existing `cargo run ...` / `cargo xtask ...` behavior for every other caller (`slice_checks`, `impact`, and `repository_checks(base)` called without `xtask`). When `binary` is provided, it returns `(str(binary), *args)`.
2. **Exact binary judged current by `xtask_is_built()` (`scripts/ci_tests.py`)**: Updated `xtask_is_built() -> Path | None` to pass `--message-format=json` to the same offline `NO_COMPILER` `cargo build` command and return the `Path` from Cargo's `compiler-artifact` message for the `xtask` bin target (when `returncode == 0` and the file exists), or `None` otherwise. Returning `Path | None` keeps boolean truthiness compatible with existing callers and tests, avoids running `cargo build` twice, and respects `CARGO_TARGET_DIR`, `WARPSPEC_CARGO_PROFILE`, and platform executable naming without guessing paths.
3. **Direct start in `run_static` only (`scripts/ci_tests.py`)**: Added an optional `xtask: Path | None = None` parameter to `repository_checks(base, xtask=None)` forwarding `binary=xtask` to `xtask_command`. `run_static` binds `xtask := xtask_is_built()` and passes it (when it is a `Path`) to `repository_checks`. When `xtask_is_built()` is falsy (`None`), behavior is unchanged: it prints the `left to quick-gate in ci.yml` notice and runs only `format_checks()` for Rust changes.
4. **Tests (`scripts/test_ci_tests.py`)**: Added two tests to `FastLocal`:
   - `test_static_checks_start_current_xtask_directly`: builds a temporary `xtask` under default and `ci-test` profiles and verifies all 6 repository checks from `run_static` invoke the exact `Path` returned by `xtask_is_built()` instead of `cargo`, while `xtask_command("check-arch")` still starts `cargo`.
   - `test_static_checks_refuse_direct_start_when_xtask_is_not_current`: builds a temporary `xtask` so a binary exists on disk, then verifies that both an unbuilt profile (`ci-test`) and editing `xtask/src/main.rs` (leaving the stale binary on disk) cause `xtask_is_built()` to return `None`, `run_static` to skip repository checks without invoking the stale binary, and `xtask_command(..., binary=None)` to keep using `cargo`.
5. **Unchanged files**: No workflow files, Rust code, or documentation files were modified (no existing documentation line was invalidated).

## Before and after timing (`run_static`)

Measured `ci.run_static("origin/master", set())` on a clean tree with `xtask` already built (`xtask/target/debug/xtask`), three alternating runs each in fresh Python 3.12 processes (`before` loaded `d152f26d5:scripts/ci_tests.py`, `after` loaded the updated `scripts/ci_tests.py`):

| Run | Before (`cargo xtask`) | After (direct `xtask`) |
| --- | --- | --- |
| 1 | 19.405s | 19.896s |
| 2 | 19.820s | 18.788s |
| 3 | 18.500s | 19.178s |
| Median | 19.405s | 19.178s |
| Mean | 19.242s | 19.287s |

Per-check durations from Run 1 (`ThreadPoolExecutor(2)`):

| Check | Before (`cargo xtask`) | After (direct `xtask`) |
| --- | --- | --- |
| `kept-answers` | 0.23s | 0.02s |
| `check-internal-ids` (files) | 1.06s | 0.98s |
| `check-internal-ids` (`--commit-range`) | 0.10s | 0.01s |
| `release-inventory` | 2.13s | 2.02s |
| `check-arch` | 11.83s | 10.49s |
| `kept-tests` | 19.26s | 19.77s |

Note on this VM: `run_static` ran standalone with a warm local filesystem cache and no competing `cargo test` build, so each `cargo xtask` startup added ~0.1–0.2s (reducing worker 2's 5-check sum from 15.35s to 13.52s, a 1.83s reduction), while total wall time remained bounded by worker 1 running `kept-tests` (~19s).

## Checks and results

### Direct vs `cargo xtask` output and exit code parity

Clean tree (`cargo xtask ...` vs `/workspace/xtask/target/debug/xtask ...`, `cwd=/workspace`):
- `kept-tests` (`verify kept-tests check --base origin/master`): exit 0/0, identical stdout and stderr
- `kept-answers` (`verify kept-answers history --base origin/master`): exit 0/0, identical stdout and stderr
- `check-internal-ids`: exit 0/0, identical stdout and stderr
- `check-internal-ids --commit-range origin/master..HEAD`: exit 0/0, identical stdout and stderr
- `release-inventory` (`verify release-inventory`): exit 0/0, identical stdout and stderr
- `check-arch`: exit 0/0, identical stdout and stderr

Planted defects (one per check, all undone afterward):
- `check-internal-ids` (appended a forbidden wave-numbered marker to `README.md`): exit 1/1, identical stdout and stderr
- `release-inventory` (removed `"interned_on_auto_cold"` from `results/release-inventory.json`): exit 1/1, identical stdout and stderr
- `check-arch` (added nonexistent backtick path to `AGENTS.md`): exit 1/1, identical stdout and stderr
- `kept-tests` (temporary commit object via `git commit-tree` removing `BagsTest` from `results/tlc-suite/baseline.tsv`, checked with `--commit`): exit 1/1, identical stdout and stderr

### New tests failing without the change and passing with it

- Against `d152f26d5:scripts/ci_tests.py` (without the change):
  - `test_static_checks_start_current_xtask_directly`: FAIL (`AssertionError: 'cargo' == 'cargo'`)
  - `test_static_checks_refuse_direct_start_when_xtask_is_not_current`: FAIL (`AssertionError: True is not an instance of <class 'pathlib.Path'>`)
- Mutation check (forcing `run_static` to fall back to the stale binary path on disk when `xtask_is_built()` returns `None`):
  - `test_static_checks_refuse_direct_start_when_xtask_is_not_current`: FAIL (`AssertionError: Lists differ: ['kept-tests', ..., 'fmt'] != ['fmt', 'fmt', 'fmt']`)
- With the change: both tests PASS.

### Python suites and repository checks

- `python3.11 scripts/ci_tests.py validate` (Python 3.11.18): PASS
- `python3.11 scripts/ci_tests.py script-tests` (Python 3.11.18): PASS (`231 passed`)
- `python3 scripts/ci_tests.py validate` (Python 3.12.3): PASS
- `python3 scripts/ci_tests.py script-tests` (Python 3.12.3): PASS (`231 passed`)
- `python3.13 scripts/ci_tests.py validate` (Python 3.13.18): PASS
- `python3.13 scripts/ci_tests.py script-tests` (Python 3.13.18): PASS (`231 passed`)
- `xtask check-arch`: PASS (`no violations`)
- `xtask check-internal-ids` and `xtask check-internal-ids --commit-range origin/master..HEAD`: PASS
- `xtask verify release-inventory`: PASS
- `xtask verify kept-tests check --base origin/master`: PASS (`7304 tests in the merge base, 7535 now, 0 not kept`)
- `xtask verify kept-answers history --base origin/master`: PASS (`0 unexplained changes`)

## What was not run

- Workspace Rust test suites, `cargo clippy`, `cargo fmt --check`, and `just pre-push` (no Rust or workflow files changed)
- `soundness_audit`, `cross_product`, TLC parity, and differential fuzzing suites
- GPU (CUDA/Metal), macOS, and Windows test suites
- GitHub Actions workflow runs (prohibited by task rules)
