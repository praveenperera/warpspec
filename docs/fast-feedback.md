# Fast feedback

Run from the checkout root with Python 3.11 or newer, Git, just and stable Rust
with Clippy and rustfmt. Install actionlint for workflow changes.

| Tier | When | Command |
| --- | --- | --- |
| 1. Incremental | After an edit, targeting 30–60 seconds with a warm build | `just fast-check` |
| 2. Focused regression | While diagnosing a subsystem | `python3 scripts/ci_tests.py audit-modules membership` or `python3 scripts/ci_tests.py fast-audit` |
| 3. Before pushing | Check formatting, workspace Clippy, repository rules, touched crates and affected audits | `just pre-push origin/master` |
| 4. Release CI | Run the platform matrix and all 18 audit shards, targeting 1–2 hours | `gh workflow run ci.yml --ref master -f run_soundness_audit=true -f use_cloudlease=false` |

## Incremental checks

```sh
python3 scripts/ci_tests.py fast-local --base origin/master
just fast-check --dry-run
just fast-check --paths crates/gen/src/pipeline/specialize.rs --dry-run
just fast-check --force
```

The default selection combines the three-dot diff against `origin/master` with
staged, unstaged and untracked files. `--paths` replaces the selection for a
focused run. Preflight checks workflow dependencies, timings and test exclusions.
Architecture and internal-ID checks always apply. Changes under `scripts/` run
the Python suite. Changed workflows run actionlint. Rust changes select Clippy
and tests for the owning Cargo target. Generator and interpreter edits select
pipeline or evaluation regressions. Edits to an audit module select that module,
including nested files. GPU suites get compile checks locally.

A cold build or an expensive module can exceed the target. Checks run in a
private build directory. A successful run records the Git snapshot, working
changes, selection, commands, build settings and tool versions. An identical
run prints `reused (unchanged)`. Use `--force` after changing external fixtures.
Pre-push and CI always run their checks independently of this stamp.

Failures print the check, owner, exit status and reproduction command immediately.
Independent checks continue. A failed preflight blocks test execution that
depends on the policy. See [local audit limits](../xtask/README.md#select-soundness-tests).

## Inspect and reproduce CI

```sh
python3 scripts/ci_tests.py validate
python3 scripts/ci_tests.py matrix --include-soundness
python3 scripts/ci_tests.py windows-matrix
python3 scripts/ci_tests.py plan cli
python3 scripts/ci_tests.py plan windows-tlc
python3 scripts/ci_tests.py plan soundness_audit
python3 scripts/ci_tests.py run windows-tlc 2/6
python3 scripts/ci_tests.py run cli 1/4
python3 scripts/ci_tests.py run soundness_audit 7/18 --full
```

Preflight runs before the build matrices. Windows separates generator and
cache-file tests from CLI tests. Pull requests run a Windows TLC smoke suite.
Full runs balance the shards by the durations in `scripts/ci_test_timings.json`.
New cases get the suite median weight. Plan totals estimate serial work and
exclude compilation and runner queues.

Record durations again from a finished run, naming the timings to replace, the
libtest threads the jobs used and a pattern for their names:

```sh
python3 scripts/ci_timings.py RUN
python3 scripts/ci_timings.py RUN check 1 'test \(check .*'
```

On a pull request, `failed-last` first runs the Linux tests that failed in the
last failing run of the same branch. It waits for no other build, so a failure
that remains shows early. The planned jobs still run every test they hold.

A failed shard emits a GitHub annotation and job summary while other shards
continue. Reproduce on the reported platform at the same commit. Retry only
confirmed infrastructure failures such as a lost runner, on that same commit.
Fix code failures and verify the new commit. A partial retry cannot certify
a full release. Follow the [release checklist](releasing.md) for the remaining
evidence, including nightly soundness and fuzzing.
