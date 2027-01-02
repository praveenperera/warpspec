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
Architecture and internal-ID checks always apply. A changed Rust file, manifest or
table of recorded answers runs `cargo xtask verify kept-tests`, which compares the last
commit with `--base` and fails on a deleted, disabled or weakened test. A change under
`tests/` runs `cargo xtask verify release-inventory`, which fails when
`results/release-inventory.json` does not name the release audits' tests. Changes under
`scripts/` run the Python suite. Changed workflows run actionlint and
`cargo xtask verify workflows`. Rust changes select Clippy for the owning Cargo target.

`scripts/ci_slice.py` selects the tests from the changed lines. An edited test selects itself.
An edited helper, constant or type of a suite selects every test that reaches its name, and an
edited spec the tests that name it or list its folder. A change it cannot place, such as one to
a macro, a `use`, an attribute or an impl, selects the whole suite and prints the reason. So does
a source that does not parse. An edited library selects all its unit tests, and the output names
the suites left to CI. A run that executes fewer tests than it selected fails. GPU suites get
compile checks locally.

A file that reaches every job, such as one in `tests/support`, runs the quickest suite that
compiles it. The output says that `ci.yml` runs all suites, and the run fails if the plan of
`ci.yml` for the same change is not the full one. A changed Rust file that no rule explains
fails, and so does any change to Rust that runs no test.

A cold build or an expensive module can exceed the target. Checks run in a
private build directory. A successful run records the Git snapshot, working
changes, selection, commands, build settings and tool versions. An identical
run prints `reused (unchanged)`. Use `--force` after changing external fixtures.
Pre-push and CI always run their checks independently of this stamp.

Failures print the check, owner, exit status and reproduction command immediately.
Independent checks continue. A failed preflight blocks test execution that
depends on the policy. The checks that only read the sources (`check-arch`, `check-internal-ids`,
`kept-tests` and `release-inventory`) run beside the tests at the lowest priority, and each prints
its result when it ends. In `ci.yml`, `preflight` checks only the plan and its configuration, since
every job waits for it. The tests of the scripts run beside the others in `script-tests`, on every
pull request, and `ci-required` needs them. See [local audit limits](../xtask/README.md#select-soundness-tests).

The interpreter's own unit tests run first and compile it unoptimized, since they take about a
second at either level and the optimized build takes four times as long. Every suite that searches
with the interpreter keeps it optimized there, and so do all tests of `ci.yml`.
The checker that runs the sentinel models is built with the interpreter at level 1. Unoptimized, it
would hide a slowdown that costs the same at every level, and the largest model would come too near
its time limit.

On a pull request the one job of `pr-fast-feedback.yml` runs the same slice first, so that it
answers on one runner. It builds the product and runs the sentinel models only when the change
can reach them. The tests of the sentinel's grader run only when the change can reach `xtask`, a
crate it builds from, or the models. `ci.yml` runs the slice's tests again and decides the merge.

Beside these tests, at the lowest priority, the job makes the quick gate's checks of the sources:
formatting, internal IDs in files, commits and the title, architecture rules, the release inventory,
kept tests, and changes to recorded answers. Each runs to its end and prints its own failure. They
need `xtask`, and the job does not compile it for them: with a compiler that only refuses,
`cargo build` shows whether the cached one is current. If it is not, the log says that they are left
to `quick-gate` in `ci.yml`, which always runs them, and the job checks the formatting of changed
Rust alone.

The job starts from the crates the last push to `master` compiled. Cargo rebuilds a crate whose
files are newer than its build, and a checkout makes every file new, so `scripts/ci_mtimes.py`
gives each file whose Git object is in the cached record the time its content first came in. A
changed or unknown file stays new and its crate is compiled. That push compiles the unit tests with
`ci_tests.py slice-units`, which builds them as the slice does, so that the slice can use them.
`ci.yml` does not use this cache.

Measured on January 2, 2027, on GitHub's free `ubuntu-24.04` runners: one run for each change, in
seconds from the start of the run, its queue included.

| Change | First failure | Complete |
| --- | --- | --- |
| A script | 21 | 21 |
| A spec that tests name | 39 | 47 |
| A test in `tests/alias.rs` | 40 | 42 |
| A test in `tests/check.rs` | 47 | 48 |
| An attribute in `tests/alias.rs`, which selects the whole suite | 45 | 52 |
| A `soundness_audit` module | 63 | 66 |
| `warpspec-tableau` | 50 | 101 |
| `warpspec-gen` | 70 | 105 |
| `warpspec-interp` | 88 | 148 |
| `xtask` | 78 | 140 |
| `pr-fast-feedback.yml`, which starts without the caches | 153 | 281 |
| A README, no fault | | 19 |
| A test in `tests/alias.rs`, no fault | | 49 |
| `warpspec-tableau`, no fault | | 116 |

A planted fault caused each failure.

## What CI skips

### Two kinds of skip

An intentional skip names the check, the reason, and the workflow, job and trigger that runs
it instead. Anything skipped without all of these is a coverage hole and a bug: give it a job
or a row in the table.

The table comes from the planner (`scripts/ci_skips.py`). A job that a pull request can go
without and that has no row fails `preflight`, and so does a row whose workflow, job or trigger
does not exist.

<!-- skips: scripts/ci_skips.py --write -->

| Check | Jobs | On a focused pull request it runs when | Why it can wait | Where it runs instead |
| --- | --- | --- | --- | --- |
| Linux test jobs | `cache_eviction`, `check` 1 of 3, `cli` 1 of 4, `crates`, `crates-gen`, `crates-lir`, `tlc` 1 of 1, `xtask` | The crate graph or a file the tests name connects the change to the job | The change cannot fail them | `ci.yml` `tests`, `ci.yml` `tests-prebuilt`: `full-ci` label or push to `master` |
| The other CLI shards | `check` 2–3 of 3, `cli` 2–4 of 4 | The shard holds a changed suite, or a changed file that its suite names | Shard 1 stands for the rest when a change only links into the command | `ci.yml` `tests-prebuilt`: `full-ci` label or push to `master` |
| macOS suites | `cli` 1–2 of 2, `generator` | `core` for code that differs by system or a changed core suite, with only the unit tests of the generator | Linux runs the same tests | `ci.yml` `macos`: `full-ci` label or push to `master` |
| Build of the Metal tests | `metal-build` | The change touches the Metal crate or a suite the job builds. A change to a crate that they share with Linux does not start it | The full batch before the merge builds them, and no job runs them (see the holes below) | `ci.yml` `macos`: `full-ci` label or push to `master` |
| Windows suites | `cli` 1–2 of 2, `generator` | `core` for code that differs by system or a changed core suite | Linux runs the same tests | `ci.yml` `windows`: `full-ci` label or push to `master` |
| Standalone host and installed action | `action`, `host` | The change reaches the host crate, or what the action installs and checks | The change cannot fail them | `ci.yml` `action`, `ci.yml` `host`: `full-ci` label or push to `master` |
| `rustc` comparison | `macos-rustc`, `rustc-check` 1–4 of 4, `rustc-cli` 1–4 of 4, `rustc-cross_product` 1 of 1, `rustc-tlc` 1 of 1, `windows-rustc` | The `soundness-audit` label asks for it | It builds one runner per spec and costs more than all other tests | `nightly-soundness.yml` `audit`: nightly on `master`; `release.yml` `soundness-audit`: version tag; `soundness-audit.yml` `platform-rustc`, `soundness-audit.yml` `shards`: by hand |
| Full soundness audit | `soundness_audit` 1–18 of 18 | Always the fixed regressions and the modules the change selects | It adds 18 long jobs | `nightly-soundness.yml` `audit`: nightly on `master`; `release.yml` `soundness-audit`: version tag; `soundness-audit.yml` `shards`: by hand |
| Release archives and packaged install | `build-linux`, `crates-smoke`, `upload-assets` | The change touches the release files, npm packages or manifests | They take about 20 minutes, and `master` checks them before any tag | `release.yml` `build-linux`, `release.yml` `crates-smoke`, `release.yml` `upload-assets`: push to `master` |
| Kani, Miri and Lean | `miri-core`, `miri-tableau`, `verify` | The change touches a crate that a Kani or Miri job builds, a cargo manifest or lockfile, the planner, or the Lean sources | Each proves named crates or models | `kani.yml` `verify`, `lean.yml` `verify`, `miri.yml` `miri-core`, `miri.yml` `miri-tableau`: push to `master` that changes those paths or by hand |
| Answers of the previous release | `check` | Never | The build does not give every recorded answer yet, so each pull request would fail. `preflight` checks that no recorded answer changes | `nightly-soundness.yml` `kept-answers`: nightly on `master`; `release.yml` `kept-answers`: version tag |
| Sentinel models and their TLC samples | `sentinel` | The change can reach the product, the models or `xtask` | A test, a script or documentation cannot change an answer of the product | `pr-fast-feedback.yml` `slice`: push to `master` |
| Tests of the sentinel's grader | `sentinel_grader` | The change can reach `xtask`, a crate it builds from, or the models | The grader's tests run on fake checkers, so a change to the product alone cannot fail them | `pr-fast-feedback.yml` `slice`: push to `master` |
| Generated specs against TLC | `adversarial`, `fuzz_diff`, `random`, `random-cases` | Never | It needs Java and TLC, and new specs each night find more than the same ones per change | `nightly-soundness.yml` `fuzz`: nightly on `master`; `fuzztla-nightly.yml` `adversarial`, `fuzztla-nightly.yml` `random`, `fuzztla-nightly.yml` `random-cases`, `fuzztla-nightly.yml` `tlc-tests`: by hand |
| Trace validation against TLC | `trace_validate` | Never | It needs Java and TLC | `nightly-soundness.yml` `fuzz`: nightly on `master`; `fuzztla-nightly.yml` `tlc-checks`: by hand |
| TLC receipts of the models in `formal/` | `formal-models` | Never | It needs Java and TLC | `nightly-soundness.yml` `fuzz`: nightly on `master`; `fuzztla-nightly.yml` `tlc-checks`: by hand |

These checks run in no workflow. They are known holes, not intentional skips:

| Check | Reason | Command |
| --- | --- | --- |
| CUDA suite | No free runner has an NVIDIA GPU | `cargo test --locked --test cuda_matrix -- --ignored --test-threads=1` |
| CUDA, NVRTC and `ptxas` tests of the other suites | No free runner has an NVIDIA GPU or its toolkit. [Releasing](releasing.md#run-the-cuda-tests-on-an-nvidia-machine) has all the commands | `cargo test --locked -p warpspec-cuda -- --ignored` |
| Metal suite | It needs a GPU the Metal backend accepts | `cargo test --locked --test metal_matrix -- --ignored --test-threads=1` |
| Metal tests of the other suites | The free runner's GPU is not accepted, so `macos (metal-build)` only builds them. [Releasing](releasing.md#run-the-metal-tests-on-a-mac) has all the commands | `cargo test --locked -p warpspec-metal` |

<!-- end of skips -->

The tests that run whole checks on macOS and Windows compare with `rustc` there too, in the jobs
`macos-rustc` and `windows-rustc` of `soundness-audit.yml`. On Windows, `windows-tlc` of
`nightly-soundness.yml` compares the tests in `tests/tlc.rs`: nightly or by hand, and a release
needs its success. On a pull request these tests run with `auto`, `interp` and `jit`.

To make the comparison on your machine, set `WARPSPEC_TEST_RUSTC=1`. Without it, leave out the
tests that only run `rustc` with `cargo test -- --skip _on_rustc`, since each fails rather than
pass and check nothing.

`LINUX_ONLY_RUSTC` in `scripts/ci_tests.py` lists the suites that only Linux compares, with the
reason. Preflight fails when any other suite that can make the comparison runs on a system where
no job makes it. In the full batch `cache_eviction`, `code_cache`, `conform` and `progress` build
`rustc` runners on both systems, for the tests about the runner itself that `RUSTC_TESTS` of
`xtask/src/arch/rules.rs` names.

GitHub runs a scheduled workflow only on `master`, so the nightly run never sees a branch. To
get the `rustc` comparison and the full audit before a merge, dispatch them on the branch:

```sh
gh workflow run soundness-audit.yml --ref BRANCH
```

### When to run a check again

- Locally, a check that passed on identical inputs is not run again. `just fast-check` keeps
  that record. Use `--force` to ignore it.
- In CI, every planned job runs its tests, whatever passed before. Shards share one build of
  the test binaries, and each checks that the build is of its own commit.
- Expensive checks wait for the full batch on the final commit of the pull request. Ask for it
  with the `full-ci` label. The push to `master` runs the batch again as a second net.
- Release evidence always comes from real runs on the release commit.

### Report savings as two numbers

Keep these apart, because only the second one moves coverage:

1. Time saved by doing the same work faster, such as sharing one build.
2. Time saved by not running work on a pull request, with the table row that says where it
   runs instead.

Measure both on the same kind of machine. Do not add them unless one run shows the sum.

## Inspect and reproduce CI

```sh
python3 scripts/ci_tests.py validate
python3 scripts/ci_skips.py
python3 scripts/ci_tests.py matrix --include-soundness
python3 scripts/ci_tests.py pr-plan --full
python3 scripts/ci_tests.py plan cli
python3 scripts/ci_tests.py plan windows-cli
python3 scripts/ci_tests.py plan soundness_audit
python3 scripts/ci_tests.py run windows-tlc 2/3
python3 scripts/ci_tests.py run cli 1/4
python3 scripts/ci_tests.py run soundness_audit 7/18 --full
```

`scripts/ci_platform_suites.json` records the suites that run on macOS and Windows in the
full batch. Preflight fails when one loses its job there, also by moving to another package.
Give a moved suite a job on both systems, then record its new package.

Preflight runs before the build matrices. One Linux job builds every suite of `warpspec`, and
the jobs that run them share its binaries. Each macOS and Windows `cli` job builds `warpspec`
for itself and runs a share of the unit tests, CLI suites and `tlc.rs`, because a shared build
there would end the batch later. A `generator` job on each system runs the tests of
`warpspec-gen` and `warpspec-cachefile`. Full runs balance the shards by the durations in
`scripts/ci_test_timings.json`.
New cases get the suite median weight. Plan totals estimate serial work and
exclude compilation and runner queues.

macOS, Windows and `host` jobs start beside `quick-gate`, not after it, so a commit that fails the
gate still uses their runners. Waiting would end each of them about 5 minutes later.

A job saves its dependency cache once everything is built, also when a test fails. GitHub keeps
a branch's caches for that branch alone, except for those of `master`, which every branch reads.
Only pull requests and `master` save a cache. A run of another branch or of a tag reads what `master`
saved, because the repository has 10 GB for all caches and GitHub removes old ones above that. When
`quick-gate` starts without a cache, its summary says so, with the size of all caches. Such a run
takes longer, because it compiles every dependency again, so leave it out of a comparison of times.
`scripts/ci_tests.py validate` checks the condition of every step that saves a cache.

Record durations again from a finished run, naming the timings to replace, the
libtest threads the jobs used and a pattern for their names:

```sh
python3 scripts/ci_timings.py RUN
python3 scripts/ci_timings.py RUN check 1 'test \(check .*'
python3 scripts/ci_timings.py RUN windows-cli 1 'windows \(cli .*'
```

On a pull request, `failed-last` first runs the Linux tests that failed in the
last failing run of the same branch. It waits for no other build, so a failure
that remains shows early. The planned jobs still run every test they hold. Each
test runs with the command, settings and cache of the job that holds it, and the
job fails unless exactly the named tests ran. A test that the sources no longer
hold is left out with a notice, and so is one whose job has passed since.

A failed shard emits a GitHub annotation and job summary while other shards
continue. Reproduce on the reported platform at the same commit. Retry only
confirmed infrastructure failures such as a lost runner, on that same commit.
Fix code failures and verify the new commit. A partial retry cannot certify
a full release. Follow the [release checklist](releasing.md) for the remaining
evidence, including nightly soundness and fuzzing.
