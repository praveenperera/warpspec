# xtask

The repository's build, generation and verification tasks, run from the repo root as
`cargo xtask <group> <task>` (`cargo xtask --help` lists every flag). Each flag that
replaced an environment variable of the old scripts still reads that variable.

| Old script | Command |
| --- | --- |
| `scripts/gen_models.sh` | `cargo xtask gen models --check` verifies the built-in model snapshots |
| `scripts/gen_sweep.py` | `cargo xtask gen sweep` |
| `scripts/sweep_check.py` | `cargo xtask verify sweep-check` (`SWEEP_*` variables or `--cfgs`, `--jobs`, ...) |
| `scripts/trace_check.py` | `cargo xtask verify traces` (`TRACE_CFGS`, `TRACE_TSV`) |
| `scripts/tlc.sh` | `cargo xtask tlc run` |
| `scripts/tlc_bench.sh` | `cargo xtask tlc bench` |
| `scripts/tlc_examples_oracle.py` | `cargo xtask tlc examples-oracle` |
| `scripts/tlc_oracle_missing.sh` | `cargo xtask tlc oracle-missing` |
| `scripts/cpu_bench.sh` | `cargo xtask bench cpu` (engine microbenchmark) |
| `scripts/gen_cpu_suite.sh` | Removed: `cargo xtask bench cli` times the real CLI |
| `scripts/lm_cpu_suite.sh` | `cargo xtask bench lm-cpu-suite` (engine microbenchmark) |
| `scripts/size_cpu_arm.sh` | Removed: `cargo xtask bench cli --case compact` covers the compact set |
| `scripts/scan_features.py` | `cargo xtask scan-features examples` |

## Repository tools

Run these commands from the checkout root.

| Command | Result |
| --- | --- |
| `cargo fetch-corpus` | Fetch the pinned Examples, CommunityModules and TLAPM checkouts. |
| `cargo xtask check-sweep WARPSPEC [FLAGS...]` | Compare each regression model with TLC and report GPU blockers. A documented TLC soundness bug (`soundResult` in the manifest) must report its sound verdict and TLC's counts; TLC's known-wrong verdict fails. Use `--cpu` for a CPU run. |
| `cargo xtask check-internal-ids` | Check tracked files. Use `--commit-range BASE..HEAD` for commits or `--check-env LABEL VARIABLE` for a title. |
| `cargo xtask check-arch` | Check the allowed direct normal and build dependencies for each workspace and host crate, forbidden dependency paths, required edges, retired modules, compiler heap history, single owners of a job, wildcard arms in decision matches, and the source paths cited in `AGENTS.md`, `docs/architecture.md`, `README.md` and `crates/*/README.md`. The rules live in `xtask/src/arch/rules.rs`. |
| `cargo xtask homebrew TAG [SHA256SUMS.txt]` | Write the formula to standard output. Without a file, download checksums from the release. |
| `cargo xtask pcal-regen [JAR]` | Rebuild the PlusCal translation fixtures. |
| `cargo xtask pcal-oracle SPEC OUTPUT` | Write the explode fixture from a copy of the input. Set `FORCE_OMIT_PC=1` for the omitted program counter. |
| `cargo xtask bench cli --baseline PATH [--gate]` | Time `warpspec check` against the pinned v0.4.0 binary on the default cases in `specs/bench/cases.toml`. With `--gate`, the command refuses a busy host unless you pass `--allow-busy`. See [Benchmarks](../docs/benchmarks.md#the-cli-against-v040). |
| `cargo xtask bench cli --baseline PATH --suite interp` | Force both interpreters on MCInnerSerial, SchedulingAllocator and MCKVsnap after `cargo fetch-corpus`. This suite uses the [release checks](../docs/benchmarks.md#release-comparisons). |
| `cargo xtask bench cli --baseline PATH --confirm-rounds 3 --gate` | Flag a median ratio above 1.10 when the smallest candidate measurement exceeds the largest baseline measurement by at least 5 ms or 4 MiB. Use [five and nine pairs](../docs/benchmarks.md#paired-checks) for confirmation. |
| `cargo xtask bench cli --baseline PATH --suite release` | Run the [nine release cases](../docs/benchmarks.md#release-comparisons) after `cargo fetch-corpus`. The command enforces fixed limits and the idle-host check without `--gate`. Use `--allow-busy` only for debugging. |
| `cargo xtask bench jit-coverage --baseline PATH [--gate]` | Compare JIT coverage and answers on the regression manifest or use `--corpus` for all Examples models without JIT exceptions. Add `--gate --max-slowdown 1.5` to fail when a matching one-thread JIT run takes more than 1.5 times the baseline time. Set the minimum baseline time with `--min-baseline-s` (default 0.5 seconds). See [Benchmarks](../docs/benchmarks.md#the-cli-against-v040) for timeout rules. |

For a failure in `Next` or `Init`, add the observed TLC exit to the model in `specs/regress/manifest.json`. For example, `"evaluation": {"kind": "next_evaluation", "exit": 255}` records a general error in `Next`. The sweep reports a mismatch if the entry is absent or the kind or exit differs.

Both PlusCal commands use a JDK and read `TLA2TOOLS_JAR` or `tools/tla2tools.jar`.

## Where each decision lives

Each entry point gathers evidence, and one owner decides what it means. Change a rule in
its owner, never in the command that runs it.

| Command | Use | Decides in | Tested in |
| --- | --- | --- | --- |
| `cargo xtask check-arch` | Crate layers, single owners, wildcard arms and cited paths | tables in `xtask/src/arch/rules.rs`, one check module per rule family beside it | `xtask/src/arch/tests.rs` |
| `cargo xtask select-audit` | Pick the `soundness_audit` modules a diff affects | `RULES` in `xtask/src/audit.rs` | the same file |
| `python3 scripts/ci_tests.py fast-local` (`just fast-check`) | Quick checks while editing | `scripts/ci_tests.py`, which calls `check-arch` and `select-audit` | `scripts/test_ci_tests.py` |
| `cargo xtask bench jit-coverage --completion-diff` | Release panel, two binaries | `xtask/src/completion.rs` | `xtask/src/completion/tests.rs`, `xtask/tests/completion_gate.rs` |
| `cargo xtask sentinel` | Small reviewed models, one binary against fixed limits | `xtask/src/completion.rs`. `xtask/src/sentinel/probe.rs` checks only continued traces, postconditions and interpreter scaling | `xtask/tests/completion_gate.rs`, `xtask/src/sentinel.rs` |
| `cargo xtask continuous-check` | Commits to `master`, rotating models against the previous binary | `xtask/src/completion.rs`. `xtask/src/continuous/compare.rs` names the subsystem and screens time, memory and growth | `xtask/tests/completion_gate.rs`, `xtask/src/continuous/compare.rs` |
| `cargo xtask bench cli` | Speed and memory against v0.4.0 | `xtask/src/bench/cli.rs` | `xtask/tests/bench_cli.rs` |
| `cargo xtask fuzz diff` | Random and adversarial specs against TLC | `xtask/src/fuzz/diff.rs`, with the cases in `xtask/src/fuzz/templates.rs` | `xtask/tests/fuzz_diff.rs`, `xtask/tests/fuzz_soundness_templates.rs` |
| `cargo test --manifest-path xtask/Cargo.toml --test soundness_oracles` | Small graphs, symmetry orbits, stored actions and ordered arms, each with the answer a finite model computes | `xtask/src/fuzz/soundness_oracles.rs`, which depends on no engine | `xtask/tests/soundness_oracles.rs` |
| `cargo xtask verify` | Oracles, traces, suites and release records | one module per task in `xtask/src/verify` | beside each module |

### Completion evidence

A completion loss hides behind a correct answer: the interpreter takes over and the verdict
still matches. `xtask/src/completion.rs` is the only place that decides whether that happened.

1. `Probe::capture` runs one `Mode` of a model. Its result is a `Capture`, which keeps a
   timeout or a crash as evidence instead of an error.
2. `Receipts::parse` decodes the forced build, the forced search and the cold automatic
   search together. A report that is missing or contradicts itself does not parse.
3. A grader returns a `Change`. `compare_completion` and `compare_expected` compare two
   binaries, `compare_limit` holds one to a word limit, `compare_search` checks a diagnostic
   or interpreter search and `compare_dispatch` checks which engine the automatic search
   reached.
4. Only `Change::holds` passes a change by itself. `Ledger::accepts` passes a reviewed loss
   in `specs/completion/accepted-losses.toml` until its release expires, in the panel only.

| Evidence | Change |
| --- | --- |
| The forced JIT falls back, stops or declines where it compiled before, or the checker refuses the whole model | `Lost` |
| The packed state needs more words | `Wider` |
| Either search answers differently, or contradicts the reviewed or TLC answer | `AnswerChanged` |
| A process times out, crashes or reports something contradictory, or a binary has no row | `Undecided` |

`Undecided` always fails and no ledger entry can cover it. Only `continuous-check` can go on
without whole receipts: `compare_partial` then compares process by process, for a model whose
previous binary left no evidence or that `specs/continuous/manifest.toml` lists with a gap.

`Mode::Auto` is the automatic search as users get it, where a fast interpreter may win the
tier 0 race. `Mode::Diagnostic` turns the race off. Only the first is completion evidence.

### Following a rule change

To change a completion rule, edit the grader, then `xtask/src/completion/tests.rs`. Extend
the `Fault` table in `xtask/tests/completion_gate.rs` for a new way to fail. It runs all three
commands on a fake checker with that fault and requires the same `Change` from each. If the
report format changes, `xtask/src/completion/wire.rs` is the only decoder.

To change an architecture rule, edit its table in `xtask/src/arch/rules.rs`. The tests read
the same tables, so a new `SINGLE_OWNERS` entry is checked for a second owner, a missing
owner file and test-only code without further edits, unless it reads a crate that
`bystander` in the tests has no file for. A new decision type goes in
a list that `DECISION_SURFACES` uses, with the file that defines it. Every match on it in
that surface's modules, and in any module they are split into, must then name its variants.

To change what a code path selects, edit `RULES` in `xtask/src/audit.rs` and add the path to
the table in its tests. Write a prefix without `.rs`, so it also covers the module's
directory. `Area::select` in `xtask/src/sentinel.rs` does the same for models.

## Checking a change before handoff

Use `just fast-check` for incremental feedback. It runs the architecture and
internal-ID checks, then checks the packages, scripts and workflows selected
from the diff. Use `just fast-check --dry-run` to inspect the commands and
`just fast-check --force` to repeat a successful run. See
[Fast feedback](../docs/fast-feedback.md) for scope, reuse and shard commands.

Changes to `xtask/fetch-corpus` run formatting and Clippy with that tool’s own manifest.

`cargo xtask verify handoff` maps each file changed since `--base` (default `origin/master`,
else `HEAD~1`) to the package that owns it, from `cargo metadata`, and runs that change's
checks one at a time: the workflow structure check, actionlint on changed workflows when it
is on `PATH`, `cargo fmt --check`, `cargo xtask check-internal-ids`, clippy with
`-D warnings`, and each touched package's unit tests (`--lib` for the workspace crates,
`crates/host` and `xtask`, `--bin` for the root binary). Integration tests do not run
automatically: changed files under `tests/` or a package's own `tests/` are listed as notes,
and `--audit <filter>` (repeatable) runs that `soundness_audit` filter. A note
says that the audits cover the rustc runner only with `WARPSPEC_TEST_RUSTC=1`, and without it they
skip the tests of that runner alone. `crates/host`'s lint has known failures, so it runs only
with `--clippy-host`. A test step passes only when it
exits 0 and libtest reports at least one executed test, so a filter that matches nothing
fails. It refuses a dirty tree unless `--allow-dirty`, `--jobs N` sets `CARGO_BUILD_JOBS`
for every cargo command, and `--dry-run` prints the plan without running it. The summary
names the commit, tree and base it ran on and each step's result and test counts.

`cargo xtask verify workflows` checks every `.github/workflows` file for rules actionlint
cannot see: each remote action or reusable workflow is pinned to a 40-character commit SHA,
and a job runs `cargo` only after an earlier step, or an earlier command in the same step,
installs a Rust toolchain (`dtolnay/rust-toolchain`, `actions-rust-lang/setup-rust-toolchain`
or `rustup toolchain install`). An install with an `if:` covers only the steps whose own `if:` is
the same or adds terms to it with `&&`. `run:` scripts are split into shell commands, so cargo named
in a comment, a quoted argument or a heredoc's body does not count, while cargo behind a
wrapper (`env`, `sudo`, `timeout`, `bash -c`, ...), a redirection or a command substitution
does. It exits 1 on any violation.

## TLC oracle results

The [Examples release oracle](../docs/benchmarks.md#tlaplusexamples-coverage) must cover every exhaustive configuration exactly once. Only completed single-worker successes supply reference counts. Rebuild xtask after a refresh. The manifest export from `scan-features examples` lacks the live classifications and cannot replace the release table.

Set `WARPSPEC_TLC_CACHE_DIR` to choose the shared TLC cache directory. The default
is `~/.cache/warpspec/tlc-oracle`, or `$XDG_CACHE_HOME/warpspec/tlc-oracle` when
`XDG_CACHE_HOME` is absolute. Differential fuzzing, trace validation, conformance
checks and example logs reuse finished runs. A forced refresh removes the previous
answer before TLC starts. Without a cache location, a forced run uses no store.

`cargo xtask tlc examples-oracle` writes a log for each model. An existing log never
replaces a check. Set `WARPSPEC_TLC_NO_CACHE=1` to run TLC again and refresh stored
results. The shared cache tracks embedded configs, all files beside the spec, Java
overrides in library directories, and the dependencies listed in JAR manifests.
The examples command puts trace explorer files in a temporary directory and records
it as `<trace-dir>` in the log. Only the exact
`TLCGet("level")` call is eligible for reuse. Other calls can read JVM properties,
the installation path, or the clock, so TLC runs again. The cache is also off if `JAVA_TOOL_OPTIONS`, `_JAVA_OPTIONS`, or `JDK_JAVA_OPTIONS` is nonempty.

## Validating counterexamples against TLC

`cargo xtask verify validate-traces` runs `warpspec check --cpu --json` on the regression
fixtures TLC fails, the corpus models whose TLC verdict is an invariant, deadlock or
liveness failure, and every fuzz campaign's regression candidates. It then checks each
safety trace and liveness lasso the reports carry with TLC, through a generated wrapper
module and config per case. Every state must give exactly the spec's variables, read with
`warpspec-syntax`. A safety trace must start in an initial state, take only steps of the
next-state relation (each the action warpspec names, which must be an operator of the
spec), keep every invariant, constraint and PROPERTY clause TLC checks at a state or step
(split as TLC splits it) until its last state, and end in the reported violation,
evaluation error or deadlock (which `CHECK_DEADLOCK FALSE` rules out). Every trace of a
`--continue` report is checked, and its top level must repeat the list's first failure. A
lasso must be a fair behavior of the `SPECIFICATION`, closing step included, that violates
the property, and with deadlock checking on it may not step to itself from a deadlocked
state. `docs/architecture.md` describes the encoding.

It needs a release `warpspec` binary (`--warpspec`, default
`$CARGO_TARGET_DIR/release/warpspec`, else `target/release/warpspec`) and
`tools/tla2tools.jar` (`--tools`; from a linked worktree, the main checkout's `tools/`),
and reads modules a spec extends from `third_party/CommunityModules/modules` as well.
It writes `results/gen/trace-validate.tsv`, keeps each case's TLC files under
`target/trace-validate/`, and exits nonzero when any counterexample fails. `--cfgs` checks
only the given cfgs, `--report out.json` validates saved reports (whose `spec` and `cfg`
fields name the model) without running warpspec, and `--jobs` (4) sets how many cases run
at once. `xtask/tests/trace_validate.rs` corrupts traces (a wrong initial state, an
illegal step, a mislabelled or unknown action, a missing variable, a model value spelled
like a constant, a last state that does not violate, a violation of an aliased `[]P`
property or one reached through a call or a `<-` replacement, an earlier action-property
violation, a deadlock the config does not check, a lasso stuck on a deadlock, a bad trace in
a `--continue` report or a top level that does not repeat its first failure, a lasso step
outside the next-state action or the action of a `SPECIFICATION` reached through an
instance, a constraint that fails to evaluate at the last or initial state, an evaluation
error credited to the wrong clause, a broken or unfair lasso) and checks that each fails
with the expected diagnosis, while a constraint TLC skips after one that is FALSE may fail
to evaluate; it needs `java` and the jar.

## TLC's own test models

Use `--backend auto-cold` (the default) to check without a warm cache, or select
`jit`, `interp` or `rustc`. The suite checks which engine ran. A match also requires
the same named violation, trace values and ordered prints. TLC writes prints to
a separate file so they cannot be confused with diagnostic messages.

`cargo xtask verify tlc-suite` runs every model of tlaplus/tlaplus's
`tlatools/org.lamport.tlatools/test-model` (the specs TLC's own JUnit tests check), at the
revision the jar is pinned to, through TLC and through `warpspec check --cpu --tlc-ints`, in
the model's directory with TLC's Java overrides there and `CommunityModules-deps.jar`, which
must sit beside the jar, on its classpath and `-Dtlc2.tool.impl.Tool.cdot=true`, as TLC's
own tests run `\cdot` (without the CommunityModules, SANY rejects a model that extends one,
such as `Functions` or `CSV`). `--fetch` checks out
only that directory into the gitignored `third_party/tlaplus` (about 18 MB); `--test-model`
(or `TLC_TEST_MODEL`) points at another checkout. Each model is a cfg and the spec it names
by its stem. Both reports are parsed strictly. TLC's needs its `TLC2 Version` banner and
its `Finished in` report, and on a pass its generated and distinct state counts. warpspec's
needs a JSON report whose `exit_code` is the process's exit status, whose `result` is `ok`,
`violation`, `deadlock`, `error` or `stopped` with an exit code that result can have, and
on a pass its generated, distinct and depth counts. warpspec's counts are tier 0's
`stopped_bfs` (TLC's totals where a failure stopped the search), else its `stats`; a
compiled runner's `compiled_bfs` is never compared. Each model gets exactly one class. It
is a `match` when the exit codes, named violation, trace, prints and counts agree.
On a pass, warpspec must report all counts that TLC reports. On a violation or error,
the suite compares each count that both report.

- A deadlock ends the comparison at the first trace. The suite ignores secondary temporal errors.
- A liveness trace must have a nonempty cycle and a link back to its first state.
  The checkers can find different cycles or different declared properties in a model
  with several temporal properties. The suite compares state fields and, for a single
  initial state, its values. With `ALIAS`, equal-length traces must match exactly.
  For different lengths, the initial record and the field names must agree.
- Calls to `RandomSubset` or `RandomElement` in the search can change counts and paths.
  The suite still checks the verdict, named property, trace structure and printed output.
- The suite compares initial states that TLC prints. On an initial evaluation error
  (exit 75 or 151 at depth 1 before initial state generation finishes), any initial state
  warpspec reports must match TLC's printed state (or be a single structured state if TLC
  printed none), and warpspec may omit the trace.
  If Java rejects an alias format before it prints the trace, warpspec must report
  the format error and preserve the original states through the reported depth.

The class is `expected_unsupported` for an exit 1 refusal (`runner:unsupported`, or
`generation` from an older release), an encoding limit (`encoding_overflow` or
`generation:init_encoding`), or a replay limit (`recount_limit`) with more than one thread.
A `capacity` or `runner:unsettled` stop is a `mismatch`. Other classes are
`mismatch` for a difference, `timeout` (`--timeout`
seconds, 120 by default, for either checker), or a `harness_error` when either report is
missing or malformed, or the runner reports a fault. A fault cannot become an expected refusal or a recorded mismatch. The summary
counts the compared models as matches plus mismatches, with refusals, timeouts, harness
errors and skipped models (cfgs with no spec, models `--only` leaves out) apart.
By default, two models run at once (`--jobs 2`). Both checkers use one worker
per model (`--threads 1` for warpspec). TLC checks liveness after the search
with `-lncheck final -seed 0 -fp 0`. Its verdicts (and timeouts, tagged with their timeout
duration) are cached under `target/tlc-suite-cache` (override with `--tlc-cache` or
`TLC_SUITE_CACHE`) under a machine-portable key built from the pinned `TLAPLUS_REV`, the
portable TLC flags, the Java `.class` overrides under `test-model`, the model's relative
path, and the filenames and content hashes of every file in the model's directory
(`--no-cache` reruns them). `tla2tools.jar`, `CommunityModules-deps.jar`, and Java are
checked and invoked lazily on cache misses only (or up front under `--no-cache`), so a
populated `--tlc-cache` satisfies hits without Java or TLC installed. `--only` takes
substrings of model names.

`results/tlc-suite/baseline.tsv` starts with a `# tlaplus <rev>` line. Before it runs
anything the suite fails when that pin, the `TLAPLUS_REV` xtask is built with, and the
`test-model` checkout's git HEAD disagree (it only warns when `--test-model` is not in a
tlaplus/tlaplus git checkout; `tla2tools.jar`'s manifest `X-Git-Revision` is required to
match `TLAPLUS_REV` lazily whenever TLC is needed), and, on a run without `--only`, when the suite has models the baseline lacks or the baseline
lists models the suite lacks. It writes `results/tlc-suite/tlc-suite.tsv` (model, class,
both exits, both distinct, generated and depth counts, detail, timings and the witness for a corrected violation).

Each baseline row is `model`, `class`, `answer`, `tlc` and `note`. A `mismatch` records
warpspec's answer (`exit=N` and any `stop=KIND[:REASON]`, which must match the run's stop or its absence exactly, `distinct=N`, `generated=N`, `depth=N`), and a
`tlc_bug:<bug>` row, required for every TLC soundness bug `docs/tlc-compatibility.md`
documents in the suite and allowed for no other model, records the sound answer and TLC's
known-wrong one. A corrected violation requires `witness=<JSON>` with the specific failure and its concrete counterexample. The suite and release record compare the parsed states, actions and any loop closure with this independent reference. The run exits nonzero on a regression against the baseline: any harness
error, a mismatch the baseline does not list, a baseline match that is now anything else (a
timeout or a refusal included), a baseline mismatch that now times out or gives another wrong
answer, and for a TLC bug, TLC's known-wrong answer (even though the comparison classes it a
match), any other wrong answer, a refusal, a timeout, or TLC no longer giving its recorded
answer. Each failure stands until the baseline row is edited to record it. A baseline that
lists a model twice is refused. `--update-baseline` rewrites the baseline from the run and
pins it to `TLAPLUS_REV`, keeping each model's note and, where the model now times out, its
earlier finished class, so a slow run never records a timeout over a verdict; it never
rewrites a `tlc_bug` row, refuses a run with a harness error or one that fails a TLC bug,
and only a full run can move the pin. `results/tlc-suite/README.md` gives the counts and
what each mismatch and TLC bug is.

## Conformance suites

`cargo xtask verify-conformance --suite <NAME>` (repeatable) checks every model of a suite
with TLC (`-workers 1 -seed 0 -fp 0`) and with `warpspec check --cpu --tlc-ints --json`, side
by side, and writes `summary.json`, `report.md` and `models.tsv` under `--out-dir`
(`results/conformance`). Use `--backend auto-cold` (the default) for a check without a
compiled cache, or `--backend jit`, `interp` or `rustc` to force an engine.
`--backend auto-warm` builds first and requires a reported compiled cache hit.
Reports show the request, the selected CPU engine and the cache result.

A pass requires the requested execution mode and matching verdict, counts, depth,
safety trace values, ordered prints and postcondition results where TLC reports them.
A refusal, timeout, mismatch or missing verdict fails the run. Use `--no-fail` to
write the same report without returning a nonzero status. If the config or printed
output cannot be read, that model gets a harness error and the suite continues.
For temporal checks with symmetry, the reduced search provides the counts, safety
trace and search prints. The full search provides the liveness verdict. If the
verdict changes, its postcondition results and prints follow that verdict.

TLC and warpspec both run with their environment cleared but for
`PATH`, `HOME`, `TMPDIR`, `LANG`, `JAVA_HOME`, the JVM option variables, `CARGO_HOME`,
`RUSTUP_HOME`, `WARPSPEC_NO_GPU=1` and the suite's own, so a spec that reads its environment
(`IOEnv`) sees the same one under both checkers in a run. TLC's finished runs are
stored in the shared oracle cache, keyed by that environment among the model's
inputs, as TLC's exit code and output, which are parsed again on each run. The suites, each fetched at a pinned upstream revision into
the gitignored `third_party/suites/` (shallow and sparse) and turned into models under
`target/conformance-suites/`:

- `pstack`: the statechart corpus of a `pstack` checkout (`_scratch/pstack`, or `--pstack-dir`)
- `tlc-test-model`: TLC's own `test-model` directory, as `verify tlc-suite` fetches it
- `validation-test-suite`: the TLA+ Foundation's tool qualification suite
  (tlaplus/ValidationTestSuite). Its Python generator (`python3` with PyYAML and jinja2)
  writes about 19,600 one-worker TLC models (each TLC model it pairs with Apalache or with a
  second TLC model). A case names its models from its own folder (`specification/` or a
  variant such as `-workers 2/`), and a model written under several paths runs once, under
  the shortest, with `--only` matching any of them. Models in another folder get that folder as a library (TLC's
  `-DTLA-Library`, warpspec's `--lib`). Its anomalous-condition cases, which starve TLC of
  memory, disk or file handles, are left out
- `community-modules`: CommunityModules' `tests/`, each `*Tests.tla` on its own plus every cfg
  there, with TLC given the CommunityModules jar released from the same revision (downloaded
  and checked against its sha256) and the environment variables its own test target sets
- `mch-conformance`: the reduced TLA+ modules in model-checker-hardening's (FuzzTLA's)
  `conformance/` and `findings/` reports, each with the cfg printed beside it, else FuzzTLA's
  own entry points (`INIT Init`, `NEXT Next`, `INVARIANT Inv`, no deadlock check)
- `value-module-semantics`: TLC's `ValueSemanticsAssume` and `ModuleSemanticsAssume` models

`--pstack`/`--pstack-dir`, `--tlc-test-model <DIR>` and `--fetch-tlc-test-model` still select
the first two. `--only` takes substrings of model names.

## Differential fuzzing against TLC

The fuzz tools set `WARPSPEC_TLC_STOP_TAG=1` for `warpspec tlc` so that the stop tag on standard error identifies a refusal even when the model prints similar text. The `fault` tag signals a tool failure, never a refusal. Both encoding limits and invariant overflows use `encoding_overflow`.
Fuzz and conformance checks classify WarpSpec stops by tag or JSON error kind, reason and process exit code. Untagged argument errors cannot count as backend refusals. A failure to encode an initial value must carry the `init_encoding` reason.

`cargo xtask fuzz` runs FuzzTLA campaigns with warpspec as its generic checker (`setup`,
`init`, `run`, `report`, `extract`, `recheck`, `adapter`). `cargo xtask fuzz diff` needs no
FuzzTLA: it generates its own specs (records, variant records, sequences, functions with
`EXCEPT`, `CHOOSE`, `LOCAL` definitions, quantifiers, `\div` and `%` on negative values,
CONSTRAINT and ACTION_CONSTRAINT), or with `--template` draws from an adversarial family
(`override`, `module-overrides`, `symmetry`, `hostile-text`, `multiplicity`, `runtime-set-tuple`,
`lazy-function`, `stored-function`, `made-strings`, `infinite-compare`, `subseq`, `temporal`, `tlcget-key`,
`runtime-class-set`, `continued-deadlock`, `community-io`, `statement-cache`, `mixed-failures`,
`simulation-order`, `set-quantifier`, `bitwise`, `bag-queries`, `query-overflow`, `init-order`, `pruned-action`,
`filter-fault`, and `community` for sequence folds and nested SVG traces using
`CommunityModules-deps.jar`). The checks compare the interpreter, cold
default, Cranelift and rustc searches, continuation, DFID and seeded walks with pinned TLC.
The thread checks (`threads*`) and storage checks (`compact`, `spill`) also compare directly
against pinned TLC. Every mismatch is minimized into a module, cfg and `repro.json` under
`<out>/mismatches/`, and the command exits 1 when there is any. `cargo xtask fuzz minimize`
shrinks any module and cfg on which a check fails. Both commands require the pinned TLC revision, load the verified CommunityModules jar and use matching sources for replay. They need `java`, `tla2tools.jar`
(`--tla2tools` or `TLA2TOOLS_JAR`) and a release `warpspec` (`--warpspec` or
`WARPSPEC_BIN`). `xtask/tests/fuzz_diff.rs` holds the TLC-backed tests, which PR CI leaves
out and `.github/workflows/fuzztla-nightly.yml` runs each night before a 300-spec campaign.
See [docs/fuzzing.md](../docs/fuzzing.md#generated-campaigns-fuzz-diff).

By default, `query-overflow` uses only `continue-tlc` to check TLC's signed 32-bit
integer limit. `init-order` runs `bfs,jit,interp,cold-auto,threads`. `pruned-action`
adds `compact,spill` to those five checks. `bitwise`, `bag-queries` and `filter-fault`
also run `continue,dfid`. See [the checks](../docs/fuzzing.md#the-checks) for all defaults.

The default minimum coverage is 50% per check. For `infinite-compare`, the
interpreter requires 20% because seven of ten expression forms can require
unsupported comparisons with infinite sets. For `mixed-failures`, `continue-tlc`
requires 25% because the compatibility command can refuse searches with
competing failures. An explicit
`--min-coverage` applies to all checks. A refused check does not count as a match.

The harness compares module and configuration rejections by exit code.
Matching rejections count as `no_reference`. For a
continued search that stops on an error after invariant violations, it compares
the prior invariant names and the path to the error. Trace replay permits earlier
false invariants in the same state only for continued searches.
TLC can list several temporal properties for one finite trace, including some that
fail only if the last state repeats forever. The harness therefore replays every
finite temporal violation: TLC runs the model again, held to the reported states
and at most one step past them, with only the property WarpSpec names. TLC must
find that property violated on exactly the reported trace.
When the interpreter diagnoses an initial-state error before a compiled runner
starts, the report credits the interpreter. A TLC depth-first search that fails
inside Java while writing an uninitialized worker register has no reference
verdict. The summary records that failure separately from a false assumption.

## Crate packaging

`cargo xtask package-check` is a fast static preflight for whether each workspace crate's
`cargo package` tarball is self-contained. It lists each crate's files with
`cargo package --list`, walks the module graph from Cargo's targets, and fails on any of
these:

- a normal or build path dependency with no version (cargo drops path-only dev dependencies)
  or an explicit wildcard `*` version (which crates.io rejects)
- a `#[path]` or `#[cfg_attr(..., path = "...")]` attribute (resolving inline module
  directories as rustc does, under each directory a conditional `path` can select and the
  default one), or an `include!`, `include_str!` or `include_bytes!` call (with `(`, `{` or
  `[` delimiters, plain/escaped/raw strings, or `concat!(env!("CARGO_MANIFEST_DIR"), ...)`)
  that leaves the crate or names a file the tarball omits
- a plain `mod name;` whose `name.rs` or `name/mod.rs` exists in the source tree but not in
  the tarball
- a `CARGO_MANIFEST_DIR` path expression or local variable binding (including `.parent()`,
  `.join(...)`, `.push(...)` and `.pop()` chains in `build.rs` or source files) that climbs
  outside the crate, or that joins or pushes a rooted path (`/...`, `\...` or `C:...`),
  which replaces the crate directory
- a `.crate` archive over crates.io's 10 MiB limit (measured from
  `cargo package --no-verify --allow-dirty --offline` when Cargo can package the crate,
  falling back to a local tar+gzip estimate when unpublished or unversioned dependencies
  prevent packaging yet)

Static scanning covers manifest dependencies, literal/concat include paths, local
`CARGO_MANIFEST_DIR` chains and archive size; full compilation verification of unpacked
archives (such as dynamic `build.rs` logic or macro-generated paths) comes from running
`cargo package` once dependencies resolve from published crates.

Includes in test, example and bench targets and items or modules reachable only behind
test-only `#[cfg(...)]` predicates (whether leaving the crate or omitted from the tarball)
are counted but do not fail the check (`--verbose` lists them). Blockers left for the final
rename and fold sit in `KNOWN_BLOCKERS` in `xtask/src/package_check.rs`. The check also
fails when a listed blocker is gone, so the list only shrinks.

## Select soundness tests

Run `just pre-push` against `origin/master` or pass another base ref. It checks
audit sources for `#[ignore]` before compiling anything. For a nonempty selection,
it builds the audit once and asks that binary for all tests and for ignored tests
before starting Clippy or crate tests. It prints the selected modules, test count
and estimated serial time. Unmeasured tests use the suite median from
`scripts/ci_test_timings.json`, or a rough five seconds each without audit data.
The estimate excludes compilation. On success the last line lists HEAD and the
checks that passed. `just audit` runs only the affected audit.

Local runs stop above 200 selected tests or if any selected test has a recorded
duration over ten minutes. Narrow the selection, or explicitly allow the original
selection when needed.

```bash
python3 scripts/ci_tests.py audit-modules membership unfiltered_guard
python3 scripts/ci_tests.py audit-modules evaluation_order 1/2
python3 scripts/ci_tests.py audit-modules evaluation_order 2/2
python3 scripts/ci_tests.py affected-audit modules.txt 1/2 --full
WARPSPEC_ALLOW_LARGE_PR_AUDIT=1 just pre-push
```

The override only lifts the size and duration limits. It preserves the filters,
shard boundaries and ignored-test checks. GitHub Actions jobs already have
separate workspaces and run their assigned tests without local size limits.

Use the script for parallel local shards. Each job owns its Cargo target,
intermediate outputs and test cache until it exits. On POSIX one job can reuse
the locked `target/local-tests` directory. With an explicit `CARGO_TARGET_DIR`,
each worktree has its own subdirectory there.
Concurrent jobs and other platforms use temporary directories there. Shards
list and execute the same prebuilt test binary. For parallel Cargo commands
outside the script, give each job its own target and build directories.

```bash
python3 scripts/ci_tests.py fast-audit
cargo xtask select-audit --run-parity --base origin/master > modules.txt
python3 scripts/ci_tests.py affected-audit modules.txt
```

With `--run-parity`, changes to Rust emission, symmetry or direct lowering also run
the Cranelift differential and direct lowering parity suites. A note says that they cover
the rustc runner only with `WARPSPEC_TEST_RUSTC=1`, without which they skip the tests of that runner
alone.
The selector compares the base commit with HEAD, including both paths of renames.
Each changed or deleted source file selects the tests from all matching path
rules. Changes to value evaluation, formatting and staging share a set of tests
for membership, stored sets, domain order, quantifiers, text and traces.
Shared harness changes select tests for fixture loading, storage and the filter
guard. A change to one audit module selects only that module. For example,
editing `membership.rs` selects `membership` alone.
Removed modules add no tests. Documentation and automation can select no tests.

The selector reads module names and paths from `tests/soundness_audit.rs` and
prints each selected name once in sorted order. Every declared test module must
have a rule, and every rule must name existing modules. It stops on an unknown source
path, an undeclared audit file, a missing module, or a missing fixture named by
an include macro or a literal spec path. Fixture paths also have selection
rules for tests that construct file names at run time.
Run the affected tests only after the selector succeeds. CI always runs the fast
checks for evaluation errors, trace values, state counts and repeated effects.
The nightly workflow runs all 18 shards and the TLC differential campaigns.

Linux jobs use GitHub runners by default. In `praveenperera/warpspec`,
`praveenperera` can select GCP Spot runners with `use_cloudlease` on a manual
run or with the `cloudlease-ci` label on their own same-repository pull request.
Both the original actor and the person who starts a rerun must be `praveenperera`.
GitHub reads the label when the pull request opens, reopens or gets new commits.
At those times the label also selects the full soundness audit. Changing labels
alone does not start or cancel checks. To run now, use a manual run.
Standard builds use 16 cores.
Host tests, cache eviction and individual audit shards use 8 cores.

The macOS test jobs use GitHub's `macos-15` runners by default. To use a
self-hosted Apple silicon runner, set the repository variable
`MACOS_SELF_HOSTED_CI` to `true` and select the owner-only runner option above.
The runner must have the labels `self-hosted`, `macOS` and `ARM64`.

GitHub does not enforce CI before a merge: `master` has no ruleset and no merge
queue. Before merging, give the pull request the `full-ci` label, then push its
final commit, or close and reopen the pull request if that commit is already pushed.
Merge once `ci-required` passes and its summary says the full batch ran. The push to
`master` runs the full batch again, with the release archive and package install checks.

## Publishing to crates.io

`cargo xtask publish` publishes, in `cargo xtask publish-order`'s order, every crate version
crates.io doesn't have yet. Only `.github/workflows/release.yml` publishes a release, through
crates.io trusted publishing. Outside GitHub Actions (`GITHUB_ACTIONS` is not `true`), a run
without `--dry-run` or `--allow-new` fails before it reads crates.io.

`--allow-new` is only for a crate's first version, which trusted publishing can't create
(`docs/releasing.md`). Before the workspace version bump, keep the new crate and its internal pins at the last published version. Run outside CI with a token, it publishes crates crates.io has never seen
and skips versions crates.io already has. If any crate crates.io already has lacks this version,
it fails naming those crates before publishing anything, since new versions of existing crates
go up only from the release workflow. In CI, a crate crates.io has never seen fails the run
unless `--allow-new` is given.

## Run soundness audit shards

```bash
cargo xtask audit-shards 1/18 2/18 --workers 4
cargo xtask audit-shards --all --json-out audit.json
```

The runner builds the test executable once. To reuse a build from the same
checkout, pass `--bin <path>` with the matching warpspec binary still in place.
Shard K takes every 18th sorted test name starting at K, as in CI. Workers take
the next test from any selected shard. Each worker reuses its own temporary
home and cache under `~/.cache/tla-gpu/audit-shards` until the run ends.
Workers share Cargo's package downloads and the installed toolchain. The
next run removes abandoned caches when no other run is active.
The worker count defaults to the number of available CPUs and cannot exceed
256. Each worker uses one Cargo build job. Use fewer workers on shared hosts
or when memory is limited. Allow extra time for the first model builds on
large machines. This run does not verify GPU toolchains in your usual home.

Each test has one hour by default: with rustc the slowest took 49 minutes on a hosted
runner. Change it with `--test-timeout-secs`. A timeout stops its process group.
An empty shard, ignored test, incorrect test count, timeout or test failure
makes the command fail. The JSON contains `shards` for diagnostics. Only builds
from a known, clean Git checkout on Linux or macOS without `--bin` include `soundness_audit`
for the release record. The runner sets `WARPSPEC_TEST_RUSTC=1` for every test, and
each result names the engines covered, the platform, commit and SHA-256
hash of the sorted test names in that shard, one per line with a final newline.
Each shard reports the sum of test times
in `duration_s`. The failed count includes timeouts. Each failure includes
the last 8 KiB of output. The terminal shows the full failure output.
The report identifies the checkout at startup (`null` if Git data is unavailable)
and the sorted test list. With `--bin`, `prebuilt` is true: the checkout
does not identify the commit that produced the executable.

## Kept answers and tests

These checks fail when a change loses an answer v0.4.0 gave, or a test that checked one:

| Command | Pull request | Nightly and release |
|---|---|---|
| `kept-answers check` and `baseline` | Not yet: the build does not give every recorded answer, so each pull request would fail | Job `kept-answers`, every mode |
| `kept-answers history` | `preflight`, against the merge base | Job `kept-answers-history`, against each commit of `master` that changed the rows |
| `kept-tests check` | `preflight`, with `--base` | Job `kept-tests`, with `--release` |

`ci-required` needs `preflight`, and a release needs the success of all three jobs. Before you merge
a change that can lose an answer, run `kept-answers check` yourself.

### Answers

`results/kept-answers` holds one row per case of `panel.toml`, which has every cfg of
`specs/regress` and `specs/effects`, the cfgs of `tests/specs` that TLC answers, and the models
of earlier losses. A row has TLC's answer to
each search: breadth-first, `-continue`, `-dfid 8`, `-simulate` and `-generate`. An answer is the
exit code, the counts, the violated property or the error, every trace state, every printed line
in order, and the register values the model prints as `<<"register", i, v>>`.

A row also says what v0.4.0 did in each mode. A mode is an engine and a way to search:

| Engine | Ways |
|---|---|
| `auto` and `jit` | plain, `--fp128`, `--compact`, `--spill`, `--checkpoint`, `--recover`, `--continue`, `--dfid`, `--simulate`, `--generate` |
| `auto` on a warm cache, `auto` without the interpreter's probe, `interp` | plain |
| `jit` | the hash table in place of the bitmap, with four threads |

A row names all 24 modes, and a mode v0.4.0 refused says so. A run that
ran out of time or memory is `not_captured`, which is neither an answer nor a stop. Each answer names the engine that
gave it and, after a fallback, the reason. On a default check the interpreter's probe may finish
first and hide that the compiled model stops. Only the modes where no probe runs are held to the
engine, so `auto` also runs with `WARPSPEC_TIER0=off`.

`options.toml` lists command lines, each with a row under `options/`. `warpspec tlc` and TLC run
with the same options, and `warpspec check` with options that ask TLC the same, where it has them.
A row also names the files the options wrote. Nothing can allow a stop here: an option v0.4.0 took
must still work.

```bash
cargo xtask verify kept-answers check                # build this checkout and judge it
cargo xtask verify kept-answers check --scope engines  # only each engine's plain search
cargo xtask verify kept-answers check --scope gpu      # no search, only which cases the GPU takes
cargo xtask verify kept-answers check --commit SHA   # the same for another commit
cargo xtask verify kept-answers check --case ID      # only this case; repeatable
cargo xtask verify kept-answers build --out DIR      # build this checkout for check --build DIR
cargo xtask verify kept-answers judge FILE...        # judge what check --evidence FILE saved
cargo xtask verify kept-answers baseline             # v0.4.0 still does what the rows say
cargo xtask verify kept-answers history --base REF   # no row changed, no open loss added without an entry
cargo xtask verify kept-answers open-losses FILE...  # write the open losses from a full check's evidence
cargo xtask verify kept-answers closes --branch NAME --commit SHA --build DIR  # name the branch that gives them back
```

For a pull request there is `--scope engines`, which no workflow runs yet. It has four modes: `interp`, `auto` with
and without the interpreter's probe, and `jit`. They cover the answers, the prints, the registers
and the engine that answers. The scope leaves out a warm cache, the hash table, `--fp128`,
`--compact`, `--spill`, `--checkpoint`, `--recover`, `--continue`, `--dfid`, `--simulate` and
`--generate`, and the check prints that list. The nightly run uses `--scope full`, with
all 24 modes, and a release `--scope release`, which also refuses undocumented differences.

In CI one job builds `warpspec` once for the four parts of the check. `build` records the commit
and the binary's SHA-256, and `check --build` refuses a binary that does not match them or is of
another commit. Each part saves its evidence, and `judge` reads all of it at the end, so a part
that did not run fails. A part with no case fails too.

`baseline --passed FILE` saves a pass and does not run again within a week while these are the same:
the rows, the specs and cfgs they name, v0.4.0's archive, and the sources of `xtask` and of the
crates it is built from. It prints that it did not run, or what made it run. Where there is no
earlier pass to compare, it runs. `--always` makes it run, as for a release.

| Result | Meaning |
|---|---|
| `LOST` | v0.4.0 reached TLC's verdict in this mode or with these options and the build stops, or does not write a file v0.4.0 wrote. Also where v0.4.0's compiled model answered and the build falls back to the interpreter |
| `WRONG` | The build answers, but not as TLC does, or shows a trace TLC refuses. The line names each part that differs |
| `OPEN` | `--scope release` only: `open-losses.toml` has entries. The other scopes print how many they passed over |
| `BROKEN` | The run ran out of time or memory, wrote no readable report, or has a trace TLC could not replay |
| `MISSING`, `STALE` | The evidence lacks a case or a mode, or is of another commit, or the case's row changed after the run. `STALE` also names an entry that no longer applies |
| `ADDED`, `CHANGED` | `history` only: an open loss or a row that the base does not have, without an entry in `changes.toml` |
| `UNDOCUMENTED` | `--scope release` only: a listed difference that `docs/tlc-compatibility.md` does not explain |
| `DIFFERS` | The build gives TLC's verdict, and `differences.toml` lists each other part that is not TLC's. It does not fail |
| `EXCUSED` | The build stops where v0.4.0's exit code was wrong, where v0.4.0 ran out of time or memory, or where an entry allows the stop. It does not fail |

TLC decides what is right, so an answer that differs from TLC's fails even where v0.4.0 gave the
same one. `results/kept-answers/differences.toml` lists the known differences, one entry for each
case and part (`counts`, `depth`, `trace`, `prints`, `repeated-prints`, `registers` or
`other-properties`), with the modes and a reason. An entry holds only while the part is what
v0.4.0 gave, and fails once it is TLC's. An entry for a `trace` also holds where TLC replayed the
build's, and `shows`, the states of one trace, allows that trace alone. None can name a wrong verdict. A release also needs
`documented`, a heading of `docs/tlc-compatibility.md`. Where TLC's answer is a
bug listed in `docs/tlc-compatibility.md`, giving it fails. TLC's simulator never checks an initial
property, so a walk of such a model must fail as TLC's breadth-first search does, or in an initial
state that TLC confirms. These rules cover what TLC does not
decide:

- The reference is TLC with `-noGenerateSpecTE`. By default TLC loads `_TLCTrace` and the modules
  that extends with every model, which changes the order of strings, and a cfg replacement such as
  `R <- \leq` then names the standard operator in place of the module's own. `capture` runs the plain
  search of each case both ways and stores the default's answer as `tlc_by_default` where it is
  another one. That is a note: a build that gives it is `WRONG`, unless `differences.toml` has an
  entry.
- Another cycle than TLC's is right where TLC replays it as a fair behavior that violates the
  property. Where v0.4.0 showed TLC's own, a change to another one fails until it is listed.
- The lines TLC prints again while it rebuilds a counterexample are compared as
  `repeated-prints`, apart from the search's own. A resumed search may print only the end of the
  sequence.
- `--dfid`, `--simulate` and `--generate` are not held to TLC's totals.
- TLC draws its walks, and the order in which `-dfid` explores, at random. Where sixteen seeds
  (four for a crossing) do not all give one answer, the row has `walks` in place of `answered`, as
  the next section says. A model that draws values at random has them for every search. Where
  a build's answer to such a model is not TLC's, `check` asks once more, as `check --seed` is for
  walks alone.
- TLC exits 255 for some errors in a model, for its own crashes and for a search it does not
  support. Only an error in the model is an answer. For the others the build is held to v0.4.0's.
- After `-continue` a row has the failure TLC's exit code is for, as a report's top-level trace has.
- A search TLC did not finish, as where `-continue` never ends, is not run. The check prints how
  many there are.
- Where TLC names no invariant, no property or no totals, any that WarpSpec gives are accepted.
- TLC's `-continue` exits 0 after violated invariants, where `check --continue` exits 12, as
  `docs/cli.md` says. That difference alone is not a failure.
- WarpSpec's integers have 64 bits by default, so TLC decides a model on which its 32-bit
  integers overflow only with `tlc_ints = true`. Without it, the previous release's answer counts.

#### Answers that depend on the seed

`walks` has one entry for each way the search ended: the exit code and the failure, and what else a
build that ends so is held to. `null` means that TLC's own runs differ there, so nothing is compared.

| Field | What is checked |
|---|---|
| `trace.only` | Eight runs or more showed this trace and no other, so the build must show it |
| `trace: "replayed"` | TLC showed several traces, or ran too seldom to rule out another. TLC replays the build's: it must start in an initial state, take only steps of the model, stay within the constraints, and have the failure in its last state and in none before. A trace TLC refuses is `WRONG`, and one it could not replay is `BROKEN`. TLC replays the variables, so the names a state shows are compared with the breadth-first trace's, where an `ALIAS` changes them. Not for a `--dfid` trace of several states, where TLC shows the variables in spite of an `ALIAS`: one that shows the `ALIAS` is not noticed |
| `trace.unjudged` | TLC cannot replay a trace of its own here, and this says why. The trace is not checked |
| `states` | The trace's length, for `-dfid` only. With one worker TLC explores everything up to a level before it goes one deeper, so it finds the failure at the least depth that has one |
| `prints`, `trace_prints`, `registers` | What each run printed and the values of its registers |

The judge is TLC itself (`xtask/src/verify/trace_validate`), not WarpSpec's own replay. `capture`
writes `replayed` only after TLC accepted one of its own traces of that model. Each run of `check`
first has TLC accept two right traces, one that ends in a false invariant and one that ends in an
error in a temporal formula, and refuse six wrong ones: from no initial state, with a step that is
not the model's, through a state the constraint leaves out, ending before the failure, going on
after it, and ending in an error that TLC does not meet. In the other searches too, a trace that is not TLC's is replayed, and one that is
no behavior of the model is `WRONG` whatever `differences.toml` says.

TLC can also cut a `-dfid` trace short, or show a state of another path in it, when a failure is one
step from an initial state that is not the first it explores. The length comes from the traces TLC
can replay.

`check` therefore needs Java, `tools/tla2tools.jar` and `tools/CommunityModules-deps.jar`.
- `tests/specs/tier0/OneBig.tla` is no case. Each run builds a value of 2.5 million entries, so its
  24 modes take over 20 minutes. `tests/tier0.rs` checks its answer on the interpreter and `auto`,
  but not under forced `jit`, which v0.4.0 refused on models like it.

A stop that replaces an answer needs an entry in `xtask/src/verify/kept_answers/allowed.rs`. An
entry names a case, the engines and the ways to search, never the stop's message, and holds only
while its ground does:

| Ground | Covers | Holds while |
|---|---|---|
| The order of Java's strings | Forced `jit` only | `interp` and plain `auto`, cold and warm, give TLC's answer. The entry names an edit that changes TLC's exit code. `auto` may then fall back to the interpreter |
| Totals after an initial state's error | Every engine | v0.4.0's totals differ from TLC's |
| A documented TLC bug | Every engine | `docs/tlc-compatibility.md` lists the case |
| TLC's error while it rebuilds a trace | Every engine | TLC ended with an error, and the build gives the failure of TLC's plain search, with TLC's counts and a trace that TLC replayed |
| The integer policy | Every engine | TLC ended at its 32-bit limit, and v0.4.0 gave an error there. The entry also names the ways that end at their own bound within 64 bits, which may find no violation. Any other answer still fails |

An entry fails as `STALE` once its case answers, and where v0.4.0 had no answer to lose. An
integer policy entry passes over the modes v0.4.0 stopped in.

`results/kept-answers/open-losses.toml` lists the answers that are lost today. An entry has a case,
its modes, TLC's answer and revision, the release that gave it, what the build gives instead, the
owner and a reason. The check fails where the answer is not the record's. An entry fails once its case answers again
or gives something else, so the list only shrinks, and `history` refuses a new entry without an
`[[open_loss]]` in `changes.toml`. A `WRONG` answer cannot be listed. With `--scope release` a
list with any entry fails. `open-losses` writes the file from the evidence of every part of a
`--scope full` check of one commit, and fails if anything else is wrong in it. A case whose row
changed needs only a new run of its own, which replaces the older one.

The owner is the branch whose build gives the answer back, or `nobody`. `closes` runs the listed
answers on that build, writes the owners and prints each wrong answer it met. The first branch that
closes an entry keeps it while its build does.

The matrix has every way a search can end beside each pair of features: 15 outcomes, such as a
deadlock or an error in `VIEW`, against none, one and two of `SYMMETRY`, `VIEW`, `CONSTRAINT` and the
others that `xtask/src/verify/kept_answers/matrix.rs` names. That file writes the small models, which
fail at their third step. Command lines add what no mode has, such as `--coverage` or two options
together. The rows are in `results/kept-answers/matrix/`, one file for each outcome. A new outcome,
feature or setting in that file fails the record's test until `capture` has written its rows.
A model that TLC ends in another way than its name says is refused. The exceptions are two models
that violate `(n = 3) ~> (n = 0)` and that TLC passes for most seeds, because it merges states under
`SYMMETRY` or `VIEW`. Their rows keep TLC's pass, which then fails a build, and the same model
without the reduction shows the violation. A build must report that violation or stop.
`--scope engines` leaves the matrix out.

#### Which cases a GPU takes

`gpu.json` says of every case whether v0.4.0 would check it on a GPU, with CUDA and with Metal:
`eligible`, `refused`, or `stopped` where startup ended the check first. It names the release's
commit and the SHA-256 of both programs, and a case that is missing or there twice fails. Each
scope asks the build the same with `check --gpu-report=cuda` and `check --gpu-report=metal`, which
need no GPU and no Mac and run no search, and reads the report's fields, never its notes.
`--scope gpu` asks only that.

`gpu-cases.toml` adds the models that have no answer under `cases/`, mostly because a search of them
takes too long: every cfg of `corpus/examples` and `specs` that the panel lacks. A `slow`
entry is a case v0.4.0 needs minutes for: a build is asked each time, and v0.4.0 only when its answers
are captured. A model it gave no answer to is a `not_asked` entry, with what it said once and why it
is not asked. The check prints each of those, and a cfg of `corpus/examples/specifications` that is in neither list fails.

Some cases v0.4.0 took gave no answer once a GPU searched them, or a wrong one. A `false_yes` entry
says so, with the GPU it was seen on. Refusing such a case is no loss. A build that takes it fails
until its search is compared with TLC and the entry is removed.

A case v0.4.0 took and the build does not is `LOST`, whether the build refuses it, stops, or
answers the check at startup so that no model is compiled. It can be listed in `open-losses.toml`
under `gpu_cuda` or `gpu_metal`, by the same rules as an answer, except that the entry names no
answer of TLC's. `closes` asks a branch's build about these cases too. A case v0.4.0 did not take is no
loss. v0.4.0 cannot be told which GPU to report on, so `baseline` asks it only about the system's own.

An accepted case shows only that the compiler takes the model. It does not show that a GPU gives
TLC's answer: that is what the runs on GPU hardware check.

`capture-gpu --save FILE` on Linux and then `capture-gpu --with FILE` on macOS, or the other way
round, write `gpu.json`. The release does not change, so `history` refuses another value for a case
without a `[gpu_record]` in `changes.toml`.

For new cases, `add-gpu` on Linux asks only what `gpu.json` lacks. Only a Mac can ask v0.4.0 about
Metal, so the case is `not_asked` there until `add-gpu` runs on a Mac, or on Linux with the file
`capture-gpu --save` wrote on one (`add-gpu --with FILE`). Every check prints these cases. They pass
in a pull request and at night, and `--scope release` refuses them.

`open-losses` replaces only what its evidence covers in full. With the evidence of `--scope gpu` it
leaves the lost answers as they are, and without the part `gpu` of the evidence, as of a build that
has no `--gpu-report=cuda`, the cases a GPU lost.

#### Add a model

To add a model, add a `[[case]]` to `panel.toml`, or a `[[run]]` to `options.toml`, and run `cargo xtask verify kept-answers capture`
with Java, `tools/tla2tools.jar` and `tools/CommunityModules-deps.jar` present, and for a case
`add-gpu`. A unit test fails while a cfg of `specs/regress` has no case, or one of `specs` is in
neither the panel nor `gpu-cases.toml`. Where TLC cannot read a model, or its numbers leave TLC's
32 bits, `for_tlc = {spec = ..., cfg = ...}` names one with the same states for TLC to answer. If a
spec changes, capture its row again with
`--case ID`, and add an entry to `results/kept-answers/changes.toml` with the row's new digest and
the reason.

### Tests

```bash
cargo xtask verify kept-tests check --base origin/master   # since the merge base
cargo xtask verify kept-tests check --release              # since v0.4.0
cargo xtask verify kept-tests list                         # the names entries use
```

This compares the committed tests with those of the merge base, of v0.4.0, or of both. It reads tests
by following `mod` declarations from every Cargo target, and it expands the macros that write
tests, so a file no target loads counts as deleted.

| Result | Meaning |
|---|---|
| `DELETED` | No test has its name, its body, or a name its history leads to |
| `NOT RUN` | It gained `#[ignore]`, or a `cfg` condition that is not met on Linux, macOS or Windows, which the line names |
| `WEAKENED` | An expected answer became a stop, checks were only removed, or a row of `specs/regress/manifest.json` or `results/tlc-suite/baseline.tsv` changed for the worse |

The same rules hold for the helpers and tables tests share. To replace a test, add an entry to
`results/kept-tests/replaced.toml` that names the tests that check the behavior now. Each of them
must exist and run in CI. If the code a deleted test named is gone too, name that code in
`code_gone` instead. `check` lists such code under each deleted test, and the entry fails while
the code is there. For a test of a removed command or file, write `words_gone = ["verify old-suite"]`
with words its strings have in a row. The entry fails while a tracked source, test, workflow or
document other than `CHANGELOG.md` and the recorded `results` has them, or while the command lines
still accept each word. One word that is neither a path nor an option such as `--old-option`, and
fewer than four characters, are refused. An entry for a weakened test holds the digest of its new expectations,
so it does not excuse a later change.

`results/kept-tests/renames.json` lists the commits that renamed v0.4.0's tests. Each check reads
those commits again. Write the file with `cargo xtask verify kept-tests renames`.

The check compares what tests say, so it cannot see a test that keeps its text while the code it
calls checks less, or a changed expected value that is still an answer.

## Release records

Use a clean checkout of the candidate with full history and release tags.
Run `cargo fetch-corpus` to fetch the pinned Examples checkout and its
submodules. Install Java, `tla2tools.jar`, `CommunityModules-deps.jar` and the GitHub CLI. Use a new input directory for each commit. Run long jobs and
all GPU checks through the hardware queue.

Collect these inputs in `$inputs` on the candidate commit.

- `metadata.json` contains `tlc_version` and `workflows`. Each workflow object has
  `name`, positive `run_id` and `attempt`, full `head_sha` and `conclusion`. Include
  CI, Soundness audit and FuzzTLA stock matrix. Every recorded run must have
  concluded `success`. Publication checks the tag and latest attempts against GitHub.
- Run the stock matrix with the pinned FuzzTLA revision, 1,600 entries, eight
  shards and seed 1. The collector downloads the report for the recorded run and
  checks its SHA and attempt. Collect it before GitHub expires the artifact.
- Save each queued check as `<check>.json`. Each file contains a `run` object
  with `check`, a distinct nonempty queue `job_id`, the full candidate `commit_sha`
  and `status` (`passed` or `failed`). Every check must pass. Include these fields
  alongside `run` in the corresponding file.
  - For `direct_ptx`, `nvrtc` and `metal_macos`, require `table_full_error` equal
    to `ERR_TABLE_FULL` and an integer `elapsed_ms` from 1 through 14,999.
  - For `perf_rss`, set `previous` to the full SHA of the previous stable release.
  - For `cargo_less_smoke`, test the binary from a draft release archive on a
    host without Cargo. Set `archive_sha256` to the SHA-256 of that archive.
- Run each command below from the candidate checkout. The collector builds and
  passes the candidate binary explicitly to each fuzz and TLC run. It writes
  `commit_sha` into each result and refuses to overwrite an existing result.

```bash
set -e
inputs=_scratch/release-inputs
mkdir -p "$inputs/fuzz"
cargo xtask release-evidence "$inputs" --run tlc-suite
for family in random override module-overrides symmetry hostile-text multiplicity runtime-set-tuple \
  lazy-function stored-function made-strings infinite-compare subseq temporal tlcget-key \
  runtime-class-set continued-deadlock community-io statement-cache mixed-failures \
  simulation-order set-quantifier bitwise bag-queries query-overflow init-order pruned-action filter-fault \
  model-or-set
do
  cargo xtask release-evidence "$inputs/fuzz" --run "$family"
done
cargo xtask release-evidence "$inputs" --run cross-product
for k in {1..18}
do
  cargo xtask release-evidence "$inputs" --run "audit-$k"
done
# Download the draft archives to dist and collect the smoke result before assembly.
previous=$(git describe --tags --abbrev=0 --match 'v[0-9]*' --exclude '*-*' HEAD^)
previous_sha=$(git rev-parse "$previous^{commit}")
cargo xtask release-evidence "$inputs" > evidence.json
cargo xtask verify release-record generate --version 0.5.0 --commit "$(git rev-parse HEAD)" \
  --previous-commit "$previous_sha" --evidence evidence.json --archives-dir dist --out release-record.json
cargo xtask verify release-record verify release-record.json --version 0.5.0 \
  --commit "$(git rev-parse HEAD)" --previous-commit "$previous_sha" --archives-dir dist
```

To repeat a fuzz campaign, add `--seed` to its capture command, for example
`cargo xtask release-evidence "$inputs/fuzz" --run temporal --seed 1797294272814469051`.
Use a fresh output directory. Only fuzz templates accept a seed. Without it,
`fuzz diff` chooses a seed as usual. The saved campaign includes the seed in both cases.
The collector also accepts older campaigns that have no seed.

The collector checks the exact test list of each audit shard. The cross-product and audit
captures build their tests from the checkout, or run the binaries of a
`WARPSPEC_PREBUILT_MANIFEST` whose `commit_sha` is the commit of the checkout. They and
`--inventory` refuse a manifest with no commit or with another one. The collector builds the previous
stable release and candidate from Git archives and runs every exhaustive Examples model
in four configurations: `default` (no backend flags, cold), `jit` (`--cpu-backend jit`),
`cpu` (`--cpu`, cold) and `cpu_jit` (`--cpu --cpu-backend jit`). Allow 120 seconds per
invocation. The collector refuses to start unless the Examples checkout and model inventory
match the pinned ones. It runs every model before it fails, then names every invalid run and
regression at once.

`--run corpus` saves a passing capture as `corpus.json`. `--reuse-corpus` reads it back
instead of building and running both releases again, and holds it to the same checks. It
accepts a capture only from the same Git repository and host, for the same candidate and
previous release commits, Examples revision, model inventory and run settings. The
output of `rustc -vV` and the values of `RUSTFLAGS` and `CARGO_ENCODED_RUSTFLAGS` must also
match. A capture that does not record them is refused, so capture the corpus again.

Every run hides NVIDIA GPUs, may hold 9 GiB with all it starts, and has a cache that is empty
before the first run of its model on its release. `cpu_jit` loads the code `jit` just compiled
there, on purpose, so the corpus also checks loading it. A run over the time or memory limit
gives no answer. The comparison names all such runs, and never compares them as verdicts.

The comparison can also run in parts that `--run corpus-join` turns into the same
`corpus.json`:

| `--run` | Writes | Does |
| --- | --- | --- |
| `corpus-binary-SIDE` | `corpus-binary-SIDE` and its `.json` build record | Builds the `baseline` (previous release) or `candidate` from its commit's `git archive`. The record holds the commit, cargo command, toolchain, platform and SHA-256. No part runs a binary without a matching record |
| `corpus-SIDE-K-of-N` | `corpus-SIDE-K-of-N.jsonl` | Runs shard K on that binary, one run at a time. The first line holds everything that could change a run, and each later line one raw report, written when its run ends. The same command resumes an interrupted part |
| `corpus-baseline-again-K-of-N` | `corpus-baseline-again-K-of-N.jsonl` | Tries the timeouts of a finished baseline part once more |
| `corpus-import-RUN_ID` | a GitHub run's parts and binaries | Takes them from a successful run's artifacts. The candidate's must come from the `Corpus shards` workflow on the candidate commit. Any run may make the baseline's, which that commit does not change |
| `corpus-join` | `corpus.json` | Reads the reports and compares them as `--run corpus` does |

The shards follow from the model inventory, N and the run times in `results/corpus-costs.tsv`,
which only balance them. New times for one release leave the other's parts valid. Joining refuses
a part of another commit, binary, Examples revision, inventory, plan, toolchain or platform, or
with other arguments, environment, threads, cache or limits. It names every missing, repeated,
foreign or cut-off run, and every part without its saved checksum.

A part may come from another machine, since counts, verdicts and traces do not depend on speed.
Timeouts do. The previous release's timeout could hide a lost answer, so where the candidate
gave no answer either, it is tried again on the machine that joins, unless a second try from that
machine is there. The candidate's timeout is tried once more where the previous release answered,
and then counts as a lost answer. `joined` in `corpus.json` lists each part with its checksum and
machine, and the runs the join tried again.

Where the candidate stops and the previous release reached a limit, the comparison fails unless
`results/corpus-accepted-stops.toml` lists the model, configurations, exact stop, previous
commit and reason.

With `tools/tla2tools.jar` present, each counterexample is replayed through TLC as
`verify validate-traces` does, and TLC decides between two answers that differ only in
their prints. Without it, a changed counterexample or changed prints fail.
The record uses schema 4. It contains `version` without a leading v, `commit_sha`,
`created_at_utc`, `schema_version`, `tlc_version`, `workflows`, `hardware_checks`,
`soundness_audit`, `summaries` and `archives`. The audit has `total_shards` and
`shards` with `index` (1 through 18), `platform` (`macos` or `linux`), `commit_sha`, `tests_sha256`, `engines`,
`passed`, `failed` and `status`. `engines` is always `["interp", "jit", "rustc"]`. The collector sets
`WARPSPEC_TEST_RUSTC=1` for the tests, and a shard without all three does not parse. `summaries.cross_product` has the same field
under the same rule, as does its capture. Every shard must pass with zero failures. The verifier checks counts
and SHA-256 digests of sorted test names (one per line with a final newline) for a
single platform. When the test list changes, refresh the reference:

```bash
cargo xtask verify release-inventory --write
```

This reads the tests of both platforms from the sources, with the lister of `kept-tests`, and builds
none of them. Without `--write` it compares the two lists and names what differs. CI does that on
every pull request, and `just fast-check` does when a test changes.

The lists the built tests print decide. On Linux, CI compares the reference with them too.
`cargo xtask release-evidence . --inventory` prints the reference with the lists of the platform it
runs on. No CI job does this on macOS.

The verifier checks `summaries.candidate` against the release SHA. It applies these
rules to the other summary fields.

| Field | Required evidence |
| --- | --- |
| `tlc_suite` | `revision` and `models` mapping every pinned baseline model to its result: `class` and the `tlc` and `warpspec` answers (`exit` and any `stop`, `distinct`, `generated`, `depth` and `witness` for a corrected violation). The class must fit the answers by the suite's own comparison rule: a `match` has the same exit, no stop of warpspec's own (only a spec or cfg rejection at its own exit, 150 or 151) and the same counts, TLC's answer never has a stop, an `expected_unsupported` has warpspec's unsupported, encoding or replay-limit stop at exit 1, and a record that breaks this does not parse. A model that draws at random records no counts. Each is judged against its baseline record as the suite's gate judges it. Require at least 324 verified answers (TLC's matches and documented TLC bugs' sound answers; never a recorded mismatch, refusal or timeout), all previous matches, no new or changed mismatches, no harness errors, and no known-wrong TLC answer. |
| `fuzz_diff` | One `summary.json` per family, including random. Retain `template`, `specs`, `passed`, `failures`, `comparisons` and `per_check`. Each check has `mode`, `mandatory`, `threshold`, `outcomes`, `actual_backend`, `matched_backend` and `cache`. Require 100 specs per family, 1,000 comparisons overall, and 25 matches and 25% coverage per runnable check or its stricter threshold. Require 25 backend matches each for BFS (rustc), JIT, forced interpreter and cold auto when selected by the template. Cold auto cannot reuse a cached runner. Only template-defined skips are allowed. |
| `fuzztla` | Complete stock `AggregateSummary` including every shard. The sibling fields `matrix_run_id` and `matrix_attempt` identify the recorded GitHub run. Require at least two comparisons per shard, 100 overall and 25% coverage of attempted TLC-valid entries. Reject faults, unchecked entries, TLC-valid mismatches and soundness disagreements on rejected inputs. |
| `cross_product` | `engines` is `["interp", "jit", "rustc"]`; a capture without it was made with the rustc cells switched off, so collect it again. The full sorted `tests` list includes all 12 combinations of packed, sparse, interned and nullable values with cold auto, JIT and rustc. |
| `corpus` | Pinned `examples` and `previous` SHAs, plus `default`, `jit`, `cpu` and `cpu_jit`, each with its `requested` mode and CPU backend and `rows` keyed by configuration. Each row has `baseline` and `candidate` outcomes of `timeout`, `memory` (the run reached the memory limit), `stopped` (with `backend`, `exit_code` and `stop` as `kind` or `kind:reason`) or an `answer` object with `verdict`, `exit_code`, the `backend` it answered on, its `origin` (`check`, `startup` for an error before search, `no_states` for a pass over a model with no states to search, or `init_fault` for Init's own `init_evaluation` error on the interpreter), `totals` (`counts` with `distinct`, `generated`, `depth`, or `unreported` for a failure without totals), `failure_sha256` over the violation and error identity, `witness` (`none`, or a `trace` digest with TLC's replay `confirmed`, `refuted` or `unavailable`) and `prints_sha256` over everything the run printed, in order: the search's prints, then the POSTCONDITIONs' (a report before 0.5 keeps the POSTCONDITIONs' only in `postcondition.printed`, a later one also ends `prints` with them, so both hash the same sequence). A run on a backend its configuration does not request fails, except Init's own fault on the interpreter, which runs any model the compiler declines because Init fails before the first state, and a stop there; only an error settled at startup with no search totals, or a `no_states` pass from 0.5 or later with zero `distinct`, `generated` and `depth`, may name no backend. A report before 0.5 names the CPU with no engine on a stop or a startup error, which counts as no backend; an answer the search gave must name its engine. Only exit 1 with `generation`, `capacity`, `encoding_overflow`, `generation:init_encoding`, `recount_limit`, `runner:unsupported` or `runner:unsettled` qualifies as a corpus refusal. Only a baseline before 0.5 can include `legacy` with its `version` and the `cpu_backend` echoed on a GPU run. Such a baseline may also stop at exit 1 with bare `runner` or `usage`. Neither stop counts as evidence. Faults and input rejections fail verification. Where `results/examples-oracle.tsv` records TLC's success, the candidate must give it, even if the previous release gave the same wrong answer; a candidate that stops after the previous release gave TLC's answer fails (a narrow stop may replace a wrong answer, and is not evidence), a `timeout` or `memory` after any previous answer fails, a stop after a previous `timeout` or `memory` fails unless `results/corpus-accepted-stops.toml` lists it, and where both releases gave TLC's answer the prints, failure and witness must hold. Where two answers differ only in their prints, the collector runs the pinned TLC on the model and records `tlc_prints` on the row: `printed` with the SHA-256 of what TLC printed to standard output if its run gave the same exit code and every state count it reports, or `unavailable`. The row passes only if TLC printed exactly what the candidate did, whether or not the oracle records a success. Missing or `unavailable` evidence fails, and so does `tlc_prints` on any other row. Without an oracle the candidate may only repeat an answer the previous release gave, or replace a counterexample TLC refuted with a narrow refusal or the same answer with a confirmed counterexample (after a previous `timeout`, `memory` or stop, any answer is allowed), and it is never evidence. It may also refuse a model listed in `xtask/src/verify/release_record/refusals.rs`, where the previous release copied a documented TLC soundness bug. Each entry names the model, the configurations, the exact wrong answer and the exact stop, so any other loss fails. A different counterexample passes only when TLC confirms both; a refuted one always fails. Require at least 25 answers verified against TLC per configuration. Diagnostic wording is excluded from the digests. |

Every fuzz tally includes `attempted`, `compared`, `matched`, `mismatched`, `refused`,
`unsupported`, `timed_out`, `no_reference` and `skipped`. The verifier recomputes
both totals. Skips do not count as attempts. Only matches and mismatches count
as comparisons.

`generate` hashes all five release archives and records each `filename`, `sha256`
and `size_bytes`. It writes the record and verifies it. Use `--created-at` to set
the UTC timestamp. With `--archives-dir`, verification checks the exact files and
their bytes, including any `SHA256SUMS.txt` and `.sha256` sidecars. Both publication
paths require this check. See [Releasing](../docs/releasing.md) for the upload procedure.

`--min-compared SUITE=N` and `--require-workflow NAME` can only increase requirements.
Use `--report out.json` to save the verdict and violations. Any violation fails verification.

## PlusCal translation parity

`cargo xtask verify pcal-parity` translates every module under `corpus/examples` and `specs`
that holds a PlusCal algorithm with `warpspec-pcal` and with pcal.trans from
`tools/tla2tools.jar` (`--tools` or `PCAL_PARITY_TOOLS`; from a linked worktree, the main
checkout's `tools/`), and compares the rewritten modules and `.cfg` files byte for byte.
`--extra DIR` adds a directory, `--only TEXT` keeps matching paths, `--sany` parses both
translations with SANY and `--tlc` model-checks both with TLC (`--tlc-timeout` seconds
each). It caches pcal.trans's results under `target/pcal-oracle-cache` (`--no-cache`
reruns it), writes `results/pcal/parity.tsv` and exits 1 when a module has no byte parity, unless
SANY accepted both translations and TLC checked both to the same result (both failing to
parse or to check never counts), or `--no-fail` is given. `--manifest FILE`
rewrites the SHA-256 manifest `crates/pcal/tests/corpus.rs` checks. See
[docs/pcal.md](../docs/pcal.md#parity-with-pcaltrans).

## Stress, sanitizers and the GPU sanitizer gates

`cargo xtask verify stress [--reps N] [--threads 1,4,24]` runs the chaos-sizing suite
(`crates/host/tests/chaos.rs`) and the metamorphic suite (`tests/metamorphic.rs`) in release
builds at full depth: the same test files `cargo test` runs on a small matrix, with
`WARPSPEC_STRESS_DEEP=1` adding EWD998 N=3, PaxosCommit and LamportMutex and every spill
budget and width, `WARPSPEC_STRESS_REPS` (`--reps`, default 3) repeating every run, and
`WARPSPEC_STRESS_THREADS` (`--threads`, default 1, 4 and every core, at least 8) setting
the thread counts. The forced-spill suite (`crates/host/tests/spill.rs`) runs once beside them,
with its own fixed settings. Each run must give the
same counts, or the same verdict with a counterexample of the same length, whatever its
threads, table, compact set, spill budget or integer width. It sets `WARPSPEC_TEST_RUSTC=1` for the
metamorphic suite, which then covers the rustc runner too. It prints a PASS or FAIL line
per suite and exits 1 if one failed. Set `WARPSPEC_STRESS_*` on a plain `cargo test` to
run part of the matrix.

`cargo xtask verify sanitizers [--sanitizers address,thread] [--toolchain nightly]` builds
std and the host with `-Zsanitizer=address` and then `-Zsanitizer=thread` (each in
`sanitize-<name>` under `--target-dir`, `$CARGO_TARGET_DIR` or `crates/host/target`) and runs the
host's unit tests and its chaos and forced-spill suites, whose host runs are instrumented
too; `--threads` (default `1,4,8`) keeps the instrumented chaos matrix small. It needs a
nightly toolchain with `rust-src` and says how to install whichever is missing.

`cargo xtask verify gpu --bin WARPSPEC --out DIR` runs the CUDA kernels of a built WarpSpec
under compute-sanitizer's `memcheck`, `racecheck` and `synccheck`. `specs/gpu/sanitizer.toml`
names small models for the search, symmetry, trace, simulation and liveness kernels, and each
runs with direct PTX and with NVRTC. A run passes only if the GPU gave the listed answer and the
tool's summary counts nothing. A tool that printed no summary fails the run. So that a blind tool
cannot pass, kernels with a planted out-of-bounds write, shared-memory race and bad warp barrier
run first and must be reported, and a program without CUDA must not count as clean.

`racecheck` looks only at shared memory and `synccheck` only at barriers. The command disassembles
the kernels each `memcheck` run cached, and where they hold neither, it records the tool as
`not_applicable` with the reason. The planted kernels check that reading too. Today's kernels have no
shared memory and no barrier, only shuffles over the full warp, so `memcheck` is the only tool that
says anything about them. No tool sees a race on global memory, where the search keeps its tables,
queues and counters, and the record lists that under `not_covered`.

It starts only in a job of the GPU job queue, which sets `HOMEBASED_JOB_ID` and
`CUDA_VISIBLE_DEVICES`. An empty `CUDA_VISIBLE_DEVICES` is no protection: compute-sanitizer starts
its target without it. Every finished run is kept under `DIR/runs`, so a job that had to yield
(exit 75) goes on from there, and `DIR/gpu.json` has all results with the binary's SHA-256, the
GPU and the tool's version. A directory with another binary's runs is refused.

## Built-in models

`cargo xtask gen models` and `cargo xtask gen models --check` verify the files in
`model/gen` against `model/builtins.sha256`. Each digest covers the catalog options,
the spec and its imports, the configuration and the Rust snapshot. These fixtures
use the built-in kernel interface, not the CLI's standalone runner output.

Use `--out DIR` to export verified snapshots to a directory outside `model/gen`.
The corpus sweeps use the warpspec CLI instead.
