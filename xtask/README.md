# xtask

The repository's build, generation and verification tasks, run from the repo root as
`cargo xtask <group> <task>` (`cargo xtask --help` lists every flag). Each flag that
replaced an environment variable of the old scripts still reads that variable.

| Old script | Command |
| --- | --- |
| `scripts/env.sh` | `eval "$(cargo xtask build env)"`; `--check` reports missing toolchain pieces |
| `scripts/install-oxide.sh` | `cargo xtask build install-oxide` |
| `scripts/oxide-setup.sh` | `cargo xtask build oxide-setup` |
| `scripts/build-ptx.sh [ARCH]` | `cargo xtask build ptx [ARCH]` |
| `scripts/build-gpu.sh` | `cargo xtask build gpu` |
| `scripts/gen_models.sh` | `cargo xtask gen models` (`--check` diffs against `model/gen` instead of writing) |
| `scripts/gen_sweep.py` | `cargo xtask gen sweep` |
| `scripts/sweep_check.py` | `cargo xtask verify sweep-check` (`SWEEP_*` variables or `--cfgs`, `--jobs`, ...) |
| `scripts/trace_check.py` | `cargo xtask verify traces` (`TRACE_CFGS`, `TRACE_TSV`) |
| `scripts/compact_check.py` | `cargo xtask verify compact [--gpu] [--wide] [--load L] HOST MODEL[:SLOTS[:FRONTIER]]...` |
| `scripts/gpu_verify.py build` | `cargo xtask verify gpu-build` |
| `scripts/gpu_verify.py run` | `./xtask verify gpu-run` inside the unpacked bundle |
| `modal run scripts/gpu_verify_modal.py` | `cargo xtask verify gpu-modal` (the Modal entrypoint stays in Python) |
| `scripts/gpu-run.sh TAG [PHASES]` | `cargo xtask verify gpu-suite TAG [PHASES] [--sanitizers memcheck,racecheck,synccheck]` |
| `scripts/tlc.sh` | `cargo xtask tlc run` |
| `scripts/tlc_bench.sh` | `cargo xtask tlc bench` |
| `scripts/tlc_profile.sh` | `cargo xtask tlc profile` (runs `scripts/JfrSplit.java`) |
| `scripts/tlc_examples_oracle.py` | `cargo xtask tlc examples-oracle` |
| `scripts/tlc_oracle_missing.sh` | `cargo xtask tlc oracle-missing` |
| `scripts/pc_r3_oracles.sh` | `cargo xtask tlc pc-r3-oracles` |
| `scripts/cpu_bench.sh` | `cargo xtask bench cpu` |
| `scripts/gen_cpu_suite.sh` | `cargo xtask bench gen-cpu-suite` |
| `scripts/lm_cpu_suite.sh` | `cargo xtask bench lm-cpu-suite` |
| `scripts/size_cpu_arm.sh` | `cargo xtask bench size-cpu-arm` |
| `scripts/tlamc_bench.sh` | `cargo xtask bench tlamc` |
| `scripts/scan_features.py` | `cargo xtask scan-features examples\|industrial` |
| `scripts/cpu-submit.sh` | `cargo xtask submit cpu` |
| `scripts/gpu-submit.sh` | `cargo xtask submit gpu` |

## TLC oracle results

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

`cargo xtask verify tlc-suite` runs every model of tlaplus/tlaplus's
`tlatools/org.lamport.tlatools/test-model` (the specs TLC's own JUnit tests check), at the
revision the jar is pinned to, through TLC and through `warpspec check --cpu --tlc-ints`, in
the model's directory with TLC's Java overrides there and `CommunityModules-deps.jar`, which
must sit beside the jar, on its classpath and `-Dtlc2.tool.impl.Tool.cdot=true`, as TLC's
own tests run `\cdot` (without the CommunityModules, SANY rejects a model that extends one,
such as `Functions` or `CSV`). `--fetch` checks out
only that directory into the gitignored `third_party/tlaplus` (about 18 MB); `--test-model`
(or `TLC_TEST_MODEL`) points at another checkout. Each model is a cfg and the spec it names
by its stem. A model is a `match` (the same exit code, and the same distinct states when
both pass), `expected_unsupported` (warpspec refused it at generation, exit 1
`stopped:generation`, or stopped on its own encoding's limit, exit 1
`stopped:encoding_overflow`), a `mismatch` (anything else), a `timeout` (`--timeout` seconds, 120 by default, for either checker) or a
`harness_error` (TLC printed no `TLC2 Version` banner or no `Finished in` report, as when
the JVM cannot load it, so there is no verdict). `--jobs` (2) models run at once, each
warpspec run with `--threads` (4) workers and TLC with one, so the machine stays usable. TLC
runs with `-seed 0 -fp 0`, and its verdicts (and timeouts, tagged with their timeout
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
both exits, both distinct counts, detail) and exits nonzero on a regression against the
baseline: a mismatch the baseline does not list, a baseline match that is now unsupported or
a mismatch, or any harness error. A match that now times out is reported without failing.
`--update-baseline` rewrites the baseline from the run and pins it to `TLAPLUS_REV`, keeping
each model's note and, where the model now times out, its earlier finished class; it
refuses a run with a harness error, and only a full run can move the pin.
`results/tlc-suite/README.md` gives the counts and what each mismatch is.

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

`cargo xtask fuzz` runs FuzzTLA campaigns with warpspec as its generic checker (`setup`,
`init`, `run`, `report`, `extract`, `recheck`, `adapter`). `cargo xtask fuzz diff` needs no
FuzzTLA: it generates its own specs (records, variant records, sequences, functions with
`EXCEPT`, `CHOOSE`, `LOCAL` definitions, quantifiers, `\div` and `%` on negative values,
CONSTRAINT and ACTION_CONSTRAINT), or with `--template` draws from an adversarial family
(`override`, `symmetry`, `hostile-text`, `multiplicity`, `runtime-set-tuple`,
`lazy-function`, `infinite-compare`, `subseq`, `temporal`, `tlcget-key`,
`runtime-class-set`), and checks each
with TLC and with warpspec's BFS, `--threads`, `--compact`, `--compact` with `--spill`, `--continue` and
`--dfid`, and checks its Cranelift JIT and C CPU backends against its rustc runner. Every mismatch is minimized into a module, cfg and `repro.json` under
`<out>/mismatches/`, and the command exits 1 when there is any. `cargo xtask fuzz minimize`
shrinks any module and cfg on which a check fails. It needs `java`, `tla2tools.jar`
(`--tla2tools` or `TLA2TOOLS_JAR`) and a release `warpspec` (`--warpspec` or
`WARPSPEC_BIN`). `xtask/tests/fuzz_diff.rs` holds the TLC-backed tests, which PR CI leaves
out and `.github/workflows/fuzztla-nightly.yml` runs each night before a 300-spec campaign.
See [docs/fuzzing.md](../docs/fuzzing.md#generated-campaigns-fuzz-diff).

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
threads, table, compact set, spill budget or integer width. It prints a PASS or FAIL line
per suite and exits 1 if one failed. Set `WARPSPEC_STRESS_*` on a plain `cargo test` to
run part of the matrix.

`cargo xtask verify sanitizers [--sanitizers address,thread] [--toolchain nightly]` builds
std and the host with `-Zsanitizer=address` and then `-Zsanitizer=thread` (each in
`sanitize-<name>` under `--target-dir`, `$CARGO_TARGET_DIR` or `crates/host/target`) and runs the
host's unit tests and its chaos and forced-spill suites, whose host runs are instrumented
too; `--threads` (default `1,4,8`) keeps the instrumented chaos matrix small. It needs a
nightly toolchain with `rust-src` and says how to install whichever is missing.

`cargo xtask verify gpu-suite` runs every sanitizer gate under compute-sanitizer's
`memcheck`, `racecheck` and `synccheck`, each into `<gate>-<tool>-....txt` (such as
`gen-racecheck-lm_c6-mask.txt`), echoing `<tool> clean (...)` or `<tool> failed (...)`.
`--sanitizers memcheck` (`GPU_SANITIZERS`, which `verify gpu-run` reads too) runs a subset.
The suite's dry pass checks each tool's flags on `/bin/true` before the suite runs anything
on the GPU, and `verify gpu-run` refuses a bad `GPU_SANITIZERS` before its corpus pass.
`verify gpu-modal --sanitizers` (or `GPU_SANITIZERS`) passes the list to the Modal
container's `verify gpu-run`.

## The sharded GPU verification bundle

`verify gpu-build` packs the corpus models that passed on the CPU first-fit-decreasing
into PTX shards of at most `--shard-max-bytes` (4 MB) of generated Rust, so no single
cargo-oxide build stalls on one huge LLVM module, and builds `--jobs` (4) shards at a time
beside the base PTX and the host binary. A shard compiles only its own models' seed,
expand, filter and insert kernels (the kernels crate without `builtin-models`, its models in
`src/models.rs`); the base PTX holds the hand-written kernels and `model/gen`. `--max-bytes` (`GPU_VERIFY_MAX_BYTES`, default
1000000, or `unlimited`) skips the largest models; a model larger than a shard still builds
alone, and the largest generated models (10 MB and up) take hours in LLVM by themselves.

The bundle holds the host, `ptx/verify_shard_<k>.ptx`, `expected.tsv` (with each model's
shard), `shards.tsv`, the source tree and this xtask binary, so the GPU box needs no Rust
toolchain: `gpu-run` loads each model's shard through the host's `TLAGPU_PTX` variable,
then runs the suite's gencheck, kvs, sym and genpc phases on the embedded base PTX.
