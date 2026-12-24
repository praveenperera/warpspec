//! The command line: `cargo xtask <group> <task>`. Each flag that replaced an environment
//! variable of the old scripts still reads that variable

use std::collections::BTreeSet;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::str::FromStr;
use std::time::Duration;

use clap::{Args, Parser, Subcommand};
use color_eyre::eyre::{Result, bail};

use crate::bench::host::RepoRoot;
use crate::bench::{self, BenchCommand};
use crate::build::{self, Arch};
use crate::fuzz::{self, FuzzCommand};
use crate::generate::{self, ModelsOpts};
use crate::gpu_run::{self, CudaSanitizers, LmOpts, Phases, SuiteOpts};
use crate::package_check;
use crate::package_smoke;
use crate::ptx_sweep::{self, PtxSweepOpts};
use crate::publish;
use crate::scan::{self, ScanArgs};
use crate::submit::{self, SubmitCommand};
use crate::tlc::{self, TlcCommand};
use crate::util;
use crate::verify::bundle::{self, BuildOpts, MaxBytes};
use crate::verify::compact::{self, CompactOpts, DirectHost, ModelSpec};
use crate::verify::conformance::{self, ConformanceOpts, SuiteTarget};
use crate::verify::handoff::{self, AuditFilter, HandoffOpts};
use crate::verify::pcal_parity;
use crate::verify::release_record::{
    self, CommitSha, ComparisonSuite, Expected, GenerateOpts, Label, Policy, UtcTimestamp,
    VerifyOpts, Version,
};
use crate::verify::sanitizers::{self, SanitizerOpts, Sanitizers};
use crate::verify::sany_parity::{self, ParityOpts};
use crate::verify::stress::{self, StressOpts, ThreadList};
use crate::verify::suites::{self, SuiteName};
use crate::verify::sweep::{self, SweepOpts};
use crate::verify::tlc_suite;
use crate::verify::trace_validate::{self, ValidateOpts, Warpspec};
use crate::verify::traces::{self, TraceOpts};
use crate::verify::workflows;

/// Build, generation, verification, TLC, benchmark, scan, fuzzing and submission tasks for
/// warpspec
#[derive(Debug, Parser)]
#[command(name = "cargo xtask", version)]
pub struct Cli {
    /// The checkout to work on (default: the one around the working directory)
    #[arg(long, alias = "repo-root", env = "XTASK_REPO_ROOT", global = true)]
    pub root: Option<PathBuf>,
    #[command(subcommand)]
    pub cmd: Cmd,
}

/// A task group
#[derive(Debug, Subcommand)]
pub enum Cmd {
    /// Check repository files, commits and PR text for internal IDs
    CheckInternalIds(crate::ids::Options),
    /// Check the crate layering, retired modules and legacy compiler mechanisms
    CheckArch,
    /// Collect release evidence or refresh the test inventory
    ReleaseEvidence(crate::verify::release_record::collect::Options),
    /// Compare the CLI with the regression manifest
    CheckSweep {
        warpspec: PathBuf,
        #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
        flags: Vec<String>,
    },
    /// Render the Homebrew formula for a release
    Homebrew { tag: String, sums: Option<PathBuf> },
    /// Regenerate the PlusCal translation fixtures
    PcalRegen {
        #[arg(env = "TLA2TOOLS_JAR")]
        jar: Option<PathBuf>,
    },
    /// Record a PlusCal explode fixture from a copy of a spec
    PcalOracle {
        spec: PathBuf,
        output: PathBuf,
        #[arg(long, env = "TLA2TOOLS_JAR")]
        jar: Option<PathBuf>,
    },
    /// Profile one-worker PaxosCommit checks with `warpspec check` and tla-mc under Callgrind
    ProfilePaxos {
        /// Where the reports go [default: _scratch/paxos-profile]
        #[arg(long)]
        out: Option<PathBuf>,
        /// The warpspec binary, with its symbols kept [default: build this checkout's
        /// target/profiling/warpspec]
        #[arg(long)]
        warpspec: Option<PathBuf>,
    },
    /// The cuda-oxide toolchain and the PTX and host builds
    #[command(subcommand)]
    Build(BuildCmd),
    /// Generator runs over model/gen and the corpus
    #[command(subcommand)]
    Gen(GenCmd),
    /// Checks against TLC on the CPU and the GPU
    #[command(subcommand)]
    Verify(VerifyCmd),
    /// Run reproducible side-by-side conformance gates (`--suite`, `--pstack` and/or
    /// `--tlc-test-model`) comparing warpspec against tools/tla2tools.jar and writing structured
    /// JSON + Markdown reports
    VerifyConformance(VerifyConformanceArgs),
    /// Run, time, profile and collect oracle counts from TLC
    #[command(subcommand)]
    Tlc(TlcCommand),
    /// Benchmark `warpspec check` against a pinned release, or run the engine microbenchmarks
    #[command(subcommand)]
    Bench(BenchCommand),
    /// Scan TLA+ specs and TLC configs for the features a new checker must support
    ScanFeatures(ScanArgs),
    /// Submit CPU tasks and GPU queue jobs through homebased
    #[command(subcommand)]
    Submit(SubmitCommand),
    /// Differential testing against TLC and Apalache with FuzzTLA
    #[command(subcommand)]
    Fuzz(FuzzCommand),
    /// Check that each published crate's `cargo package` tarball builds on its own: publishable
    /// with crates.io's metadata, exact version pins on path dependencies, no includes outside
    /// the crate, and under crates.io's size limit
    PackageCheck {
        /// List each test or example include that reaches outside its package
        #[arg(long)]
        verbose: bool,
    },
    /// Package every published crate, install warpspec from the tarballs alone outside the
    /// checkout, and check a spec with it on the rustc runner
    PackageSmoke {
        /// Work here instead of a fresh temporary directory, which must be outside the checkout
        #[arg(long)]
        work_dir: Option<PathBuf>,
        /// Keep the temporary directory
        #[arg(long)]
        keep: bool,
    },
    /// Run soundness audit shards with one shared pool of workers
    AuditShards(crate::audit_shards::Options),
    /// Print affected soundness audit modules, one per line
    SelectAudit {
        /// Also run both parity suites for generator changes
        #[arg(long)]
        run_parity: bool,
        /// Compare HEAD with this commit or ref
        #[arg(long)]
        base: String,
    },
    /// Print the published crates in the order they go up to crates.io, one
    /// `<name> <version> <manifest>` line each
    PublishOrder,
    /// Publish to crates.io, in publish order, every crate version it does not have yet. Outside
    /// GitHub Actions (`GITHUB_ACTIONS=true`) only `--dry-run` and `--allow-new` run: releases
    /// publish through .github/workflows/release.yml's trusted publishing
    #[command(after_long_help = publish::REGISTRATION_HELP)]
    Publish {
        /// Only say what would be published
        #[arg(long)]
        dry_run: bool,
        /// Publish crates crates.io does not have at all, which needs an account's token. Outside
        /// GitHub Actions it publishes only those: it refuses when any crate crates.io already
        /// has lacks this version
        #[arg(long)]
        allow_new: bool,
    },
}

/// `cargo xtask build`
#[derive(Debug, Subcommand)]
pub enum BuildCmd {
    /// Print the cuda-oxide environment as shell exports (`eval "$(cargo xtask build env)"`)
    Env {
        /// Also report, on stderr, which pieces of the toolchain are missing
        #[arg(long)]
        check: bool,
    },
    /// Install cargo-oxide at the pinned cuda-rust commit under the project CARGO_HOME
    InstallOxide,
    /// Build cargo-oxide's codegen backend into the project CARGO_HOME (no kernels)
    OxideSetup,
    /// Build kernels/ to kernels/ptx/tla_gpu.<ARCH>.ptx plus ptxas -v stats and tool versions
    Ptx {
        /// The arch to build for
        #[arg(default_value = "sm_120")]
        arch: Arch,
    },
    /// Build the sm_120 PTX and the GPU host binary (CPU only: run it as a homebased task
    /// before the GPU job, never inside one)
    Gpu,
}

/// `cargo xtask gen`
#[derive(Debug, Subcommand)]
pub enum GenCmd {
    /// Verify built-in kernel snapshots against their specs and cfgs
    Models {
        /// External warpspec-gen with --inline support, for --out or --check
        #[arg(long)]
        gen_bin: Option<PathBuf>,
        /// The generator's cargo target directory
        #[arg(long, env = "GEN_TARGET")]
        target_dir: Option<PathBuf>,
        /// Export the fixtures or external generator output to a separate directory
        #[arg(long)]
        out: Option<PathBuf>,
        /// With --gen-bin, compare generated files against model/gen in scratch space
        #[arg(long)]
        check: bool,
    },
    /// Run the generator on every corpus model and write results/gen/sweep.tsv
    Sweep {
        /// The warpspec CLI binary
        #[arg(long, env = "SWEEP_GEN")]
        gen_bin: Option<PathBuf>,
        /// The output file (default results/gen/sweep.tsv)
        #[arg(long)]
        out: Option<PathBuf>,
        /// A generator run's limit in seconds
        #[arg(long, default_value_t = 120)]
        timeout: u64,
    },
    /// Emit every exhaustive corpus model and regression fixture the CUDA lowering takes as
    /// direct PTX (warpspec-ptx) and assemble it with ptxas; writes results/gen/ptx-sweep.tsv
    PtxSweep {
        /// The warpspec CLI binary
        #[arg(long, env = "SWEEP_GEN")]
        gen_bin: Option<PathBuf>,
        /// ptxas
        #[arg(
            long,
            env = "WARPSPEC_PTXAS",
            default_value = "/usr/local/cuda/bin/ptxas"
        )]
        ptxas: PathBuf,
        /// The archs to assemble for
        #[arg(
            long,
            value_delimiter = ',',
            default_value = "sm_75,sm_80,sm_89,sm_120"
        )]
        archs: Vec<String>,
        /// The output file (default results/gen/ptx-sweep.tsv)
        #[arg(long)]
        out: Option<PathBuf>,
        /// A generator run's limit in seconds
        #[arg(long, default_value_t = 120)]
        timeout: u64,
    },
}

/// `cargo xtask verify`
#[derive(Debug, Subcommand)]
pub enum VerifyCmd {
    /// Check every corpus model the generator accepts, and the regression fixtures, on the
    /// CPU against TLC; writes results/gen/sweep-check.tsv
    SweepCheck(SweepArgs),
    /// Compare generated CPU counterexample traces, or with --warpspec Metal ones, against
    /// single-worker TLC logs; writes results/gen/trace-check.tsv
    /// (trace-check-metal.tsv)
    Traces(TracesArgs),
    /// Check every counterexample trace and liveness lasso `warpspec check --json` prints
    /// against TLC as an independent oracle; writes results/gen/trace-validate.tsv
    ValidateTraces(ValidateTracesArgs),
    /// Compare the warpspec-syntax front end with SANY on every TLA+ module in the repo;
    /// writes results/syntax/sany-parity.tsv
    SanyParity(SanyParityArgs),
    /// Translate every PlusCal algorithm in the repo with warpspec-pcal and with pcal.trans
    /// and compare the modules and .cfg files byte for byte (with --sany and --tlc, also what
    /// SANY and TLC make of both); writes results/pcal/parity.tsv
    PcalParity(PcalParityArgs),
    /// Check every model of TLC's own test suite (tlaplus/tlaplus test-model) with TLC and
    /// with warpspec and compare them; writes results/tlc-suite/tlc-suite.tsv and gates on
    /// results/tlc-suite/baseline.tsv
    TlcSuite(TlcSuiteArgs),
    /// Check the compact visited set against the 8-byte table
    Compact {
        /// Run gen-gpu-bfs instead of gen-cpu-bfs
        #[arg(long)]
        gpu: bool,
        /// Use at least 2^28 buckets, the big runs' fixed 40-bit layout
        #[arg(long)]
        wide: bool,
        /// The target load
        #[arg(long, default_value_t = 0.9)]
        load: f64,
        /// The host binary
        host: PathBuf,
        /// Models as NAME[:SLOTS[:FRONTIER]]
        #[arg(required = true)]
        models: Vec<ModelSpec>,
    },
    /// Build the sharded GPU verification bundle (CPU only)
    GpuBuild(GpuBuildArgs),
    /// Run an unpacked bundle on the GPU box: every corpus model, then the regression phases
    GpuRun {
        /// The unpacked bundle (default: the directory holding this binary)
        #[arg(long)]
        bundle: Option<PathBuf>,
    },
    /// Run the bundle on one Modal L40S
    GpuModal {
        /// The bundle archive (default ~/.cache/tla-gpu/gpu-verify.tgz)
        #[arg(long, env = "GPU_VERIFY_BUNDLE")]
        bundle: Option<PathBuf>,
        /// Where the results go (default results/gpu/modal-l40s)
        #[arg(long)]
        out: Option<PathBuf>,
        /// compute-sanitizer tools the bundle's regression gates run the host under:
        /// memcheck,racecheck,synccheck, or initcheck where the list names it
        #[arg(long, env = "GPU_SANITIZERS", default_value_t = CudaSanitizers::default())]
        sanitizers: CudaSanitizers,
    },
    /// One GPU-queue job of benchmark and regression phases
    GpuSuite(SuiteArgs),
    /// The chaos-sizing and metamorphic suites at full depth on the CPU: larger models,
    /// every spill budget, a thread list and repeats
    Stress(StressArgs),
    /// The host's unit, chaos and spill tests under AddressSanitizer and ThreadSanitizer
    /// (needs a nightly toolchain with rust-src)
    Sanitizers(SanitizerArgs),
    /// Generate or verify the release record that binds a candidate commit and version to its
    /// archives, workflow runs, soundness-audit shards, TLC comparisons and hardware checks
    #[command(subcommand)]
    ReleaseRecord(ReleaseRecordCmd),
    /// Run the checks a change needs before handoff: each touched package's full unit
    /// suite, fmt, clippy, the internal-id scan, the workflow structure check and any
    /// soundness_audit filters, then print the commit, tree and per-step results; a test
    /// command that executes no test fails
    Handoff(HandoffArgs),
    /// Check every .github/workflows file for rules actionlint cannot see: a job that runs
    /// cargo installs a Rust toolchain in an earlier step, and remote actions pin a commit SHA
    Workflows,
}

/// `cargo xtask verify handoff`
#[derive(Debug, Args)]
pub struct HandoffArgs {
    /// The revision the change is measured from (default: origin/master if it exists, else
    /// HEAD~1)
    #[arg(long)]
    pub base: Option<String>,
    /// A soundness_audit test filter to run, such as a module name; repeatable. A filter
    /// that runs no test fails the handoff
    #[arg(long = "audit", value_name = "FILTER")]
    pub audits: Vec<AuditFilter>,
    /// Print the plan, with every command, without running any of them
    #[arg(long)]
    pub dry_run: bool,
    /// Accept uncommitted and untracked changes, and check them along with base...HEAD
    #[arg(long)]
    pub allow_dirty: bool,
    /// Also run clippy on crates/host when it changed (outside the workspace lint, with
    /// known lints)
    #[arg(long)]
    pub clippy_host: bool,
    /// CARGO_BUILD_JOBS for every cargo command (default: inherited)
    #[arg(long)]
    pub jobs: Option<std::num::NonZeroU32>,
}

/// `cargo xtask verify release-record`
#[derive(Debug, Subcommand)]
pub enum ReleaseRecordCmd {
    /// Write a record from an evidence file and the archives on disk, hashing their bytes, then
    /// verify it; exits nonzero when it would be rejected
    Generate(ReleaseRecordGenerateArgs),
    /// Check the record against the release, including all five platform archive names and
    /// all six audit shards. Exit nonzero and list every violation on rejection
    Verify(ReleaseRecordVerifyArgs),
}

/// What a release record must show beyond the release gate's defaults; each flag only adds to
/// what is required
#[derive(Debug, Args)]
pub struct ReleaseRecordPolicyArgs {
    /// Full commit SHA of the preceding release tag
    #[arg(long)]
    pub previous_commit: CommitSha,
    /// Also require a successful run of this workflow (by its `name:`) on the commit; CI,
    /// Soundness audit and FuzzTLA stock matrix are always required. Repeatable
    #[arg(long = "require-workflow", value_name = "NAME")]
    pub require_workflows: Vec<Label>,
    /// Raise the built-in minimum for SUITE to N comparisons:
    /// tlc_suite, fuzz_diff, fuzztla or cross_product. Repeatable
    #[arg(long = "min-compared", value_name = "SUITE=N")]
    pub min_compared: Vec<MinCompared>,
    /// Write the verdict and violations to a separate JSON file outside the archives directory
    #[arg(long)]
    pub report: Option<PathBuf>,
}

impl ReleaseRecordPolicyArgs {
    fn policy(&self) -> Policy {
        let mut policy = Policy::release();
        for name in &self.require_workflows {
            policy.require_workflow(name.clone());
        }
        for m in &self.min_compared {
            policy.raise_min_compared(m.suite, m.min);
        }
        policy
    }
}

/// `SUITE=N` for `--min-compared`
#[derive(Clone, Copy, Debug)]
pub struct MinCompared {
    pub suite: ComparisonSuite,
    pub min: NonZeroU64,
}

impl FromStr for MinCompared {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, String> {
        let (suite, n) = text
            .split_once('=')
            .ok_or_else(|| format!("expected SUITE=N, not {text:?}"))?;
        let min = n
            .parse()
            .map_err(|_| format!("expected a positive count after {suite}=, not {n:?}"))?;
        Ok(Self {
            suite: suite.parse()?,
            min,
        })
    }
}

/// `cargo xtask verify release-record generate`
#[derive(Debug, Args)]
pub struct ReleaseRecordGenerateArgs {
    /// The release version, without the tag's leading v
    #[arg(long)]
    pub version: Version,
    /// The full SHA of the release commit
    #[arg(long)]
    pub commit: CommitSha,
    /// JSON with tlc_version, workflows, soundness_audit, summaries and
    /// hardware_checks
    #[arg(long)]
    pub evidence: PathBuf,
    /// All five release archives, with SHA256SUMS.txt and each archive's .sha256 when present
    #[arg(long)]
    pub archives_dir: PathBuf,
    /// Write the record to a separate file outside the archives directory
    #[arg(long)]
    pub out: PathBuf,
    /// Record this time (YYYY-MM-DDTHH:MM:SSZ) instead of now
    #[arg(long)]
    pub created_at: Option<UtcTimestamp>,
    #[command(flatten)]
    pub policy: ReleaseRecordPolicyArgs,
}

/// `cargo xtask verify release-record verify`
#[derive(Debug, Args)]
pub struct ReleaseRecordVerifyArgs {
    /// The record to check
    pub record: PathBuf,
    /// The release version the record must name, without the tag's leading v
    #[arg(long)]
    pub version: Version,
    /// The full SHA of the commit the record, its workflow runs and hardware checks must name
    #[arg(long)]
    pub commit: CommitSha,
    /// Re-hash the archives here and check them, SHA256SUMS.txt and each .sha256 against the
    /// record; without it the archive bytes are not checked
    #[arg(long)]
    pub archives_dir: Option<PathBuf>,
    #[command(flatten)]
    pub policy: ReleaseRecordPolicyArgs,
}

/// `cargo xtask verify stress`
#[derive(Debug, Args)]
pub struct StressArgs {
    /// Runs of each configuration, so a race that loses one run in a few shows
    #[arg(long, env = "WARPSPEC_STRESS_REPS", default_value = "3")]
    pub reps: std::num::NonZeroUsize,
    /// Comma-separated thread counts each configuration runs at (default: 1, 4 and every
    /// core, at least 8)
    #[arg(long, env = "WARPSPEC_STRESS_THREADS")]
    pub threads: Option<ThreadList>,
}

/// `cargo xtask verify sanitizers`
#[derive(Debug, Args)]
pub struct SanitizerArgs {
    /// Comma-separated sanitizers: address,thread
    #[arg(long, default_value_t = Sanitizers::default())]
    pub sanitizers: Sanitizers,
    /// The nightly toolchain to build with
    #[arg(long, env = "SANITIZER_TOOLCHAIN", default_value = "nightly")]
    pub toolchain: String,
    /// Where each sanitizer's build goes, as sanitize-<name> under it (default
    /// $CARGO_TARGET_DIR, else host/target)
    #[arg(long)]
    pub target_dir: Option<PathBuf>,
    /// Comma-separated thread counts the chaos suite runs at; instrumented runs are slow,
    /// so the default stays small
    #[arg(long, default_value = "1,4,8")]
    pub threads: ThreadList,
}

/// `cargo xtask verify sweep-check`
#[derive(Debug, Args)]
pub struct SweepArgs {
    /// Check these comma-separated cfg paths instead
    #[arg(long, env = "SWEEP_CFGS", value_delimiter = ',')]
    pub cfgs: Option<Vec<String>>,
    /// The warpspec CLI binary
    #[arg(long, env = "SWEEP_GEN")]
    pub gen_bin: Option<PathBuf>,
    /// The prefix of the per-slot cargo target directories
    #[arg(long, env = "SWEEP_TARGET")]
    pub target: Option<PathBuf>,
    /// Threads each checker run gets
    #[arg(long, env = "SWEEP_THREADS", default_value_t = 4)]
    pub threads: u32,
    /// Models built into one host binary
    #[arg(long, env = "SWEEP_BATCH", default_value_t = 4)]
    pub batch: usize,
    /// Batches built and run at once
    #[arg(long, env = "SWEEP_JOBS", default_value_t = 4)]
    pub jobs: usize,
    /// A checker run's limit in seconds
    #[arg(long, env = "SWEEP_TIMEOUT", default_value_t = 600)]
    pub timeout: u64,
    /// A batch build's limit in seconds
    #[arg(long, env = "SWEEP_BUILD_TIMEOUT", default_value_t = 2400)]
    pub build_timeout: u64,
    /// The output file (default results/gen/sweep-check.tsv, or sweep-check-spill.tsv with
    /// --spill)
    #[arg(long, env = "SWEEP_TSV")]
    pub tsv: Option<PathBuf>,
    /// Run each liveness model with this `--liveness-engine` instead of the host's default
    #[arg(long, value_enum, env = "SWEEP_LIVENESS_ENGINE")]
    pub liveness_engine: Option<sweep::LiveEngine>,
    /// Force the spill tier on every model, safety only: a compact set of this many buckets,
    /// a 2^14-slot level table and 1 MiB of host memory, past which runs and frontier chunks
    /// go to files under model/sweep/spill
    #[arg(long, env = "SWEEP_SPILL", value_name = "BUCKETS")]
    pub spill: Option<u64>,
    /// Force the auto-sized table to spill partway: the memory each run's table and frontier
    /// may take (`gen-cpu-bfs --auto-ram`, such as 1M), past which it moves to the compact set
    /// and spills to files under model/sweep/spill
    #[arg(
        long,
        env = "SWEEP_AUTO_RAM",
        value_name = "BYTES",
        conflicts_with = "spill"
    )]
    pub auto_ram: Option<String>,
}

/// `cargo xtask verify traces`
#[derive(Debug, Args)]
pub struct TracesArgs {
    /// Check these comma-separated cfg paths instead of every cfg with a counterexample log
    #[arg(long, env = "TRACE_CFGS", value_delimiter = ',')]
    pub cfgs: Option<Vec<String>>,
    /// The output file (default results/gen/trace-check.tsv, or trace-check-metal.tsv with
    /// --warpspec)
    #[arg(long, env = "TRACE_TSV")]
    pub tsv: Option<PathBuf>,
    /// Per-model timeout in seconds
    #[arg(long, default_value_t = 600)]
    pub timeout: u64,
    /// Trace each cfg with this `warpspec` binary on the Metal backend (`warpspec check
    /// --gpu --json`), which reconstructs the trace on the GPU, instead of the sweep's CPU
    /// host binaries
    #[arg(long, value_name = "WARPSPEC")]
    pub warpspec: Option<PathBuf>,
}

/// `cargo xtask verify validate-traces`
#[derive(Debug, Args)]
pub struct ValidateTracesArgs {
    /// Validate these comma-separated cfg paths instead of the regression fixtures TLC
    /// fails and every fuzz campaign's regression candidates
    #[arg(long, value_delimiter = ',')]
    pub cfgs: Option<Vec<String>>,
    /// Validate these saved `warpspec check --json` reports instead of running warpspec; each
    /// report's `spec` and `cfg` fields name its model
    #[arg(long, conflicts_with = "cfgs")]
    pub report: Vec<PathBuf>,
    /// The warpspec binary (default:
    /// $CARGO_TARGET_DIR/release/warpspec, else target/release/warpspec)
    #[arg(long, env = "WARPSPEC_BIN")]
    pub warpspec: Option<PathBuf>,
    /// warpspec's cache directory (default: its own)
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// The directory holding tla2tools.jar (default: tools/, or the main checkout's from a
    /// linked worktree)
    #[arg(long, env = "TRACE_VALIDATE_TOOLS")]
    pub tools: Option<PathBuf>,
    /// Cases validated at once
    #[arg(long, default_value_t = 4)]
    pub jobs: usize,
    /// One warpspec check's limit in seconds, runner build included
    #[arg(long, default_value_t = 600)]
    pub timeout: u64,
    /// One TLC run's limit in seconds
    #[arg(long, default_value_t = 300)]
    pub tlc_timeout: u64,
    /// The output file (default results/gen/trace-validate.tsv; none with --report)
    #[arg(long)]
    pub tsv: Option<PathBuf>,
}

/// `cargo xtask verify pcal-parity`
#[derive(Debug, Args)]
pub struct PcalParityArgs {
    /// Also search this directory, such as the TLA+ tools' test-model/pcal (repeatable)
    #[arg(long)]
    pub extra: Vec<PathBuf>,
    /// Keep only modules whose path contains one of these
    #[arg(long)]
    pub only: Vec<String>,
    /// The directory holding tla2tools.jar (default: tools/, or the main checkout's from a
    /// linked worktree)
    #[arg(long, env = "PCAL_PARITY_TOOLS")]
    pub tools: Option<PathBuf>,
    /// Modules compared at once
    #[arg(long, default_value_t = 4)]
    pub jobs: usize,
    /// Parse both translations with SANY
    #[arg(long)]
    pub sany: bool,
    /// Model-check both translations with TLC, using the .cfg each translator wrote
    #[arg(long)]
    pub tlc: bool,
    /// One TLC run's limit in seconds
    #[arg(long, default_value_t = 60)]
    pub tlc_timeout: u64,
    /// Rerun pcal.trans even where target/pcal-oracle-cache has a result
    #[arg(long)]
    pub no_cache: bool,
    /// Exit 0 even when a module has no byte parity
    #[arg(long)]
    pub no_fail: bool,
    /// The output file (default results/pcal/parity.tsv)
    #[arg(long)]
    pub tsv: Option<PathBuf>,
    /// Also write the SHA-256 manifest of pcal.trans's output for the corpus modules that
    /// pcal/tests/corpus.rs checks without Java (pcal/tests/corpus-oracle.tsv)
    #[arg(long)]
    pub manifest: Option<PathBuf>,
}

/// `cargo xtask verify sany-parity`
#[derive(Debug, Args)]
pub struct SanyParityArgs {
    /// Keep only modules whose repo-relative path contains one of these
    #[arg(long)]
    pub only: Vec<String>,
    /// SANY runs at once
    #[arg(long, default_value_t = 12)]
    pub jobs: usize,
    /// Rerun SANY even where target/sany-cache has a result
    #[arg(long)]
    pub no_cache: bool,
    /// Exit 0 even when unlisted mismatches remain
    #[arg(long)]
    pub no_fail: bool,
    /// Per-JVM timeout in seconds
    #[arg(long, default_value_t = 60)]
    pub timeout: u64,
    /// The output file (default results/syntax/sany-parity.tsv)
    #[arg(long)]
    pub tsv: Option<PathBuf>,
    /// Check these modules instead of sweeping the repo
    pub files: Vec<PathBuf>,
}

/// `cargo xtask verify-conformance`
#[derive(Debug, Args)]
pub struct VerifyConformanceArgs {
    /// CPU comparison to run directly against TLC
    #[arg(long, value_enum, default_value = "auto-cold")]
    pub backend: conformance::Backend,
    /// Run these suites, each fetched at its pinned upstream revision; repeatable
    #[arg(long, value_enum)]
    pub suite: Vec<SuiteName>,
    /// Run the `pstack` statechart corpus (default: `_scratch/pstack/skills/statechart/scripts/test/corpus`)
    #[arg(long)]
    pub pstack: bool,
    /// Override the `pstack` checkout or statechart corpus directory (implies `--pstack`)
    #[arg(long, value_name = "DIR")]
    pub pstack_dir: Option<PathBuf>,
    /// Run TLC's `test-model` conformance suite at `<DIR>`
    #[arg(long, value_name = "DIR")]
    pub tlc_test_model: Option<PathBuf>,
    /// Fetch pinned `tlaplus/tlaplus` `test-model` into `third_party/tlaplus` and include it
    #[arg(long, conflicts_with = "tlc_test_model")]
    pub fetch_tlc_test_model: bool,
    /// The warpspec binary (default: `$CARGO_TARGET_DIR/release/warpspec`, else `target/release/warpspec`)
    #[arg(long, env = "WARPSPEC_BIN")]
    pub warpspec: Option<PathBuf>,
    /// warpspec's cache directory (default: its own)
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// Directory holding `tla2tools.jar` (default: `tools/`, or the main checkout's from a linked worktree)
    #[arg(long)]
    pub tools: Option<PathBuf>,
    /// Models checked concurrently
    #[arg(long, default_value_t = 4)]
    pub jobs: usize,
    /// warpspec CPU threads per model
    #[arg(long, default_value_t = 1)]
    pub threads: usize,
    /// Per-model timeout in seconds for each checker
    #[arg(long, default_value_t = 120)]
    pub timeout: u64,
    /// Keep only models whose name contains one of these substrings
    #[arg(long)]
    pub only: Vec<String>,
    /// Run TLC again and refresh the shared oracle cache
    #[arg(long)]
    pub no_cache: bool,
    /// Directory where `summary.json`, `report.md`, and `models.tsv` are written (default: `results/conformance`)
    #[arg(long)]
    pub out_dir: Option<PathBuf>,
    /// Explicit path for the JSON summary (default: `<out-dir>/summary.json`)
    #[arg(long)]
    pub json: Option<PathBuf>,
    /// Explicit path for the Markdown report (default: `<out-dir>/report.md`)
    #[arg(long)]
    pub markdown: Option<PathBuf>,
    /// Exit 0 even if mismatches or harness errors are found
    #[arg(long)]
    pub no_fail: bool,
}

/// `cargo xtask verify tlc-suite`
#[derive(Debug, Args)]
pub struct TlcSuiteArgs {
    /// CPU backend to compare with TLC
    #[arg(long, value_enum, default_value = "auto-cold")]
    pub backend: tlc_suite::Backend,
    /// TLC's test-model directory (default: third_party/tlaplus's, or the main checkout's
    /// from a linked worktree)
    #[arg(long, env = "TLC_TEST_MODEL")]
    pub test_model: Option<PathBuf>,
    /// Check tlaplus/tlaplus out at the pinned revision into third_party/tlaplus first,
    /// only its test-model directory, unless it is there already
    #[arg(long, conflicts_with = "test_model")]
    pub fetch: bool,
    /// The warpspec binary (default:
    /// $CARGO_TARGET_DIR/release/warpspec, else target/release/warpspec)
    #[arg(long, env = "WARPSPEC_BIN")]
    pub warpspec: Option<PathBuf>,
    /// warpspec's cache directory (default: its own)
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// The directory holding tla2tools.jar (default: tools/, or the main checkout's from a
    /// linked worktree)
    #[arg(long)]
    pub tools: Option<PathBuf>,
    /// Models checked at once, each by TLC (one worker) and then warpspec
    #[arg(long, default_value_t = 2)]
    pub jobs: usize,
    /// warpspec's CPU threads on each model
    #[arg(long, default_value_t = 1)]
    pub threads: usize,
    /// One checker's limit on one model, in seconds
    #[arg(long, default_value_t = 120)]
    pub timeout: u64,
    /// Keep only models whose name (the cfg's path under test-model) contains one of these
    #[arg(long)]
    pub only: Vec<String>,
    /// Rerun TLC even where target/tlc-suite-cache has its result
    #[arg(long)]
    pub no_cache: bool,
    /// Where TLC's oracle results are cached (default target/tlc-suite-cache)
    #[arg(long, env = "TLC_SUITE_CACHE")]
    pub tlc_cache: Option<PathBuf>,
    /// Rewrite the baseline from this run instead of gating on it
    #[arg(long)]
    pub update_baseline: bool,
    /// The output file (default results/tlc-suite/tlc-suite.tsv)
    #[arg(long)]
    pub tsv: Option<PathBuf>,
    /// The baseline (default results/tlc-suite/baseline.tsv)
    #[arg(long)]
    pub baseline: Option<PathBuf>,
}

/// `cargo xtask verify gpu-build`
#[derive(Debug, Args)]
pub struct GpuBuildArgs {
    /// The bundle directory; gpu-verify.tgz goes next to it (default ~/.cache/tla-gpu/gpu-verify)
    #[arg(long, env = "GPU_VERIFY_OUT")]
    pub out: Option<PathBuf>,
    /// The PTX arch; sm_89 also runs on an L40S, an H100 or a 5090
    #[arg(long, env = "GPU_VERIFY_ARCH", default_value = "sm_120")]
    pub arch: Arch,
    /// Skip models whose generated Rust is larger than this many bytes, or `unlimited`
    #[arg(long, env = "GPU_VERIFY_MAX_BYTES", default_value_t = MaxBytes::default())]
    pub max_bytes: MaxBytes,
    /// The most generated Rust one PTX shard compiles
    #[arg(long, default_value_t = 4_000_000)]
    pub shard_max_bytes: u64,
    /// PTX shards built at once, beside the base PTX and host build
    #[arg(long, default_value_t = 4)]
    pub jobs: usize,
    /// The generator's cargo target directory
    #[arg(long, env = "GEN_TARGET")]
    pub gen_target: Option<PathBuf>,
}

/// `cargo xtask verify gpu-suite`
#[derive(Debug, Args)]
pub struct SuiteArgs {
    /// The results directory's name under results/gpu
    pub tag: String,
    /// Comma-separated phases: check,bench,size,sizeprobe,n5,ncu,fp,hostfp,pciediag,pcie,
    /// lmcheck,lmbench,lmbig,lmncu,compact,gencheck,genbench,genbig,sizetest,kvs,sym,genncu,genpc,spill,
    /// genlive
    #[arg(default_value = "check,bench,fp")]
    pub phases: Phases,
    /// The host binary (default ~/.cache/tla-gpu/target-host-gpu/release/warpspec-host)
    #[arg(long, env = "TLAGPU_BIN")]
    pub bin: Option<PathBuf>,
    /// Run only the dry pass; GPU_RUN_DRY=1 does the same
    #[arg(long)]
    pub dry_only: bool,
    /// lmbig's --slots
    #[arg(long, env = "LM_SLOTS", default_value_t = LmOpts::default().slots)]
    pub lm_slots: u64,
    /// lmbig's --frontier
    #[arg(long, env = "LM_FRONTIER", default_value_t = LmOpts::default().frontier)]
    pub lm_frontier: u64,
    /// lmncu's ncu --launch-skip
    #[arg(long, env = "LM_NCU_SKIP", default_value_t = LmOpts::default().ncu_skip)]
    pub lm_ncu_skip: u64,
    /// compute-sanitizer tools each sanitizer gate runs the host under:
    /// memcheck,racecheck,synccheck, or initcheck where the list names it
    #[arg(long, env = "GPU_SANITIZERS", default_value_t = CudaSanitizers::default())]
    pub sanitizers: CudaSanitizers,
}

fn code(ok: bool) -> ExitCode {
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Runs a parsed command line
pub fn run(cli: Cli) -> Result<ExitCode> {
    // gpu-run inside an unpacked bundle has no checkout around it
    if let Cmd::Verify(VerifyCmd::GpuRun { bundle }) = &cli.cmd {
        let bundle = match bundle {
            Some(b) => b.clone(),
            None => std::env::current_exe()?
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_default(),
        };
        return Ok(code(bundle::gpu_run(&bundle)?));
    }

    // a release record names its own files and is checked where the release assets are
    if let Cmd::Verify(VerifyCmd::ReleaseRecord(cmd)) = &cli.cmd {
        let accepted = match cmd {
            ReleaseRecordCmd::Generate(a) => release_record::generate(&GenerateOpts {
                expected: Expected {
                    previous: a.policy.previous_commit.clone(),
                    commit: a.commit.clone(),
                    version: a.version.clone(),
                },
                evidence: a.evidence.clone(),
                archives_dir: a.archives_dir.clone(),
                out: a.out.clone(),
                created_at: a.created_at.clone(),
                policy: a.policy.policy(),
                report: a.policy.report.clone(),
            })?,
            ReleaseRecordCmd::Verify(a) => release_record::verify_file(&VerifyOpts {
                record: a.record.clone(),
                expected: Expected {
                    previous: a.policy.previous_commit.clone(),
                    commit: a.commit.clone(),
                    version: a.version.clone(),
                },
                archives_dir: a.archives_dir.clone(),
                policy: a.policy.policy(),
                report: a.policy.report.clone(),
            })?,
        };
        return Ok(code(accepted));
    }

    // scan-features resolves its own paths and needs no repository root
    if let Cmd::ScanFeatures(args) = cli.cmd {
        scan::run(args)?;
        return Ok(ExitCode::SUCCESS);
    }

    // a non-empty root override wins; an empty XTASK_REPO_ROOT means the default checkout
    let root_arg = cli.root.filter(|p| !p.as_os_str().is_empty());

    // FuzzTLA runs the adapter from a copy inside its corpus, with no checkout around it
    if let Cmd::Fuzz(command) = cli.cmd {
        let root = match command {
            FuzzCommand::Adapter(_)
            | FuzzCommand::Setup(_)
            | FuzzCommand::MatrixPlan(_)
            | FuzzCommand::MatrixShard(_)
            | FuzzCommand::MatrixAggregate(_) => None,
            _ => Some(util::repo_root(root_arg.as_deref())?),
        };
        return fuzz::run(root.as_deref(), command);
    }
    let root = util::repo_root(root_arg.as_deref())?;
    let cache = util::cache_dir()?;
    match cli.cmd {
        Cmd::CheckInternalIds(opts) => return crate::ids::run(&root, opts),
        Cmd::CheckArch => return crate::arch::run(&root),
        Cmd::ReleaseEvidence(opts) => release_record::collect::run(&root, opts)?,
        Cmd::CheckSweep { warpspec, flags } => crate::check_sweep::run(&root, &warpspec, &flags)?,
        Cmd::Homebrew { tag, sums } => crate::maintenance::homebrew(&root, &tag, sums.as_deref())?,
        Cmd::PcalRegen { jar } => crate::maintenance::regen(&root, jar)?,
        Cmd::PcalOracle { spec, output, jar } => {
            crate::maintenance::oracle(&root, &spec, &output, jar)?
        }
        Cmd::ProfilePaxos { out, warpspec } => crate::profile::run(&root, out, warpspec)?,
        Cmd::ScanFeatures(_) | Cmd::Fuzz(_) => unreachable!("handled before the root is needed"),
        Cmd::PackageCheck { verbose } => return Ok(code(package_check::run(&root, verbose)?)),
        Cmd::PackageSmoke { work_dir, keep } => package_smoke::run(&root, work_dir, keep)?,
        Cmd::AuditShards(opts) => return Ok(code(crate::audit_shards::run(&root, opts)?)),
        Cmd::SelectAudit { base, run_parity } => crate::audit::run(&root, &base, run_parity)?,
        Cmd::PublishOrder => publish::print_order(&root)?,
        Cmd::Publish { dry_run, allow_new } => {
            let mode = if dry_run {
                publish::Mode::DryRun
            } else {
                publish::Mode::Publish
            };
            let new = if allow_new {
                publish::NewCrates::Create
            } else {
                publish::NewCrates::Refuse
            };
            publish::publish(&root, publish::Runner::from_env(), mode, new)?
        }
        Cmd::VerifyConformance(a) => {
            let mut names: BTreeSet<SuiteName> = a.suite.iter().copied().collect();
            if a.pstack || a.pstack_dir.is_some() {
                names.insert(SuiteName::Pstack);
            }
            if a.fetch_tlc_test_model {
                names.insert(SuiteName::TlcTestModel);
            }
            let mut suites = Vec::new();
            if let Some(dir) = &a.tlc_test_model {
                names.remove(&SuiteName::TlcTestModel);
                let tm_root = conformance::resolve_test_model_dir(dir)?;
                suites.push(SuiteTarget::discover("tlc-test-model", tm_root)?);
            }
            for name in names {
                suites.push(suites::prepare(&root, name, a.pstack_dir.as_deref())?);
            }
            let tools = trace_validate::tools_dir(&root, a.tools)?;
            let out_dir = match a.out_dir {
                Some(d) => util::absolute(&d)?,
                None => root.join("results/conformance"),
            };
            let json_out = match a.json {
                Some(p) => util::absolute(&p)?,
                None => out_dir.join("summary.json"),
            };
            let markdown_out = match a.markdown {
                Some(p) => util::absolute(&p)?,
                None => out_dir.join("report.md"),
            };
            let cm = util::community_modules(&root);
            let opts = ConformanceOpts {
                backend: a.backend,
                suites,
                jar: tools.join("tla2tools.jar"),
                community_modules_dir: cm.is_dir().then_some(cm),
                warpspec: trace_validate::warpspec_bin(&root, a.warpspec)?,
                cache_dir: a.cache_dir.map(|d| util::absolute(&d)).transpose()?,
                jobs: a.jobs,
                threads: a.threads,
                timeout: Duration::from_secs(a.timeout),
                only: a.only,
                no_cache: a.no_cache,
                out_dir,
                json_out,
                markdown_out,
            };
            let report = conformance::run(&opts)?;
            return Ok(code(a.no_fail || report.passed));
        }
        Cmd::Tlc(command) => {
            let repo = RepoRoot::resolve(Some(root))?;
            tlc::run(&repo, command)?;
        }
        Cmd::Bench(command) => {
            let repo = RepoRoot::resolve(Some(root))?;
            bench::run(&repo, command)?;
        }
        Cmd::Submit(command) => {
            let repo = RepoRoot::resolve(Some(root))?;
            submit::run(&repo, command)?;
        }
        Cmd::Build(b) => match b {
            BuildCmd::Env { check } => return Ok(code(build::env(&root, check)?)),
            BuildCmd::InstallOxide => build::install_oxide(&root)?,
            BuildCmd::OxideSetup => build::oxide_setup(&root)?,
            BuildCmd::Ptx { arch } => build::ptx(&root, &arch)?,
            BuildCmd::Gpu => build::gpu(&root)?,
        },
        Cmd::Gen(g) => match g {
            GenCmd::Models {
                gen_bin,
                target_dir,
                out,
                check,
            } => {
                let opts = ModelsOpts {
                    gen_bin,
                    target: target_dir.unwrap_or(cache.join("target-gen")),
                    out,
                    check,
                };
                return Ok(code(generate::models(&root, &opts)?));
            }
            GenCmd::Sweep {
                gen_bin,
                out,
                timeout,
            } => {
                let gen_bin = match gen_bin {
                    Some(g) => g,
                    None => util::default_gen_bin()?,
                };
                generate::sweep(
                    &root,
                    &gen_bin,
                    &out.unwrap_or(root.join("results/gen/sweep.tsv")),
                    Duration::from_secs(timeout),
                )?;
            }
            GenCmd::PtxSweep {
                gen_bin,
                ptxas,
                archs,
                out,
                timeout,
            } => {
                let opts = PtxSweepOpts {
                    gen_bin: util::absolute(&match gen_bin {
                        Some(g) => g,
                        None => util::default_gen_bin()?,
                    })?,
                    ptxas,
                    archs,
                    timeout: Duration::from_secs(timeout),
                    tsv: out.unwrap_or(root.join("results/gen/ptx-sweep.tsv")),
                    work: cache.join("ptx-sweep"),
                };
                return Ok(code(ptx_sweep::ptx_sweep(&root, &opts)?));
            }
        },
        Cmd::Verify(v) => match v {
            VerifyCmd::SweepCheck(a) => {
                let opts = SweepOpts {
                    gen_bin: util::absolute(&match a.gen_bin {
                        Some(g) => g,
                        None => util::default_gen_bin()?,
                    })?,
                    target_prefix: a.target.unwrap_or(cache.join("target-host-sweep")),
                    threads: a.threads,
                    batch: a.batch,
                    jobs: a.jobs,
                    timeout: Duration::from_secs(a.timeout),
                    build_timeout: Duration::from_secs(a.build_timeout),
                    tsv: a.tsv.unwrap_or(root.join(if a.spill.is_some() {
                        "results/gen/sweep-check-spill.tsv"
                    } else if a.auto_ram.is_some() {
                        "results/gen/sweep-check-autospill.tsv"
                    } else {
                        "results/gen/sweep-check.tsv"
                    })),
                    cfgs: a.cfgs.filter(|c| c.iter().any(|s| !s.is_empty())),
                    liveness_engine: a.liveness_engine,
                    spill: a.spill,
                    auto_ram: a.auto_ram,
                };
                sweep::sweep_check(&root, &opts)?;
            }
            VerifyCmd::PcalParity(a) => {
                let opts = pcal_parity::PcalParityOpts {
                    extra: a.extra,
                    only: a.only,
                    tools: trace_validate::tools_dir(&root, a.tools)?,
                    jobs: a.jobs,
                    sany: a.sany,
                    tlc: a.tlc,
                    tlc_timeout: Duration::from_secs(a.tlc_timeout),
                    no_cache: a.no_cache,
                    tsv: a.tsv.unwrap_or(root.join("results/pcal/parity.tsv")),
                    manifest: a.manifest,
                };
                let rows = pcal_parity::pcal_parity(&root, &opts)?;
                return Ok(code(a.no_fail || !rows.iter().any(|r| r.is_failure())));
            }
            VerifyCmd::SanyParity(a) => {
                let opts = ParityOpts {
                    files: a.files,
                    only: a.only,
                    jobs: a.jobs,
                    no_cache: a.no_cache,
                    timeout: Duration::from_secs(a.timeout),
                    tsv: a.tsv.unwrap_or(root.join("results/syntax/sany-parity.tsv")),
                };
                let rows = sany_parity::sany_parity(&root, &opts)?;
                return Ok(code(a.no_fail || !rows.iter().any(|r| r.is_failure())));
            }
            VerifyCmd::TlcSuite(a) => {
                let test_model = match (a.fetch, a.test_model) {
                    (true, _) => tlc_suite::fetch(&root)?,
                    (false, Some(d)) => util::absolute(&d)?,
                    (false, None) => tlc_suite::default_test_model(&root),
                };
                let tools = util::absolute(&trace_validate::tools_dir(&root, a.tools)?)?;
                let tlc_cache = a
                    .tlc_cache
                    .map(|d| util::absolute(&d))
                    .transpose()?
                    .unwrap_or_else(|| root.join("target/tlc-suite-cache"));
                let opts = tlc_suite::SuiteOpts {
                    backend: a.backend,
                    test_model,
                    jar: tools.join("tla2tools.jar"),
                    warpspec: trace_validate::warpspec_bin(&root, a.warpspec)?,
                    cache_dir: a.cache_dir.map(|d| util::absolute(&d)).transpose()?,
                    jobs: a.jobs,
                    threads: a.threads,
                    timeout: Duration::from_secs(a.timeout),
                    only: a.only,
                    no_cache: a.no_cache,
                    tlc_cache,
                    tsv: a
                        .tsv
                        .unwrap_or(root.join("results/tlc-suite/tlc-suite.tsv")),
                    baseline: a
                        .baseline
                        .unwrap_or(root.join("results/tlc-suite/baseline.tsv")),
                    update_baseline: a.update_baseline,
                };
                return Ok(code(tlc_suite::tlc_suite(&opts)?));
            }
            VerifyCmd::Traces(a) => {
                let file = if a.warpspec.is_some() {
                    "results/gen/trace-check-metal.tsv"
                } else {
                    "results/gen/trace-check.tsv"
                };
                let opts = TraceOpts {
                    cfgs: a.cfgs.filter(|c| c.iter().any(|s| !s.is_empty())),
                    tsv: a.tsv.unwrap_or(root.join(file)),
                    timeout: Duration::from_secs(a.timeout),
                    metal: a.warpspec,
                };
                return Ok(code(traces::trace_check(&root, &opts)?));
            }
            VerifyCmd::ValidateTraces(a) => {
                let tools = trace_validate::tools_dir(&root, a.tools)?;
                let oracle = trace_validate::oracle::Oracle::in_tools(
                    &tools,
                    Duration::from_secs(a.tlc_timeout),
                )
                .map_err(|e| color_eyre::eyre::eyre!(e))?
                .with_modules([util::community_modules(&root)]);
                let saved = !a.report.is_empty();
                let cases = if saved {
                    a.report
                        .iter()
                        .map(|p| trace_validate::report_case(p))
                        .collect::<Result<Vec<_>>>()?
                } else {
                    match a.cfgs.filter(|c| c.iter().any(|s| !s.is_empty())) {
                        Some(cfgs) => trace_validate::named_cases(&root, &cfgs)?,
                        None => trace_validate::default_cases(&root)?,
                    }
                };
                let warpspec = if saved {
                    None
                } else {
                    Some(Warpspec {
                        bin: trace_validate::warpspec_bin(&root, a.warpspec)?,
                        cache_dir: a.cache_dir,
                        timeout: Duration::from_secs(a.timeout),
                    })
                };
                let tsv = match (a.tsv, saved) {
                    (Some(t), _) => Some(t),
                    (None, false) => Some(root.join("results/gen/trace-validate.tsv")),
                    (None, true) => None,
                };
                let opts = ValidateOpts {
                    cases,
                    warpspec,
                    oracle,
                    jobs: a.jobs,
                    work: root.join("target/trace-validate"),
                    tsv,
                };
                let rows = trace_validate::validate_traces(&opts)?;
                return Ok(code(!rows.iter().any(|r| {
                    matches!(
                        r.verdict,
                        trace_validate::RowVerdict::Fail | trace_validate::RowVerdict::Unavailable
                    )
                })));
            }
            VerifyCmd::Compact {
                gpu,
                wide,
                load,
                host,
                models,
            } => {
                let mut runner = DirectHost {
                    bin: host,
                    args_only: std::env::var_os("TLAGPU_ARGS_ONLY").is_some(),
                };
                let (lines, bad) =
                    compact::compact_check(&mut runner, &CompactOpts { gpu, wide, load }, &models)?;
                for l in &lines {
                    util::say(l);
                }

                return Ok(code(bad == 0));
            }
            VerifyCmd::GpuBuild(a) => {
                let opts = BuildOpts {
                    out: a.out.unwrap_or(cache.join("gpu-verify")),
                    arch: a.arch,
                    max_bytes: a.max_bytes,
                    shard_max_bytes: a.shard_max_bytes,
                    jobs: a.jobs,
                    gen_target: a.gen_target.unwrap_or(cache.join("target-gen")),
                };
                bundle::gpu_build(&root, &opts)?;
            }
            VerifyCmd::GpuRun { .. } | VerifyCmd::ReleaseRecord(_) => {
                unreachable!("handled before the root is needed")
            }
            VerifyCmd::GpuModal {
                bundle,
                out,
                sanitizers,
            } => {
                return Ok(code(bundle::gpu_modal(
                    &root,
                    bundle.as_deref(),
                    out.as_deref(),
                    &sanitizers,
                )?));
            }
            VerifyCmd::GpuSuite(a) => {
                let opts = SuiteOpts {
                    root: root.clone(),
                    tag: a.tag,
                    phases: a.phases,
                    bin: match a.bin {
                        Some(b) => b,
                        None => gpu_run::default_bin()?,
                    },
                    // only 1, as the script's test, so GPU_RUN_DRY=0 or 2 still runs the job
                    dry_only: a.dry_only
                        || std::env::var_os("GPU_RUN_DRY").is_some_and(|v| v == "1"),
                    lm: LmOpts {
                        slots: a.lm_slots,
                        frontier: a.lm_frontier,
                        ncu_skip: a.lm_ncu_skip,
                    },
                    sanitizers: a.sanitizers,
                };
                if opts.tag.is_empty() {
                    bail!("the tag names results/gpu/<tag>; it can't be empty");
                }

                return Ok(code(gpu_run::suite(&opts)?));
            }
            VerifyCmd::Stress(a) => {
                let opts = StressOpts {
                    reps: a.reps,
                    threads: a.threads.unwrap_or_else(ThreadList::spread),
                };
                return Ok(code(stress::stress(&root, &opts)?));
            }
            VerifyCmd::Sanitizers(a) => {
                let target_base = match a.target_dir {
                    Some(t) => t,
                    None => std::env::var_os("CARGO_TARGET_DIR")
                        .filter(|t| !t.is_empty())
                        .map(PathBuf::from)
                        .unwrap_or_else(|| root.join("crates/host/target")),
                };
                let opts = SanitizerOpts {
                    toolchain: a.toolchain,
                    sanitizers: a.sanitizers,
                    target_base,
                    threads: a.threads,
                };
                return Ok(code(sanitizers::sanitizers(&root, &opts)?));
            }
            VerifyCmd::Handoff(a) => {
                let opts = HandoffOpts {
                    base: a.base,
                    audits: a.audits,
                    dry_run: a.dry_run,
                    allow_dirty: a.allow_dirty,
                    clippy_host: a.clippy_host,
                    jobs: a.jobs,
                };
                return Ok(code(handoff::run(&root, &opts)?));
            }
            VerifyCmd::Workflows => return Ok(code(workflows::run(&root)?)),
        },
    }

    Ok(ExitCode::SUCCESS)
}
