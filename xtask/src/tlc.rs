//! TLC runs: one-off checks, timed benchmark runs with kept logs, JFR profiles, and the
//! oracle counts the GPU checker is compared against

use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::Read;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use clap::{Args, Subcommand};
use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use regex::Regex;
use serde::Deserialize;

use crate::bench::host::{
    self, IdleGate, LineSink, RepoRoot, RunLog, StdoutSink, Tag, TailSink, WallClock, Workers,
};
use crate::bench::tlamc::{self, TlamcRun};
use crate::scan::Manifest;
use crate::tlc_cache::{
    self, JvmArg, LiveRun, ModelEnv, OracleInvocation, Outcome, TlcArg, TlcCache,
};

#[derive(Debug, Subcommand)]
pub enum TlcCommand {
    /// Run TLC with the pinned jars (replaces the process, like `exec`)
    Run(RunArgs),
    /// Run a quick one-off TLC probe on an inline snippet or spec and summarize exit/counts/stdout
    Probe(ProbeArgs),
    /// Time one TLC run and keep its filtered log in results/tlc/<tag>.log
    Bench(BenchArgs),
    /// Single-worker TLC logs for tlaplus/Examples models whose manifest records no counts
    ExamplesOracle(OracleArgs),
    /// TLC counts for the specs/ configs that had no TLC log yet (oracle only, not timing)
    OracleMissing(JvmOptions),
    /// TLC under Java Flight Recorder, then the JfrSplit summary of where the time went
    Profile(ProfileArgs),
    /// CPU reference arms for PaxosCommit RM = 3 once a GPU job has left the queue
    PcR3Oracles(PcR3Args),
}

/// Dispatches one `tlc` subcommand
pub fn run(root: &RepoRoot, command: TlcCommand) -> Result<()> {
    match command {
        TlcCommand::Run(args) => {
            let invocation = TlcInvocation {
                root,
                workers: args.workers,
                spec: &args.spec,
                cfg: &args.cfg,
                jvm: args.jvm.resolve()?,
                extra: &args.extra,
            };
            host::exec("java", invocation.command())
        }
        TlcCommand::Probe(args) => probe(root, &args),
        TlcCommand::Bench(args) => {
            let jvm = args.jvm.resolve()?;
            bench(root, &args.run, &args.extra, jvm, &mut StdoutSink)
        }
        TlcCommand::ExamplesOracle(args) => examples_oracle(root, &args),
        TlcCommand::OracleMissing(jvm) => oracle_missing(root, &jvm),
        TlcCommand::Profile(args) => profile(root, &args),
        TlcCommand::PcR3Oracles(args) => pc_r3_oracles(root, &args),
    }
}

/// JVM settings shared by every TLC run; each flag falls back to the variable the scripts
/// read when that is set and non-empty, then to the scripts' default
#[derive(Debug, Clone, Args)]
pub struct JvmOptions {
    /// Maximum JVM heap [env: TLC_HEAP] [default: 24g]
    #[arg(long)]
    heap: Option<String>,
    /// Extra JVM options, split on whitespace, placed before TLC's own [env: TLC_JAVA_OPTS]
    #[arg(long, allow_hyphen_values = true)]
    java_opts: Option<String>,
    /// Directory each run's TLC metadir is created under [env: TLC_METADIR]
    /// [default: /var/tmp/tlc-states]
    #[arg(long)]
    metadir: Option<PathBuf>,
}

impl JvmOptions {
    fn resolve(&self) -> Result<ResolvedJvm> {
        self.resolve_with_default_heap("24g")
    }

    fn resolve_with_default_heap(&self, default_heap: &str) -> Result<ResolvedJvm> {
        let heap = host::flag_or_env(self.heap.clone(), "TLC_HEAP")?;
        let java_opts: Option<String> = host::flag_or_env(self.java_opts.clone(), "TLC_JAVA_OPTS")?;
        let metadir = host::flag_or_env(self.metadir.clone(), "TLC_METADIR")?;
        Ok(ResolvedJvm {
            heap: heap.unwrap_or_else(|| default_heap.to_owned()),
            java_opts: java_opts
                .map(|opts| opts.split_whitespace().map(str::to_owned).collect())
                .unwrap_or_default(),
            metadir: metadir.unwrap_or_else(|| PathBuf::from("/var/tmp/tlc-states")),
        })
    }
}

/// [`JvmOptions`] with the extra options split into words
#[derive(Debug, Clone)]
struct ResolvedJvm {
    heap: String,
    java_opts: Vec<String>,
    metadir: PathBuf,
}

#[derive(Debug, Args)]
pub struct RunArgs {
    #[command(flatten)]
    jvm: JvmOptions,
    /// TLC worker count, or auto
    workers: Workers,
    /// Root module; TLC runs in its directory
    spec: PathBuf,
    /// Model config, relative to the spec's directory
    cfg: String,
    /// Extra TLC arguments, such as -deadlock
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    extra: Vec<String>,
}

#[derive(Debug, Args)]
#[group(required = true, multiple = false)]
struct ProbeSource {
    /// Inline TLA+ module source, or `@path` to read from a file
    #[arg(long)]
    tla: Option<String>,
    /// Existing TLA+ spec file to run in its directory
    #[arg(long)]
    spec: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub struct ProbeArgs {
    #[command(flatten)]
    jvm: JvmOptions,
    #[command(flatten)]
    source: ProbeSource,
    /// Inline TLC config text, or `@path` to read from a file (defaults to `INIT Init\nNEXT Next`
    /// for `--tla`, or `<spec>.cfg` beside `--spec`)
    #[arg(long)]
    cfg: Option<String>,
    /// TLC worker count
    #[arg(long, default_value = "1")]
    workers: Workers,
    /// Timeout in seconds
    #[arg(long, default_value_t = 60)]
    timeout: u64,
    /// Keep TLC chatter lines (Progress, Parsing file, Semantic processing)
    #[arg(long)]
    verbose: bool,
    /// Extra TLC arguments, such as -deadlock, -simulate, or -dfid 5
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    extra: Vec<String>,
}

/// The positional arguments of a timed run
#[derive(Debug, Clone, Args)]
pub struct BenchRun {
    /// TLC worker count, or auto
    pub workers: Workers,
    /// Root module, relative to the repository root
    pub spec: PathBuf,
    /// Model config, relative to the spec's directory
    pub cfg: String,
    /// Run name: the log goes to results/tlc/<tag>.log
    pub tag: Tag,
}

#[derive(Debug, Args)]
pub struct BenchArgs {
    #[command(flatten)]
    jvm: JvmOptions,
    #[command(flatten)]
    run: BenchRun,
    /// Extra TLC arguments, such as -deadlock
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    extra: Vec<String>,
}

/// One TLC process with the pinned jars, as scripts/tlc.sh ran it
struct TlcInvocation<'a> {
    root: &'a RepoRoot,
    workers: Workers,
    spec: &'a Path,
    cfg: &'a str,
    jvm: ResolvedJvm,
    extra: &'a [String],
}

impl TlcInvocation<'_> {
    fn command(&self) -> Command {
        let tools = crate::verify::trace_validate::tools_dir(self.root.path(), None)
            .unwrap_or_else(|_| self.root.join("tools"));
        let metadir = self.jvm.metadir.join(format!(
            "{}-w{}-{}",
            cfg_stem(self.cfg),
            self.workers,
            std::process::id()
        ));
        let mut cmd = Command::new("java");
        cmd.current_dir(spec_dir(self.spec))
            .arg("-XX:+UseParallelGC")
            .arg(format!("-Xmx{}", self.jvm.heap))
            .arg("-XX:MaxDirectMemorySize=24g")
            .args(&self.jvm.java_opts)
            .arg(format!(
                "-DTLA-Library={}",
                tools.join("tlapm-lib").display()
            ))
            .arg("-cp")
            .arg(format!(
                "{}:{}",
                tools.join("tla2tools.jar").display(),
                tools.join("CommunityModules-deps.jar").display()
            ))
            .arg("tlc2.TLC")
            .arg("-workers")
            .arg(self.workers.to_string())
            .arg("-config")
            .arg(self.cfg)
            // warnings stay on: -nowarning also switches TLC's successor walk once every
            // variable is assigned, away from the default warpspec matches
            .args(["-cleanup", "-metadir"])
            .arg(metadir)
            .args(self.extra)
            .arg(spec_file_name(self.spec));
        cmd
    }
}

/// The directory a spec runs in, as `dirname` gives it
fn spec_dir(spec: &Path) -> &Path {
    match spec.parent() {
        Some(dir) if !dir.as_os_str().is_empty() => dir,
        _ => Path::new("."),
    }
}

fn spec_file_name(spec: &Path) -> &std::ffi::OsStr {
    spec.file_name().unwrap_or(spec.as_os_str())
}

/// `basename "$cfg" .cfg`
fn cfg_stem(cfg: &str) -> &str {
    let name = cfg.trim_end_matches('/').rsplit('/').next().unwrap_or(cfg);
    match name.strip_suffix(".cfg") {
        Some(stem) if !stem.is_empty() => stem,
        _ => name,
    }
}

/// TLC's chatter that a kept log leaves out
fn is_tlc_noise(line: &str) -> bool {
    line.starts_with("Progress")
        || line.starts_with("Checkpointing")
        || ["Semantic processing", "Linting of", "Parsing file"]
            .iter()
            .any(|needle| line.contains(needle))
}

fn resolve_inline_or_file(raw: &str) -> Result<String> {
    if let Some(path) = raw.strip_prefix('@') {
        fs::read_to_string(path).wrap_err_with(|| format!("could not read {path}"))
    } else {
        Ok(raw.to_owned())
    }
}

fn extract_module_name(src: &str) -> Result<String> {
    let re = Regex::new(r"(?m)^-{4,}\s*MODULE\s+([A-Za-z_][A-Za-z0-9_]*)\s*-{4,}")
        .expect("static regex");
    re.captures(src)
        .and_then(|caps| caps.get(1))
        .map(|m| m.as_str().to_owned())
        .ok_or_else(|| eyre!("no `---- MODULE <Name> ----` header found in --tla input"))
}

fn parse_probe_counts(stdout: &str) -> Option<(u64, u64)> {
    let re = Regex::new(r"(\d+)\s+states generated,\s+(\d+)\s+distinct states found")
        .expect("static regex");
    re.captures_iter(stdout)
        .last()
        .and_then(|caps| Some((caps[1].parse().ok()?, caps[2].parse().ok()?)))
}

fn resolve_probe_spec_cfg(
    spec_path: &Path,
    raw_cfg: Option<&str>,
    caller_cwd: &Path,
    scratch_dir: &Path,
) -> Result<String> {
    match raw_cfg {
        Some(raw) if raw.starts_with('@') => {
            let target = Path::new(&raw[1..]);
            let full = if target.is_absolute() {
                target.to_path_buf()
            } else {
                caller_cwd.join(target)
            };
            let cfg_text = fs::read_to_string(&full)
                .wrap_err_with(|| format!("could not read {}", full.display()))?;
            let cfg_path = scratch_dir.join("probe.cfg");
            fs::write(&cfg_path, cfg_text).wrap_err("could not write probe .cfg")?;
            Ok(cfg_path.to_string_lossy().into_owned())
        }
        Some(raw) => {
            if !raw.contains('\n') {
                let candidate = Path::new(raw);
                let caller_path = if candidate.is_absolute() {
                    candidate.to_path_buf()
                } else {
                    caller_cwd.join(candidate)
                };
                if caller_path.is_file() {
                    return Ok(caller_path
                        .canonicalize()
                        .wrap_err_with(|| {
                            format!("could not resolve cfg {}", caller_path.display())
                        })?
                        .to_string_lossy()
                        .into_owned());
                }
                let beside_spec = spec_dir(spec_path).join(candidate);
                if beside_spec.is_file() {
                    return Ok(beside_spec
                        .canonicalize()
                        .wrap_err_with(|| {
                            format!("could not resolve cfg {}", beside_spec.display())
                        })?
                        .to_string_lossy()
                        .into_owned());
                }
            }
            let cfg_path = scratch_dir.join("probe.cfg");
            fs::write(&cfg_path, raw).wrap_err("could not write probe .cfg")?;
            Ok(cfg_path.to_string_lossy().into_owned())
        }
        None => {
            let stem = spec_path
                .file_stem()
                .and_then(|s| s.to_str())
                .ok_or_else(|| eyre!("spec path has no valid stem"))?;
            let default_cfg = spec_dir(spec_path).join(format!("{stem}.cfg"));
            if !default_cfg.is_file() {
                bail!("no {stem}.cfg beside {}; pass --cfg", spec_path.display());
            }
            Ok(default_cfg
                .canonicalize()
                .wrap_err_with(|| format!("could not resolve cfg {}", default_cfg.display()))?
                .to_string_lossy()
                .into_owned())
        }
    }
}

fn probe(root: &RepoRoot, args: &ProbeArgs) -> Result<()> {
    let tools = crate::verify::trace_validate::tools_dir(root.path(), None)?;
    let jar = tools.join("tla2tools.jar");
    ensure!(
        jar.is_file(),
        "TLC jar not found at {} (install tools/tla2tools.jar first)",
        jar.display()
    );

    let tmp = tempfile::tempdir().wrap_err("could not create probe tempdir")?;
    let traces = tmp.path().join("traces");
    fs::create_dir_all(&traces).wrap_err("could not create probe trace dir")?;

    let (spec_path, cfg_arg) = match (&args.source.tla, &args.source.spec) {
        (Some(raw_tla), None) => {
            let src = resolve_inline_or_file(raw_tla)?;
            let module = extract_module_name(&src)?;
            let spec_path = tmp.path().join(format!("{module}.tla"));
            let cfg_name = format!("{module}.cfg");
            let cfg_text = match &args.cfg {
                Some(raw_cfg) => resolve_inline_or_file(raw_cfg)?,
                None => "INIT Init\nNEXT Next\n".to_owned(),
            };
            fs::write(&spec_path, src).wrap_err("could not write probe .tla")?;
            fs::write(tmp.path().join(&cfg_name), cfg_text)
                .wrap_err("could not write probe .cfg")?;
            (spec_path, cfg_name)
        }
        (None, Some(spec)) => {
            let spec_path = spec
                .canonicalize()
                .wrap_err_with(|| format!("could not resolve spec {}", spec.display()))?;
            let caller_cwd = std::env::current_dir()
                .wrap_err("could not determine current working directory")?;
            let cfg_arg =
                resolve_probe_spec_cfg(&spec_path, args.cfg.as_deref(), &caller_cwd, tmp.path())?;
            (spec_path, cfg_arg)
        }
        _ => unreachable!("clap group requires exactly one of --tla or --spec"),
    };

    let mut extra = vec![
        "-teSpecOutDir".to_owned(),
        traces.to_string_lossy().into_owned(),
    ];
    extra.extend(args.extra.iter().cloned());

    let mut jvm = args.jvm.resolve_with_default_heap("2g")?;
    jvm.metadir = tmp.path().join("metadir");

    let invocation = TlcInvocation {
        root,
        workers: args.workers,
        spec: &spec_path,
        cfg: &cfg_arg,
        jvm,
        extra: &extra,
    };

    let started = Instant::now();
    let run = run_with_limit(invocation.command(), Duration::from_secs(args.timeout))?;
    let elapsed_ms = started.elapsed().as_millis();

    match run {
        LiveRun::Exited {
            exit_code,
            stdout,
            stderr,
        } => {
            let exit = exit_code
                .map(|c| c.to_string())
                .unwrap_or_else(|| "signal".to_owned());
            let counts = parse_probe_counts(&stdout)
                .map(|(g, d)| format!("{g}/{d}"))
                .unwrap_or_else(|| "n/a".to_owned());
            println!("tlc probe: exit={exit} states={counts} elapsed={elapsed_ms}ms");
            for line in stdout.lines() {
                if args.verbose || !is_tlc_noise(line) {
                    println!("{line}");
                }
            }
            if !stderr.trim().is_empty() {
                eprintln!("--- stderr ---\n{stderr}");
            }
        }
        LiveRun::TimedOut { stdout } => {
            println!(
                "tlc probe: timeout after {}s elapsed={elapsed_ms}ms",
                args.timeout
            );
            for line in stdout.lines() {
                if args.verbose || !is_tlc_noise(line) {
                    println!("{line}");
                }
            }
            bail!("TLC probe timed out after {}s", args.timeout);
        }
    }
    Ok(())
}

/// Times one TLC run, keeping its filtered output in results/tlc/<tag>.log, as
/// scripts/tlc_bench.sh did
fn bench(
    root: &RepoRoot,
    run: &BenchRun,
    extra: &[String],
    jvm: ResolvedJvm,
    sink: &mut dyn LineSink,
) -> Result<()> {
    let log_path = root.join(format!("results/tlc/{}.log", run.tag));
    let header = format!(
        "host={} date={} workers={} cfg={}\n{}",
        host::hostname()?,
        host::chicago_date("%F %T %Z")?,
        run.workers,
        run.cfg,
        host::uptime()?
    );
    let mut log = RunLog::create(log_path, &header)?;
    let spec = root.join(&run.spec);
    let invocation = TlcInvocation {
        root,
        workers: run.workers,
        spec: &spec,
        cfg: &run.cfg,
        jvm,
        extra,
    };
    let clock = WallClock::start();
    let status = host::run_merged(invocation.command(), |line| {
        if is_tlc_noise(line) {
            Ok(())
        } else {
            log.tee(line, sink)
        }
    })?;
    host::check_status("TLC", status)?;
    log.tee(&clock.line(), sink)
}

#[derive(Debug, Args)]
pub struct ProfileArgs {
    #[command(flatten)]
    jvm: JvmOptions,
    #[command(flatten)]
    run: BenchRun,
}

/// A TLC bench run under JFR; the recording goes to results/tlc/<tag>.jfr and the JfrSplit
/// summary to results/tlc/<tag>-split.md
fn profile(root: &RepoRoot, args: &ProfileArgs) -> Result<()> {
    let out = root.join("results/tlc");
    fs::create_dir_all(&out)?;
    let jfr = out.join(format!("{}.jfr", args.run.tag));
    let mut jvm = args.jvm.resolve()?;
    jvm.java_opts.insert(
        0,
        format!(
            "-XX:StartFlightRecording=filename={},settings=profile",
            jfr.display()
        ),
    );
    bench(root, &args.run, &[], jvm, &mut StdoutSink)?;
    let split = jfr_split(root, &jfr)?;
    let split_path = out.join(format!("{}-split.md", args.run.tag));
    fs::write(&split_path, &split)
        .wrap_err_with(|| format!("could not write {}", split_path.display()))?;
    print!("\n{split}");
    Ok(())
}

/// Runs scripts/JfrSplit.java (the JRE ships no `jfr` CLI) on a recording
fn jfr_split(root: &RepoRoot, jfr: &Path) -> Result<String> {
    let out = Command::new("java")
        .arg(root.join("scripts/JfrSplit.java"))
        .arg(jfr)
        .stderr(Stdio::inherit())
        .output()
        .wrap_err("could not run JfrSplit")?;
    host::check_status("JfrSplit", out.status)?;
    String::from_utf8(out.stdout).wrap_err("JfrSplit printed non-UTF-8 output")
}

/// The specs/ configs that had no TLC log, run on 8 workers
fn oracle_missing(root: &RepoRoot, jvm: &JvmOptions) -> Result<()> {
    let mut runs = vec![
        (
            "specs/ewd998/EWD998.tla",
            "EWD998_N3_safety.cfg".to_owned(),
            "ewd998-n3-w8".to_owned(),
        ),
        (
            "specs/ewd998/MC_EWD998_big.tla",
            "MC_EWD998_big_N2.cfg".to_owned(),
            "ewd998big-n2-w8".to_owned(),
        ),
    ];
    for c in [8, 9, 10] {
        runs.push((
            "specs/lamport_mutex/MCLamportMutex.tla",
            format!("MC_c{c}.cfg"),
            format!("lm-c{c}-w8"),
        ));
    }

    for (spec, cfg, tag) in runs {
        let run = BenchRun {
            workers: "8".parse().map_err(|e: String| eyre!(e))?,
            spec: spec.into(),
            cfg,
            tag: tag.parse().map_err(|e: String| eyre!(e))?,
        };
        bench(root, &run, &[], jvm.resolve()?, &mut StdoutSink)?;
    }

    Ok(())
}

#[derive(Debug, Args)]
pub struct PcR3Args {
    #[command(flatten)]
    jvm: JvmOptions,
    /// GPU queue job whose timing these arms must not overlap
    job: String,
}

/// `homebased --json resource job show` output, down to the field read
#[derive(Debug, Deserialize)]
struct JobShow {
    job: JobRecord,
}

#[derive(Debug, Deserialize)]
struct JobRecord {
    state: JobStateRecord,
}

#[derive(Debug, Deserialize)]
struct JobStateRecord {
    state: String,
}

fn job_state(job: &str) -> Result<String> {
    let out = Command::new("homebased")
        .args(["--json", "resource", "job", "show", job])
        .stderr(Stdio::inherit())
        .output()
        .wrap_err("could not run homebased")?;
    host::check_status("homebased resource job show", out.status)?;
    let show: JobShow = serde_json::from_slice(&out.stdout)
        .wrap_err("could not read `homebased resource job show` output")?;
    Ok(show.job.state.state)
}

/// Waits for the GPU job to leave the queue and for an idle box, then runs tla-mc and TLC
/// on PaxosCommit RM = 3 with 24 workers each
fn pc_r3_oracles(root: &RepoRoot, args: &PcR3Args) -> Result<()> {
    while matches!(job_state(&args.job)?.as_str(), "queued" | "active") {
        thread::sleep(Duration::from_secs(60));
    }

    println!(
        "gpu job {} is {} at {}",
        args.job,
        job_state(&args.job)?,
        host::chicago_date("%F %T %Z")?
    );
    IdleGate::LOAD_UNDER_2.wait_bounded(120, Duration::from_secs(60))?;
    host::print_uptime()?;

    let workers: Workers = "24".parse().map_err(|e: String| eyre!(e))?;
    let tag: Tag = "pc-r3-w24".parse().map_err(|e: String| eyre!(e))?;
    let spec = PathBuf::from("specs/paxos_commit/PaxosCommit.tla");
    let cfg = "PaxosCommit_rm3.cfg".to_owned();

    let mut tail = TailSink::new(5, Some("progress"));
    let tlamc_run = TlamcRun {
        workers,
        spec: spec.clone(),
        cfg: cfg.clone(),
        tag: tag.clone(),
    };
    // the tail prints before any failure returns, as the old pipelines' `tail` did
    let tlamc_result = tlamc::run(root, &tlamc_run, &tlamc::Mode::from_env(), &mut tail);
    tail.finish();
    tlamc_result?;

    // the same TLC settings as every other oracle run; the box has 56 GB
    let mut tail = TailSink::new(8, None);
    let run = BenchRun {
        workers,
        spec,
        cfg,
        tag,
    };
    let bench_result = bench(root, &run, &[], args.jvm.resolve()?, &mut tail);
    tail.finish();
    bench_result
}

#[derive(Debug, Args)]
pub struct OracleArgs {
    /// Comma-separated cfg paths to run instead of the models without manifest counts
    /// [env: ORACLE_CFGS]
    #[arg(long)]
    cfgs: Option<String>,
    /// TLC processes at once [env: ORACLE_JOBS] [default: 4]
    #[arg(long)]
    jobs: Option<NonZeroUsize>,
    /// Each run's limit in seconds [env: ORACLE_TIMEOUT] [default: 3600]
    #[arg(long)]
    timeout: Option<u64>,
    /// Each JVM's heap [env: ORACLE_HEAP] [default: 6g]
    #[arg(long)]
    heap: Option<String>,
}

/// [`OracleArgs`] with the environment and defaults applied
#[derive(Debug)]
struct OracleSettings {
    cfgs: Option<String>,
    jobs: NonZeroUsize,
    timeout: u64,
    heap: String,
    /// The shared store of finished TLC runs ([`crate::tlc_cache`])
    cache: TlcCache,
}

impl OracleArgs {
    fn resolve(&self) -> Result<OracleSettings> {
        Ok(OracleSettings {
            cfgs: host::flag_or_env(self.cfgs.clone(), "ORACLE_CFGS")?,
            jobs: host::flag_or_env(self.jobs, "ORACLE_JOBS")?
                .unwrap_or(NonZeroUsize::new(4).expect("4 is positive")),
            timeout: host::flag_or_env(self.timeout, "ORACLE_TIMEOUT")?.unwrap_or(3600),
            heap: host::flag_or_env(self.heap.clone(), "ORACLE_HEAP")?
                .unwrap_or_else(|| "6g".to_owned()),
            cache: TlcCache::from_env()?,
        })
    }
}

/// One exhaustive tlaplus/Examples model, as its manifest lists it
#[derive(Debug, Clone)]
struct ExampleModel {
    cfg: String,
    spec: String,
    action_composition: bool,
}

/// How far an oracle log got
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OracleLog {
    /// TLC printed its verdict: final counts or an error
    Finished,
    /// The run hit the oracle's time limit, so it is retried
    TimedOut,
    /// No verdict, as from a run that died mid-way
    Unfinished,
}

impl OracleLog {
    /// Classifies a log's text
    pub fn classify(text: &str) -> Self {
        static VERDICT: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| {
            Regex::new("Model checking completed|Error:").expect("verdict regex")
        });
        if text.contains("ORACLE TIMEOUT") {
            Self::TimedOut
        } else if VERDICT.is_match(text) {
            Self::Finished
        } else {
            Self::Unfinished
        }
    }
}

/// The last line naming the result: TLC's final counts, an error or the time limit
pub fn verdict_line(text: &str) -> Option<&str> {
    text.lines().rev().find(|line| {
        line.contains("states generated") || line.contains("Error") || line.contains("TIMEOUT")
    })
}

/// The log name for a cfg: its path below specifications/ in lowercase snake case
pub fn oracle_slug(cfg: &str) -> String {
    static NON_ALNUM: std::sync::LazyLock<Regex> =
        std::sync::LazyLock::new(|| Regex::new("[^a-z0-9]+").expect("slug regex"));
    let trimmed = cfg.strip_prefix("specifications/").unwrap_or(cfg);
    let trimmed = trimmed.strip_suffix(".cfg").unwrap_or(trimmed);
    NON_ALNUM
        .replace_all(&trimmed.to_lowercase(), "_")
        .into_owned()
}

fn example_models(examples: &Path, wanted: Option<&str>) -> Result<Vec<ExampleModel>> {
    let mut manifests: Vec<PathBuf> = fs::read_dir(examples.join("specifications"))
        .wrap_err_with(|| format!("could not list {}/specifications", examples.display()))?
        .filter_map(|entry| entry.ok().map(|e| e.path().join("manifest.json")))
        .filter(|path| path.is_file())
        .collect();
    manifests.sort();

    let mut models = Vec::new();
    for path in manifests {
        let manifest = Manifest::read(&path)?;
        for module in manifest.modules {
            for model in module.models {
                if model.mode.as_str() != Some("exhaustive search") {
                    continue;
                }

                let counted = model.distinct_states.is_some()
                    && model.total_states.is_some()
                    && model.state_depth.is_some();
                models.push((
                    ExampleModel {
                        cfg: model.path,
                        spec: module.path.clone(),
                        action_composition: module
                            .features
                            .iter()
                            .any(|f| f == "action composition"),
                    },
                    counted,
                ));
            }
        }
    }

    Ok(match wanted {
        Some(wanted) => {
            let names: HashSet<&str> = wanted.split(',').collect();
            models
                .into_iter()
                .filter(|(m, _)| names.contains(m.cfg.as_str()))
                .map(|(m, _)| m)
                .collect()
        }
        None => models
            .into_iter()
            .filter(|(_, counted)| !counted)
            .map(|(m, _)| m)
            .collect(),
    })
}

/// Runs TLC with one worker on each selected tlaplus/Examples model, `jobs` at a time, and
/// prints each result in model order, as scripts/tlc_examples_oracle.py did
fn examples_oracle(root: &RepoRoot, args: &OracleArgs) -> Result<()> {
    let examples = root.join("corpus/examples");
    let out = root.join("results/tlc/examples");
    let args = &args.resolve()?;
    let models = example_models(&examples, args.cfgs.as_deref())?;
    fs::create_dir_all(&out)?;

    let next = AtomicUsize::new(0);
    let (tx, rx) = mpsc::channel();
    let mut failed = 0usize;
    thread::scope(|scope| {
        for _ in 0..args.jobs.get().min(models.len().max(1)) {
            let tx = tx.clone();
            let (next, models, examples, out) = (&next, &models, &examples, &out);
            scope.spawn(move || {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(model) = models.get(index) else {
                        break;
                    };

                    let result = oracle_run(root, examples, out, model, args, run_with_limit);
                    if tx.send((index, result)).is_err() {
                        break;
                    }
                }
            });
        }

        drop(tx);
        // print in model order as results arrive, like `pool.map`
        let mut pending = BTreeMap::new();
        let mut printed = 0;
        for (index, result) in rx {
            pending.insert(index, result);
            while let Some(result) = pending.remove(&printed) {
                match result {
                    Ok(line) => println!("{line}"),
                    Err(report) => {
                        failed += 1;
                        eprintln!("{}: {report:?}", models[printed].cfg);
                    }
                }

                printed += 1;
            }
        }
    });

    if failed > 0 {
        bail!("{failed} oracle runs failed");
    }

    Ok(())
}

fn oracle_run(
    root: &RepoRoot,
    examples: &Path,
    out: &Path,
    model: &ExampleModel,
    args: &OracleSettings,
    live: impl FnOnce(Command, Duration) -> Result<LiveRun>,
) -> Result<String> {
    let slug = oracle_slug(&model.cfg);
    let log = out.join(format!("{slug}-w1.log"));
    // disabling trace exploration can change TLC's value order; redirect its files instead
    let traces = tempfile::tempdir()?;
    let spec = examples.join(&model.spec);
    let tools = root.join("tools");
    let mut jvm = vec![
        JvmArg::parse("-XX:+UseParallelGC")?,
        JvmArg::parse(&format!("-Xmx{}", args.heap))?,
    ];
    if model.action_composition {
        jvm.push(JvmArg::parse("-Dtlc2.tool.impl.Tool.cdot=true")?);
    }
    let invocation = OracleInvocation {
        java: "java".into(),
        jvm,
        library: Vec::new(),
        classpath: vec![
            tools.join("tla2tools.jar"),
            tools.join("CommunityModules-deps.jar"),
            tools.join("tlapm-lib"),
        ],
        // warnings stay on: -nowarning also switches TLC's successor walk once every
        // variable is assigned, away from the default warpspec matches
        tlc: TlcArg::flags(["-workers", "1"])
            .chain([TlcArg::Config(examples.join(&model.cfg))])
            .chain(TlcArg::flags(["-cleanup"]))
            .chain([TlcArg::TraceScratch(traces.path().to_owned())])
            .chain([TlcArg::Metadir(PathBuf::from(format!(
                "/var/tmp/tlc-oracle/{slug}"
            )))])
            .collect(),
        dir: spec_dir(&spec).to_path_buf(),
        spec: spec_file_name(&spec).to_string_lossy().into_owned(),
        env: ModelEnv::Inherited,
    };
    let command = tlc_cache::command_line(&invocation.command()?);
    let timeout = args.timeout;
    let served = args.cache.run(
        &invocation,
        |cmd| {
            let mut run = live(cmd, Duration::from_secs(timeout))?;
            // a later cache hit will have a different scratch directory
            if let LiveRun::Exited { stdout, stderr, .. } = &mut run {
                for stream in [stdout, stderr] {
                    *stream =
                        stream.replace(traces.path().to_string_lossy().as_ref(), "<trace-dir>");
                }
            }
            Ok(run)
        },
        |out| OracleLog::classify(&universal_newlines(&out.both())) == OracleLog::Finished,
    )?;
    let text = match served.outcome {
        Outcome::Exited(out) => universal_newlines(&out.both()),
        Outcome::Killed { stdout, stderr } => universal_newlines(&format!("{stdout}{stderr}")),
        Outcome::TimedOut { stdout } => format!("{stdout}\nORACLE TIMEOUT after {timeout} s\n"),
    };
    let log_text = format!("# {command}\n{text}")
        .replace(traces.path().to_string_lossy().as_ref(), "<trace-dir>");
    fs::write(&log, log_text).wrap_err_with(|| format!("could not write {}", log.display()))?;
    Ok(format!(
        "{}: {}",
        model.cfg,
        verdict_line(&text).unwrap_or("no result")
    ))
}

/// Capture a TLC oracle run, reusing only answers the caller can parse and removing
/// the invocation's disposable state directory after a live run
pub fn cached_oracle(
    cache: &TlcCache,
    invocation: &OracleInvocation,
    timeout: Duration,
    accept: impl Fn(&tlc_cache::TlcOutput) -> bool,
) -> Result<Outcome> {
    use crate::util::{Waited, capture};
    let served = cache.run(
        invocation,
        |mut cmd| {
            let waited = capture(&mut cmd, Some(timeout));
            if let Some(dir) = invocation.metadir() {
                let _ = fs::remove_dir_all(invocation.dir.join(dir));
            }
            Ok(match waited? {
                Waited::Done(c) => LiveRun::Exited {
                    exit_code: c.status.code(),
                    stdout: c.stdout,
                    stderr: c.stderr,
                },
                Waited::TimedOut => LiveRun::TimedOut {
                    stdout: String::new(),
                },
            })
        },
        accept,
    )?;
    Ok(served.outcome)
}

/// Python's text-mode newline translation of captured output
fn universal_newlines(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

/// Runs `cmd` with captured output, killing it once `limit` passes; a run cut off keeps
/// the standard output it printed
fn run_with_limit(mut cmd: Command, limit: Duration) -> Result<LiveRun> {
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .wrap_err("could not start java")?;
    let mut stdout_pipe = child.stdout.take().ok_or_else(|| eyre!("no stdout pipe"))?;
    let mut stderr_pipe = child.stderr.take().ok_or_else(|| eyre!("no stderr pipe"))?;
    let deadline = Instant::now() + limit;
    thread::scope(|scope| {
        let stdout = scope.spawn(move || {
            let mut buf = Vec::new();
            stdout_pipe.read_to_end(&mut buf).map(|_| buf)
        });
        let stderr = scope.spawn(move || {
            let mut buf = Vec::new();
            stderr_pipe.read_to_end(&mut buf).map(|_| buf)
        });
        let exited = loop {
            if let Some(status) = child.try_wait()? {
                break Some(status);
            }

            if Instant::now() >= deadline {
                child.kill()?;
                child.wait()?;
                break None;
            }

            thread::sleep(Duration::from_millis(200));
        };
        let join = |handle: thread::ScopedJoinHandle<'_, std::io::Result<Vec<u8>>>| {
            handle
                .join()
                .map_err(|_| eyre!("output reader panicked"))?
                .map(|buf| String::from_utf8_lossy(&buf).into_owned())
                .wrap_err("could not read child output")
        };
        let stdout = join(stdout)?;
        let stderr = join(stderr)?;
        Ok(match exited {
            Some(status) => LiveRun::Exited {
                exit_code: status.code(),
                stdout,
                stderr,
            },
            None => LiveRun::TimedOut { stdout },
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finished_examples_log_cannot_skip_a_refresh() {
        let tmp = tempfile::tempdir().unwrap();
        let root = RepoRoot::resolve(Some(tmp.path().to_owned())).unwrap();
        let args = OracleSettings {
            cfgs: None,
            jobs: NonZeroUsize::MIN,
            timeout: 10,
            heap: "1g".into(),
            cache: TlcCache::new(tlc_cache::CacheSettings::Store {
                dir: root.join("store"),
                reads: tlc_cache::Reads::Refresh,
            }),
        };
        let model = ExampleModel {
            spec: "Spec.tla".into(),
            cfg: "Spec.cfg".into(),
            action_composition: false,
        };
        let log = root.join("spec-w1.log");
        let old = "Model checking completed. No error has been found.\n";
        assert_eq!(OracleLog::classify(old), OracleLog::Finished);
        fs::write(&log, old).unwrap();
        let result = oracle_run(&root, root.path(), root.path(), &model, &args, |cmd, _| {
            let mut args = cmd.get_args();
            assert!(args.any(|arg| arg == "-teSpecOutDir"));
            let traces = Path::new(args.next().unwrap());
            assert_ne!(traces, root.path());
            fs::write(traces.join("Spec_TTrace_123.tla"), "trace")?;
            Ok(LiveRun::Exited {
                exit_code: Some(12),
                stdout: "Error: Invariant Safe is violated.\n".into(),
                stderr: String::new(),
            })
        })
        .unwrap();
        assert_eq!(result, "Spec.cfg: Error: Invariant Safe is violated.");
        assert!(
            fs::read_to_string(&log)
                .unwrap()
                .contains("-teSpecOutDir <trace-dir>")
        );
        assert!(
            fs::read_to_string(log)
                .unwrap()
                .ends_with("Error: Invariant Safe is violated.\n")
        );
    }

    #[test]
    fn cfg_stem_matches_basename_suffix_strip() {
        assert_eq!(cfg_stem("MC_c8.cfg"), "MC_c8");
        assert_eq!(cfg_stem("dir/EWD998_N3_safety.cfg"), "EWD998_N3_safety");
        assert_eq!(cfg_stem("plain"), "plain");
        assert_eq!(cfg_stem(".cfg"), ".cfg");
    }

    #[test]
    fn noise_filter_matches_the_grep() {
        assert!(is_tlc_noise(
            "Progress(12) at 2026-01-01: 1 states generated"
        ));
        assert!(is_tlc_noise("Checkpointing of run states"));
        assert!(is_tlc_noise("Semantic processing of module Naturals"));
        assert!(is_tlc_noise("Parsing file /x/EWD998.tla"));
        assert!(!is_tlc_noise(
            "Model checking completed. No error has been found."
        ));
        assert!(!is_tlc_noise(" Progress is not at the start"));
    }

    #[test]
    fn oracle_logs_classify_and_summarize() {
        let done = "x\n13 states generated, 7 distinct states found, 0 states left on queue.\n\
                    Model checking completed. No error has been found.\n";
        assert_eq!(OracleLog::classify(done), OracleLog::Finished);
        assert_eq!(
            verdict_line(done),
            Some("13 states generated, 7 distinct states found, 0 states left on queue.")
        );
        let timeout = "Progress\n\nORACLE TIMEOUT after 5 s\n";
        assert_eq!(OracleLog::classify(timeout), OracleLog::TimedOut);
        assert_eq!(verdict_line(timeout), Some("ORACLE TIMEOUT after 5 s"));
        assert_eq!(OracleLog::classify("Starting...\n"), OracleLog::Unfinished);
        assert_eq!(
            oracle_slug("specifications/ewd840/EWD840_anim.cfg"),
            "ewd840_ewd840_anim"
        );
    }

    #[test]
    fn probe_helpers_parse_module_headers_counts_and_files() {
        let src = "\\* comment\n---- MODULE MyProbe_1 ----\nEXTENDS Naturals\n====\n";
        assert_eq!(extract_module_name(src).unwrap(), "MyProbe_1");
        assert!(extract_module_name("VARIABLE x\n").is_err());

        let out =
            "Progress\n4 states generated, 3 distinct states found, 0 states left on queue.\n";
        assert_eq!(parse_probe_counts(out), Some((4, 3)));
        assert_eq!(parse_probe_counts("Error: parsing failed\n"), None);

        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("inline.cfg");
        fs::write(&path, "INIT Init\n").unwrap();
        assert_eq!(
            resolve_inline_or_file(&format!("@{}", path.display())).unwrap(),
            "INIT Init\n"
        );
        assert_eq!(resolve_inline_or_file("INIT A\n").unwrap(), "INIT A\n");
    }

    #[test]
    fn probe_spec_cfg_resolves_relative_paths_across_directories() {
        let tmp = tempfile::tempdir().unwrap();
        let spec_dir = tmp.path().join("specs");
        let caller_dir = tmp.path().join("caller");
        let cfg_dir = caller_dir.join("cfgs");
        let scratch = tmp.path().join("scratch");
        fs::create_dir_all(&spec_dir).unwrap();
        fs::create_dir_all(&cfg_dir).unwrap();
        fs::create_dir_all(&scratch).unwrap();

        let spec = spec_dir.join("Foo.tla");
        let default_cfg = spec_dir.join("Foo.cfg");
        let sibling_cfg = spec_dir.join("Sibling.cfg");
        let caller_cfg = cfg_dir.join("Alt.cfg");
        fs::write(&spec, "---- MODULE Foo ----\n====\n").unwrap();
        fs::write(&default_cfg, "INIT Init\n").unwrap();
        fs::write(&sibling_cfg, "INIT InitS\n").unwrap();
        fs::write(&caller_cfg, "INIT InitC\n").unwrap();

        let from_caller =
            resolve_probe_spec_cfg(&spec, Some("cfgs/Alt.cfg"), &caller_dir, &scratch).unwrap();
        assert_eq!(
            PathBuf::from(&from_caller),
            caller_cfg.canonicalize().unwrap()
        );
        assert!(Path::new(&from_caller).is_absolute());

        let from_spec =
            resolve_probe_spec_cfg(&spec, Some("Sibling.cfg"), &caller_dir, &scratch).unwrap();
        assert_eq!(
            PathBuf::from(&from_spec),
            sibling_cfg.canonicalize().unwrap()
        );
        assert!(Path::new(&from_spec).is_absolute());

        let from_default = resolve_probe_spec_cfg(&spec, None, &caller_dir, &scratch).unwrap();
        assert_eq!(
            PathBuf::from(&from_default),
            default_cfg.canonicalize().unwrap()
        );

        let from_at =
            resolve_probe_spec_cfg(&spec, Some("@cfgs/Alt.cfg"), &caller_dir, &scratch).unwrap();
        assert_eq!(fs::read_to_string(&from_at).unwrap(), "INIT InitC\n");
    }
}
