//! `cargo xtask verify-conformance`: reproducible side-by-side conformance gate comparing
//! `warpspec` against `tools/tla2tools.jar` on TLC's `test-model` suite and/or the `pstack`
//! statechart corpus, emitting structured pass/refuse/mismatch JSON, Markdown, and TSV reports.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use color_eyre::eyre::{Context, Result, bail};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::tlc_suite::{self, Model, Run};
use crate::util::{Waited, capture, capture_now};

/// Subpath of the `pstack` statechart corpus inside a `pstack` checkout
const PSTACK_CORPUS_SUBPATH: &str = "skills/statechart/scripts/test/corpus";
/// Default location of a local `pstack` checkout relative to the repository root
const PSTACK_DEFAULT_REL: &str = "_scratch/pstack";

/// One conformance suite target to run
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuiteTarget {
    /// Short name recorded in JSON/Markdown (`pstack` or `tlc-test-model`)
    pub name: String,
    /// Root directory containing `.tla`/`.cfg` models
    pub root: PathBuf,
}

/// Configuration for [`run`]
#[derive(Debug)]
pub struct ConformanceOpts {
    pub suites: Vec<SuiteTarget>,
    pub jar: PathBuf,
    pub community_modules_dir: Option<PathBuf>,
    pub warpspec: PathBuf,
    pub cache_dir: Option<PathBuf>,
    pub tlc_cache: PathBuf,
    pub jobs: usize,
    pub threads: usize,
    pub timeout: Duration,
    pub only: Vec<String>,
    pub no_cache: bool,
    pub out_dir: PathBuf,
    pub json_out: PathBuf,
    pub markdown_out: PathBuf,
}

/// Classification of one side-by-side model check
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Pass,
    Refused,
    Mismatch,
    Timeout,
    HarnessError,
}

impl Status {
    pub const ALL: [Self; 5] = [
        Self::Pass,
        Self::Refused,
        Self::Mismatch,
        Self::Timeout,
        Self::HarnessError,
    ];

    pub fn label(self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Refused => "refused",
            Self::Mismatch => "mismatch",
            Self::Timeout => "timeout",
            Self::HarnessError => "harness_error",
        }
    }
}

/// Counts by [`Status`]
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Totals {
    pub total: usize,
    pub pass: usize,
    pub refused: usize,
    pub mismatch: usize,
    pub timeout: usize,
    pub harness_error: usize,
}

impl Totals {
    pub fn record(&mut self, status: Status) {
        self.total += 1;
        match status {
            Status::Pass => self.pass += 1,
            Status::Refused => self.refused += 1,
            Status::Mismatch => self.mismatch += 1,
            Status::Timeout => self.timeout += 1,
            Status::HarnessError => self.harness_error += 1,
        }
    }

    pub fn add(&mut self, other: &Self) {
        self.total += other.total;
        self.pass += other.pass;
        self.refused += other.refused;
        self.mismatch += other.mismatch;
        self.timeout += other.timeout;
        self.harness_error += other.harness_error;
    }

    pub fn passed(&self) -> bool {
        self.mismatch == 0 && self.harness_error == 0
    }
}

/// Serialized outcome of one checker run
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "state", rename_all = "snake_case")]
pub enum RunSummary {
    Done {
        exit: i32,
        distinct: Option<u64>,
        generated: Option<u64>,
        #[serde(skip_serializing_if = "String::is_empty", default)]
        result: String,
        #[serde(skip_serializing_if = "String::is_empty", default)]
        error: String,
    },
    Timeout,
    NoVerdict {
        exit: i32,
        detail: String,
    },
}

impl From<&Run> for RunSummary {
    fn from(r: &Run) -> Self {
        match r {
            Run::Done {
                exit,
                distinct,
                generated,
                result,
                error,
            } => Self::Done {
                exit: *exit,
                distinct: *distinct,
                generated: *generated,
                result: result.clone(),
                error: error.clone(),
            },
            Run::Timeout => Self::Timeout,
            Run::NoVerdict { exit, detail } => Self::NoVerdict {
                exit: *exit,
                detail: detail.clone(),
            },
        }
    }
}

/// One model's side-by-side result
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ModelReport {
    pub name: String,
    pub spec: String,
    pub cfg: String,
    pub status: Status,
    pub detail: String,
    pub tlc: RunSummary,
    pub warpspec: RunSummary,
    pub tlc_s: f64,
    pub warpspec_s: f64,
}

/// Summary of one conformance suite (`pstack` or `tlc-test-model`)
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SuiteReport {
    pub name: String,
    pub root: String,
    pub unpaired_cfgs: usize,
    pub duration_s: f64,
    pub totals: Totals,
    pub models: Vec<ModelReport>,
}

/// Top-level structured report written to `summary.json`
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ConformanceReport {
    pub warpspec_bin: String,
    pub tla2tools_jar: String,
    pub threads: usize,
    pub timeout_s: u64,
    pub passed: bool,
    pub totals: Totals,
    pub suites: Vec<SuiteReport>,
}

/// Classify a `(tlc, warpspec)` run pair into `pass`, `refused`, `mismatch`, `timeout`, or
/// `harness_error`.
pub fn classify(tlc: &Run, ws: &Run) -> (Status, String) {
    let (
        Run::Done {
            exit: te,
            distinct: td,
            error: terr,
            ..
        },
        Run::Done {
            exit: we,
            distinct: wd,
            result: wres,
            error: werr,
            ..
        },
    ) = (tlc, ws)
    else {
        return match (tlc, ws) {
            (Run::NoVerdict { exit, detail }, _) | (_, Run::NoVerdict { exit, detail }) => (
                Status::HarnessError,
                format!("no verdict, exit {exit}: {detail}"),
            ),
            (Run::Timeout, Run::Timeout) => (Status::Timeout, "both timed out".into()),
            (Run::Timeout, _) => (Status::Timeout, "TLC timed out".into()),
            _ => (Status::Timeout, "warpspec timed out".into()),
        };
    };

    if te == we {
        return match (te, td, wd) {
            (0, Some(t), Some(w)) if t != w => (
                Status::Mismatch,
                format!("both pass, TLC finds {t} distinct states, warpspec {w}"),
            ),
            _ => (Status::Pass, String::new()),
        };
    }

    let refused = *we == 1
        && matches!(
            wres.as_str(),
            "stopped:generation" | "stopped:encoding_overflow" | "stopped:capacity"
        );
    if refused {
        return (Status::Refused, format!("{wres}: {werr}"));
    }

    let missed = match (te, we) {
        (0, 10..=14) => "warpspec reports a violation TLC does not; ",
        (10..=14, 0) => "warpspec misses TLC's violation; ",
        _ => "",
    };
    (
        Status::Mismatch,
        format!("{missed}TLC exits {te} ({terr}), warpspec {we} ({wres}: {werr})"),
    )
}

/// Resolve the `pstack` statechart corpus directory from an explicit override or the repo's
/// `_scratch/pstack` (checking the main checkout when run from a linked git worktree).
pub fn resolve_pstack_dir(root: &Path, explicit: Option<&Path>) -> Result<PathBuf> {
    if let Some(dir) = explicit {
        let abs = crate::util::absolute(dir)?;
        let sub = abs.join(PSTACK_CORPUS_SUBPATH);
        if sub.is_dir() {
            return Ok(sub);
        }
        if abs.is_dir() {
            return Ok(abs);
        }
        bail!("pstack directory {} does not exist", abs.display());
    }

    let own = root.join(PSTACK_DEFAULT_REL).join(PSTACK_CORPUS_SUBPATH);
    if own.is_dir() {
        return Ok(own);
    }
    if let Some(main) = main_checkout_root(root) {
        let shared = main.join(PSTACK_DEFAULT_REL).join(PSTACK_CORPUS_SUBPATH);
        if shared.is_dir() {
            return Ok(shared);
        }
    }
    bail!(
        "{} is missing; pass --pstack-dir <DIR> pointing to a pstack checkout or statechart corpus",
        own.display()
    )
}

/// Resolve TLC's `test-model` directory, accepting either `test-model` itself or a
/// `tlaplus/tlaplus` checkout root containing `tlatools/org.lamport.tlatools/test-model`.
pub fn resolve_test_model_dir(dir: &Path) -> Result<PathBuf> {
    let abs = crate::util::absolute(dir)?;
    let nested = abs.join(tlc_suite::TEST_MODEL);
    if nested.is_dir() {
        return Ok(nested);
    }
    if abs.is_dir() {
        return Ok(abs);
    }
    bail!("TLC test-model directory {} does not exist", abs.display())
}

fn main_checkout_root(root: &Path) -> Option<PathBuf> {
    let out = Command::new("git")
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
        .current_dir(root)
        .output()
        .ok()
        .filter(|o| o.status.success())?;
    let common = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    common.parent().map(Path::to_path_buf)
}

/// Run all requested conformance suites and write JSON, Markdown, and TSV reports.
pub fn run(opts: &ConformanceOpts) -> Result<ConformanceReport> {
    if opts.suites.is_empty() {
        bail!("no conformance suite selected; pass --pstack and/or --tlc-test-model <DIR>");
    }
    if !opts.jar.is_file() {
        bail!("{} is missing; TLC is the oracle", opts.jar.display());
    }
    if !opts.warpspec.is_file() {
        bail!(
            "{} is missing; build warpspec first",
            opts.warpspec.display()
        );
    }

    fs::create_dir_all(&opts.tlc_cache)?;
    fs::create_dir_all(&opts.out_dir)?;

    let deps_jar = opts.jar.with_file_name("CommunityModules-deps.jar");
    let deps_jar = deps_jar.is_file().then_some(deps_jar);

    let mut suite_reports = Vec::with_capacity(opts.suites.len());
    let mut overall_totals = Totals::default();

    for suite in &opts.suites {
        let report = run_suite(opts, suite, deps_jar.as_deref())?;
        overall_totals.add(&report.totals);
        suite_reports.push(report);
    }

    let report = ConformanceReport {
        warpspec_bin: opts.warpspec.display().to_string(),
        tla2tools_jar: opts.jar.display().to_string(),
        threads: opts.threads,
        timeout_s: opts.timeout.as_secs(),
        passed: overall_totals.passed(),
        totals: overall_totals,
        suites: suite_reports,
    };

    if let Some(parent) = opts.json_out.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(
        &opts.json_out,
        serde_json::to_string_pretty(&report)? + "\n",
    )
    .wrap_err_with(|| format!("write {}", opts.json_out.display()))?;

    let markdown = render_markdown(&report);
    if let Some(parent) = opts.markdown_out.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(&opts.markdown_out, &markdown)
        .wrap_err_with(|| format!("write {}", opts.markdown_out.display()))?;

    write_tsv(&opts.out_dir.join("models.tsv"), &report)?;

    println!(
        "verify-conformance: {} models across {} suite(s): {} pass, {} refused, {} mismatch, {} timeout, {} harness_error -> {}",
        report.totals.total,
        report.suites.len(),
        report.totals.pass,
        report.totals.refused,
        report.totals.mismatch,
        report.totals.timeout,
        report.totals.harness_error,
        if report.passed { "PASS" } else { "FAIL" }
    );
    println!("  json:     {}", opts.json_out.display());
    println!("  markdown: {}", opts.markdown_out.display());

    Ok(report)
}

fn run_suite(
    opts: &ConformanceOpts,
    suite: &SuiteTarget,
    deps_jar: Option<&Path>,
) -> Result<SuiteReport> {
    let (mut models, unpaired) = tlc_suite::models(&suite.root)?;
    if !opts.only.is_empty() {
        models.retain(|m| opts.only.iter().any(|o| m.name.contains(o.as_str())));
    }
    if models.is_empty() {
        bail!(
            "suite {} ({}) matched 0 models (--only {:?})",
            suite.name,
            suite.root.display(),
            opts.only
        );
    }

    let meta = std::env::temp_dir().join(format!(
        "warpspec-conformance-{}-{}",
        suite.name,
        std::process::id()
    ));
    if meta.exists() {
        let _ = fs::remove_dir_all(&meta);
    }
    fs::create_dir_all(&meta)?;

    let oracle = TlcOracle {
        jar: &opts.jar,
        deps_jar,
        community_modules_dir: opts.community_modules_dir.as_deref(),
        suite_root: &suite.root,
        toolchain: toolchain_digest(&opts.jar, deps_jar, &suite.root)?,
        cache: &opts.tlc_cache,
        meta: &meta,
        no_cache: opts.no_cache,
        timeout: opts.timeout,
    };

    println!(
        "conformance [{}]: {} models ({} unpaired cfgs), {} jobs, {} threads, {}s timeout",
        suite.name,
        models.len(),
        unpaired.len(),
        opts.jobs,
        opts.threads,
        opts.timeout.as_secs()
    );

    let started = Instant::now();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(opts.jobs.max(1))
        .build()?;

    let rows: Vec<ModelReport> = pool.install(|| {
        models
            .par_iter()
            .map(|m| -> Result<ModelReport> {
                let t0 = Instant::now();
                let tlc = oracle.run(m)?;
                let tlc_s = t0.elapsed().as_secs_f64();

                let t1 = Instant::now();
                let ws = run_warpspec(opts, m)?;
                let warpspec_s = t1.elapsed().as_secs_f64();

                let (status, detail) = classify(&tlc, &ws);
                println!("  [{:<14}] {:<13} {}", suite.name, status.label(), m.name);
                Ok(ModelReport {
                    name: m.name.clone(),
                    spec: format!("{}.tla", m.spec),
                    cfg: m.cfg.clone(),
                    status,
                    detail,
                    tlc: RunSummary::from(&tlc),
                    warpspec: RunSummary::from(&ws),
                    tlc_s,
                    warpspec_s,
                })
            })
            .collect::<Result<Vec<_>>>()
    })?;

    let _ = fs::remove_dir_all(&meta);

    let mut totals = Totals::default();
    for r in &rows {
        totals.record(r.status);
    }

    Ok(SuiteReport {
        name: suite.name.clone(),
        root: suite.root.display().to_string(),
        unpaired_cfgs: unpaired.len(),
        duration_s: started.elapsed().as_secs_f64(),
        totals,
        models: rows,
    })
}

fn run_warpspec(opts: &ConformanceOpts, m: &Model) -> Result<Run> {
    let mut cmd = Command::new(&opts.warpspec);
    cmd.current_dir(&m.dir)
        .arg("check")
        .arg(format!("{}.tla", m.spec))
        .arg(&m.cfg)
        .args(["--cpu", "--tlc-ints", "--json", "--threads"])
        .arg(opts.threads.max(1).to_string())
        .env("WARPSPEC_NO_GPU", "1");
    if let Some(c) = &opts.cache_dir {
        cmd.arg("--cache-dir").arg(c);
    }
    Ok(match capture(&mut cmd, Some(opts.timeout))? {
        Waited::TimedOut => Run::Timeout,
        Waited::Done(c) => tlc_suite::warpspec_run(c.status.code().unwrap_or(-1), &c.stdout),
    })
}

const JVM: [&str; 3] = [
    "-XX:+UseParallelGC",
    "-Xmx4g",
    "-Dtlc2.tool.impl.Tool.cdot=true",
];

const TLC_FLAGS: [&str; 7] = [
    "-workers",
    "1",
    "-noGenerateSpecTE",
    "-seed",
    "0",
    "-fp",
    "0",
];

const JAVA_ENV: [&str; 3] = ["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"];

struct TlcOracle<'a> {
    jar: &'a Path,
    deps_jar: Option<&'a Path>,
    community_modules_dir: Option<&'a Path>,
    suite_root: &'a Path,
    toolchain: String,
    cache: &'a Path,
    meta: &'a Path,
    no_cache: bool,
    timeout: Duration,
}

impl TlcOracle<'_> {
    fn run(&self, m: &Model) -> Result<Run> {
        let key = self.key(m)?;
        let cached = self.cache.join(format!("{key}.json"));
        if !self.no_cache
            && let Ok(text) = fs::read_to_string(&cached)
            && let Ok(run @ Run::Done { .. }) = serde_json::from_str(&text)
        {
            return Ok(run);
        }

        let mut cp_entries: Vec<&Path> = vec![self.jar];
        if let Some(deps) = self.deps_jar {
            cp_entries.push(deps);
        }
        cp_entries.push(self.suite_root);
        let classpath = std::env::join_paths(cp_entries)
            .wrap_err("a classpath entry holds the path separator")?;

        let safe_name = m.name.replace(['/', '\\', ' '], "_");
        let metadir = self.meta.join(safe_name);
        let mut cmd = Command::new("java");
        cmd.current_dir(&m.dir).args(JVM);
        if let Some(cm) = self.community_modules_dir
            && cm.is_dir()
        {
            cmd.arg(format!("-DTLA-Library={}", cm.display()));
        }
        cmd.arg("-cp")
            .arg(&classpath)
            .arg("tlc2.TLC")
            .args(TLC_FLAGS)
            .arg("-metadir")
            .arg(&metadir)
            .arg("-config")
            .arg(&m.cfg)
            .arg(&m.spec);

        let run = match capture(&mut cmd, Some(self.timeout))? {
            Waited::TimedOut => Run::Timeout,
            Waited::Done(c) => tlc_suite::tlc_run(c.status.code().unwrap_or(-1), &c.both()),
        };
        let _ = fs::remove_dir_all(&metadir);

        if matches!(run, Run::Done { .. }) {
            let _ = fs::write(&cached, serde_json::to_string(&run)?);
        }
        Ok(run)
    }

    fn key(&self, m: &Model) -> Result<String> {
        let mut hash = Sha256::new();
        let mut field = |bytes: &[u8]| {
            hash.update(bytes);
            hash.update([0]);
        };
        field(b"conformance-v1");
        field(self.toolchain.as_bytes());
        for a in JVM {
            field(a.as_bytes());
        }
        for a in TLC_FLAGS {
            field(a.as_bytes());
        }
        field(m.name.as_bytes());
        field(m.spec.as_bytes());
        field(m.cfg.as_bytes());
        field(if self.community_modules_dir.is_some_and(Path::is_dir) {
            b"cm:dir"
        } else {
            b"cm:none"
        });
        for var in JAVA_ENV {
            field(var.as_bytes());
            field(std::env::var_os(var).unwrap_or_default().as_encoded_bytes());
        }
        let mut files: Vec<PathBuf> = fs::read_dir(&m.dir)
            .wrap_err_with(|| format!("read {}", m.dir.display()))?
            .map(|e| e.map(|e| e.path()))
            .collect::<std::io::Result<_>>()?;
        files.retain(|p| p.is_file());
        files.sort();
        for f in files {
            field(f.file_name().unwrap_or_default().as_encoded_bytes());
            field(&fs::read(&f).wrap_err_with(|| format!("read {}", f.display()))?);
        }
        Ok(hex(&hash.finalize()))
    }
}

fn toolchain_digest(jar: &Path, deps_jar: Option<&Path>, suite_root: &Path) -> Result<String> {
    let mut hash = Sha256::new();
    let version = capture_now(Command::new("java").arg("-version")).wrap_err("run java")?;
    if !version.status.success() {
        bail!("java -version failed: {}", version.both().trim());
    }
    hash.update(version.both().as_bytes());
    hash.update([0]);
    hash.update(Sha256::digest(
        fs::read(jar).wrap_err_with(|| format!("read {}", jar.display()))?,
    ));
    if let Some(deps) = deps_jar {
        hash.update(Sha256::digest(
            fs::read(deps).wrap_err_with(|| format!("read {}", deps.display()))?,
        ));
    }
    let mut classes = Vec::new();
    let mut dirs = vec![suite_root.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        for e in fs::read_dir(&dir).wrap_err_with(|| format!("read {}", dir.display()))? {
            let p = e?.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|e| e == "class") {
                classes.push(p);
            }
        }
    }
    classes.sort();
    for c in classes {
        hash.update(
            c.strip_prefix(suite_root)
                .unwrap_or(&c)
                .as_os_str()
                .as_encoded_bytes(),
        );
        hash.update([0]);
        hash.update(Sha256::digest(
            fs::read(&c).wrap_err_with(|| format!("read {}", c.display()))?,
        ));
    }
    Ok(hex(&hash.finalize()))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

fn write_tsv(path: &Path, report: &ConformanceReport) -> Result<()> {
    let mut out = String::from(
        "suite\tmodel\tspec\tcfg\tstatus\ttlc_exit\ttlc_distinct\twarpspec_exit\twarpspec_result\twarpspec_distinct\tdetail\ttlc_s\twarpspec_s\n",
    );
    let cols = |r: &RunSummary| -> (String, String, String) {
        match r {
            RunSummary::Done {
                exit,
                distinct,
                result,
                ..
            } => (
                exit.to_string(),
                distinct.map(|d| d.to_string()).unwrap_or_default(),
                result.clone(),
            ),
            RunSummary::Timeout => ("timeout".into(), String::new(), String::new()),
            RunSummary::NoVerdict { exit, .. } => {
                (format!("no_verdict:{exit}"), String::new(), String::new())
            }
        }
    };
    for s in &report.suites {
        for m in &s.models {
            let (te, td, _) = cols(&m.tlc);
            let (we, wd, wres) = cols(&m.warpspec);
            let detail = m.detail.replace(['\t', '\n'], " ");
            let _ = writeln!(
                out,
                "{}\t{}\t{}\t{}\t{}\t{te}\t{td}\t{we}\t{wres}\t{wd}\t{detail}\t{:.2}\t{:.2}",
                s.name,
                m.name,
                m.spec,
                m.cfg,
                m.status.label(),
                m.tlc_s,
                m.warpspec_s
            );
        }
    }
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, out).wrap_err_with(|| format!("write {}", path.display()))
}

/// Render a human-readable Markdown conformance report.
pub fn render_markdown(report: &ConformanceReport) -> String {
    let mut md = String::new();
    let badge = if report.passed { "PASS" } else { "FAIL" };
    let _ = writeln!(md, "# WarpSpec Conformance Report ({badge})\n");
    let _ = writeln!(md, "- **warpspec:** `{}`", report.warpspec_bin);
    let _ = writeln!(md, "- **TLC jar:** `{}`", report.tla2tools_jar);
    let _ = writeln!(
        md,
        "- **Settings:** threads={}, timeout={}s\n",
        report.threads, report.timeout_s
    );

    let _ = writeln!(md, "## Suite Summary\n");
    let _ = writeln!(
        md,
        "| Suite | Total | Pass | Refused | Mismatch | Timeout | Harness Error | Duration |"
    );
    let _ = writeln!(
        md,
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    for s in &report.suites {
        let _ = writeln!(
            md,
            "| `{}` | {} | {} | {} | {} | {} | {} | {:.1}s |",
            s.name,
            s.totals.total,
            s.totals.pass,
            s.totals.refused,
            s.totals.mismatch,
            s.totals.timeout,
            s.totals.harness_error,
            s.duration_s
        );
    }
    let _ = writeln!(
        md,
        "| **Total** | **{}** | **{}** | **{}** | **{}** | **{}** | **{}** | - |\n",
        report.totals.total,
        report.totals.pass,
        report.totals.refused,
        report.totals.mismatch,
        report.totals.timeout,
        report.totals.harness_error
    );

    for s in &report.suites {
        let problems: Vec<&ModelReport> = s
            .models
            .iter()
            .filter(|m| matches!(m.status, Status::Mismatch | Status::HarnessError))
            .collect();
        if !problems.is_empty() {
            let _ = writeln!(md, "## Mismatches & Harness Errors (`{}`)\n", s.name);
            let _ = writeln!(md, "| Model | Status | Detail |");
            let _ = writeln!(md, "| --- | --- | --- |");
            for m in problems {
                let detail = m.detail.replace('|', "\\|");
                let _ = writeln!(md, "| `{}` | `{}` | {detail} |", m.name, m.status.label());
            }
            md.push('\n');
        }

        let refused: Vec<&ModelReport> = s
            .models
            .iter()
            .filter(|m| matches!(m.status, Status::Refused | Status::Timeout))
            .collect();
        if !refused.is_empty() {
            let _ = writeln!(md, "## Refused & Timed Out (`{}`)\n", s.name);
            let _ = writeln!(md, "| Model | Status | Detail |");
            let _ = writeln!(md, "| --- | --- | --- |");
            for m in refused {
                let detail = m.detail.replace('|', "\\|");
                let _ = writeln!(md, "| `{}` | `{}` | {detail} |", m.name, m.status.label());
            }
            md.push('\n');
        }

        let _ = writeln!(
            md,
            "<details>\n<summary>All models in `{}` ({})</summary>\n",
            s.name,
            s.models.len()
        );
        let _ = writeln!(
            md,
            "| Model | Status | TLC (exit / distinct) | warpspec (exit / distinct) | Detail |"
        );
        let _ = writeln!(md, "| --- | --- | --- | --- | --- |");
        let fmt_run = |r: &RunSummary| match r {
            RunSummary::Done { exit, distinct, .. } => match distinct {
                Some(d) => format!("{exit} / {d}"),
                None => format!("{exit} / -"),
            },
            RunSummary::Timeout => "timeout".into(),
            RunSummary::NoVerdict { exit, .. } => format!("no_verdict:{exit}"),
        };
        for m in &s.models {
            let detail = m.detail.replace('|', "\\|");
            let _ = writeln!(
                md,
                "| `{}` | `{}` | {} | {} | {detail} |",
                m.name,
                m.status.label(),
                fmt_run(&m.tlc),
                fmt_run(&m.warpspec)
            );
        }
        let _ = writeln!(md, "\n</details>\n");
    }

    // Include a deterministic status count map comment for quick scanning
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for s in &report.suites {
        for m in &s.models {
            *counts.entry(m.status.label()).or_default() += 1;
        }
    }
    let summary_line = Status::ALL
        .iter()
        .map(|st| {
            format!(
                "{}={}",
                st.label(),
                counts.get(st.label()).copied().unwrap_or(0)
            )
        })
        .collect::<Vec<_>>()
        .join(" ");
    let _ = writeln!(md, "<!-- conformance-totals: {summary_line} -->");
    md
}

#[cfg(test)]
mod tests {
    use super::*;

    fn done(exit: i32, distinct: Option<u64>, result: &str, error: &str) -> Run {
        Run::Done {
            exit,
            distinct,
            generated: None,
            result: result.into(),
            error: error.into(),
        }
    }

    #[test]
    fn classify_separates_pass_refused_mismatch_timeout_and_harness_error() {
        assert_eq!(
            classify(&done(0, Some(10), "", ""), &done(0, Some(10), "ok", "")).0,
            Status::Pass
        );
        assert_eq!(
            classify(&done(12, None, "", ""), &done(12, None, "violation", "")).0,
            Status::Pass
        );
        assert_eq!(
            classify(&done(0, Some(10), "", ""), &done(0, Some(11), "ok", "")).0,
            Status::Mismatch
        );
        for stop in [
            "stopped:generation",
            "stopped:encoding_overflow",
            "stopped:capacity",
        ] {
            assert_eq!(
                classify(&done(0, Some(5), "", ""), &done(1, None, stop, "limit")).0,
                Status::Refused,
                "{stop}"
            );
        }
        assert_eq!(
            classify(
                &done(0, Some(5), "", ""),
                &done(1, None, "stopped:runner", "crash")
            )
            .0,
            Status::Mismatch
        );
        assert_eq!(
            classify(&done(12, None, "", ""), &done(0, Some(5), "ok", "")).0,
            Status::Mismatch
        );
        assert_eq!(
            classify(&Run::Timeout, &done(0, Some(5), "ok", "")).0,
            Status::Timeout
        );
        assert_eq!(
            classify(
                &Run::NoVerdict {
                    exit: 1,
                    detail: "no jvm".into()
                },
                &done(0, Some(5), "ok", "")
            )
            .0,
            Status::HarnessError
        );
    }

    #[test]
    fn resolve_dirs_accept_repo_root_or_corpus_subpath() {
        let tmp = tempfile::tempdir().unwrap();
        let pstack_root = tmp.path().join("pstack");
        let corpus = pstack_root.join(PSTACK_CORPUS_SUBPATH);
        fs::create_dir_all(&corpus).unwrap();
        assert_eq!(
            resolve_pstack_dir(tmp.path(), Some(&pstack_root)).unwrap(),
            corpus
        );
        assert_eq!(
            resolve_pstack_dir(tmp.path(), Some(&corpus)).unwrap(),
            corpus
        );

        let tlaplus_root = tmp.path().join("tlaplus");
        let test_model = tlaplus_root.join(tlc_suite::TEST_MODEL);
        fs::create_dir_all(&test_model).unwrap();
        assert_eq!(resolve_test_model_dir(&tlaplus_root).unwrap(), test_model);
        assert_eq!(resolve_test_model_dir(&test_model).unwrap(), test_model);
    }

    #[test]
    fn markdown_and_tsv_render_cleanly() {
        let report = ConformanceReport {
            warpspec_bin: "/bin/warpspec".into(),
            tla2tools_jar: "/tools/tla2tools.jar".into(),
            threads: 1,
            timeout_s: 120,
            passed: false,
            totals: Totals {
                total: 3,
                pass: 1,
                refused: 1,
                mismatch: 1,
                timeout: 0,
                harness_error: 0,
            },
            suites: vec![SuiteReport {
                name: "pstack".into(),
                root: "/tmp/pstack".into(),
                unpaired_cfgs: 0,
                duration_s: 1.5,
                totals: Totals {
                    total: 3,
                    pass: 1,
                    refused: 1,
                    mismatch: 1,
                    timeout: 0,
                    harness_error: 0,
                },
                models: vec![
                    ModelReport {
                        name: "Counter/Counter".into(),
                        spec: "Counter.tla".into(),
                        cfg: "Counter.cfg".into(),
                        status: Status::Pass,
                        detail: String::new(),
                        tlc: RunSummary::Done {
                            exit: 0,
                            distinct: Some(4),
                            generated: Some(4),
                            result: String::new(),
                            error: String::new(),
                        },
                        warpspec: RunSummary::Done {
                            exit: 0,
                            distinct: Some(4),
                            generated: Some(4),
                            result: "ok".into(),
                            error: String::new(),
                        },
                        tlc_s: 0.4,
                        warpspec_s: 0.1,
                    },
                    ModelReport {
                        name: "Refused/Refused".into(),
                        spec: "Refused.tla".into(),
                        cfg: "Refused.cfg".into(),
                        status: Status::Refused,
                        detail: "stopped:generation: unsupported".into(),
                        tlc: RunSummary::Done {
                            exit: 0,
                            distinct: Some(2),
                            generated: Some(2),
                            result: String::new(),
                            error: String::new(),
                        },
                        warpspec: RunSummary::Done {
                            exit: 1,
                            distinct: None,
                            generated: None,
                            result: "stopped:generation".into(),
                            error: "unsupported".into(),
                        },
                        tlc_s: 0.3,
                        warpspec_s: 0.1,
                    },
                    ModelReport {
                        name: "Bad/Bad".into(),
                        spec: "Bad.tla".into(),
                        cfg: "Bad.cfg".into(),
                        status: Status::Mismatch,
                        detail: "TLC exits 0 (), warpspec 13 (violation: )".into(),
                        tlc: RunSummary::Done {
                            exit: 0,
                            distinct: Some(3),
                            generated: Some(3),
                            result: String::new(),
                            error: String::new(),
                        },
                        warpspec: RunSummary::Done {
                            exit: 13,
                            distinct: Some(3),
                            generated: Some(3),
                            result: "violation".into(),
                            error: String::new(),
                        },
                        tlc_s: 0.3,
                        warpspec_s: 0.2,
                    },
                ],
            }],
        };

        let md = render_markdown(&report);
        assert!(md.contains("# WarpSpec Conformance Report (FAIL)"));
        assert!(md.contains("`pstack`"));
        assert!(md.contains("## Mismatches & Harness Errors (`pstack`)"));
        assert!(md.contains("## Refused & Timed Out (`pstack`)"));
        assert!(md.contains("pass=1 refused=1 mismatch=1 timeout=0 harness_error=0"));

        let tmp = tempfile::tempdir().unwrap();
        let tsv = tmp.path().join("models.tsv");
        write_tsv(&tsv, &report).unwrap();
        let text = fs::read_to_string(&tsv).unwrap();
        assert_eq!(text.lines().count(), 4);
        assert!(
            text.contains(
                "pstack\tCounter/Counter\tCounter.tla\tCounter.cfg\tpass\t0\t4\t0\tok\t4"
            )
        );
    }
}
