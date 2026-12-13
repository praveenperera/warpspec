//! `cargo xtask verify-conformance`: reproducible side-by-side conformance gate comparing
//! `warpspec` against `tools/tla2tools.jar` on the suites [`super::suites`] pins (TLC's
//! `test-model`, the `pstack` statechart corpus, the TLA+ Foundation's ValidationTestSuite,
//! CommunityModules' tests, model-checker-hardening's reports, and TLC's value and module
//! semantics models), emitting structured pass/refuse/mismatch JSON, Markdown, and TSV reports.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;
use std::time::{Duration, Instant};

use color_eyre::eyre::{Context, Result, bail};
use rayon::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

use super::tlc_suite::{self, Model, Run};
use crate::fuzz::adapter::{generator_crashed, init_outside_encoding};
use crate::util::{Waited, absolute, capture, capture_now};

/// Subpath of the `pstack` statechart corpus inside a `pstack` checkout
const PSTACK_CORPUS_SUBPATH: &str = "skills/statechart/scripts/test/corpus";
/// Default location of a local `pstack` checkout relative to the repository root
const PSTACK_DEFAULT_REL: &str = "_scratch/pstack";

/// One conformance suite target to run
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuiteTarget {
    /// Short name recorded in JSON/Markdown, such as `pstack` or `validation-test-suite`
    pub name: String,
    /// Root directory of the suite's models, on TLC's classpath for the Java overrides there
    pub root: PathBuf,
    /// The models to check
    pub models: Vec<SuiteModel>,
    /// The cfgs or modules no model could be made of
    pub unpaired: Vec<String>,
    /// The CommunityModules jar TLC runs with instead of the one beside `tla2tools.jar`
    pub deps_jar: Option<PathBuf>,
    /// The module library TLC gets as `-DTLA-Library` instead of the CommunityModules checkout
    pub library: Option<PathBuf>,
    /// Environment variables both checkers run with
    pub env: Vec<(String, String)>,
}

impl SuiteTarget {
    /// Every cfg under `root` paired with its spec, as [`tlc_suite::models`] pairs them
    pub fn discover(name: &str, root: PathBuf) -> Result<Self> {
        let root = absolute(&root)?;
        let (models, unpaired) = tlc_suite::models(&root)?;
        Ok(Self {
            name: name.into(),
            root,
            models: models
                .into_iter()
                .map(|model| SuiteModel {
                    model,
                    lib: Vec::new(),
                    aliases: Vec::new(),
                })
                .collect(),
            unpaired,
            deps_jar: None,
            library: None,
            env: Vec::new(),
        })
    }
}

/// One model of a suite and the extra module directories it needs
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuiteModel {
    pub model: Model,
    /// Directories searched for modules after the model's own: TLC's `-DTLA-Library` and
    /// warpspec's `--lib`
    pub lib: Vec<PathBuf>,
    /// Other names the suite writes this same model under, which `--only` matches too
    pub aliases: Vec<String>,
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
        #[serde(skip_serializing_if = "Option::is_none", default)]
        violation: Option<String>,
        /// The states of the violation's trace, where the run printed one
        #[serde(skip_serializing_if = "Option::is_none", default)]
        trace: Option<usize>,
        #[serde(skip_serializing_if = "String::is_empty", default)]
        error: String,
        #[serde(skip_serializing_if = "std::ops::Not::not", default)]
        unreduced_symmetry_liveness: bool,
    },
    Timeout,
    NoVerdict {
        exit: i32,
        detail: String,
    },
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

// TLC names a check split out of a PROPERTY conjunct by where the conjunct is written
// (`line 10, col 40 to line 10, col 51 of module M`), so a name may hold spaces
static TLC_INV_VIOLATED: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^Error: Invariant (.+?) is violated").expect("valid regex"));
static TLC_TEMP_VIOLATED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^Error: Temporal property (.+?) was violated").expect("valid regex")
});
static TLC_ACTION_PROP_VIOLATED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^Error: Action property (.+?) is violated").expect("valid regex")
});
static TLC_INIT_PROP_VIOLATED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^Error: Property (.+?) is violated by the initial state").expect("valid regex")
});

static TLC_TRACE_STATE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^State \d+: ").expect("valid regex"));

/// The states of the trace TLC printed: an initial state's violation prints that one state
/// with no `State 1:` header
fn tlc_trace_len(output: &str) -> Option<usize> {
    if output.contains("is violated by the initial state:") {
        return Some(1);
    }
    let n = TLC_TRACE_STATE.find_iter(output).count();
    (n > 0).then_some(n)
}

/// Parse TLC's exit status and combined output into a [`RunSummary`].
pub fn parse_tlc_run(exit: i32, output: &str) -> RunSummary {
    match tlc_suite::tlc_run(exit, output) {
        Run::Done {
            exit,
            distinct,
            generated,
            // this gate compares counts and traces, not the search's depth
            depth: _,
            result,
            error,
        } => {
            let violation = TLC_INV_VIOLATED
                .captures(output)
                .map(|c| c[1].to_string())
                .or_else(|| TLC_TEMP_VIOLATED.captures(output).map(|c| c[1].to_string()))
                .or_else(|| {
                    TLC_ACTION_PROP_VIOLATED
                        .captures(output)
                        .map(|c| c[1].to_string())
                })
                .or_else(|| {
                    TLC_INIT_PROP_VIOLATED
                        .captures(output)
                        .map(|c| c[1].to_string())
                });
            RunSummary::Done {
                exit,
                distinct,
                generated,
                result,
                violation,
                trace: tlc_trace_len(output),
                error,
                unreduced_symmetry_liveness: false,
            }
        }
        Run::Timeout => RunSummary::Timeout,
        Run::NoVerdict { exit, detail } => RunSummary::NoVerdict { exit, detail },
    }
}

/// Parse `warpspec check --json` stdout and exit status into a [`RunSummary`].
pub fn parse_warpspec_run(exit: i32, stdout: &str) -> RunSummary {
    let parsed: Option<Value> = stdout
        .lines()
        .rev()
        .find_map(|l| serde_json::from_str::<Value>(l).ok());
    let Some(v) = parsed else {
        return RunSummary::Done {
            exit,
            distinct: None,
            generated: None,
            result: "no_report".into(),
            violation: None,
            trace: None,
            error: "warpspec printed no JSON report".into(),
            unreduced_symmetry_liveness: false,
        };
    };
    if let Some(reported) = v["exit_code"].as_i64()
        && reported != i64::from(exit)
    {
        return RunSummary::Done {
            exit,
            distinct: None,
            generated: None,
            result: "exit_code_mismatch".into(),
            violation: None,
            trace: None,
            error: format!("report names exit code {reported}, process exited {exit}"),
            unreduced_symmetry_liveness: false,
        };
    }
    let result = v["result"].as_str().unwrap_or("no_report");
    let kind = v["error"]["kind"].as_str();
    let error = v["error"]["message"]
        .as_str()
        .map(|m| clip(m.lines().next().unwrap_or_default(), 160).to_string())
        .unwrap_or_default();
    let violation = v["violation"]["property"]
        .as_str()
        .filter(|s| !s.is_empty())
        .map(str::to_string);
    let unreduced_symmetry_liveness = v["symmetry_liveness"]["mode"]
        .as_str()
        .is_some_and(|m| m == "unreduced");
    RunSummary::Done {
        exit,
        distinct: v["stats"]["distinct"].as_u64(),
        generated: v["stats"]["generated"].as_u64(),
        result: match kind {
            Some(k) => format!("{result}:{k}"),
            None => result.to_string(),
        },
        violation,
        trace: v["trace"].as_array().map(Vec::len),
        error,
        unreduced_symmetry_liveness,
    }
}

fn clip(s: &str, n: usize) -> &str {
    match s.char_indices().nth(n) {
        Some((i, _)) => &s[..i],
        None => s,
    }
}

/// Classify a `(tlc, warpspec)` run pair into `pass`, `refused`, `mismatch`, `timeout`, or
/// `harness_error`.
pub fn classify(tlc: &RunSummary, ws: &RunSummary) -> (Status, String) {
    let (
        RunSummary::Done {
            exit: te,
            distinct: td,
            generated: tg,
            violation: tviol,
            trace: ttrace,
            error: terr,
            ..
        },
        RunSummary::Done {
            exit: we,
            distinct: wd,
            generated: wg,
            result: wres,
            violation: wviol,
            trace: wtrace,
            error: werr,
            ..
        },
    ) = (tlc, ws)
    else {
        return match (tlc, ws) {
            (RunSummary::NoVerdict { exit, detail }, _)
            | (_, RunSummary::NoVerdict { exit, detail }) => (
                Status::HarnessError,
                format!("no verdict, exit {exit}: {detail}"),
            ),
            (RunSummary::Timeout, RunSummary::Timeout) => {
                (Status::Timeout, "both timed out".into())
            }
            (RunSummary::Timeout, _) => (Status::Timeout, "TLC timed out".into()),
            _ => (Status::Timeout, "warpspec timed out".into()),
        };
    };

    if matches!(wres.as_str(), "no_report" | "exit_code_mismatch") {
        return (
            Status::Mismatch,
            format!("warpspec returned {wres} (exit {we}): {werr}"),
        );
    }

    if te == we {
        if *te == 0 {
            if wres != "ok" {
                return (
                    Status::Mismatch,
                    format!("warpspec exited 0 with non-ok result {wres:?}: {werr}"),
                );
            }
            let Some(t_distinct) = td else {
                return (
                    Status::HarnessError,
                    "TLC exited 0 without distinct-state count".into(),
                );
            };
            let Some(w_distinct) = wd else {
                return (
                    Status::Mismatch,
                    "warpspec exited 0 without distinct-state count".into(),
                );
            };
            if t_distinct != w_distinct {
                return (
                    Status::Mismatch,
                    format!(
                        "both pass, TLC finds {t_distinct} distinct states, warpspec {w_distinct}"
                    ),
                );
            }
            match (tg, wg) {
                (Some(t_gen), Some(w_gen)) if t_gen != w_gen => {
                    return (
                        Status::Mismatch,
                        format!(
                            "both pass with {t_distinct} distinct states, TLC generated {t_gen}, warpspec {w_gen}"
                        ),
                    );
                }
                (Some(_), None) => {
                    return (
                        Status::Mismatch,
                        "warpspec exited 0 without generated-state count".into(),
                    );
                }
                _ => {}
            }
            return (Status::Pass, String::new());
        }
        if *te == 12 {
            match (tviol.as_deref(), wviol.as_deref()) {
                (Some(tinv), Some(winv)) if tinv != winv => {
                    return (
                        Status::Mismatch,
                        format!("both exit 12, TLC violates invariant {tinv}, warpspec {winv}"),
                    );
                }
                (Some(tinv), None) => {
                    return (
                        Status::Mismatch,
                        format!("both exit 12, TLC violates invariant {tinv}, warpspec named none"),
                    );
                }
                (None, Some(winv)) => {
                    return (
                        Status::Mismatch,
                        format!("both exit 12, TLC named no invariant, warpspec violates {winv}"),
                    );
                }
                _ => {}
            }
        }
        if *te == 13
            && let (Some(tprop), Some(wprop)) = (tviol.as_deref(), wviol.as_deref())
            && tprop != wprop
        {
            return (
                Status::Mismatch,
                format!("both exit 13, TLC violates property {tprop}, warpspec {wprop}"),
            );
        }
        // a violation's counts and trace are TLC's too, where both runs print them; a
        // temporal trace's lasso is laid out differently, so only a safety trace is compared
        if matches!(te, 12 | 13) {
            for (what, t, w) in [("distinct", td, wd), ("generated", tg, wg)] {
                if let (Some(t), Some(w)) = (t, w)
                    && t != w
                {
                    return (
                        Status::Mismatch,
                        format!("both exit {te}, TLC counts {t} {what} states, warpspec {w}"),
                    );
                }
            }
        }
        if *te == 12
            && let (Some(t), Some(w)) = (ttrace, wtrace)
            && t != w
        {
            return (
                Status::Mismatch,
                format!("both exit 12, TLC's trace has {t} states, warpspec's {w}"),
            );
        }
        return (Status::Pass, String::new());
    }

    let refused = *we == 1
        && ((wres == "stopped:generation"
            && !generator_crashed(werr)
            && !init_outside_encoding(werr))
            || matches!(
                wres.as_str(),
                "stopped:encoding_overflow" | "stopped:capacity"
            ));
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
        let abs = absolute(dir)?;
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
    let abs = absolute(dir)?;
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
        bail!(
            "no conformance suite selected; pass --suite <NAME>, --pstack or --tlc-test-model <DIR>"
        );
    }
    // Resolve paths to absolute before child processes switch `current_dir` into each model dir.
    let jar = absolute(&opts.jar)?;
    let warpspec = absolute(&opts.warpspec)?;
    let tlc_cache = absolute(&opts.tlc_cache)?;
    let out_dir = absolute(&opts.out_dir)?;
    let json_out = absolute(&opts.json_out)?;
    let markdown_out = absolute(&opts.markdown_out)?;
    let cache_dir = opts.cache_dir.as_deref().map(absolute).transpose()?;
    let community_modules_dir = opts
        .community_modules_dir
        .as_deref()
        .map(absolute)
        .transpose()?
        .filter(|p| p.is_dir());

    if !jar.is_file() {
        bail!("{} is missing; TLC is the oracle", jar.display());
    }
    if !warpspec.is_file() {
        bail!("{} is missing; build warpspec first", warpspec.display());
    }

    fs::create_dir_all(&tlc_cache)?;
    fs::create_dir_all(&out_dir)?;

    let deps_jar = jar.with_file_name("CommunityModules-deps.jar");
    let deps_jar = deps_jar.is_file().then_some(deps_jar);

    let mut suite_reports = Vec::with_capacity(opts.suites.len());
    let mut overall_totals = Totals::default();

    for suite in &opts.suites {
        let report = run_suite(
            opts,
            suite,
            &jar,
            suite.deps_jar.as_deref().or(deps_jar.as_deref()),
            suite
                .library
                .as_deref()
                .or(community_modules_dir.as_deref()),
            &warpspec,
            cache_dir.as_deref(),
            &tlc_cache,
        )?;
        overall_totals.add(&report.totals);
        suite_reports.push(report);
    }

    let report = ConformanceReport {
        warpspec_bin: warpspec.display().to_string(),
        tla2tools_jar: jar.display().to_string(),
        threads: opts.threads,
        timeout_s: opts.timeout.as_secs(),
        passed: overall_totals.passed(),
        totals: overall_totals,
        suites: suite_reports,
    };

    if let Some(parent) = json_out.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(&json_out, serde_json::to_string_pretty(&report)? + "\n")
        .wrap_err_with(|| format!("write {}", json_out.display()))?;

    let markdown = render_markdown(&report);
    if let Some(parent) = markdown_out.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(&markdown_out, &markdown)
        .wrap_err_with(|| format!("write {}", markdown_out.display()))?;

    write_tsv(&out_dir.join("models.tsv"), &report)?;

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
    println!("  json:     {}", json_out.display());
    println!("  markdown: {}", markdown_out.display());

    Ok(report)
}

#[allow(clippy::too_many_arguments)]
fn run_suite(
    opts: &ConformanceOpts,
    suite: &SuiteTarget,
    jar: &Path,
    deps_jar: Option<&Path>,
    community_modules_dir: Option<&Path>,
    warpspec: &Path,
    cache_dir: Option<&Path>,
    tlc_cache: &Path,
) -> Result<SuiteReport> {
    let mut models = suite.models.clone();
    let unpaired = &suite.unpaired;
    if !opts.only.is_empty() {
        models.retain(|m| {
            opts.only.iter().any(|o| {
                std::iter::once(&m.model.name)
                    .chain(&m.aliases)
                    .any(|n| n.contains(o.as_str()))
            })
        });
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
        jar,
        deps_jar,
        community_modules_dir,
        suite_root: &suite.root,
        env: &suite.env,
        toolchain: toolchain_digest(jar, deps_jar, community_modules_dir, &suite.root)?,
        cache: tlc_cache,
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
            .map(|sm| -> Result<ModelReport> {
                let m = &sm.model;
                let t0 = Instant::now();
                let tlc = oracle.run(sm)?;
                let tlc_s = t0.elapsed().as_secs_f64();

                let t1 = Instant::now();
                let ws = run_warpspec(
                    warpspec,
                    cache_dir,
                    opts.threads,
                    opts.timeout,
                    sm,
                    &suite.env,
                )?;
                let warpspec_s = t1.elapsed().as_secs_f64();

                // When warpspec checked temporal PROPERTIES under SYMMETRY soundly over every
                // state (`symmetry_liveness.mode == "unreduced"`), TLC's orbit-reduced liveness
                // verdict is documented as unsound; verify the reduced distinct count against
                // normal TLC and the liveness verdict against TLC with `nosymmetry=true`.
                // Never fall back silently to the reduced oracle if the unreduced run times out
                // or fails to produce a verdict.
                let effective_tlc = if matches!(
                    ws,
                    RunSummary::Done {
                        unreduced_symmetry_liveness: true,
                        ..
                    }
                ) && let RunSummary::Done {
                    distinct: t_distinct,
                    generated: t_generated,
                    ..
                } = &tlc
                {
                    match oracle.run_with_symmetry(sm, false)? {
                        RunSummary::Done {
                            exit,
                            result,
                            violation,
                            error,
                            trace,
                            ..
                        } => RunSummary::Done {
                            exit,
                            distinct: *t_distinct,
                            generated: *t_generated,
                            result,
                            violation,
                            error,
                            trace,
                            unreduced_symmetry_liveness: false,
                        },
                        other => other,
                    }
                } else {
                    tlc.clone()
                };

                let (status, detail) = classify(&effective_tlc, &ws);
                println!("  [{:<14}] {:<13} {}", suite.name, status.label(), m.name);
                Ok(ModelReport {
                    name: m.name.clone(),
                    spec: format!("{}.tla", m.spec),
                    cfg: m.cfg.clone(),
                    status,
                    detail,
                    tlc: effective_tlc,
                    warpspec: ws,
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

fn run_warpspec(
    warpspec: &Path,
    cache_dir: Option<&Path>,
    threads: usize,
    timeout: Duration,
    sm: &SuiteModel,
    env: &[(String, String)],
) -> Result<RunSummary> {
    let m = &sm.model;
    let mut cmd = Command::new(warpspec);
    model_env(&mut cmd, env)
        .current_dir(&m.dir)
        .arg("check")
        .arg(format!("{}.tla", m.spec))
        .arg(&m.cfg)
        .args(["--cpu", "--tlc-ints", "--json", "--threads"])
        .arg(threads.max(1).to_string());
    for lib in &sm.lib {
        cmd.arg("--lib").arg(lib);
    }
    if let Some(c) = cache_dir {
        cmd.arg("--cache-dir").arg(c);
    }
    Ok(match capture(&mut cmd, Some(timeout))? {
        Waited::TimedOut => RunSummary::Timeout,
        Waited::Done(c) => parse_warpspec_run(c.status.code().unwrap_or(-1), &c.stdout),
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

/// The variables TLC and warpspec both inherit; every other one is cleared, so a spec
/// reading its environment (`IOEnv`) sees the same names and values under both checkers:
/// these, [`FIXED_ENV`], and the suite's own, which the cache key holds. The Java ones let
/// TLC start and the Rust ones let warpspec find its toolchain
const MODEL_ENV: [&str; 10] = [
    "PATH",
    "HOME",
    "TMPDIR",
    "LANG",
    "JAVA_HOME",
    "JAVA_TOOL_OPTIONS",
    "_JAVA_OPTIONS",
    "JDK_JAVA_OPTIONS",
    "CARGO_HOME",
    "RUSTUP_HOME",
];

/// Set alike for both checkers: warpspec must not probe a GPU, and TLC sees the same value
/// so a spec reading it gets one answer
const FIXED_ENV: [(&str, &str); 1] = [("WARPSPEC_NO_GPU", "1")];

/// The whole environment both checkers run a model in, a later entry of a name winning: the
/// inherited [`MODEL_ENV`] variables that are set, then [`FIXED_ENV`], then the suite's
/// `suite_env`. The TLC cache key hashes exactly this list
fn model_vars(suite_env: &[(String, String)]) -> Vec<(OsString, OsString)> {
    MODEL_ENV
        .iter()
        .filter_map(|k| Some((OsString::from(k), std::env::var_os(k)?)))
        .chain(FIXED_ENV.iter().map(|(k, v)| (k.into(), v.into())))
        .chain(suite_env.iter().map(|(k, v)| (k.into(), v.into())))
        .collect()
}

/// Clears `cmd`'s environment down to [`model_vars`]
fn model_env<'c>(cmd: &'c mut Command, suite_env: &[(String, String)]) -> &'c mut Command {
    cmd.env_clear().envs(model_vars(suite_env))
}

struct TlcOracle<'a> {
    jar: &'a Path,
    deps_jar: Option<&'a Path>,
    community_modules_dir: Option<&'a Path>,
    suite_root: &'a Path,
    env: &'a [(String, String)],
    toolchain: String,
    cache: &'a Path,
    meta: &'a Path,
    no_cache: bool,
    timeout: Duration,
}

/// TLC's exit status and output as it printed them. The cache keeps these rather than
/// the parsed [`RunSummary`], so a fix to [`parse_tlc_run`] applies to cached runs too
#[derive(Serialize, Deserialize)]
struct TlcCapture {
    exit: i32,
    output: String,
}

impl TlcOracle<'_> {
    fn run(&self, sm: &SuiteModel) -> Result<RunSummary> {
        self.run_with_symmetry(sm, true)
    }

    fn run_with_symmetry(&self, sm: &SuiteModel, with_symmetry: bool) -> Result<RunSummary> {
        let m = &sm.model;
        let key = self.key(sm, with_symmetry)?;
        let cached = self.cache.join(format!("{key}.json"));
        if !self.no_cache
            && let Ok(text) = fs::read_to_string(&cached)
            && let Ok(TlcCapture { exit, output }) = serde_json::from_str(&text)
            && let run @ RunSummary::Done { .. } = parse_tlc_run(exit, &output)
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

        let name_hash = hex(&Sha256::digest(m.name.as_bytes()));
        let metadir = self.meta.join(format!(
            "{}-{}",
            &name_hash[..16],
            if with_symmetry { "sym" } else { "nosym" }
        ));
        let mut cmd = Command::new("java");
        model_env(&mut cmd, self.env).current_dir(&m.dir).args(JVM);
        if !with_symmetry {
            cmd.arg("-Dtlc2.tool.impl.ModelConfig.nosymmetry=true");
        }
        let library: Vec<&Path> = sm
            .lib
            .iter()
            .map(PathBuf::as_path)
            .chain(self.community_modules_dir.filter(|cm| cm.is_dir()))
            .collect();
        if !library.is_empty() {
            let joined = std::env::join_paths(library)
                .wrap_err("a library directory holds the path separator")?;
            let mut arg = std::ffi::OsString::from("-DTLA-Library=");
            arg.push(joined);
            cmd.arg(arg);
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

        let waited = capture(&mut cmd, Some(self.timeout))?;
        let _ = fs::remove_dir_all(&metadir);
        let Waited::Done(c) = waited else {
            return Ok(RunSummary::Timeout);
        };
        let capture = TlcCapture {
            exit: c.status.code().unwrap_or(-1),
            output: c.both(),
        };
        let run = parse_tlc_run(capture.exit, &capture.output);
        if matches!(run, RunSummary::Done { .. }) {
            let _ = fs::write(&cached, serde_json::to_string(&capture)?);
        }
        Ok(run)
    }

    fn key(&self, sm: &SuiteModel, with_symmetry: bool) -> Result<String> {
        let m = &sm.model;
        let mut hash = Sha256::new();
        let mut field = |bytes: &[u8]| {
            hash.update(bytes);
            hash.update([0]);
        };
        field(b"conformance-v4");
        if !with_symmetry {
            field(b"nosymmetry");
        }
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
        // a cfg written outside the model's directory is hashed here, not with its files
        field(&fs::read(m.dir.join(&m.cfg)).unwrap_or_default());
        for lib in &sm.lib {
            field(lib.as_os_str().as_encoded_bytes());
            if lib.is_dir() {
                let mut tree = Sha256::new();
                hash_tree_with_ext(&mut tree, lib, "tla")?;
                field(&tree.finalize());
            }
        }
        // a spec reads every variable through IOEnv, PATH included, and an unset one differs
        // from an empty one, so the key holds the environment exactly as TLC gets it
        for (k, v) in model_vars(self.env) {
            field(k.as_encoded_bytes());
            field(v.as_encoded_bytes());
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

fn toolchain_digest(
    jar: &Path,
    deps_jar: Option<&Path>,
    community_modules_dir: Option<&Path>,
    suite_root: &Path,
) -> Result<String> {
    let version = capture_now(Command::new("java").arg("-version")).wrap_err("run java")?;
    if !version.status.success() {
        bail!("java -version failed: {}", version.both().trim());
    }
    toolchain_digest_with_java_version(
        &version.both(),
        jar,
        deps_jar,
        community_modules_dir,
        suite_root,
    )
}

fn toolchain_digest_with_java_version(
    java_version: &str,
    jar: &Path,
    deps_jar: Option<&Path>,
    community_modules_dir: Option<&Path>,
    suite_root: &Path,
) -> Result<String> {
    let mut hash = Sha256::new();
    hash.update(java_version.as_bytes());
    hash.update([0]);
    hash.update(Sha256::digest(
        fs::read(jar).wrap_err_with(|| format!("read {}", jar.display()))?,
    ));
    if let Some(deps) = deps_jar {
        hash.update(b"deps:");
        hash.update(Sha256::digest(
            fs::read(deps).wrap_err_with(|| format!("read {}", deps.display()))?,
        ));
    }
    if let Some(cm) = community_modules_dir
        && cm.is_dir()
    {
        hash.update(b"cm:");
        hash_tree_with_ext(&mut hash, cm, "tla")?;
    }
    hash.update(b"classes:");
    hash_tree_with_ext(&mut hash, suite_root, "class")?;
    // Java's classpath includes `suite_root`, so editing a shared `.tla` module directly under
    // `suite_root` can change verdicts of nested models that extend or instantiate it.
    hash.update(b"root_tla:");
    let mut root_tlas: Vec<PathBuf> = fs::read_dir(suite_root)
        .wrap_err_with(|| format!("read {}", suite_root.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.is_file() && p.extension().is_some_and(|e| e == "tla"))
        .collect();
    root_tlas.sort();
    for f in root_tlas {
        hash.update(f.file_name().unwrap_or_default().as_encoded_bytes());
        hash.update([0]);
        hash.update(Sha256::digest(
            fs::read(&f).wrap_err_with(|| format!("read {}", f.display()))?,
        ));
    }
    Ok(hex(&hash.finalize()))
}

fn hash_tree_with_ext(hash: &mut Sha256, root: &Path, ext: &str) -> Result<()> {
    let mut files = Vec::new();
    let mut dirs = vec![root.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        for e in fs::read_dir(&dir).wrap_err_with(|| format!("read {}", dir.display()))? {
            let p = e?.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|e| e == ext) {
                files.push(p);
            }
        }
    }
    files.sort();
    for f in files {
        hash.update(
            f.strip_prefix(root)
                .unwrap_or(&f)
                .as_os_str()
                .as_encoded_bytes(),
        );
        hash.update([0]);
        hash.update(Sha256::digest(
            fs::read(&f).wrap_err_with(|| format!("read {}", f.display()))?,
        ));
    }
    Ok(())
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

    #[test]
    fn both_checkers_see_only_the_shared_model_environment() {
        // cargo runs tests with its own variables set, outside the allowlist, which `IOEnv`
        // would read under one checker and not the other if either inherited them
        assert!(
            std::env::var_os("CARGO_MANIFEST_DIR").is_some(),
            "the test inherits a variable the model environment must drop"
        );
        let suite = [("SUITE_VAR".to_string(), "from-suite".to_string())];
        let out = model_env(&mut Command::new("env"), &suite)
            .output()
            .expect("run env");
        assert!(out.status.success());
        let text = String::from_utf8(out.stdout).expect("utf-8 environment");
        let seen: Vec<(&str, &str)> = text.lines().filter_map(|l| l.split_once('=')).collect();
        assert!(seen.contains(&("SUITE_VAR", "from-suite")), "{seen:?}");
        assert!(seen.contains(&("WARPSPEC_NO_GPU", "1")), "{seen:?}");
        assert!(!seen.iter().any(|(k, _)| *k == "CARGO_MANIFEST_DIR"));
        for (k, _) in &seen {
            assert!(
                MODEL_ENV.contains(k) || *k == "WARPSPEC_NO_GPU" || *k == "SUITE_VAR",
                "{k} leaked into the model environment"
            );
        }
    }

    fn done(
        exit: i32,
        distinct: Option<u64>,
        generated: Option<u64>,
        result: &str,
        violation: Option<&str>,
        error: &str,
    ) -> RunSummary {
        RunSummary::Done {
            exit,
            distinct,
            generated,
            result: result.into(),
            violation: violation.map(str::to_string),
            trace: None,
            error: error.into(),
            unreduced_symmetry_liveness: false,
        }
    }

    #[test]
    fn classify_separates_pass_refused_mismatch_timeout_and_harness_error() {
        assert_eq!(
            classify(
                &done(0, Some(10), Some(20), "", None, ""),
                &done(0, Some(10), Some(20), "ok", None, "")
            )
            .0,
            Status::Pass
        );
        assert_eq!(
            classify(
                &done(12, None, None, "", Some("Inv"), ""),
                &done(12, None, None, "violation", Some("Inv"), "")
            )
            .0,
            Status::Pass
        );
        // Different distinct count on exit 0 -> Mismatch
        assert_eq!(
            classify(
                &done(0, Some(10), Some(20), "", None, ""),
                &done(0, Some(11), Some(20), "ok", None, "")
            )
            .0,
            Status::Mismatch
        );
        // Same distinct count but different generated count on exit 0 -> Mismatch
        assert_eq!(
            classify(
                &done(0, Some(10), Some(20), "", None, ""),
                &done(0, Some(10), Some(21), "ok", None, "")
            )
            .0,
            Status::Mismatch
        );
        // Exit 0 without a JSON report -> Mismatch (never Pass!)
        assert_eq!(
            classify(
                &done(0, Some(10), Some(20), "", None, ""),
                &done(0, None, None, "no_report", None, "")
            )
            .0,
            Status::Mismatch
        );
        // Both exit 12 but name different invariants or one lacks an invariant name -> Mismatch
        assert_eq!(
            classify(
                &done(12, None, None, "", Some("InvA"), ""),
                &done(12, None, None, "violation", Some("InvB"), "")
            )
            .0,
            Status::Mismatch
        );
        assert_eq!(
            classify(
                &done(12, None, None, "", Some("InvA"), ""),
                &done(12, None, None, "violation", None, "")
            )
            .0,
            Status::Mismatch
        );
        // Both exit 13 but name different temporal properties -> Mismatch
        assert_eq!(
            classify(
                &done(13, None, None, "", Some("LiveA"), ""),
                &done(13, None, None, "violation", Some("LiveB"), "")
            )
            .0,
            Status::Mismatch
        );
        // Clean refusals stay Refused
        for stop in [
            "stopped:generation",
            "stopped:encoding_overflow",
            "stopped:capacity",
        ] {
            assert_eq!(
                classify(
                    &done(0, Some(5), Some(10), "", None, ""),
                    &done(1, None, None, stop, None, "unsupported: RandomElement")
                )
                .0,
                Status::Refused,
                "{stop}"
            );
        }
        // Out-of-encoding initial values indicate a wrong inferred encoding, not a refusal
        assert_eq!(
            classify(
                &done(0, Some(5), Some(10), "", None, ""),
                &done(
                    1,
                    None,
                    None,
                    "stopped:generation",
                    None,
                    "initial value 7 does not fit Int"
                )
            )
            .0,
            Status::Mismatch
        );
        // Generator panics or empty messages on stopped:generation must be Mismatch, never Refused
        for crash in [
            "thread 'main' panicked at gen/src/ty.rs:10:5",
            "no error message",
            "",
        ] {
            assert_eq!(
                classify(
                    &done(0, Some(5), Some(10), "", None, ""),
                    &done(1, None, None, "stopped:generation", None, crash)
                )
                .0,
                Status::Mismatch,
                "crash={crash:?}"
            );
        }
        assert_eq!(
            classify(
                &done(0, Some(5), Some(10), "", None, ""),
                &done(1, None, None, "stopped:runner", None, "crash")
            )
            .0,
            Status::Mismatch
        );
        assert_eq!(
            classify(
                &done(12, None, None, "", Some("Inv"), ""),
                &done(0, Some(5), Some(10), "ok", None, "")
            )
            .0,
            Status::Mismatch
        );
        assert_eq!(
            classify(
                &RunSummary::Timeout,
                &done(0, Some(5), Some(10), "ok", None, "")
            )
            .0,
            Status::Timeout
        );
        assert_eq!(
            classify(
                &RunSummary::NoVerdict {
                    exit: 1,
                    detail: "no jvm".into()
                },
                &done(0, Some(5), Some(10), "ok", None, "")
            )
            .0,
            Status::HarnessError
        );
    }

    #[test]
    fn parses_tlc_violations_named_by_their_location() {
        let at = "line 10, col 40 to line 10, col 51 of module TLC_M0";
        for (exit, line) in [
            (12, format!("Error: Invariant {at} is violated.")),
            (
                12,
                format!("Error: Invariant {at} is violated by the initial state:"),
            ),
            (13, format!("Error: Action property {at} is violated.")),
            (13, format!("Error: Temporal property {at} was violated.")),
            (
                13,
                format!("Error: Property {at} is violated by the initial state:"),
            ),
        ] {
            let tlc = parse_tlc_run(
                exit,
                &format!(
                    "TLC2 Version 2.19\n{line}\n3 states generated, 2 distinct states found, 0 states left on queue.\nFinished in 00s\n"
                ),
            );
            assert!(
                matches!(tlc, RunSummary::Done { violation: Some(ref v), .. } if v == at),
                "{line}: {tlc:?}"
            );
        }
    }

    #[test]
    fn a_violation_with_another_trace_or_count_is_a_mismatch() {
        // Init == x = 0, Next == x' = x + 1, Inv == x < 2: TLC exits 12 with 0 -> 1 -> 2
        // and 3 generated, 3 distinct states (TLC 2026.11.28)
        let tlc = parse_tlc_run(
            12,
            "TLC2 Version 2.19\nError: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next line 4, col 9 to line 4, col 18 of module M>\nx = 1\n\nState 3: <Next line 4, col 9 to line 4, col 18 of module M>\nx = 2\n\n3 states generated, 3 distinct states found, 0 states left on queue.\nFinished in 00s\n",
        );
        assert!(
            matches!(
                tlc,
                RunSummary::Done {
                    trace: Some(3),
                    distinct: Some(3),
                    ..
                }
            ),
            "{tlc:?}"
        );
        let ws = |trace: &str, stats: &str| {
            parse_warpspec_run(
                12,
                &format!(
                    r#"{{"result":"violation","exit_code":12,"violation":{{"kind":"invariant","property":"Inv"}},"stats":{stats},"trace":{trace}}}"#
                ),
            )
        };
        let same = ws("[{},{},{}]", r#"{"distinct":3,"generated":3}"#);
        assert_eq!(classify(&tlc, &same).0, Status::Pass);
        let short = ws("[{},{}]", "null");
        assert_eq!(classify(&tlc, &short).0, Status::Mismatch);
        let counts = ws("[{},{},{}]", r#"{"distinct":2,"generated":2}"#);
        assert_eq!(classify(&tlc, &counts).0, Status::Mismatch);

        // an initial state's violation prints that state alone, with no header
        let init = parse_tlc_run(
            12,
            "TLC2 Version 2.19\nError: Invariant Inv is violated by the initial state:\nx = 0\n\nFinished in 00s\n",
        );
        assert!(
            matches!(init, RunSummary::Done { trace: Some(1), .. }),
            "{init:?}"
        );
    }

    #[test]
    fn parses_tlc_and_warpspec_violations_and_exit_mismatches() {
        let tlc = parse_tlc_run(
            12,
            "TLC2 Version 2.19\nError: Invariant NotTwo is violated.\n3 states generated, 2 distinct states found, 0 states left on queue.\nFinished in 00s\n",
        );
        assert!(matches!(
            tlc,
            RunSummary::Done {
                exit: 12,
                distinct: Some(2),
                generated: Some(3),
                violation: Some(ref v),
                ..
            } if v == "NotTwo"
        ));

        let ws = parse_warpspec_run(
            12,
            r#"{"result":"violation","exit_code":12,"violation":{"kind":"invariant","property":"NotTwo"},"stats":{"distinct":2,"generated":3}}"#,
        );
        assert_eq!(classify(&tlc, &ws).0, Status::Pass);

        let mismatch_exit = parse_warpspec_run(
            0,
            r#"{"result":"violation","exit_code":12,"violation":{"kind":"invariant","property":"NotTwo"}}"#,
        );
        assert_eq!(classify(&tlc, &mismatch_exit).0, Status::Mismatch);
    }

    #[test]
    fn community_modules_edits_invalidate_cache_digest() {
        let tmp = tempfile::tempdir().unwrap();
        let jar = tmp.path().join("tla2tools.jar");
        let suite = tmp.path().join("suite");
        let cm = tmp.path().join("cm");
        fs::write(&jar, b"jar-bytes").unwrap();
        fs::create_dir_all(&suite).unwrap();
        fs::create_dir_all(&cm).unwrap();
        fs::write(cm.join("Foo.tla"), "---- MODULE Foo ----\nA == 1\n====\n").unwrap();

        let d1 = toolchain_digest_with_java_version("openjdk 21", &jar, None, Some(&cm), &suite)
            .unwrap();
        fs::write(cm.join("Foo.tla"), "---- MODULE Foo ----\nA == 2\n====\n").unwrap();
        let d2 = toolchain_digest_with_java_version("openjdk 21", &jar, None, Some(&cm), &suite)
            .unwrap();
        assert_ne!(d1, d2);
        // Editing a shared `.tla` module directly under `suite_root` also invalidates the digest
        fs::write(
            suite.join("Shared.tla"),
            "---- MODULE Shared ----\nX == 1\n====\n",
        )
        .unwrap();
        let d3 = toolchain_digest_with_java_version("openjdk 21", &jar, None, Some(&cm), &suite)
            .unwrap();
        assert_ne!(d2, d3);
        fs::write(
            suite.join("Shared.tla"),
            "---- MODULE Shared ----\nX == 2\n====\n",
        )
        .unwrap();
        let d4 = toolchain_digest_with_java_version("openjdk 21", &jar, None, Some(&cm), &suite)
            .unwrap();
        assert_ne!(d3, d4);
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
                        tlc: done(0, Some(4), Some(4), "", None, ""),
                        warpspec: done(0, Some(4), Some(4), "ok", None, ""),
                        tlc_s: 0.4,
                        warpspec_s: 0.1,
                    },
                    ModelReport {
                        name: "Refused/Refused".into(),
                        spec: "Refused.tla".into(),
                        cfg: "Refused.cfg".into(),
                        status: Status::Refused,
                        detail: "stopped:generation: unsupported".into(),
                        tlc: done(0, Some(2), Some(2), "", None, ""),
                        warpspec: done(1, None, None, "stopped:generation", None, "unsupported"),
                        tlc_s: 0.3,
                        warpspec_s: 0.1,
                    },
                    ModelReport {
                        name: "Bad/Bad".into(),
                        spec: "Bad.tla".into(),
                        cfg: "Bad.cfg".into(),
                        status: Status::Mismatch,
                        detail: "TLC exits 0 (), warpspec 13 (violation: )".into(),
                        tlc: done(0, Some(3), Some(3), "", None, ""),
                        warpspec: done(13, Some(3), Some(3), "violation", None, ""),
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
