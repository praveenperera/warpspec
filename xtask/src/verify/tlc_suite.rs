//! `cargo xtask verify tlc-suite`: TLC's own model-checking suite, the `test-model` directory of
//! tlaplus/tlaplus at the revision of the `tla2tools.jar` the oracle scripts use, checked by
//! TLC and by warpspec model by model
//!
//! Each cfg under `test-model` is one model, checked against the spec beside it with the same
//! name (`Spec.cfg`), else the longest spec name it starts with (`ActionLevelPropA.cfg` checks
//! `ActionLevelProp.tla`), else the directory's only spec. Both checkers run with TLC's
//! defaults in the model's directory, which is where TLC's own tests run it: TLC with one
//! worker and `test-model` on its classpath for the operators its tests override in Java,
//! warpspec with `check --cpu --tlc-ints`. TLC's JUnit tests pass some models other options,
//! such as `-deadlock`; this suite gives both checkers the same defaults instead, so it
//! compares the two, not each with what a test expects.
//!
//! Each model gets one class:
//!
//! - `match`: the same exit code, and on a search that passed the same distinct states
//! - `expected_unsupported`: warpspec refused the model at generation (exit 1,
//!   `stopped:generation`), or stopped on its own encoding's limit (exit 1,
//!   `stopped:encoding_overflow`), so it gave no answer
//! - `mismatch`: any other difference, such as a different verdict or count
//! - `timeout`: either checker ran past `--timeout`
//! - `harness_error`: TLC printed no banner or no final report, such as when the JVM could
//!   not start it, so there is no verdict to compare; never cached, and it always fails
//!
//! The rows go to a TSV, and `results/tlc-suite/baseline.tsv` records each model's class with
//! a note, under a `# tlaplus <rev>` line that pins the revision it was recorded at. The run
//! fails before it starts when [`TLAPLUS_REV`] or the `test-model` checkout's HEAD differ from
//! that pin, or, on a full run, when the models differ from the baseline's; `tla2tools.jar`,
//! `CommunityModules-deps.jar`, and the jar's `X-Git-Revision` are verified lazily on the first
//! cache miss (or up front under `--no-cache`), so a populated `--tlc-cache` satisfies hits
//! without Java or TLC installed. The gate fails on a mismatch the baseline does not list as
//! one, on a model the baseline lists as a match that is now unsupported or a mismatch, and on
//! any harness error; a match that timed out is only reported, since a loaded machine can cause
//! it. `--update-baseline` rewrites the baseline from the run, keeping each model's note, and a
//! model's earlier finished class where it now times out. TLC runs with `-seed 0 -fp 0` and
//! its verdicts (and timeouts, tagged with their timeout duration) are cached under
//! `target/tlc-suite-cache` (or `--tlc-cache`) with a machine-portable key built from
//! [`TLAPLUS_REV`], the portable TLC flags, the `.class` overrides under `test-model`, the
//! model's relative path, and the content hashes of every file in the model's directory.
//! TLC runs with `CommunityModules-deps.jar` beside `tla2tools.jar` on its classpath, as some
//! models extend its modules (`examples/bcastByz` extends Functions, `qlearning/Counter` CSV),
//! which warpspec bundles

use std::collections::{BTreeMap, HashMap};
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{LazyLock, Mutex, OnceLock};
use std::time::{Duration, Instant};

use color_eyre::eyre::{Context, Result, bail, eyre};
use flate2::read::DeflateDecoder;
use rayon::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::util::{Waited, capture};

/// The tlaplus/tlaplus revision of the jar the oracle scripts use (TLC 2026.12.01)
pub const TLAPLUS_REV: &str = "faafd1753ce53f89ea378419a697cfd2c905f3b7";
/// Where the suite sits in a tlaplus/tlaplus checkout
pub const TEST_MODEL: &str = "tlatools/org.lamport.tlatools/test-model";
/// Where `--fetch` checks tlaplus/tlaplus out, under the repository root (gitignored)
pub const CHECKOUT: &str = "third_party/tlaplus";
const UPSTREAM: &str = "https://github.com/tlaplus/tlaplus";

/// What one run checks and where it writes
#[derive(Debug)]
pub struct SuiteOpts {
    /// The `test-model` directory
    pub test_model: PathBuf,
    pub jar: PathBuf,
    /// warpspec
    pub warpspec: PathBuf,
    /// warpspec's cache directory, when not its default
    pub cache_dir: Option<PathBuf>,
    /// Models checked at once, each by TLC then warpspec
    pub jobs: usize,
    /// warpspec's CPU threads for each model
    pub threads: usize,
    /// One checker's limit on one model
    pub timeout: Duration,
    /// Keep only models whose name contains one of these
    pub only: Vec<String>,
    /// Rerun TLC where the cache has its result
    pub no_cache: bool,
    /// Where TLC's results are cached
    pub tlc_cache: PathBuf,
    pub tsv: PathBuf,
    pub baseline: PathBuf,
    /// Rewrite the baseline from this run instead of gating on it
    pub update_baseline: bool,
}

/// One model: a cfg and the spec it checks
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model {
    /// The cfg's path under `test-model` without `.cfg`, such as `pcal/Either4`
    pub name: String,
    pub dir: PathBuf,
    /// The spec's module name
    pub spec: String,
    /// The cfg's file name
    pub cfg: String,
}

/// Every model under `test_model`, by name, and the cfgs no spec could be paired with
pub fn models(test_model: &Path) -> Result<(Vec<Model>, Vec<String>)> {
    let mut models = Vec::new();
    let mut unpaired = Vec::new();
    let mut dirs = vec![test_model.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        let mut cfgs = Vec::new();
        let mut specs = Vec::new();
        for e in fs::read_dir(&dir).wrap_err_with(|| format!("read {}", dir.display()))? {
            let p = e?.path();
            if p.is_dir() {
                dirs.push(p);
                continue;
            }
            let stem = p
                .file_stem()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned();
            match p.extension().and_then(|e| e.to_str()) {
                Some("cfg") => cfgs.push(stem),
                Some("tla") => specs.push(stem),
                _ => {}
            }
        }
        specs.sort();
        for cfg in cfgs {
            let rel = dir.strip_prefix(test_model).unwrap_or(&dir).join(&cfg);
            let name = portable_path(&rel);
            match pair(&cfg, &specs) {
                Some(spec) => models.push(Model {
                    name,
                    dir: dir.clone(),
                    spec: spec.to_string(),
                    cfg: format!("{cfg}.cfg"),
                }),
                None => unpaired.push(name),
            }
        }
    }
    models.sort_by(|a, b| a.name.cmp(&b.name));
    unpaired.sort();
    Ok((models, unpaired))
}

/// The spec a cfg named `cfg` checks among `specs`, the module names beside it
fn pair<'s>(cfg: &str, specs: &'s [String]) -> Option<&'s str> {
    if let Some(s) = specs.iter().find(|s| *s == cfg) {
        return Some(s);
    }
    let prefixed = specs
        .iter()
        .filter(|s| cfg.starts_with(s.as_str()))
        .max_by_key(|s| s.len());
    match (prefixed, specs) {
        (Some(s), _) => Some(s),
        (None, [only]) => Some(only),
        (None, _) => None,
    }
}

/// How one checker's run on a model ended
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Run {
    Done {
        exit: i32,
        /// Distinct and generated states, where the checker reported them
        distinct: Option<u64>,
        generated: Option<u64>,
        /// warpspec's `result`, and `error.kind` or the stop's kind when it has one
        result: String,
        /// The first line of its error, if any
        error: String,
    },
    Timeout,
    /// TLC exited without its banner or final report, so it never reached a verdict, as when
    /// the JVM fails to start or load TLC
    NoVerdict {
        exit: i32,
        /// The last line it printed
        detail: String,
    },
}

/// One model's class; see the module docs
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    Match,
    ExpectedUnsupported,
    Mismatch,
    Timeout,
    HarnessError,
}

impl Class {
    /// Every class, in the summary's order
    pub const ALL: [Self; 5] = [
        Self::Match,
        Self::ExpectedUnsupported,
        Self::Mismatch,
        Self::Timeout,
        Self::HarnessError,
    ];

    pub fn label(self) -> &'static str {
        match self {
            Self::Match => "match",
            Self::ExpectedUnsupported => "expected_unsupported",
            Self::Mismatch => "mismatch",
            Self::Timeout => "timeout",
            Self::HarnessError => "harness_error",
        }
    }

    /// A class a baseline can record, which a harness error never is
    pub fn parse(label: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .filter(|c| *c != Self::HarnessError)
            .find(|c| c.label() == label)
    }
}

/// The class of a model TLC ran as `tlc` and warpspec as `ws`, with why
pub fn classify(tlc: &Run, ws: &Run) -> (Class, String) {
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
                Class::HarnessError,
                format!("no verdict, exit {exit}: {detail}"),
            ),
            (Run::Timeout, Run::Timeout) => (Class::Timeout, "both timed out".into()),
            (Run::Timeout, _) => (Class::Timeout, "TLC timed out".into()),
            _ => (Class::Timeout, "warpspec timed out".into()),
        };
    };
    if te == we {
        return match (te, td, wd) {
            (0, Some(t), Some(w)) if t != w => (
                Class::Mismatch,
                format!("both pass, TLC finds {t} distinct states, warpspec {w}"),
            ),
            _ => (Class::Match, String::new()),
        };
    }
    // a refusal names a construct warpspec lacks, and an overflow its encoding's limit: each
    // stops with no verdict of TLC's
    let refused = *we == 1 && wres == "stopped:generation";
    let overflowed = *we == 1 && wres == "stopped:encoding_overflow";
    if refused || overflowed {
        return (Class::ExpectedUnsupported, werr.clone());
    }
    // a verdict TLC does not reach, or one it reaches that warpspec misses
    let missed = match (te, we) {
        (0, 10..=14) => "warpspec reports an error TLC does not; ",
        (10..=14, 0) => "warpspec misses TLC's error; ",
        _ => "",
    };
    (
        Class::Mismatch,
        format!("{missed}TLC exits {te} ({terr}), warpspec {we} ({wres}: {werr})"),
    )
}

static COUNTS: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(\d+) states generated, (\d+) distinct states found").expect("a valid regex")
});

/// TLC's run from its exit status and output; a verdict needs TLC's banner and its final
/// `Finished in` report, which it prints after every check, passed, violated or rejected
pub fn tlc_run(exit: i32, output: &str) -> Run {
    let started = output.lines().any(|l| l.starts_with("TLC2 Version "));
    let finished = output.lines().any(|l| l.starts_with("Finished in "));
    if !(started && finished) {
        let last = output.lines().rfind(|l| !l.trim().is_empty());
        return Run::NoVerdict {
            exit,
            detail: clip(last.unwrap_or("no output").trim(), 160).to_string(),
        };
    }
    let counts = COUNTS.captures_iter(output).last();
    let num = |i: usize| counts.as_ref().and_then(|c| c[i].parse().ok());
    let error = output
        .lines()
        .find(|l| l.starts_with("Error: "))
        .map(|l| clip(l.trim_start_matches("Error: "), 160).to_string())
        .unwrap_or_default();
    Run::Done {
        exit,
        distinct: num(2),
        generated: num(1),
        result: String::new(),
        error,
    }
}

/// warpspec's run from its exit status and `--json` report
pub fn warpspec_run(exit: i32, report: &str) -> Run {
    let v: Value = report
        .lines()
        .rev()
        .find_map(|l| serde_json::from_str(l).ok())
        .unwrap_or(Value::Null);
    let result = v["result"].as_str().unwrap_or("no_report");
    let kind = v["error"]["kind"].as_str();
    let error = v["error"]["message"]
        .as_str()
        .map(|m| clip(m.lines().next().unwrap_or_default(), 160).to_string())
        .unwrap_or_default();
    Run::Done {
        exit,
        distinct: v["stats"]["distinct"].as_u64(),
        generated: v["stats"]["generated"].as_u64(),
        result: match kind {
            Some(k) => format!("{result}:{k}"),
            None => result.to_string(),
        },
        error,
    }
}

fn clip(s: &str, n: usize) -> &str {
    match s.char_indices().nth(n) {
        Some((i, _)) => &s[..i],
        None => s,
    }
}

/// One model's row
#[derive(Clone, Debug)]
pub struct Row {
    pub model: Model,
    pub tlc: Run,
    pub warpspec: Run,
    pub class: Class,
    pub detail: String,
    pub tlc_s: f64,
    pub warpspec_s: f64,
}

/// A baseline entry: the class a model had and why
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Baseline {
    pub class: Class,
    pub note: String,
}

/// A baseline file: the tlaplus/tlaplus revision it was recorded at and each model's entry
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BaselineFile {
    /// The revision from its `# tlaplus <rev>` line
    pub tlaplus: Option<String>,
    pub models: BTreeMap<String, Baseline>,
}

const BASELINE_HEADER: &str = "model\tclass\tnote";
const PIN_PREFIX: &str = "# tlaplus ";

/// Reads `model<TAB>class<TAB>note` lines and the `# tlaplus <rev>` pin, skipping the header
/// and other `#` comments
pub fn parse_baseline(text: &str) -> Result<BaselineFile> {
    let mut out = BaselineFile::default();
    for (i, line) in text.lines().enumerate() {
        if let Some(rev) = line.strip_prefix(PIN_PREFIX) {
            if out.tlaplus.is_some() {
                bail!("baseline line {}: a second `{PIN_PREFIX}<rev>` line", i + 1);
            }
            out.tlaplus = Some(rev.trim().to_string());
            continue;
        }
        if line.is_empty() || line.starts_with('#') || line == BASELINE_HEADER {
            continue;
        }
        let mut cols = line.splitn(3, '\t');
        let (Some(model), Some(class)) = (cols.next(), cols.next()) else {
            bail!("baseline line {}: not model<TAB>class<TAB>note", i + 1);
        };
        let class = Class::parse(class)
            .ok_or_else(|| eyre!("baseline line {}: unknown class {class:?}", i + 1))?;
        let note = cols.next().unwrap_or_default().to_string();
        out.models
            .insert(model.to_string(), Baseline { class, note });
    }
    Ok(out)
}

/// The models only the baseline has and those only the run has, on a full run
pub fn inventory_diff(
    models: &[Model],
    baseline: &BTreeMap<String, Baseline>,
) -> (Vec<String>, Vec<String>) {
    let run: std::collections::BTreeSet<&str> = models.iter().map(|m| m.name.as_str()).collect();
    let missing = baseline
        .keys()
        .filter(|k| !run.contains(k.as_str()))
        .cloned()
        .collect();
    let new = run
        .iter()
        .filter(|m| !baseline.contains_key(**m))
        .map(|m| m.to_string())
        .collect();
    (missing, new)
}

/// What the run changed against the baseline
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Gate {
    /// Models that fail the gate, with why
    pub failures: Vec<String>,
    /// Matches that timed out, reported only
    pub unsteady: Vec<String>,
    /// Models that now do better than the baseline says
    pub improved: Vec<String>,
}

/// The gate over `rows` against `baseline`
pub fn gate(rows: &[Row], baseline: &BTreeMap<String, Baseline>) -> Gate {
    let mut g = Gate::default();
    for r in rows {
        let was = baseline.get(&r.model.name).map(|b| b.class);
        let name = &r.model.name;
        match (was, r.class) {
            (_, Class::HarnessError) => g
                .failures
                .push(format!("{name}: a harness error: {}", r.detail)),
            (Some(w), now) if w == now => {}
            (_, Class::Mismatch) => g
                .failures
                .push(format!("{name}: a new mismatch: {}", r.detail)),
            (Some(Class::Mismatch), now) => {
                g.improved
                    .push(format!("{name}: mismatch -> {}", now.label()));
            }
            (Some(Class::Match), Class::Timeout) => {
                g.unsteady.push(format!("{name}: match -> timeout"));
            }
            (Some(Class::Match), now) => {
                g.failures
                    .push(format!("{name}: match -> {}: {}", now.label(), r.detail))
            }
            (Some(w), Class::Match) => {
                g.improved.push(format!("{name}: {} -> match", w.label()));
            }
            (None, Class::Match) => g.improved.push(format!("{name}: new, a match")),
            _ => {}
        }
    }
    g
}

/// Runs the suite, writes the TSV, and gates on (or with `--update-baseline` rewrites) the
/// baseline; returns whether the gate passed
pub fn tlc_suite(opts: &SuiteOpts) -> Result<bool> {
    if !opts.test_model.is_dir() {
        bail!(
            "{} is missing; pass --test-model, or --fetch to check out tlaplus/tlaplus {} into {CHECKOUT}",
            opts.test_model.display(),
            &TLAPLUS_REV[..7]
        );
    }
    let (mut models, unpaired) = models(&opts.test_model)?;
    if !opts.only.is_empty() {
        models.retain(|m| opts.only.iter().any(|o| m.name.contains(o.as_str())));
    }
    if models.is_empty() {
        bail!("no models selected (--only {:?})", opts.only);
    }
    let full = opts.only.is_empty();
    let baseline = match fs::read_to_string(&opts.baseline) {
        Ok(text) => {
            parse_baseline(&text).wrap_err_with(|| format!("parse {}", opts.baseline.display()))?
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && opts.update_baseline => {
            BaselineFile::default()
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => bail!(
            "{} is missing; --update-baseline writes one",
            opts.baseline.display()
        ),
        Err(e) => return Err(e).wrap_err_with(|| format!("read {}", opts.baseline.display())),
    };
    check_pins(opts, baseline.tlaplus.as_deref())?;
    if full {
        let (missing, new) = inventory_diff(&models, &baseline.models);
        for (what, list) in [
            ("in the baseline but not the suite", &missing),
            ("in the suite but not the baseline", &new),
        ] {
            if !list.is_empty() {
                println!("{} models {what}:", list.len());
                for m in list {
                    println!("  {m}");
                }
            }
        }
        // the gate compares model by model, so a model either side lacks would go unchecked
        if !opts.update_baseline && !(missing.is_empty() && new.is_empty()) {
            bail!(
                "the suite's models differ from {}; check the test-model checkout, or rerun with --update-baseline",
                opts.baseline.display()
            );
        }
    }
    let deps = community_modules(&opts.jar);
    let meta = tempfile_dir_path("tlc-suite-meta");
    let oracle = Oracle::new(
        &opts.jar,
        &deps,
        &opts.test_model,
        &opts.tlc_cache,
        &meta,
        opts.no_cache,
        opts.timeout,
    )?;
    if opts.no_cache {
        oracle.ensure_tlc_ready()?;
    }
    println!(
        "tlc-suite: {} models ({} cfgs with no spec to pair), {} at once, {}s each",
        models.len(),
        unpaired.len(),
        opts.jobs,
        opts.timeout.as_secs()
    );
    let started = Instant::now();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(opts.jobs.max(1))
        .build()?;
    let rows: Vec<Row> = pool.install(|| {
        models
            .par_iter()
            .map(|m| -> Result<Row> {
                let t0 = Instant::now();
                let tlc = oracle.run(m)?;
                let tlc_s = t0.elapsed().as_secs_f64();
                let t1 = Instant::now();
                let ws = run_warpspec(opts, m)?;
                let warpspec_s = t1.elapsed().as_secs_f64();
                let (class, detail) = classify(&tlc, &ws);
                println!("{:<22} {}", class.label(), m.name);
                Ok(Row {
                    model: m.clone(),
                    tlc,
                    warpspec: ws,
                    class,
                    detail,
                    tlc_s,
                    warpspec_s,
                })
            })
            .collect::<Result<Vec<_>>>()
    })?;
    if meta.exists() {
        let _ = fs::remove_dir_all(&meta);
    }
    write_tsv(&opts.tsv, &rows)?;
    summarize(&rows, started.elapsed());
    println!("wrote {}", opts.tsv.display());
    if opts.update_baseline {
        // a harness error is no class at all, so recording the run would lose the model's
        let broken: Vec<&str> = rows
            .iter()
            .filter(|r| r.class == Class::HarnessError)
            .map(|r| r.model.name.as_str())
            .collect();
        if !broken.is_empty() {
            bail!(
                "TLC gave no verdict on {} models ({}); the baseline is unchanged",
                broken.len(),
                broken.join(", ")
            );
        }
        write_baseline(&opts.baseline, &rows, &baseline.models, full)?;
        println!("wrote {}", opts.baseline.display());
        return Ok(true);
    }
    let g = gate(&rows, &baseline.models);
    for (title, list) in [
        ("improved on the baseline", &g.improved),
        ("matches that timed out", &g.unsteady),
        ("FAIL", &g.failures),
    ] {
        if !list.is_empty() {
            println!("{title} ({}):", list.len());
            for l in list {
                println!("  {l}");
            }
        }
    }
    Ok(g.failures.is_empty())
}

/// Fails unless the baseline, [`TLAPLUS_REV`], and the `test-model` checkout are all at one
/// tlaplus/tlaplus revision, since the baseline's classes hold only for that one; warns where
/// the checkout's revision cannot be read. The TLC jar's presence and revision are checked
/// lazily by [`Oracle::ensure_tlc_ready`] when a cache miss needs to invoke TLC
fn check_pins(opts: &SuiteOpts, pin: Option<&str>) -> Result<()> {
    let baseline = opts.baseline.display();
    match pin {
        Some(p) if p == TLAPLUS_REV => {}
        // a full update records the run at TLAPLUS_REV, so it is how the pin moves
        Some(_) | None if opts.update_baseline && opts.only.is_empty() => {}
        Some(p) => bail!(
            "{baseline} is pinned to tlaplus {p} but TLAPLUS_REV is {TLAPLUS_REV}; a full run with --update-baseline moves the pin"
        ),
        None if opts.update_baseline => bail!(
            "{baseline} has no `{PIN_PREFIX}<rev>` line; only a full run with --update-baseline can add one"
        ),
        None => bail!(
            "{baseline} has no `{PIN_PREFIX}<rev>` line; a full run with --update-baseline adds one"
        ),
    }
    match checkout_rev(&opts.test_model) {
        Some(rev) if rev == TLAPLUS_REV => {}
        Some(rev) => bail!(
            "{} is checked out at {rev}, not {TLAPLUS_REV}; --fetch checks the pinned revision out",
            opts.test_model.display()
        ),
        None => eprintln!(
            "warning: {} is not in a tlaplus/tlaplus git checkout, so its revision is unchecked",
            opts.test_model.display()
        ),
    }
    Ok(())
}

/// The HEAD of the tlaplus/tlaplus checkout `test_model` sits in, or none when it is not at
/// [`TEST_MODEL`] in a git checkout, whose HEAD would then be some other repository's
fn checkout_rev(test_model: &Path) -> Option<String> {
    let git = |args: &[&str]| -> Option<String> {
        let out = Command::new("git")
            .args(args)
            .current_dir(test_model)
            .output()
            .ok()
            .filter(|o| o.status.success())?;
        Some(String::from_utf8_lossy(&out.stdout).trim().to_string())
    };
    let top = PathBuf::from(git(&["rev-parse", "--show-toplevel"])?);
    let at = top.join(TEST_MODEL).canonicalize().ok()?;
    if at != test_model.canonicalize().ok()? {
        return None;
    }
    git(&["rev-parse", "HEAD"])
}

/// The `X-Git-Revision` of the jar's `META-INF/MANIFEST.MF`, read directly from the ZIP
/// archive without invoking external tools such as `unzip`
fn jar_rev(jar: &Path) -> Result<Option<String>> {
    let bytes = fs::read(jar).wrap_err_with(|| format!("read {}", jar.display()))?;
    let Some(manifest) = read_zip_entry(&bytes, "META-INF/MANIFEST.MF")
        .wrap_err_with(|| format!("read manifest from {}", jar.display()))?
    else {
        return Ok(None);
    };
    Ok(manifest_rev(&String::from_utf8_lossy(&manifest)))
}

/// Reads a single stored (method 0) or deflated (method 8) entry from a ZIP archive via its
/// central directory
fn read_zip_entry(zip: &[u8], target: &str) -> Result<Option<Vec<u8>>> {
    const EOCD_SIG: u32 = 0x0605_4b50;
    const CD_SIG: u32 = 0x0201_4b50;
    const LOCAL_SIG: u32 = 0x0403_4b50;
    const EOCD_MIN: usize = 22;

    if zip.len() < EOCD_MIN {
        bail!("not a valid ZIP archive (truncated)");
    }
    let min_eocd = zip.len().saturating_sub(EOCD_MIN + u16::MAX as usize);
    let eocd = (min_eocd..=zip.len() - EOCD_MIN)
        .rev()
        .find(|&i| {
            read_u32_le(zip, i) == Some(EOCD_SIG)
                && read_u16_le(zip, i + 20)
                    .is_some_and(|comment_len| i + EOCD_MIN + usize::from(comment_len) == zip.len())
        })
        .ok_or_else(|| eyre!("not a valid ZIP archive (missing end-of-central-directory)"))?;

    let cd_size = read_u32_le(zip, eocd + 12).ok_or_else(|| eyre!("truncated ZIP EOCD"))?;
    let cd_offset = read_u32_le(zip, eocd + 16).ok_or_else(|| eyre!("truncated ZIP EOCD"))?;
    if cd_size == u32::MAX || cd_offset == u32::MAX {
        bail!("ZIP64 archives are not supported");
    }
    let cd_start = cd_offset as usize;
    let cd_end = cd_start
        .checked_add(cd_size as usize)
        .filter(|&end| end <= eocd)
        .ok_or_else(|| eyre!("ZIP central directory out of bounds"))?;

    let mut pos = cd_start;
    while pos < cd_end {
        if pos + 46 > cd_end || read_u32_le(zip, pos) != Some(CD_SIG) {
            bail!("malformed ZIP central directory header");
        }
        let method = read_u16_le(zip, pos + 10).unwrap();
        let comp_size = read_u32_le(zip, pos + 20).unwrap() as usize;
        let name_len = usize::from(read_u16_le(zip, pos + 28).unwrap());
        let extra_len = usize::from(read_u16_le(zip, pos + 30).unwrap());
        let comment_len = usize::from(read_u16_le(zip, pos + 32).unwrap());
        let local_offset = read_u32_le(zip, pos + 42).unwrap() as usize;

        let name_start = pos + 46;
        let name_end = name_start + name_len;
        let next = name_end + extra_len + comment_len;
        if next > cd_end {
            bail!("ZIP central directory entry exceeds directory bounds");
        }
        if &zip[name_start..name_end] == target.as_bytes() {
            if local_offset + 30 > zip.len() || read_u32_le(zip, local_offset) != Some(LOCAL_SIG) {
                bail!("malformed ZIP local file header for {target}");
            }
            let local_name_len = usize::from(read_u16_le(zip, local_offset + 26).unwrap());
            let local_extra_len = usize::from(read_u16_le(zip, local_offset + 28).unwrap());
            let data_start = local_offset
                .checked_add(30)
                .and_then(|o| o.checked_add(local_name_len))
                .and_then(|o| o.checked_add(local_extra_len))
                .ok_or_else(|| eyre!("ZIP entry offset overflow"))?;
            let data_end = data_start
                .checked_add(comp_size)
                .filter(|&end| end <= zip.len())
                .ok_or_else(|| eyre!("ZIP entry {target} exceeds archive bounds"))?;
            let compressed = &zip[data_start..data_end];
            return match method {
                0 => Ok(Some(compressed.to_vec())),
                8 => {
                    let mut out = Vec::new();
                    DeflateDecoder::new(compressed)
                        .read_to_end(&mut out)
                        .wrap_err_with(|| format!("inflate {target}"))?;
                    Ok(Some(out))
                }
                other => bail!("unsupported ZIP compression method {other} for {target}"),
            };
        }
        pos = next;
    }
    Ok(None)
}

fn read_u16_le(bytes: &[u8], offset: usize) -> Option<u16> {
    let slice: [u8; 2] = bytes.get(offset..offset + 2)?.try_into().ok()?;
    Some(u16::from_le_bytes(slice))
}

fn read_u32_le(bytes: &[u8], offset: usize) -> Option<u32> {
    let slice: [u8; 4] = bytes.get(offset..offset + 4)?.try_into().ok()?;
    Some(u32::from_le_bytes(slice))
}

fn manifest_rev(manifest: &str) -> Option<String> {
    // unfold JAR manifest continuation lines (CRLF/LF followed by a single space)
    let unfolded = manifest.replace("\r\n ", "").replace("\n ", "");
    unfolded
        .lines()
        .find_map(|l| l.strip_prefix("X-Git-Revision:"))
        .map(|r| r.trim().to_string())
}

fn tempfile_dir_path(prefix: &str) -> PathBuf {
    std::env::temp_dir().join(format!("{prefix}-{}", std::process::id()))
}

/// warpspec's check of `m`, in the model's directory as TLC's
fn run_warpspec(opts: &SuiteOpts, m: &Model) -> Result<Run> {
    let mut cmd = Command::new(&opts.warpspec);
    cmd.current_dir(&m.dir)
        .arg("check")
        .arg(format!("{}.tla", m.spec))
        .arg(&m.cfg)
        .args(["--cpu", "--tlc-ints", "--json", "--threads"])
        .arg(opts.threads.to_string())
        .env("WARPSPEC_NO_GPU", "1");
    if let Some(c) = &opts.cache_dir {
        cmd.arg("--cache-dir").arg(c);
    }
    Ok(match capture(&mut cmd, Some(opts.timeout))? {
        Waited::TimedOut => Run::Timeout,
        Waited::Done(c) => warpspec_run(c.status.code().unwrap_or(-1), &c.stdout),
    })
}

/// Version tag mixed into portable oracle cache keys so format changes never alias older entries
const CACHE_FORMAT: &[u8] = b"tlc-suite-oracle-v2";

/// Monotonic suffix for atomic cache temp files across parallel workers
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Serializes cache entry read-modify-write within a process before acquiring the cross-process
/// file lock on `<cache>/.lock`
static CACHE_WRITE_LOCK: Mutex<()> = Mutex::new(());

/// JVM environment variables cleared before spawning TLC so host environment overrides cannot
/// alter TLC's behavior relative to the portable cache key
const JAVA_ENV: [&str; 3] = ["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"];

/// A cached TLC oracle outcome on disk; `NoVerdict` is never representable here
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum CachedRun {
    Done {
        exit: i32,
        distinct: Option<u64>,
        generated: Option<u64>,
        result: String,
        error: String,
    },
    /// Timed out after at least `after_secs` seconds; reusable only when the current run's
    /// timeout is `<= after_secs`
    Timeout { after_secs: u64 },
}

impl CachedRun {
    fn from_run(run: &Run, timeout: Duration) -> Option<Self> {
        match run {
            Run::Done {
                exit,
                distinct,
                generated,
                result,
                error,
            } => Some(Self::Done {
                exit: *exit,
                distinct: *distinct,
                generated: *generated,
                result: result.clone(),
                error: error.clone(),
            }),
            Run::Timeout => Some(Self::Timeout {
                after_secs: timeout.as_secs(),
            }),
            Run::NoVerdict { .. } => None,
        }
    }

    fn into_run(self, timeout: Duration) -> Option<Run> {
        match self {
            Self::Done {
                exit,
                distinct,
                generated,
                result,
                error,
            } => Some(Run::Done {
                exit,
                distinct,
                generated,
                result,
                error,
            }),
            Self::Timeout { after_secs } if after_secs >= timeout.as_secs() => Some(Run::Timeout),
            Self::Timeout { .. } => None,
        }
    }
}

/// TLC on the suite's models, with machine-portable cached results
struct Oracle<'a> {
    jar: &'a Path,
    /// The CommunityModules jar beside it ([`community_modules`])
    deps: &'a Path,
    test_model: &'a Path,
    /// Digest of the Java `.class` overrides under `test_model` by relative POSIX path and content
    override_classes: String,
    /// Memoized content digests of model directories, keyed by `Model.dir`
    dir_digests: Mutex<HashMap<PathBuf, String>>,
    /// Lazy validation of `jar`, `deps`, and `jar_rev` on the first cache miss
    tlc_ready: OnceLock<std::result::Result<(), String>>,
    cache: &'a Path,
    /// Where each run's states directory goes, apart from the checkout
    meta: &'a Path,
    no_cache: bool,
    timeout: Duration,
}

/// TLC's JVM flags. `\cdot` is TLC's under the property its own tests set, which warpspec
/// follows; without it TLC throws on the first `\cdot` it evaluates
const JVM: [&str; 3] = [
    "-XX:+UseParallelGC",
    "-Xmx4g",
    "-Dtlc2.tool.impl.Tool.cdot=true",
];

/// TLC's flags. A fixed seed and fingerprint polynomial make a run repeatable, and so worth
/// caching; by default TLC draws both at random
const TLC_FLAGS: [&str; 7] = [
    "-workers",
    "1",
    "-noGenerateSpecTE",
    "-seed",
    "0",
    "-fp",
    "0",
];

impl<'a> Oracle<'a> {
    fn new(
        jar: &'a Path,
        deps: &'a Path,
        test_model: &'a Path,
        cache: &'a Path,
        meta: &'a Path,
        no_cache: bool,
        timeout: Duration,
    ) -> Result<Self> {
        Ok(Self {
            jar,
            deps,
            test_model,
            override_classes: override_classes_digest(test_model)?,
            dir_digests: Mutex::new(HashMap::new()),
            tlc_ready: OnceLock::new(),
            cache,
            meta,
            no_cache,
            timeout,
        })
    }

    /// Verifies that `tla2tools.jar`, `CommunityModules-deps.jar`, and the jar's manifest pin
    /// are available for running TLC; called lazily on cache miss (or up front with `--no-cache`)
    fn ensure_tlc_ready(&self) -> Result<()> {
        let ready = self.tlc_ready.get_or_init(|| {
            if !self.jar.is_file() {
                return Err(format!("{} is missing; TLC is the oracle", self.jar.display()));
            }
            // without it TLC fails to parse the models that extend a CommunityModules module,
            // which warpspec checks with its bundled copy
            if !self.deps.is_file() {
                return Err(format!(
                    "{} is missing; TLC needs the CommunityModules beside its jar for the models that extend them",
                    self.deps.display()
                ));
            }
            match jar_rev(self.jar) {
                Ok(Some(rev)) if rev == TLAPLUS_REV => {}
                Ok(Some(rev)) => {
                    return Err(format!(
                        "{} was built from tlaplus {rev}, not {TLAPLUS_REV}",
                        self.jar.display()
                    ));
                }
                Ok(None) => {
                    return Err(format!(
                        "{} names no X-Git-Revision in its manifest; refusing to run an unverified jar under pinned revision {TLAPLUS_REV}",
                        self.jar.display()
                    ));
                }
                Err(err) => {
                    return Err(format!("{err:#}"));
                }
            }
            fs::create_dir_all(self.meta).map_err(|e| format!("create {}: {e}", self.meta.display()))?;
            Ok(())
        });
        match ready {
            Ok(()) => Ok(()),
            Err(msg) => bail!("{msg}"),
        }
    }

    fn run(&self, m: &Model) -> Result<Run> {
        let key = self.key(m)?;
        let cached = self.cache.join(format!("{key}.json"));
        if !self.no_cache
            && let Some(run) = read_cached(&cached, self.timeout)
        {
            return Ok(run);
        }
        self.ensure_tlc_ready()?;
        // the platform's separator, `;` on Windows
        let classpath = std::env::join_paths([self.jar, self.deps, self.test_model])
            .wrap_err("a classpath entry holds the path separator")?;
        let metadir = self.meta.join(m.name.replace('/', "_"));
        let mut cmd = tlc_command(m, &classpath, &metadir);
        let run = match capture(&mut cmd, Some(self.timeout)).wrap_err("run java for TLC")? {
            Waited::TimedOut => Run::Timeout,
            Waited::Done(c) => tlc_run(c.status.code().unwrap_or(-1), &c.both()),
        };
        write_cached(&cached, &run, self.timeout)?;
        Ok(run)
    }

    /// A machine-portable hash of the pinned TLC revision, `.class` overrides under `test-model`,
    /// TLC's command line (with placeholders for host-specific paths), the model's relative path,
    /// and the filenames and content hashes of every regular file in the model's directory
    fn key(&self, m: &Model) -> Result<String> {
        let dir_digest = self.dir_digest(&m.dir)?;
        let mut hash = Sha256::new();
        push_field(&mut hash, CACHE_FORMAT);
        push_field(&mut hash, TLAPLUS_REV.as_bytes());
        push_field(&mut hash, self.override_classes.as_bytes());
        for a in command_line(m, "<jar>:<deps>:<test-model>", "<metadir>") {
            push_field(&mut hash, a.as_bytes());
        }
        push_field(&mut hash, m.name.as_bytes());
        push_field(&mut hash, dir_digest.as_bytes());
        Ok(hex(&hash.finalize()))
    }

    fn dir_digest(&self, dir: &Path) -> Result<String> {
        if let Some(cached) = self
            .dir_digests
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(dir)
            .cloned()
        {
            return Ok(cached);
        }
        let digest = hash_model_dir(dir)?;
        self.dir_digests
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(dir.to_path_buf(), digest.clone());
        Ok(digest)
    }
}

/// Builds the `java` command for TLC with ambient JVM option env vars cleared so cached
/// answers match the portable key's flags exactly
fn tlc_command(m: &Model, classpath: &OsStr, metadir: &Path) -> Command {
    let mut cmd = Command::new("java");
    cmd.current_dir(&m.dir);
    for var in JAVA_ENV {
        cmd.env_remove(var);
    }
    cmd.args(command_line(
        m,
        &classpath.to_string_lossy(),
        &metadir.to_string_lossy(),
    ));
    cmd
}

fn read_cached(path: &Path, timeout: Duration) -> Option<Run> {
    let text = fs::read_to_string(path).ok()?;
    let entry: CachedRun = serde_json::from_str(&text).ok()?;
    entry.into_run(timeout)
}

fn write_cached(path: &Path, run: &Run, timeout: Duration) -> Result<()> {
    let Some(entry) = CachedRun::from_run(run, timeout) else {
        return Ok(());
    };
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(dir)?;
    // serialize read-check-rename across both in-process workers and concurrent processes
    // sharing --tlc-cache so a Timeout writer can never race and overwrite a Done entry
    let _in_proc = CACHE_WRITE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let lock_path = dir.join(".lock");
    let lock_file = OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(false)
        .open(&lock_path)
        .wrap_err_with(|| format!("open {}", lock_path.display()))?;
    lock_file
        .lock()
        .wrap_err_with(|| format!("lock {}", lock_path.display()))?;
    if let CachedRun::Timeout { after_secs } = entry
        && let Ok(text) = fs::read_to_string(path)
        && let Ok(prev) = serde_json::from_str::<CachedRun>(&text)
    {
        match prev {
            CachedRun::Done { .. } => return Ok(()),
            CachedRun::Timeout { after_secs: old } if old >= after_secs => return Ok(()),
            CachedRun::Timeout { .. } => {}
        }
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_extension(format!("json.tmp.{}.{seq}", std::process::id()));
    fs::write(&tmp, serde_json::to_string(&entry)?)?;
    fs::rename(&tmp, path)?;
    Ok(())
}

fn push_field(hash: &mut Sha256, bytes: &[u8]) {
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

/// Formats a relative path with `/` separators so keys match across platforms
fn portable_path(path: &Path) -> String {
    path.components()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

/// Content digest of every regular file in `dir`, keyed by filename and file sha256 only
fn hash_model_dir(dir: &Path) -> Result<String> {
    let mut files: Vec<(OsString, PathBuf)> = Vec::new();
    for e in fs::read_dir(dir).wrap_err_with(|| format!("read {}", dir.display()))? {
        let p = e?.path();
        if p.is_file() {
            let name = p.file_name().unwrap_or_default().to_os_string();
            files.push((name, p));
        }
    }
    files.sort_by(|(a, _), (b, _)| a.cmp(b));
    let mut hash = Sha256::new();
    for (name, path) in files {
        push_field(&mut hash, name.as_encoded_bytes());
        let digest =
            Sha256::digest(fs::read(&path).wrap_err_with(|| format!("read {}", path.display()))?);
        push_field(&mut hash, &digest);
    }
    Ok(hex(&hash.finalize()))
}

/// java's arguments to check `m`, TLC's JVM flags and its own
fn command_line(m: &Model, classpath: &str, metadir: &str) -> Vec<String> {
    let mut args: Vec<String> = JVM.iter().map(|a| a.to_string()).collect();
    args.extend(["-cp".into(), classpath.into(), "tlc2.TLC".into()]);
    args.extend(TLC_FLAGS.iter().map(|a| a.to_string()));
    args.extend([
        "-metadir".into(),
        metadir.into(),
        "-config".into(),
        m.cfg.clone(),
        m.spec.clone(),
    ]);
    args
}

/// The CommunityModules jar TLC loads its modules from: `CommunityModules-deps.jar` beside
/// `jar`, where the jar's manifest `Class-Path` names it
fn community_modules(jar: &Path) -> PathBuf {
    jar.with_file_name("CommunityModules-deps.jar")
}

/// A machine-portable digest of the Java `.class` files under `test_model`, which override
/// operators on TLC's classpath; hashes relative POSIX paths and file contents only
fn override_classes_digest(test_model: &Path) -> Result<String> {
    let mut classes: Vec<(String, PathBuf)> = Vec::new();
    let mut dirs = vec![test_model.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        for e in fs::read_dir(&dir).wrap_err_with(|| format!("read {}", dir.display()))? {
            let p = e?.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|e| e == "class") {
                let rel = portable_path(p.strip_prefix(test_model).unwrap_or(&p));
                classes.push((rel, p));
            }
        }
    }
    classes.sort_by(|(a, _), (b, _)| a.cmp(b));
    let mut hash = Sha256::new();
    for (rel, path) in classes {
        push_field(&mut hash, rel.as_bytes());
        let digest =
            Sha256::digest(fs::read(&path).wrap_err_with(|| format!("read {}", path.display()))?);
        push_field(&mut hash, &digest);
    }
    Ok(hex(&hash.finalize()))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

const HEADER: &str = "model\tspec\ttlc_exit\ttlc_distinct\ttlc_generated\twarpspec_exit\twarpspec_result\twarpspec_distinct\twarpspec_generated\tclass\tdetail\ttlc_s\twarpspec_s";

fn write_tsv(path: &Path, rows: &[Row]) -> Result<()> {
    let mut out = String::from(HEADER);
    out.push('\n');
    let cols = |r: &Run| -> [String; 4] {
        let n = |x: &Option<u64>| x.map(|v| v.to_string()).unwrap_or_default();
        match r {
            Run::Done {
                exit,
                distinct,
                generated,
                result,
                ..
            } => [exit.to_string(), n(distinct), n(generated), result.clone()],
            Run::Timeout => [
                "timeout".into(),
                String::new(),
                String::new(),
                String::new(),
            ],
            Run::NoVerdict { exit, .. } => [
                format!("no_verdict:{exit}"),
                String::new(),
                String::new(),
                String::new(),
            ],
        }
    };
    for r in rows {
        let [te, td, tg, _] = cols(&r.tlc);
        let [we, wd, wg, wres] = cols(&r.warpspec);
        let detail = r.detail.replace(['\t', '\n'], " ");
        let _ = writeln!(
            out,
            "{}\t{}.tla\t{te}\t{td}\t{tg}\t{we}\t{wres}\t{wd}\t{wg}\t{}\t{detail}\t{:.2}\t{:.2}",
            r.model.name,
            r.model.spec,
            r.class.label(),
            r.tlc_s,
            r.warpspec_s
        );
    }
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    fs::write(path, out).wrap_err_with(|| format!("write {}", path.display()))
}

/// The baseline from `rows`, pinned to [`TLAPLUS_REV`], keeping each model's note; a full run
/// drops models the suite no longer has, and a filtered one keeps the rest of the old baseline
fn write_baseline(
    path: &Path,
    rows: &[Row],
    old: &BTreeMap<String, Baseline>,
    full: bool,
) -> Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    fs::write(path, baseline_text(rows, old, full))
        .wrap_err_with(|| format!("write {}", path.display()))
}

fn baseline_text(rows: &[Row], old: &BTreeMap<String, Baseline>, full: bool) -> String {
    let mut all: BTreeMap<String, Baseline> = if full { BTreeMap::new() } else { old.clone() };
    for r in rows {
        let before = old.get(&r.model.name);
        // a timeout says only that this run was slow, so it does not erase a finished class
        if r.class == Class::Timeout
            && let Some(b) = before.filter(|b| b.class != Class::Timeout)
        {
            println!(
                "keeping {}'s baseline {} over this run's timeout",
                r.model.name,
                b.class.label()
            );
            all.insert(r.model.name.clone(), b.clone());
            continue;
        }
        let note = before
            .filter(|b| b.class == r.class)
            .map(|b| b.note.clone())
            .unwrap_or_else(|| r.detail.replace(['\t', '\n'], " "));
        all.insert(
            r.model.name.clone(),
            Baseline {
                class: r.class,
                note,
            },
        );
    }
    let mut out = format!("{PIN_PREFIX}{TLAPLUS_REV}\n{BASELINE_HEADER}\n");
    for (m, b) in &all {
        let _ = writeln!(out, "{m}\t{}\t{}", b.class.label(), b.note);
    }
    out
}

fn summarize(rows: &[Row], took: Duration) {
    let mut counts: BTreeMap<Class, usize> = BTreeMap::new();
    for r in rows {
        *counts.entry(r.class).or_default() += 1;
    }
    let line = Class::ALL
        .iter()
        .map(|c| format!("{} {}", counts.get(c).copied().unwrap_or(0), c.label()))
        .collect::<Vec<_>>()
        .join(", ");
    println!(
        "tlc-suite: {} models in {:.0}s: {line}",
        rows.len(),
        took.as_secs_f64()
    );
    for r in rows
        .iter()
        .filter(|r| matches!(r.class, Class::Mismatch | Class::HarnessError))
    {
        println!("  {} {}: {}", r.class.label(), r.model.name, r.detail);
    }
}

/// The `test-model` directory of `<root>/third_party/tlaplus`, else the main checkout's when
/// `root` is a linked git worktree, whose ignored `third_party/` may be empty
pub fn default_test_model(root: &Path) -> PathBuf {
    let own = root.join(CHECKOUT).join(TEST_MODEL);
    if own.is_dir() {
        return own;
    }
    let common = Command::new("git")
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
        .current_dir(root)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()));
    match common.as_deref().and_then(Path::parent) {
        Some(main) if main.join(CHECKOUT).join(TEST_MODEL).is_dir() => {
            main.join(CHECKOUT).join(TEST_MODEL)
        }
        _ => own,
    }
}

/// Checks tlaplus/tlaplus out at [`TLAPLUS_REV`] into `<root>/third_party/tlaplus`, only its
/// `test-model` directory, unless it is there already; returns the `test-model` directory
pub fn fetch(root: &Path) -> Result<PathBuf> {
    let dir = root.join(CHECKOUT);
    let test_model = dir.join(TEST_MODEL);
    let git = |args: &[&str]| -> Result<String> {
        let out = Command::new("git")
            .args(args)
            .current_dir(&dir)
            .output()
            .wrap_err("run git")?;
        if !out.status.success() {
            bail!(
                "git {}: {}",
                args.join(" "),
                String::from_utf8_lossy(&out.stderr).trim()
            );
        }
        Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
    };
    if !dir.join(".git").exists() {
        fs::create_dir_all(&dir)?;
        git(&["init", "--quiet"])?;
        git(&["remote", "add", "origin", UPSTREAM])?;
        git(&["sparse-checkout", "set", "--no-cone", TEST_MODEL])?;
    }
    if git(&["rev-parse", "HEAD"]).ok().as_deref() != Some(TLAPLUS_REV) {
        println!(
            "fetching tlaplus/tlaplus {} into {}",
            &TLAPLUS_REV[..7],
            dir.display()
        );
        git(&[
            "fetch",
            "--quiet",
            "--depth",
            "1",
            "--filter=blob:none",
            "origin",
            TLAPLUS_REV,
        ])?;
        git(&["checkout", "--quiet", "--detach", TLAPLUS_REV])?;
    }
    if !test_model.is_dir() {
        bail!("{} has no {TEST_MODEL}", dir.display());
    }
    Ok(test_model)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn done(exit: i32, distinct: Option<u64>, result: &str) -> Run {
        Run::Done {
            exit,
            distinct,
            generated: None,
            result: result.into(),
            error: "e".into(),
        }
    }

    #[test]
    fn pairs_cfgs_with_specs() {
        let specs: Vec<String> = ["ActionLevelProp", "Action", "MC"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(pair("ActionLevelPropA", &specs), Some("ActionLevelProp"));
        assert_eq!(pair("MC", &specs), Some("MC"));
        assert_eq!(pair("Other", &specs), None);
        assert_eq!(pair("Other", &["Only".to_string()]), Some("Only"));
    }

    #[test]
    fn classifies_runs() {
        let c = |t: &Run, w: &Run| classify(t, w).0;
        assert_eq!(
            c(&done(0, Some(5), ""), &done(0, Some(5), "ok")),
            Class::Match
        );
        assert_eq!(
            c(&done(0, Some(5), ""), &done(0, Some(6), "ok")),
            Class::Mismatch
        );
        assert_eq!(
            c(&done(12, None, ""), &done(12, None, "violation")),
            Class::Match
        );
        assert_eq!(
            c(&done(0, Some(5), ""), &done(1, None, "stopped:generation")),
            Class::ExpectedUnsupported
        );
        // an encoding limit stops with no verdict of TLC's, whatever TLC finds: a pass, a
        // counterexample, or an error such as a failed Assert or its integer overflow
        for tlc in [
            done(0, Some(5), ""),
            done(12, None, ""),
            done(14, None, ""),
            done(255, None, ""),
        ] {
            assert_eq!(
                c(&tlc, &done(1, None, "stopped:encoding_overflow")),
                Class::ExpectedUnsupported
            );
        }
        // a refusal stays one whatever TLC finds, but only a generation stop is a refusal
        assert_eq!(
            c(&done(14, None, ""), &done(1, None, "stopped:generation")),
            Class::ExpectedUnsupported
        );
        assert_eq!(
            c(&done(0, Some(5), ""), &done(1, None, "stopped:runner")),
            Class::Mismatch
        );
        assert_eq!(
            c(&done(0, Some(5), ""), &done(1, None, "no_report")),
            Class::Mismatch
        );
        assert_eq!(
            c(
                &Run::NoVerdict {
                    exit: 1,
                    detail: "x".into()
                },
                &done(1, None, "stopped:generation")
            ),
            Class::HarnessError
        );
        assert_eq!(
            c(&done(12, None, ""), &done(0, Some(3), "ok")),
            Class::Mismatch
        );
        assert!(
            classify(&done(12, None, ""), &done(0, Some(3), "ok"))
                .1
                .contains("misses")
        );
        assert_eq!(c(&Run::Timeout, &done(0, None, "ok")), Class::Timeout);
    }

    #[test]
    fn reads_both_outputs() {
        let t = tlc_run(
            12,
            "TLC2 Version 2026.12.01.201816 (rev: faafd17)\nError: Invariant Inv is violated.\n7 states generated, 4 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-03 22:38:43)\n",
        );
        assert_eq!(
            t,
            Run::Done {
                exit: 12,
                distinct: Some(4),
                generated: Some(7),
                result: String::new(),
                error: "Invariant Inv is violated.".into(),
            }
        );
        // the JVM could not load TLC, or TLC died before its final report
        assert_eq!(
            tlc_run(
                1,
                "Error: Could not find or load main class tlc2.TLC\nCaused by: java.lang.ClassNotFoundException: tlc2.TLC\n"
            ),
            Run::NoVerdict {
                exit: 1,
                detail: "Caused by: java.lang.ClassNotFoundException: tlc2.TLC".into(),
            }
        );
        assert!(matches!(
            tlc_run(
                1,
                "TLC2 Version 2026.12.01.201816 (rev: faafd17)\nStarting...\n"
            ),
            Run::NoVerdict { exit: 1, .. }
        ));
        let w = warpspec_run(
            1,
            "{\"result\":\"stopped\",\"error\":{\"kind\":\"generation\",\"message\":\"no SUBSET\\nmore\"},\"stats\":null}\n",
        );
        assert_eq!(
            w,
            Run::Done {
                exit: 1,
                distinct: None,
                generated: None,
                result: "stopped:generation".into(),
                error: "no SUBSET".into(),
            }
        );
    }

    fn row(name: &str, class: Class) -> Row {
        Row {
            model: Model {
                name: name.into(),
                dir: PathBuf::new(),
                spec: name.into(),
                cfg: format!("{name}.cfg"),
            },
            tlc: Run::Timeout,
            warpspec: Run::Timeout,
            class,
            detail: "why".into(),
            tlc_s: 0.0,
            warpspec_s: 0.0,
        }
    }

    #[test]
    fn gates_on_the_baseline() {
        let baseline = parse_baseline(
            "# tlaplus abc\nmodel\tclass\tnote\nA\tmatch\t\nB\texpected_unsupported\tSUBSET\nC\tmismatch\tknown\nD\tmatch\t\nF\tmatch\t\n",
        )
        .unwrap();
        assert_eq!(baseline.tlaplus.as_deref(), Some("abc"));
        assert_eq!(baseline.models.len(), 5);
        let rows = [
            row("A", Class::ExpectedUnsupported),
            row("B", Class::Match),
            row("C", Class::Mismatch),
            row("D", Class::Timeout),
            row("E", Class::Mismatch),
            row("F", Class::HarnessError),
        ];
        let g = gate(&rows, &baseline.models);
        assert_eq!(
            g.failures,
            vec![
                "A: match -> expected_unsupported: why".to_string(),
                "E: a new mismatch: why".to_string(),
                "F: a harness error: why".to_string(),
            ]
        );
        assert_eq!(
            g.improved,
            vec!["B: expected_unsupported -> match".to_string()]
        );
        assert_eq!(g.unsteady, vec!["D: match -> timeout".to_string()]);
    }

    #[test]
    fn reads_the_baseline_pin_and_inventory() {
        assert!(parse_baseline("# tlaplus a\n# tlaplus b\n").is_err());
        assert!(parse_baseline("A\tharness_error\t\n").is_err());
        let b = parse_baseline("model\tclass\tnote\nA\tmatch\t\nB\tmatch\t\n").unwrap();
        assert_eq!(b.tlaplus, None);
        let models: Vec<Model> = ["B", "C"]
            .iter()
            .map(|n| row(n, Class::Match).model)
            .collect();
        assert_eq!(
            inventory_diff(&models, &b.models),
            (vec!["A".to_string()], vec!["C".to_string()])
        );
        let manifest = "Manifest-Version: 1.0\r\nX-Git-Revision: faafd1753ce53f89ea378419a697cfd2c905f3b7\r\nX-Git-ShortRevision: faafd17\r\n";
        assert_eq!(manifest_rev(manifest).as_deref(), Some(TLAPLUS_REV));
    }

    #[test]
    fn an_update_keeps_a_finished_class_over_a_timeout() {
        let old = parse_baseline(
            "# tlaplus x\nmodel\tclass\tnote\nA\tmatch\t\nB\ttimeout\tslow\nC\tmismatch\tknown\n",
        )
        .unwrap()
        .models;
        let rows = [
            row("A", Class::Timeout),
            row("B", Class::Timeout),
            row("C", Class::Match),
            row("D", Class::Timeout),
        ];
        assert_eq!(
            baseline_text(&rows, &old, true),
            format!(
                "# tlaplus {TLAPLUS_REV}\nmodel\tclass\tnote\nA\tmatch\t\nB\ttimeout\tslow\nC\tmatch\twhy\nD\ttimeout\twhy\n"
            )
        );
    }

    #[test]
    fn runs_tlc_with_a_fixed_seed_and_polynomial() {
        let m = row("M", Class::Match).model;
        let args = command_line(&m, "cp", "meta").join(" ");
        assert!(
            args.ends_with(
                "-cp cp tlc2.TLC -workers 1 -noGenerateSpecTE -seed 0 -fp 0 -metadir meta -config M.cfg M"
            ),
            "{args}"
        );
    }

    fn write_sample_suite(root: &Path, sub: &str, cfg_body: &str, class_bytes: &[u8]) -> Model {
        let model_dir = root.join(sub);
        fs::create_dir_all(&model_dir).unwrap();
        fs::write(
            model_dir.join("Foo.tla"),
            "---- MODULE Foo ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        )
        .unwrap();
        fs::write(model_dir.join("Foo.cfg"), cfg_body).unwrap();
        let override_dir = root.join("tlc2/overrides");
        fs::create_dir_all(&override_dir).unwrap();
        fs::write(override_dir.join("Test.class"), class_bytes).unwrap();
        let (found, _) = models(root).unwrap();
        found.into_iter().find(|m| m.spec == "Foo").unwrap()
    }

    #[test]
    fn portable_cache_key_matches_across_roots_and_tracks_inputs() {
        let tmp_a = tempfile::tempdir().unwrap();
        let tmp_b = tempfile::tempdir().unwrap();
        let root_a = tmp_a.path().join("checkout-a/test-model");
        let root_b = tmp_b.path().join("deep/nested/host-b/test-model");
        let model_a = write_sample_suite(&root_a, "sub", "INIT Init\nNEXT Next\n", b"class-v1");
        let model_b = write_sample_suite(&root_b, "sub", "INIT Init\nNEXT Next\n", b"class-v1");

        let jar_a = tmp_a.path().join("missing-a/tla2tools.jar");
        let deps_a = community_modules(&jar_a);
        let cache_a = tmp_a.path().join("cache-a");
        let meta_a = tmp_a.path().join("meta-a");
        let oracle_a = Oracle::new(
            &jar_a,
            &deps_a,
            &root_a,
            &cache_a,
            &meta_a,
            false,
            Duration::from_secs(120),
        )
        .unwrap();

        let jar_b = tmp_b.path().join("other/place/tla2tools.jar");
        let deps_b = community_modules(&jar_b);
        let cache_b = tmp_b.path().join("cache-b");
        let meta_b = tmp_b.path().join("meta-b");
        let oracle_b = Oracle::new(
            &jar_b,
            &deps_b,
            &root_b,
            &cache_b,
            &meta_b,
            false,
            Duration::from_secs(120),
        )
        .unwrap();

        let key_a = oracle_a.key(&model_a).unwrap();
        let key_b = oracle_b.key(&model_b).unwrap();
        assert_eq!(key_a, key_b);

        // changing cfg content changes the key
        let tmp_c = tempfile::tempdir().unwrap();
        let root_c = tmp_c.path().join("test-model");
        let model_c = write_sample_suite(
            &root_c,
            "sub",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            b"class-v1",
        );
        let oracle_c = Oracle::new(
            &jar_b,
            &deps_b,
            &root_c,
            &cache_b,
            &meta_b,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_ne!(key_a, oracle_c.key(&model_c).unwrap());

        // changing override .class bytes changes the key
        let tmp_d = tempfile::tempdir().unwrap();
        let root_d = tmp_d.path().join("test-model");
        let model_d = write_sample_suite(&root_d, "sub", "INIT Init\nNEXT Next\n", b"class-v2");
        let oracle_d = Oracle::new(
            &jar_b,
            &deps_b,
            &root_d,
            &cache_b,
            &meta_b,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_ne!(key_a, oracle_d.key(&model_d).unwrap());

        // changing relative model path changes the key
        let tmp_e = tempfile::tempdir().unwrap();
        let root_e = tmp_e.path().join("test-model");
        let model_e = write_sample_suite(&root_e, "other", "INIT Init\nNEXT Next\n", b"class-v1");
        let oracle_e = Oracle::new(
            &jar_b,
            &deps_b,
            &root_e,
            &cache_b,
            &meta_b,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_ne!(key_a, oracle_e.key(&model_e).unwrap());
    }

    #[test]
    fn cache_hits_skip_java_and_jar_while_misses_fail_lazily() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("test-model");
        let model = write_sample_suite(&root, "sub", "INIT Init\nNEXT Next\n", b"class-v1");

        // point jar and deps at nonexistent files; hits must never touch them or invoke java
        let missing_jar = tmp.path().join("no-such-tools/tla2tools.jar");
        let missing_deps = community_modules(&missing_jar);
        let cache = tmp.path().join("portable-cache");
        let meta = tmp.path().join("meta");

        let oracle = Oracle::new(
            &missing_jar,
            &missing_deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        let key = oracle.key(&model).unwrap();
        let cache_file = cache.join(format!("{key}.json"));

        // cache miss fails lazily with the missing jar error
        let err = oracle.run(&model).unwrap_err().to_string();
        assert!(err.contains("tla2tools.jar is missing"), "{err}");
        assert!(!meta.exists());

        // populating a finished verdict satisfies the hit without jar or java
        let expected = Run::Done {
            exit: 0,
            distinct: Some(1),
            generated: Some(2),
            result: String::new(),
            error: String::new(),
        };
        write_cached(&cache_file, &expected, Duration::from_secs(120)).unwrap();
        let hit_oracle = Oracle::new(
            &missing_jar,
            &missing_deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_eq!(hit_oracle.run(&model).unwrap(), expected);
        assert!(!meta.exists());

        // a cached timeout satisfies hits at <= its recorded timeout, and misses above it
        let slow_cache = tmp.path().join("slow-cache");
        let slow_file = slow_cache.join(format!("{key}.json"));
        write_cached(&slow_file, &Run::Timeout, Duration::from_secs(120)).unwrap();
        let timeout_hit = Oracle::new(
            &missing_jar,
            &missing_deps,
            &root,
            &slow_cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_eq!(timeout_hit.run(&model).unwrap(), Run::Timeout);

        let timeout_miss = Oracle::new(
            &missing_jar,
            &missing_deps,
            &root,
            &slow_cache,
            &meta,
            false,
            Duration::from_secs(300),
        )
        .unwrap();
        let miss_err = timeout_miss.run(&model).unwrap_err().to_string();
        assert!(miss_err.contains("tla2tools.jar is missing"), "{miss_err}");

        // a timeout never overwrites an existing finished verdict
        write_cached(&cache_file, &Run::Timeout, Duration::from_secs(120)).unwrap();
        assert_eq!(
            read_cached(&cache_file, Duration::from_secs(120)),
            Some(expected.clone())
        );

        // NoVerdict is never cached
        let nv_file = tmp.path().join("nv-cache/entry.json");
        write_cached(
            &nv_file,
            &Run::NoVerdict {
                exit: 1,
                detail: "jvm failed".into(),
            },
            Duration::from_secs(120),
        )
        .unwrap();
        assert!(!nv_file.exists());

        // end-to-end tlc_suite passes on a cached model without tla2tools.jar or java
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let fake_ws = tmp.path().join("fake-warpspec");
            fs::write(
                &fake_ws,
                "#!/bin/sh\necho '{\"result\":\"ok\",\"stats\":{\"distinct\":1,\"generated\":2}}'\n",
            )
            .unwrap();
            fs::set_permissions(&fake_ws, fs::Permissions::from_mode(0o755)).unwrap();
            let baseline = tmp.path().join("baseline.tsv");
            fs::write(
                &baseline,
                format!("# tlaplus {TLAPLUS_REV}\nmodel\tclass\tnote\nsub/Foo\tmatch\t\n"),
            )
            .unwrap();
            let tsv = tmp.path().join("out.tsv");
            let opts = SuiteOpts {
                test_model: root,
                jar: missing_jar,
                warpspec: fake_ws,
                cache_dir: None,
                jobs: 1,
                threads: 1,
                timeout: Duration::from_secs(120),
                only: Vec::new(),
                no_cache: false,
                tlc_cache: cache,
                tsv: tsv.clone(),
                baseline,
                update_baseline: false,
            };
            assert!(tlc_suite(&opts).unwrap());
            let written = fs::read_to_string(&tsv).unwrap();
            assert!(
                written.contains("sub/Foo\tFoo.tla\t0\t1\t2\t0\tok\t1\t2\tmatch"),
                "{written}"
            );
        }
    }

    #[test]
    fn tlc_command_clears_ambient_java_option_env_vars() {
        let m = row("M", Class::Match).model;
        let cmd = tlc_command(&m, OsStr::new("cp"), Path::new("meta"));
        let envs: BTreeMap<&OsStr, Option<&OsStr>> = cmd.get_envs().collect();
        for var in JAVA_ENV {
            assert_eq!(
                envs.get(OsStr::new(var)),
                Some(&None),
                "{var} must be explicitly removed before spawning java"
            );
        }
    }

    fn crc32(bytes: &[u8]) -> u32 {
        let mut crc = 0xffff_ffffu32;
        for &b in bytes {
            crc ^= u32::from(b);
            for _ in 0..8 {
                let mask = (crc & 1).wrapping_neg();
                crc = (crc >> 1) ^ (0xedb8_8320 & mask);
            }
        }
        !crc
    }

    /// Writes a minimal ZIP archive containing a single entry at `name`, either stored (method 0)
    /// or deflated (method 8)
    fn write_test_zip(path: &Path, name: &str, data: &[u8], deflate: bool) {
        use flate2::Compression;
        use flate2::write::DeflateEncoder;
        use std::io::Write;

        let crc = crc32(data);
        let (method, payload): (u16, Vec<u8>) = if deflate {
            let mut enc = DeflateEncoder::new(Vec::new(), Compression::default());
            enc.write_all(data).unwrap();
            (8, enc.finish().unwrap())
        } else {
            (0, data.to_vec())
        };
        let name_bytes = name.as_bytes();
        let comp_size = payload.len() as u32;
        let uncomp_size = data.len() as u32;
        let name_len = name_bytes.len() as u16;

        let mut out = Vec::new();
        // local file header
        out.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
        out.extend_from_slice(&20u16.to_le_bytes()); // version needed
        out.extend_from_slice(&0u16.to_le_bytes()); // flags
        out.extend_from_slice(&method.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes()); // mod time
        out.extend_from_slice(&0u16.to_le_bytes()); // mod date
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&comp_size.to_le_bytes());
        out.extend_from_slice(&uncomp_size.to_le_bytes());
        out.extend_from_slice(&name_len.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes()); // extra len
        out.extend_from_slice(name_bytes);
        out.extend_from_slice(&payload);

        let cd_offset = out.len() as u32;
        // central directory header
        out.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
        out.extend_from_slice(&20u16.to_le_bytes()); // version made by
        out.extend_from_slice(&20u16.to_le_bytes()); // version needed
        out.extend_from_slice(&0u16.to_le_bytes()); // flags
        out.extend_from_slice(&method.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes()); // mod time
        out.extend_from_slice(&0u16.to_le_bytes()); // mod date
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&comp_size.to_le_bytes());
        out.extend_from_slice(&uncomp_size.to_le_bytes());
        out.extend_from_slice(&name_len.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes()); // extra len
        out.extend_from_slice(&0u16.to_le_bytes()); // comment len
        out.extend_from_slice(&0u16.to_le_bytes()); // disk start
        out.extend_from_slice(&0u16.to_le_bytes()); // internal attr
        out.extend_from_slice(&0u32.to_le_bytes()); // external attr
        out.extend_from_slice(&0u32.to_le_bytes()); // local header offset
        out.extend_from_slice(name_bytes);

        let cd_size = (out.len() as u32) - cd_offset;
        // end of central directory record
        out.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes()); // disk number
        out.extend_from_slice(&0u16.to_le_bytes()); // cd start disk
        out.extend_from_slice(&1u16.to_le_bytes()); // entries on disk
        out.extend_from_slice(&1u16.to_le_bytes()); // total entries
        out.extend_from_slice(&cd_size.to_le_bytes());
        out.extend_from_slice(&cd_offset.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes()); // comment len

        fs::write(path, out).unwrap();
    }

    #[test]
    fn ensure_tlc_ready_requires_verified_jar_revision() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("test-model");
        write_sample_suite(&root, "sub", "INIT Init\nNEXT Next\n", b"class-v1");
        let tools = tmp.path().join("tools");
        fs::create_dir_all(&tools).unwrap();
        let jar = tools.join("tla2tools.jar");
        let deps = community_modules(&jar);
        fs::write(&deps, b"dummy").unwrap();
        let cache = tmp.path().join("cache");
        let meta = tmp.path().join("meta");

        // jar with no X-Git-Revision is refused so unverified jars cannot populate pinned keys
        write_test_zip(
            &jar,
            "META-INF/MANIFEST.MF",
            b"Manifest-Version: 1.0\r\n",
            false,
        );
        let oracle = Oracle::new(
            &jar,
            &deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        let err = oracle.ensure_tlc_ready().unwrap_err().to_string();
        assert!(err.contains("names no X-Git-Revision"), "{err}");

        // jar with a mismatched revision is refused
        write_test_zip(
            &jar,
            "META-INF/MANIFEST.MF",
            b"Manifest-Version: 1.0\r\nX-Git-Revision: 0000000000000000000000000000000000000000\r\n",
            true,
        );
        let oracle = Oracle::new(
            &jar,
            &deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        let err = oracle.ensure_tlc_ready().unwrap_err().to_string();
        assert!(err.contains("was built from tlaplus"), "{err}");

        // corrupt/non-ZIP jar reports an archive read error instead of a missing header
        fs::write(&jar, b"not a zip archive").unwrap();
        let oracle = Oracle::new(
            &jar,
            &deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        let err = oracle.ensure_tlc_ready().unwrap_err().to_string();
        assert!(err.contains("not a valid ZIP archive"), "{err}");

        // both stored and deflated jars matching TLAPLUS_REV are accepted directly in Rust
        // without needing external tools such as unzip
        let manifest = format!(
            "Manifest-Version: 1.0\r\nX-Git-Revision: {}\r\n {}\r\n",
            &TLAPLUS_REV[..16],
            &TLAPLUS_REV[16..]
        );
        for deflate in [false, true] {
            write_test_zip(&jar, "META-INF/MANIFEST.MF", manifest.as_bytes(), deflate);
            assert_eq!(jar_rev(&jar).unwrap().as_deref(), Some(TLAPLUS_REV));
            let oracle = Oracle::new(
                &jar,
                &deps,
                &root,
                &cache,
                &meta,
                false,
                Duration::from_secs(120),
            )
            .unwrap();
            oracle.ensure_tlc_ready().unwrap();
        }
    }

    #[test]
    fn concurrent_timeout_and_done_writes_never_lose_done() {
        use std::sync::{Arc, Barrier};
        use std::thread;

        let tmp = tempfile::tempdir().unwrap();
        let expected = Run::Done {
            exit: 0,
            distinct: Some(42),
            generated: Some(99),
            result: String::new(),
            error: String::new(),
        };

        for iter in 0..32 {
            let path = tmp.path().join(format!("entry-{iter}.json"));
            let barrier = Arc::new(Barrier::new(8));
            let mut handles = Vec::new();
            for t in 0..8 {
                let b = Arc::clone(&barrier);
                let p = path.clone();
                let exp = expected.clone();
                handles.push(thread::spawn(move || {
                    b.wait();
                    if t == 0 {
                        write_cached(&p, &exp, Duration::from_secs(120)).unwrap();
                    } else {
                        for _ in 0..8 {
                            write_cached(&p, &Run::Timeout, Duration::from_secs(120)).unwrap();
                        }
                    }
                }));
            }
            for h in handles {
                h.join().unwrap();
            }
            assert_eq!(
                read_cached(&path, Duration::from_secs(120)),
                Some(expected.clone()),
                "Done entry was lost to concurrent Timeout writers on iteration {iter}"
            );
        }
    }
}
