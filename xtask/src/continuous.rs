//! Checks rotating CPU models and scaling curves against a previous binary, run as
//! `cargo xtask continuous-check`. [`crate::bench::cli::completion`] runs and grades each
//! model; this module plans the rows, reuses saved evidence and reports

mod compare;
mod panel;

use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use clap::Args;
use color_eyre::eyre::{Result, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::bench::cli::completion::{BuildReceipt, Capture, Change, Mode, SearchReceipt};
use compare::{Before, Finding, Findings, Growth, NewCompile, Owner, Side};
use panel::{Case, Plan, Pool};

/// The version of saved reports and cached evidence
const SCHEMA: u32 = 2;

#[derive(Debug, Args)]
pub struct Options {
    #[arg(long, default_value = "target/release/warpspec")]
    bin: PathBuf,
    #[arg(long, conflicts_with = "baseline_bin")]
    baseline: Option<PathBuf>,
    #[arg(long)]
    baseline_bin: Option<PathBuf>,
    #[arg(long, default_value = "corpus/examples")]
    examples_dir: PathBuf,
    #[arg(long)]
    holdouts_dir: Option<PathBuf>,
    #[arg(long, default_value = "0")]
    rotation_seed: String,
    #[arg(long, default_value_t = 24)]
    slice_size: usize,
    #[arg(long, default_value = "1200")]
    budget_secs: NonZeroU64,
    #[arg(long, default_value = "20")]
    timeout_secs: NonZeroU64,
    #[arg(long)]
    cache_dir: Option<PathBuf>,
    #[arg(long, default_value = "continuous.json")]
    report: PathBuf,
    #[arg(long, default_value = "continuous.md")]
    summary: PathBuf,
    #[arg(long)]
    github_annotations: bool,
}

/// Runs the monitor from the checkout, so relative paths mean the same from any directory
pub fn run(root: &Path, opts: Options) -> Result<ExitCode> {
    std::env::set_current_dir(root)?;
    monitor(opts)
}

fn hash(path: &Path) -> Result<String> {
    let mut digest = Sha256::new();
    std::io::copy(&mut fs::File::open(path)?, &mut digest)?;
    Ok(format!("{:x}", digest.finalize()))
}

#[derive(Deserialize)]
struct Baseline {
    schema_version: u32,
    rows: Vec<Reference>,
}
#[derive(Deserialize)]
struct Reference {
    id: String,
    closure_sha256: String,
    probes: BTreeMap<Mode, Recorded>,
}
#[derive(Deserialize)]
struct Recorded {
    candidate: Capture,
}

enum Source {
    Oracle,
    Binary(PathBuf),
    File(BTreeMap<String, Reference>),
}

impl Source {
    /// Whether another binary's evidence is required, run now or saved earlier
    fn is_binary(&self) -> bool {
        match self {
            Self::Oracle => false,
            Self::Binary(_) | Self::File(_) => true,
        }
    }

    fn load(opts: &Options) -> Result<(Self, String)> {
        if let Some(path) = &opts.baseline_bin {
            return Ok((Self::Binary(path.clone()), hash(path)?));
        }
        if let Some(path) = &opts.baseline {
            let file: Baseline = serde_json::from_slice(&fs::read(path)?)?;
            ensure!(file.schema_version == SCHEMA, "unsupported baseline schema");
            let mut index = BTreeMap::new();
            for row in file.rows {
                ensure!(
                    index.insert(row.id.clone(), row).is_none(),
                    "duplicate baseline case"
                );
            }
            return Ok((Self::File(index), hash(path)?));
        }
        Ok((Self::Oracle, "oracle".into()))
    }
}

#[derive(Serialize, Deserialize)]
struct Pair {
    baseline: Option<Capture>,
    candidate: Capture,
}

#[derive(Serialize)]
struct Measurement {
    reused: bool,
    #[serde(flatten)]
    pair: Pair,
}

#[derive(Serialize)]
struct Alert {
    #[serde(flatten)]
    finding: Finding,
    repro: String,
}

#[derive(Serialize)]
struct Row<'a> {
    #[serde(flatten)]
    case: &'a Case,
    closure_sha256: String,
    probes: BTreeMap<Mode, Measurement>,
    /// The completion grade, absent for a row that could not be measured whole
    completion: Option<Change>,
    alerts: Vec<Alert>,
    /// What the row could not show, where that is no failure
    notes: Vec<Finding>,
    elapsed_ms: f64,
    complete: bool,
}

/// Shows a message inline in the workflow run
fn annotate(level: &str, message: &str, opts: &Options) {
    if opts.github_annotations {
        let message = message
            .replace('%', "%25")
            .replace('\r', "%0D")
            .replace('\n', "%0A");
        println!("::{level}::{message}");
    }
}

impl Row<'_> {
    fn alert(&mut self, finding: Finding, opts: &Options) {
        let repro = self
            .case
            .probe(&opts.bin, self.case.limit(finding.mode, opts.timeout_secs))
            .repro(finding.mode);
        let alert = Alert { finding, repro };
        let message = format!(
            "{} {}",
            self.case.id,
            serde_json::to_string(&alert).unwrap()
        );
        println!("FAIL {message}");
        annotate("error", &message, opts);
        self.alerts.push(alert);
    }

    fn note(&mut self, finding: Finding, opts: &Options) {
        let message = format!("{} {}", self.case.id, finding.delta);
        println!("NOTE {message}");
        annotate("notice", &message, opts);
        self.notes.push(finding);
    }

    fn sample(&self, mode: Mode) -> Option<&Capture> {
        self.probes.get(&mode).map(|m| &m.pair.candidate)
    }

    /// The admission processes of one side of the row, or the one it has no sample of
    fn side<'a>(&'a self, of: impl Fn(&'a Pair) -> Option<&'a Capture>) -> Result<Side, String> {
        let capture = |mode| {
            self.probes
                .get(&mode)
                .and_then(|m| of(&m.pair))
                .ok_or_else(|| format!("no {mode:?} sample of these inputs"))
        };
        Ok(Side::parse(
            capture(Mode::Build)?,
            capture(Mode::Jit)?,
            capture(Mode::Auto)?,
        ))
    }

    /// Grades every process the row ran, once all have run
    fn grade(&mut self, source: &Source, opts: &Options) {
        let asked = source.is_binary();
        let Findings {
            mut alerts,
            mut notes,
        } = match self.side(|pair| Some(&pair.candidate)) {
            Ok(candidate) => {
                let before = match self.side(|pair| pair.baseline.as_ref()) {
                    _ if !asked => Before::Unasked,
                    Ok(side) => Before::Ran(side),
                    Err(why) => Before::Unsampled(why),
                };
                let (change, found) = compare::admission(self.case, &before, &candidate);
                self.completion = Some(change);
                found
            }
            Err(why) => Findings {
                alerts: vec![Owner::Dispatch.finding(Mode::Auto, "evidence", why)],
                notes: vec![],
            },
        };
        if let Some(Measurement { pair, .. }) = self.probes.get(&Mode::Interp) {
            let parse =
                |capture: &Capture| SearchReceipt::parse(capture).map_err(|e| format!("{e:#}"));
            let before = match &pair.baseline {
                _ if !asked => Before::Unasked,
                Some(capture) => Before::Ran(parse(capture)),
                None => Before::Unsampled("no sample of these inputs".into()),
            };
            let found = compare::interpreter(self.case, &before, &parse(&pair.candidate));
            alerts.extend(found.alerts);
            notes.extend(found.notes);
        }
        let build = self.probes.get(&Mode::Build).map(|build| &build.pair);
        let compile = match build {
            Some(Pair {
                baseline: Some(baseline),
                candidate,
            }) => NewCompile::of(baseline, candidate),
            Some(Pair { baseline: None, .. }) | None => NewCompile::default(),
        };
        for (mode, Measurement { pair, .. }) in &self.probes {
            if let Some(baseline) = &pair.baseline {
                alerts.extend(compare::costs(
                    self.case,
                    *mode,
                    baseline,
                    &pair.candidate,
                    compile,
                ));
            }
        }
        for finding in alerts {
            self.alert(finding, opts);
        }
        for finding in notes {
            self.note(finding, opts);
        }
    }
}

/// A process in a few words, for the summary table
fn described(mode: Mode, capture: &Capture) -> String {
    let text = match mode {
        Mode::Build => BuildReceipt::parse(capture).map(|(build, words)| match words {
            Some(words) => format!("{build:?}, {words} words"),
            None => format!("{build:?}"),
        }),
        Mode::Jit | Mode::Auto | Mode::Diagnostic | Mode::Interp => {
            SearchReceipt::parse(capture).map(|search| search.to_string())
        }
    };
    let text = text.unwrap_or_else(|e| format!("{e:#}"));
    crate::util::first_chars(&text, 160)
        .replace('|', "\\|")
        .replace(['\r', '\n'], " ")
}

#[derive(Serialize)]
struct Report<'a> {
    schema_version: u32,
    binary_sha256: String,
    baseline_sha256: String,
    rotation_seed: &'a str,
    budget_secs: NonZeroU64,
    elapsed_ms: f64,
    planned: usize,
    attempted: usize,
    completed: usize,
    skipped: Vec<String>,
    budget_deferred: Vec<&'a str>,
    executed: usize,
    reused: usize,
    failures: usize,
    rows: Vec<Row<'a>>,
    growth: Vec<Growth>,
}

impl Report<'_> {
    fn summary(&self) -> String {
        let mut text = format!(
            "## Continuous CPU checks\n\n{} planned, {} attempted, {} completed, {} outside slice, {} budget-deferred. {} probes executed, {} reused, {} alerts in {:.2} s.\n\n",
            self.planned,
            self.attempted,
            self.completed,
            self.skipped.len(),
            self.budget_deferred.len(),
            self.executed,
            self.reused,
            self.failures,
            self.elapsed_ms / 1000.
        );
        text.push_str("| Case | Mode | Outcome | Wall ms (old → new) | Peak KiB (old → new) | Reused |\n|---|---|---|---:|---:|---|\n");
        for row in &self.rows {
            for (mode, m) in &row.probes {
                let old = m.pair.baseline.as_ref();
                let new = &m.pair.candidate;
                let cost = |c: &Capture| match c.exited() {
                    Ok(p) => (
                        format!("{:.1}", p.wall.as_secs_f64() * 1000.),
                        (p.peak_rss.0 / 1024).to_string(),
                    ),
                    Err(_) => ("–".into(), "–".into()),
                };
                let (wall, rss) = cost(new);
                let (old_wall, old_rss) = old.map_or(("–".into(), "–".into()), cost);
                writeln!(
                    text,
                    "| {} | {mode:?} | {} | {old_wall} → {wall} | {old_rss} → {rss} | {} |",
                    row.case.id,
                    described(*mode, new),
                    m.reused
                )
                .unwrap();
            }
        }
        text.push_str("\n| Interpreter curve | Wall exponent | RSS ratio |\n|---|---:|---:|\n");
        for growth in &self.growth {
            writeln!(text, "{growth}").unwrap();
        }
        for row in &self.rows {
            let alerts = row.alerts.iter().map(|a| ("**alert**", &a.finding));
            for (kind, f) in alerts.chain(row.notes.iter().map(|f| ("note", f))) {
                writeln!(
                    text,
                    "\n- {kind} {} {:?} · {} · {}",
                    row.case.id, f.mode, f.metric, f.delta
                )
                .unwrap();
            }
        }
        text
    }
}

struct Session<'a> {
    opts: &'a Options,
    source: Source,
    start: Instant,
    budget: Duration,
    binary: String,
    baseline: String,
}

impl Session<'_> {
    fn remaining(&self) -> Duration {
        self.budget.saturating_sub(self.start.elapsed())
    }

    /// Runs or reuses one mode on both sides, or nothing once the budget is spent
    fn measure(&self, row: &Row<'_>, mode: Mode) -> Result<Option<Measurement>> {
        let key = serde_json::to_vec(&(
            SCHEMA,
            &self.binary,
            &row.closure_sha256,
            mode,
            &self.baseline,
        ))?;
        let path = self
            .opts
            .cache_dir
            .as_ref()
            .map(|dir| dir.join(format!("{:x}.json", Sha256::digest(key))));
        if let Some(path) = path.as_ref().filter(|p| p.exists()) {
            let pair: Pair = serde_json::from_slice(&fs::read(path)?)?;
            ensure!(
                self.source.is_binary() == pair.baseline.is_some(),
                "wrong cache reference"
            );
            return Ok(Some(Measurement { pair, reused: true }));
        }
        let limit = row.case.limit(mode, self.opts.timeout_secs);
        let run = |bin: &Path| -> Option<Capture> {
            let left = self.remaining();
            if left.is_zero() {
                return None;
            }
            let capture = row.case.probe(bin, left.min(limit)).capture(mode);
            // a limit the budget shortened says nothing about the model
            (left >= limit || !matches!(capture, Capture::TimedOut)).then_some(capture)
        };
        let baseline = match &self.source {
            Source::Oracle => None,
            Source::Binary(bin) => match run(bin) {
                Some(capture) => Some(capture),
                None => return Ok(None),
            },
            Source::File(index) => index
                .get(&row.case.id)
                .filter(|r| r.closure_sha256 == row.closure_sha256)
                .and_then(|r| r.probes.get(&mode))
                .map(|r| r.candidate.clone()),
        };
        let Some(candidate) = run(&self.opts.bin) else {
            return Ok(None);
        };
        let pair = Pair {
            baseline,
            candidate,
        };
        if let Some(path) = path
            && self.reusable(row.case, mode, &pair)
        {
            fs::write(path, serde_json::to_vec(&pair)?)?;
        }
        Ok(Some(Measurement {
            pair,
            reused: false,
        }))
    }

    /// Whether running the pair again could only repeat it. Grades are computed from the saved
    /// evidence every time, so a saved failure still fails
    fn reusable(&self, case: &Case, mode: Mode, pair: &Pair) -> bool {
        let finished = |capture: &Capture| capture.exited().is_ok();
        finished(&pair.candidate)
            && match &pair.baseline {
                Some(old) => {
                    let compile = NewCompile::default();
                    finished(old)
                        && compare::costs(case, mode, old, &pair.candidate, compile).is_empty()
                }
                None => !self.source.is_binary(),
            }
    }
}

fn monitor(opts: Options) -> Result<ExitCode> {
    let start = Instant::now();
    let Plan { selected, skipped } = panel::plan(&opts)?;
    let (source, baseline) = Source::load(&opts)?;
    let session = Session {
        opts: &opts,
        source,
        start,
        budget: Duration::from_secs(opts.budget_secs.get()),
        binary: hash(&opts.bin)?,
        baseline,
    };
    if let Some(dir) = &opts.cache_dir {
        fs::create_dir_all(dir)?
    }
    let mut report = Report {
        schema_version: SCHEMA,
        binary_sha256: session.binary.clone(),
        baseline_sha256: session.baseline.clone(),
        rotation_seed: &opts.rotation_seed,
        budget_secs: opts.budget_secs,
        elapsed_ms: 0.,
        planned: selected.len(),
        attempted: 0,
        completed: 0,
        skipped,
        budget_deferred: vec![],
        executed: 0,
        reused: 0,
        failures: 0,
        rows: vec![],
        growth: vec![],
    };
    for case in &selected {
        if session.remaining().is_zero() {
            report.budget_deferred.push(&case.id);
            continue;
        }
        let started = Instant::now();
        report.attempted += 1;
        let mut row = Row {
            case,
            closure_sha256: String::new(),
            probes: BTreeMap::new(),
            completion: None,
            alerts: vec![],
            notes: vec![],
            elapsed_ms: 0.,
            complete: true,
        };
        match case.closure() {
            Err(e) => {
                row.alert(
                    Owner::Dispatch.finding(Mode::Build, "input", format!("{e:#}")),
                    &opts,
                );
                row.complete = false;
            }
            Ok(closure) => {
                row.closure_sha256 = closure;
                let interpreted = matches!(case.pool, Pool::Anchor | Pool::Scaling(..));
                for mode in [Mode::Build, Mode::Jit, Mode::Auto, Mode::Interp] {
                    if mode == Mode::Interp && !interpreted {
                        continue;
                    }
                    match session.measure(&row, mode) {
                        Ok(Some(m)) => {
                            if m.reused {
                                report.reused += 1
                            } else {
                                report.executed += 1
                            }
                            row.complete &= m.pair.candidate.exited().is_ok();
                            row.probes.insert(mode, m);
                        }
                        Ok(None) => {
                            report.budget_deferred.push(&case.id);
                            row.complete = false;
                            break;
                        }
                        Err(e) => {
                            row.alert(
                                Owner::Dispatch.finding(mode, "probe", format!("{e:#}")),
                                &opts,
                            );
                            row.complete = false;
                        }
                    }
                }
                if report.budget_deferred.last() != Some(&case.id.as_str()) {
                    row.grade(&session.source, &opts);
                }
            }
        }
        if let Some(last) = report.rows.last()
            && let (Some(a), Some(b)) = (last.sample(Mode::Interp), row.sample(Mode::Interp))
            && let Some((growth, findings)) = compare::growth((last.case, a), (case, b))
        {
            report.growth.push(growth);
            for finding in findings {
                row.alert(finding, &opts);
            }
        }
        report.completed += usize::from(row.complete);
        report.failures += row.alerts.len();
        row.elapsed_ms = started.elapsed().as_secs_f64() * 1000.;
        println!(
            "{} {:.1} ms, {} alerts",
            case.id,
            row.elapsed_ms,
            row.alerts.len()
        );
        report.rows.push(row);
    }
    report.elapsed_ms = start.elapsed().as_secs_f64() * 1000.;
    fs::write(&opts.report, serde_json::to_vec_pretty(&report)?)?;
    fs::write(&opts.summary, report.summary())?;
    println!(
        "{} planned, {} attempted, {} completed, {} skipped, {} deferred; {} executed, {} reused, {} failures",
        report.planned,
        report.attempted,
        report.completed,
        report.skipped.len(),
        report.budget_deferred.len(),
        report.executed,
        report.reused,
        report.failures
    );
    Ok(
        if report.failures == 0 && report.budget_deferred.is_empty() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        },
    )
}
