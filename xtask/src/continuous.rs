mod compare;
mod panel;
mod probe;

use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use clap::{Args, CommandFactory, FromArgMatches};
use color_eyre::eyre::{Result, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use xtask::cli::Cli;

use compare::{Finding, Growth, Owner};
use panel::{Case, Plan, Pool};
use probe::{Mode, Outcome, Sample};

#[derive(Args)]
struct Options {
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

pub fn dispatch() -> Result<ExitCode> {
    let command = clap::Command::new("continuous-check")
        .about("Check rotating CPU models and scaling curves");
    let mut matches = Cli::command()
        .subcommand(Options::augment_args(command))
        .get_matches();
    if let Some(args) = matches.subcommand_matches("continuous-check") {
        let opts = Options::from_arg_matches(args)?;
        std::env::set_current_dir(xtask::util::repo_root(
            matches.get_one::<PathBuf>("root").map(PathBuf::as_path),
        )?)?;
        monitor(opts)
    } else {
        xtask::cli::run(Cli::from_arg_matches_mut(&mut matches)?)
    }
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
    candidate: Sample,
}

enum Source {
    Oracle,
    Binary(PathBuf),
    File(BTreeMap<String, Reference>),
}

impl Source {
    fn load(opts: &Options) -> Result<(Self, String)> {
        if let Some(path) = &opts.baseline_bin {
            return Ok((Self::Binary(path.clone()), hash(path)?));
        }
        if let Some(path) = &opts.baseline {
            let file: Baseline = serde_json::from_slice(&fs::read(path)?)?;
            ensure!(file.schema_version == 1, "unsupported baseline schema");
            let mut index = BTreeMap::new();
            for row in file.rows {
                for (mode, probe) in &row.probes {
                    probe.candidate.check(*mode)?;
                }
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
    baseline: Option<Sample>,
    candidate: Sample,
}

#[derive(Serialize)]
struct Measurement {
    reused: bool,
    #[serde(flatten)]
    pair: Pair,
}

#[derive(Serialize)]
struct Alert {
    mode: Mode,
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
    alerts: Vec<Alert>,
    elapsed_ms: f64,
    complete: bool,
}

impl Row<'_> {
    fn alert(&mut self, mode: Mode, finding: Finding, opts: &Options) {
        let alert = Alert {
            mode,
            finding,
            repro: mode.repro(self.case, &opts.bin),
        };
        let message = format!(
            "{} {}",
            self.case.id,
            serde_json::to_string(&alert).unwrap()
        );
        println!("FAIL {message}");
        if opts.github_annotations {
            println!(
                "::error::{}",
                message
                    .replace('%', "%25")
                    .replace('\r', "%0D")
                    .replace('\n', "%0A")
            );
        }
        self.alerts.push(alert);
    }

    fn sample(&self, mode: Mode) -> Option<&Sample> {
        self.probes.get(&mode).map(|m| &m.pair.candidate)
    }

    fn needs_jit(&self) -> bool {
        self.probes.get(&Mode::Build).is_some_and(|m| {
            matches!(m.pair.candidate.outcome, Outcome::Built { .. })
                || matches!(
                    m.pair.baseline,
                    Some(Sample {
                        outcome: Outcome::Built { .. },
                        ..
                    })
                )
        })
    }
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
                let label = match &new.outcome {
                    Outcome::Built { state_words, slots } => {
                        format!("{state_words} words / {slots} slots")
                    }
                    Outcome::Declined { .. } => "declined".into(),
                    Outcome::Answer {
                        engine, verdict, ..
                    } => format!(
                        "{verdict:?} {}",
                        engine.map_or("startup".into(), |e| format!("{e:?}"))
                    ),
                    Outcome::Fault { .. } => "fault".into(),
                    Outcome::Timeout => "timeout".into(),
                };
                let rss = |s: &Sample| s.peak_kib.map_or("–".into(), |k| k.to_string());
                writeln!(
                    text,
                    "| {} | {mode:?} | {label} | {} → {:.1} | {} → {} | {} |",
                    row.case.id,
                    old.map_or("–".into(), |s| format!("{:.1}", s.wall_ms)),
                    new.wall_ms,
                    old.map_or("–".into(), rss),
                    rss(new),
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
            for a in &row.alerts {
                writeln!(
                    text,
                    "\n- {} {:?} · {} · {}",
                    row.case.id, a.mode, a.finding.metric, a.finding.delta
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
    timeout: Duration,
    binary: String,
    baseline: String,
}

impl Session<'_> {
    fn remaining(&self) -> Duration {
        self.budget.saturating_sub(self.start.elapsed())
    }

    fn measure(&self, row: &mut Row<'_>, mode: Mode) -> Result<Option<Measurement>> {
        let key =
            serde_json::to_vec(&(1, &self.binary, &row.closure_sha256, mode, &self.baseline))?;
        let path = self
            .opts
            .cache_dir
            .as_ref()
            .map(|dir| dir.join(format!("{:x}.json", Sha256::digest(key))));
        let cached = match &path {
            Some(p) if p.exists() => Some(serde_json::from_slice::<Pair>(&fs::read(p)?)?),
            _ => None,
        };
        let reused = cached.is_some();
        let pair = if let Some(pair) = cached {
            pair.candidate.check(mode)?;
            if let Some(reference) = &pair.baseline {
                reference.check(mode)?;
            }
            ensure!(
                matches!(self.source, Source::Oracle) == pair.baseline.is_none(),
                "wrong cache reference"
            );
            pair
        } else {
            let case = row.case;
            let run = |bin: &Path| -> Result<Option<Sample>> {
                let left = self.remaining();
                if left.is_zero() {
                    return Ok(None);
                }
                let sample = probe::run(case, mode, bin, left.min(self.timeout))?;
                Ok(
                    (left >= self.timeout || !matches!(sample.outcome, Outcome::Timeout))
                        .then_some(sample),
                )
            };
            let baseline = match &self.source {
                Source::Oracle => None,
                Source::Binary(bin) => {
                    let Some(sample) = run(bin)? else {
                        return Ok(None);
                    };
                    Some(sample)
                }
                Source::File(index) => {
                    let reference = index
                        .get(&row.case.id)
                        .filter(|r| r.closure_sha256 == row.closure_sha256)
                        .and_then(|r| r.probes.get(&mode));
                    if reference.is_none() {
                        row.alert(
                            mode,
                            Owner::Dispatch
                                .finding("baseline", "missing mode or changed inputs".into()),
                            self.opts,
                        );
                    }
                    reference.map(|r| r.candidate.clone())
                }
            };
            let Some(candidate) = run(&self.opts.bin)? else {
                return Ok(None);
            };
            Pair {
                baseline,
                candidate,
            }
        };
        let findings = compare::compare(row.case, mode, &pair.candidate, pair.baseline.as_ref());
        if !reused
            && findings.is_empty()
            && let Some(path) = path
            && (matches!(self.source, Source::Oracle)
                || pair.baseline.as_ref().is_some_and(|s| {
                    !matches!(s.outcome, Outcome::Fault { .. } | Outcome::Timeout)
                }))
        {
            fs::write(path, serde_json::to_vec(&pair)?)?;
        }
        for finding in findings {
            row.alert(mode, finding, self.opts);
        }
        Ok(Some(Measurement { pair, reused }))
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
        timeout: Duration::from_secs(opts.timeout_secs.get()),
        binary: hash(&opts.bin)?,
        baseline,
    };
    if let Some(dir) = &opts.cache_dir {
        fs::create_dir_all(dir)?
    }
    let mut report = Report {
        schema_version: 1,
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
            alerts: vec![],
            elapsed_ms: 0.,
            complete: true,
        };
        match case.closure() {
            Err(e) => {
                row.alert(
                    Mode::Build,
                    Owner::Dispatch.finding("input", format!("{e:#}")),
                    &opts,
                );
                row.complete = false;
            }
            Ok(closure) => {
                row.closure_sha256 = closure;
                for mode in [Mode::Build, Mode::Auto, Mode::Jit, Mode::Interp] {
                    if (mode == Mode::Jit && !row.needs_jit())
                        || (mode == Mode::Interp
                            && !matches!(case.pool, Pool::Anchor | Pool::Scaling(..)))
                    {
                        continue;
                    }
                    match session.measure(&mut row, mode) {
                        Ok(Some(m)) => {
                            if m.reused {
                                report.reused += 1
                            } else {
                                report.executed += 1
                            }
                            if matches!(
                                m.pair.candidate.outcome,
                                Outcome::Timeout | Outcome::Fault { .. }
                            ) {
                                row.complete = false;
                            }
                            row.probes.insert(mode, m);
                        }
                        Ok(None) => {
                            report.budget_deferred.push(&case.id);
                            row.complete = false;
                            break;
                        }
                        Err(e) => {
                            row.alert(
                                mode,
                                Owner::Dispatch.finding("probe", format!("{e:#}")),
                                &opts,
                            );
                            row.complete = false;
                        }
                    }
                }
            }
        }
        if let Some(last) = report.rows.last()
            && let (Some(a), Some(b)) = (last.sample(Mode::Interp), row.sample(Mode::Interp))
            && let Some((growth, findings)) = compare::growth((last.case, a), (case, b))
        {
            report.growth.push(growth);
            for finding in findings {
                row.alert(Mode::Interp, finding, &opts);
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
