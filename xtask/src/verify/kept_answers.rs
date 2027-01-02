//! `cargo xtask verify kept-answers`: a build still gives every answer the previous release
//! gave, in every engine and storage mode
//!
//! `results/kept-answers` records TLC's answer to each case of its panel, with its prints and
//! register values, and what the release did in each mode. TLC decides what is right: an
//! answer that differs from TLC's fails even where the release gave it too. A stop fails
//! wherever the release reached TLC's verdict, unless [`allowed`] names it. The command lines
//! of `options.toml` are held to the same rules, without [`allowed`]

mod allowed;
mod answer;
mod differences;
mod history;
mod judge;
mod open_losses;
mod options;
mod record;
mod reuse;
mod run;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command as Process;

use clap::{Args, Subcommand};
use color_eyre::eyre::{Report, Result, WrapErr, ensure};
use rayon::prelude::*;
use serde::Serialize;

use self::answer::Run;
use self::differences::Differences;
use self::judge::{Evidence, Failure, Judgement, Loss, Runs, Shards};
use self::open_losses::{Cell, OpenLosses};
use self::options::{List, Ran};
pub(crate) use self::record::sha256;
use self::record::{Baseline, Case, CaseId, DIR, Mode, Panel, PerMode, Record, Row, Scope};
use self::reuse::{MustRun, Passed, Seconds};
use self::run::{TIMEOUT, Warpspec};
use crate::util;
use crate::verify::release_record::collect::{build, isolated, revision};
use crate::verify::release_record::{CommitSha, Sha256Digest};
use crate::verify::trace_validate::{oracle::Oracle, tools_dir};

#[derive(Debug, Subcommand)]
pub enum Command {
    /// Run a build on every case and option list, and fail on each lost or wrong answer
    Check(CheckArgs),
    /// Build the checkout for the `--build` of `check` in other jobs
    Build {
        /// Where to put the binary and what proves which commit it is of
        #[arg(long)]
        out: PathBuf,
    },
    /// Judge the evidence `check` saved, of one part or of every part of a build
    Judge(JudgeArgs),
    /// Run the previous release and fail where it does not do what the record says
    Baseline(BaselineArgs),
    /// Write open-losses.toml from the evidence `check` saved for every part of a build, and fail
    /// on each failure that file cannot list
    OpenLosses(OpenLossesArgs),
    /// Run the answers open-losses.toml has on a branch's build, and name the branch in each entry
    /// whose answer it gives back
    Closes(ClosesArgs),
    /// Fail on a case that was removed or changed, or an open loss that was added, since another
    /// commit without an entry
    History {
        #[arg(long)]
        base: String,
    },
    /// Write the rows of new cases with TLC and the previous release
    Capture(CaptureArgs),
}

#[derive(Debug, Args)]
pub struct RunArgs {
    /// The modes to run each case in
    #[arg(long, value_enum, default_value_t)]
    scope: Scope,
    /// Check only the Kth of N parts of the cases
    #[arg(long, value_name = "K/N")]
    shard: Option<Shards>,
    /// Cases to run at once
    #[arg(long, default_value_t = 4)]
    jobs: usize,
}

#[derive(Debug, Args)]
pub struct CheckArgs {
    #[command(flatten)]
    run: RunArgs,
    /// Build and check this commit instead of the checkout's
    #[arg(long)]
    commit: Option<CommitSha>,
    /// Check the binary `build --out` put here. Refused unless it is one of that commit
    #[arg(long)]
    build: Option<PathBuf>,
    /// Save what the build answered
    #[arg(long)]
    evidence: Option<PathBuf>,
    /// Check only this case or option list; repeatable. `judge` and `open-losses` take its evidence
    /// in place of what an older row was run for
    #[arg(long)]
    case: Vec<String>,
}

#[derive(Debug, Args)]
pub struct BaselineArgs {
    #[command(flatten)]
    run: RunArgs,
    /// Skip the run where this file has a pass from the last week, and the record, the models, the
    /// release and the verifier are still the same. A pass is saved there
    #[arg(long)]
    passed: Option<PathBuf>,
    /// Run even so
    #[arg(long, requires = "passed")]
    always: bool,
}

#[derive(Debug, Args)]
pub struct JudgeArgs {
    /// Files of `check --evidence`
    #[arg(required = true)]
    evidence: Vec<PathBuf>,
    #[arg(long, value_enum, default_value_t)]
    scope: Scope,
    #[arg(long, value_name = "K/N")]
    shard: Option<Shards>,
    /// The commit the evidence must be of (default: the checkout's)
    #[arg(long)]
    commit: Option<CommitSha>,
}

#[derive(Debug, Args)]
pub struct OpenLossesArgs {
    /// Evidence of `--scope full`, which together has every part
    #[arg(required = true)]
    evidence: Vec<PathBuf>,
}

#[derive(Debug, Args)]
pub struct ClosesArgs {
    #[arg(long)]
    branch: String,
    /// The branch's commit
    #[arg(long)]
    commit: CommitSha,
    /// The binary `build --out` made of it
    #[arg(long)]
    build: PathBuf,
    #[arg(long, default_value_t = 4)]
    jobs: usize,
}

#[derive(Debug, Args)]
pub struct CaptureArgs {
    /// Write the row of this case or option list again; repeatable. Without it, only missing rows are written
    #[arg(long)]
    case: Vec<String>,
    #[arg(long, default_value_t = 4)]
    jobs: usize,
}

impl RunArgs {
    fn shard(&self) -> Shards {
        self.shard.unwrap_or(Shards::ALL)
    }
}

/// Runs the command and says whether everything is kept
pub(crate) fn run(root: &Path, command: Command) -> Result<bool> {
    match command {
        Command::Check(args) => check(root, &args),
        Command::Build { out } => {
            let commit = revision(root)?;
            reuse::save(&build(root)?, commit.clone(), &out)?;
            ensure!(
                revision(root)? == commit,
                "the checkout changed during the build"
            );
            Ok(true)
        }
        Command::Judge(args) => {
            let shipped = shipped(root)?;
            let commit = args.commit.map_or_else(|| revision(root), Ok)?;
            let evidence = joined(&args.evidence, &shipped.record.digests()?)?;
            let shard = args.shard.unwrap_or(Shards::ALL);
            report(&shipped, (args.scope, shard), &commit, &evidence)
        }
        Command::Baseline(args) => baseline(root, &args),
        Command::OpenLosses(args) => open_losses(root, &args),
        Command::Closes(args) => closes(root, &args).map(|()| true),
        Command::History { base } => history::check(root, &base),
        Command::Capture(args) => capture(root, &args).map(|()| true),
    }
}

fn pool(jobs: usize) -> Result<rayon::ThreadPool> {
    Ok(rayon::ThreadPoolBuilder::new().num_threads(jobs).build()?)
}

/// What `bin`, a build of `commit`, answers to every case and option list of the shard
fn evidence(
    root: &Path,
    record: &Record,
    args: &RunArgs,
    bin: &Path,
    commit: &CommitSha,
) -> Result<Evidence> {
    run::end_first_when_memory_runs_out();
    let runs = runs(root, record, args, bin.to_owned())?;
    let options = option_runs(root, record, args, bin)?;
    of_rows(record, commit, runs, options)
}

fn of_rows(
    record: &Record,
    commit: &CommitSha,
    runs: BTreeMap<CaseId, Runs>,
    options: BTreeMap<CaseId, Ran>,
) -> Result<Evidence> {
    let mut rows = record.digests()?;
    rows.retain(|id, _| runs.contains_key(id) || options.contains_key(id));
    Ok(Evidence {
        commit: commit.clone(),
        rows,
        runs,
        options,
    })
}

fn option_runs(
    root: &Path,
    record: &Record,
    args: &RunArgs,
    bin: &Path,
) -> Result<BTreeMap<CaseId, Ran>> {
    let rows: Vec<_> = args.shard().of_options(record).collect();
    pool(args.jobs)?.install(|| {
        rows.par_iter()
            .map(|(id, row)| {
                let ran = row.list.run(bin, &row.list.inputs(root)?)?;
                Ok(((*id).clone(), ran))
            })
            .collect()
    })
}

fn runs(
    root: &Path,
    record: &Record,
    args: &RunArgs,
    bin: PathBuf,
) -> Result<BTreeMap<CaseId, Runs>> {
    runs_in(root, record, args, bin, |_, _| true)
}

/// The runs in the modes `wanted` of each case
fn runs_in(
    root: &Path,
    record: &Record,
    args: &RunArgs,
    bin: PathBuf,
    wanted: impl Fn(&CaseId, Mode) -> bool + Sync,
) -> Result<BTreeMap<CaseId, Runs>> {
    let warpspec = Warpspec { bin };
    let rows: Vec<_> = args.shard().of(record).collect();
    pool(args.jobs)?.install(|| {
        rows.par_iter()
            .map(|row| {
                let inputs = record::inputs(root, &row.case)?;
                let runs = (row.modes(args.scope))
                    .filter(|&mode| wanted(&row.case.id, mode))
                    .map(|mode| Ok((mode, warpspec.run(&row.case, &inputs, mode)?)))
                    .collect::<Result<_>>()?;
                Ok((row.case.id.clone(), runs))
            })
            .collect()
    })
}

fn check(root: &Path, args: &CheckArgs) -> Result<bool> {
    let mut shipped = shipped(root)?;
    if !args.case.is_empty() {
        shipped.record = shipped.record.named(&args.case)?;
    }
    args.run.shard().ensure_cases(&shipped.record)?;
    let head = revision(root)?;
    let commit = args.commit.clone().unwrap_or_else(|| head.clone());
    let work = tempfile::tempdir()?;
    let bin = match &args.build {
        Some(dir) => reuse::saved(dir, &commit)?,
        None if commit == head => build(root)?,
        None => isolated(root, &commit, &work.path().join("candidate"))?,
    };
    let evidence = evidence(root, &shipped.record, &args.run, &bin, &commit)?;
    ensure!(
        revision(root)? == head,
        "the checkout changed during the run"
    );
    if let Some(path) = &args.evidence {
        fs::write(path, serde_json::to_vec_pretty(&evidence)?)
            .wrap_err_with(|| format!("writing {}", path.display()))?;
    }
    report(
        &shipped,
        (args.run.scope, args.run.shard()),
        &commit,
        &evidence,
    )
}

fn read_evidence(path: &Path) -> Result<Evidence> {
    serde_json::from_slice(&fs::read(path)?).wrap_err_with(|| format!("parsing {}", path.display()))
}

/// The evidence of several parts of one build, as one. A case may be in two parts only where its
/// row in `digests` changed after the first was run
fn joined(paths: &[PathBuf], digests: &BTreeMap<CaseId, Sha256Digest>) -> Result<Evidence> {
    let mut parts = paths.iter().map(|path| read_evidence(path));
    let mut evidence = parts.next().expect("clap requires one")?;
    for part in parts {
        evidence.join(part?, digests)?;
    }
    Ok(evidence)
}

/// Writes `open-losses.toml` for the build the evidence is of
fn open_losses(root: &Path, args: &OpenLossesArgs) -> Result<bool> {
    let record = Record::load(root)?;
    let digests = record.digests()?;
    let evidence = joined(&args.evidence, &digests)?;
    let differences = Differences::load(root)?;
    let commit = evidence.commit.clone();
    let Judgement { failures, .. } = judge::judge(
        &record,
        &digests,
        (Scope::Full, Shards::ALL),
        &commit,
        &evidence,
        judge::Reviewed {
            stops: allowed::ENTRIES,
            differences: &differences,
            open: &OpenLosses::default(),
        },
    );
    let incomplete = failures.iter().find(|failure| failure.is_of_evidence());
    ensure!(
        incomplete.is_none(),
        "the evidence does not cover the record: {}",
        incomplete.map(ToString::to_string).unwrap_or_default()
    );
    let (open, others) = OpenLosses::of(failures, &record, &OpenLosses::load(root)?)?;
    open.save(root)?;
    for failure in &others {
        println!("{failure}");
    }
    println!(
        "{commit}: {} open losses written, {} of them without an owner, and {} failures no list may have",
        open.len(),
        open.without_owner(),
        others.len()
    );
    Ok(others.is_empty())
}

/// Runs the open losses on a branch's build and makes the branch the owner of those it closes
fn closes(root: &Path, args: &ClosesArgs) -> Result<()> {
    let Shipped {
        record,
        differences,
        mut open,
    } = shipped(root)?;
    let named: BTreeSet<_> = open.cells().map(|cell| cell.case().clone()).collect();
    let record = record.only(|id| named.contains(id));
    let bin = reuse::saved(&args.build, &args.commit)?;
    let run = RunArgs {
        scope: Scope::Full,
        shard: None,
        jobs: args.jobs,
    };
    let listed: BTreeSet<_> = open.cells().cloned().collect();
    let wanted = |case: &CaseId, mode| listed.contains(&Cell::Case(case.clone(), mode));
    let runs = runs_in(root, &record, &run, bin.clone(), wanted)?;
    let options = option_runs(root, &record, &run, &bin)?;
    let evidence = of_rows(&record, &args.commit, runs, options)?;
    let Judgement { failures, .. } = judge::judge(
        &record,
        &record.digests()?,
        (Scope::Full, Shards::ALL),
        &args.commit,
        &evidence,
        judge::Reviewed {
            stops: allowed::ENTRIES,
            differences: &differences,
            open: &OpenLosses::default(),
        },
    );
    let closed = open_losses::kept(listed.iter().cloned(), &failures);
    for failure in failures.iter().filter(|failure| failure.is_wrong()) {
        println!("{failure}");
    }
    let owns = open.claim(&args.branch, &closed)?;
    open.save(root)?;
    println!(
        "{} at {}: gives back {} of {} open losses and owns {owns}; {} have no owner",
        args.branch,
        args.commit,
        closed.len(),
        open.len(),
        open.without_owner()
    );
    Ok(())
}

/// Everything a build is judged against, as the checkout has it
struct Shipped {
    record: Record,
    differences: Differences,
    open: OpenLosses,
}

/// Reads `results/kept-answers`, and fails where its files do not agree
fn shipped(root: &Path) -> Result<Shipped> {
    let record = Record::load(root)?;
    let differences = Differences::load(root)?;
    differences.check(|id| record.rows.contains_key(id) || record.options.contains_key(id))?;
    let open = OpenLosses::load(root)?;
    open.check(&record)?;
    Ok(Shipped {
        record,
        differences,
        open,
    })
}

fn report(
    Shipped {
        record,
        differences,
        open,
    }: &Shipped,
    (scope, shard): (Scope, Shards),
    commit: &CommitSha,
    evidence: &Evidence,
) -> Result<bool> {
    let Judgement {
        failures,
        excused,
        open: listed,
    } = judge::judge(
        record,
        &record.digests()?,
        (scope, shard),
        commit,
        evidence,
        judge::Reviewed {
            stops: allowed::ENTRIES,
            differences,
            open,
        },
    );
    for excused in &excused {
        println!("{excused}");
    }
    for failure in &failures {
        println!("{failure}");
    }
    println!(
        "{commit}: {} cases in {} modes and {} option lists, {} failures, {listed} open losses, {} listed above that lose nothing",
        evidence.runs.len(),
        scope.modes().len(),
        evidence.options.len(),
        failures.len(),
        excused.len()
    );
    let unknown: usize = (shard.of(record))
        .map(|row| scope.modes().len() - row.modes(scope).count())
        .sum();
    println!("not run: {unknown} searches that TLC or the previous release did not finish");
    let left_out: Vec<_> = scope.leaves_out().map(|mode| mode.to_string()).collect();
    if !left_out.is_empty() {
        println!("not run: {}", left_out.join(", "));
    }
    Ok(failures.is_empty())
}

/// Holds the record to what the release itself does, and the judge to accepting the release
/// wherever it matched TLC
fn baseline(root: &Path, args: &BaselineArgs) -> Result<bool> {
    let record = Record::load(root)?;
    args.run.shard().ensure_cases(&record)?;
    let Some(path) = &args.passed else {
        return baseline_runs(root, &record, &args.run);
    };
    let wanted = Passed {
        commit: revision(root)?,
        scope: args.run.scope,
        shard: args.run.shard(),
        at: Seconds::now()?,
        inputs: reuse::Inputs::of(root, &record)?,
    };
    let earlier = if args.always {
        Err(MustRun::Asked)
    } else {
        Passed::read(path).and_then(|passed| passed.stands_for(&wanted).map(|()| passed))
    };
    match earlier {
        Ok(passed) => {
            println!(
                "v{} not run again: it passed at {} within the last week, and the record, the \
                 models it names, the release's archive and the verifier's sources are the same",
                record.panel.baseline.version, passed.commit
            );
            return Ok(true);
        }
        Err(why) => println!("v{} runs: {why}", record.panel.baseline.version),
    }
    let kept = baseline_runs(root, &record, &args.run)?;
    if kept {
        wanted.save(path)?;
    } else if path.exists() {
        fs::remove_file(path)?;
    }
    Ok(kept)
}

fn baseline_runs(root: &Path, record: &Record, args: &RunArgs) -> Result<bool> {
    let work = tempfile::tempdir()?;
    let bin = release(&record.panel.baseline, work.path())?;
    let commit: CommitSha = crate::verify::release_record::collect::git(
        root,
        &[
            "rev-parse",
            &format!("v{}^{{commit}}", record.panel.baseline.version),
        ],
    )?
    .parse()
    .map_err(Report::msg)?;
    let evidence = evidence(root, record, args, &bin, &commit)?;
    let shard = args.shard();
    let none = Differences::default();
    let mut kept = true;
    let mut matched = 0;
    for row in shard.of(record) {
        for (&mode, run) in &evidence.runs[&row.case.id] {
            if let Some(drift) = row.baseline_drift(mode, run) {
                kept = false;
                println!("DRIFT {} {mode}: {drift}", row.case.id);
            }
            matched += usize::from(matches!(row.was.get(mode), record::Was::MatchedTlc(_)));
        }
    }
    for (id, row) in shard.of_options(record) {
        if let Some(drift) = row.baseline_drift(&evidence.options[id]) {
            kept = false;
            println!("DRIFT {id}: {drift}");
        }
        let passes = row.loss(&row.was, &none).is_none();
        matched += usize::from(passes && matches!(row.was.run, Run::Answered { .. }));
    }
    let judged = judge::judge(
        record,
        &record.digests()?,
        (args.scope, shard),
        &commit,
        &evidence,
        judge::Reviewed {
            stops: &[],
            differences: &none,
            open: &OpenLosses::default(),
        },
    );
    for failure in &judged.failures {
        let excused = match failure {
            // the release copied a documented TLC bug, which a build may not
            Failure::Mode {
                why: Loss::TlcsWrongAnswer(_),
                ..
            } => true,
            Failure::Mode { case, mode, .. } => {
                !matches!(record.rows[case].was.get(*mode), record::Was::MatchedTlc(_))
            }
            Failure::Options { list, .. } => {
                let row = &record.options[list];
                row.loss(&row.was, &none).is_some()
            }
            Failure::StaleCommit { .. }
            | Failure::OtherRow(_)
            | Failure::MissingCase(_)
            | Failure::MissingMode { .. }
            | Failure::UnknownCase(_)
            | Failure::StaleDifference { .. }
            | Failure::Undocumented { .. }
            | Failure::OpenLossGone(_)
            | Failure::OpenLossChanged { .. }
            | Failure::OpenLosses(_) => false,
        };
        if !excused {
            kept = false;
            println!("{failure}");
        }
    }
    println!(
        "v{}: {matched} runs match TLC and pass the check",
        record.panel.baseline.version
    );
    Ok(kept)
}

/// The published release binary, whose archive must have the panel's digest
fn release(baseline: &Baseline, dir: &Path) -> Result<PathBuf> {
    let name = format!("warpspec-v{}-x86_64-unknown-linux-gnu", baseline.version);
    let archive = dir.join("release.tar.gz");
    util::run_checked(
        Process::new("curl")
            .args(["-fsSL", "--retry", "3", "-o"])
            .arg(&archive)
            .arg(format!(
                "https://github.com/praveenperera/warpspec/releases/download/v{}/{name}.tar.gz",
                baseline.version
            )),
    )?;
    let bytes = fs::read(&archive)?;
    ensure!(
        sha256(&bytes) == baseline.archive_sha256,
        "{name}.tar.gz is not the release the panel names"
    );
    let out = dir.join("release");
    tar::Archive::new(flate2::read::GzDecoder::new(bytes.as_slice())).unpack(&out)?;
    let bin = [out.join(&name).join("warpspec"), out.join("warpspec")]
        .into_iter()
        .find(|path| path.is_file());
    bin.ok_or_else(|| color_eyre::eyre::eyre!("{name}.tar.gz holds no warpspec"))
}

fn capture(root: &Path, args: &CaptureArgs) -> Result<()> {
    let panel = Panel::load(root)?;
    let lists = record::option_lists(root)?;
    let [cases_dir, options_dir] = ["cases", "options"].map(|part| root.join(DIR).join(part));
    for dir in [&cases_dir, &options_dir] {
        fs::create_dir_all(dir)?;
    }
    let wanted = |dir: &Path, id: &CaseId| {
        let named = args.case.iter().any(|name| *name == id.to_string());
        named || args.case.is_empty() && !dir.join(id.file()).is_file()
    };
    let work = tempfile::tempdir()?;
    let warpspec = Warpspec {
        bin: release(&panel.baseline, work.path())?,
    };
    let oracle = Oracle::in_tools(&tools_dir(root, None)?, TIMEOUT).map_err(Report::msg)?;
    let case = |case: &Case| -> Result<()> {
        let inputs = record::inputs(root, case)?;
        let tlc = run::tlc(&oracle, case, &inputs)?;
        let was = PerMode::try_from_fn(|mode| {
            let run = warpspec.run(case, &inputs, mode)?;
            record::classify(tlc.get(mode.search()), mode, run)
        })?;
        let row = Row {
            case: case.clone(),
            tlc_revision: panel.tlc.clone(),
            inputs: inputs.digests(),
            tlc,
            baseline: panel.baseline.version.clone(),
            was,
        };
        write_row(&cases_dir, &case.id, &row)
    };
    let list = |list: &List| -> Result<()> {
        let inputs = list.inputs(root)?;
        let row = options::Row {
            list: list.clone(),
            tlc_revision: panel.tlc.clone(),
            inputs: inputs.digests(),
            tlc: list.tlc(&oracle, &inputs)?,
            baseline: panel.baseline.version.clone(),
            was: list.run(&warpspec.bin, &inputs)?,
        };
        row.check(list, &panel.tlc, &panel.baseline.version)?;
        write_row(&options_dir, &list.id, &row)
    };
    let failures: Vec<_> = pool(args.jobs)?.install(|| {
        let cases = (panel.cases().par_iter())
            .filter(|one| wanted(&cases_dir, &one.id))
            .filter_map(|one| case(one).err().map(|e| format!("{}: {e:#}", one.id)));
        let lists = (lists.par_iter())
            .filter(|one| wanted(&options_dir, &one.id))
            .filter_map(|one| list(one).err().map(|e| format!("{}: {e:#}", one.id)));
        lists.chain(cases).collect()
    });
    ensure!(failures.is_empty(), "no row for:\n{}", failures.join("\n"));
    Ok(())
}

fn write_row(dir: &Path, id: &CaseId, row: &impl Serialize) -> Result<()> {
    let mut text = serde_json::to_string_pretty(row)?;
    text.push('\n');
    Ok(fs::write(dir.join(id.file()), text)?)
}
