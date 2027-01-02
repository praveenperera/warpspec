//! `cargo xtask verify kept-answers`: a build still gives every answer the previous release
//! gave, in every engine and storage mode
//!
//! `results/kept-answers` records TLC's answer to each case of its panel, with its prints and
//! register values, and what the release did in each mode. TLC decides what is right: an
//! answer that differs from TLC's fails even where the release gave it too. A stop fails
//! wherever the release reached TLC's verdict, unless [`allowed`] names it. The command lines
//! of `options.toml` are held to the same rules, without [`allowed`]. `gpu.json` says which
//! cases the release's GPU search took, and a build that no longer takes one fails

mod allowed;
mod answer;
mod differences;
mod gpu;
mod history;
mod judge;
mod matrix;
mod open_losses;
mod options;
mod record;
mod replay;
mod reuse;
mod run;
#[cfg(test)]
mod tests;
mod walks;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command as Process;
use std::sync::Mutex;

use clap::{Args, Subcommand};
use color_eyre::eyre::{Report, Result, WrapErr, ensure};
use rayon::prelude::*;
use serde::Serialize;

use self::answer::Run;
use self::differences::Differences;
use self::gpu::{Column, GpuBackend, GpuRecord, GpuSaid, Said};
use self::judge::{Evidence, Failure, Judgement, Loss, Runs, Shards};
use self::matrix::{Crossed, matrix};
use self::open_losses::{Cell, OpenLosses};
use self::options::{List, Ran};
pub(crate) use self::record::sha256;
use self::record::{
    Baseline, Case, CaseId, DIR, Digests, GpuCases, Mode, NotAsked, Panel, PerMode, Record, Row,
    Scope,
};
use self::replay::{Judge, Replays};
use self::reuse::{MustRun, Passed, Seconds};
use self::run::{AskGpu, TIMEOUT, Warpspec};
use crate::util;
use crate::verify::release_record::CommitSha;
use crate::verify::release_record::collect::{build, git, isolated, revision};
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
    /// Ask the previous release which cases the GPU of this machine's build takes, and write
    /// gpu.json once both GPUs' answers are there
    CaptureGpu(CaptureGpuArgs),
    /// Ask the release about the cases gpu.json lacks, on this machine's GPU, and add the answers
    AddGpu(AddGpuArgs),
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
    /// Evidence of `--scope full` or `--scope gpu`, which together has every part. An entry that
    /// none of it covers stays as it is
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
    /// Write only the Kth of N parts of the rows
    #[arg(long, value_name = "K/N")]
    shard: Option<Shards>,
}

#[derive(Debug, Args)]
#[group(required = true, multiple = false)]
pub struct CaptureGpuArgs {
    /// Save what this machine's build says, to be joined on the other kind of machine
    #[arg(long, value_name = "FILE")]
    save: Option<PathBuf>,
    /// The file `--save` wrote on the other kind of machine
    #[arg(long, value_name = "FILE")]
    with: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub struct AddGpuArgs {
    /// Answers that `capture-gpu --save` wrote, of some cases or of all. A case that has one is not
    /// asked again here
    #[arg(long, value_name = "FILE")]
    with: Vec<PathBuf>,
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
            let shipped = shipped(root, Record::load(root)?)?.for_scope(args.scope);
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
        Command::CaptureGpu(args) => capture_gpu(root, &args).map(|()| true),
        Command::AddGpu(args) => add_gpu(root, &args).map(|()| true),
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
    asked: &[AskGpu],
) -> Result<Evidence> {
    run::end_first_when_memory_runs_out();
    let (runs, options) = match args.scope {
        Scope::Engines | Scope::Full | Scope::Release => (
            runs(root, record, args, bin.to_owned())?,
            option_runs(root, record, args, bin)?,
        ),
        Scope::Gpu => Default::default(),
    };
    let gpu = gpus_said(root, record, args, bin, asked)?;
    of_rows(record, commit, runs, options, gpu)
}

fn of_rows(
    record: &Record,
    commit: &CommitSha,
    runs: BTreeMap<CaseId, Runs>,
    options: BTreeMap<CaseId, Ran>,
    gpu: GpuSaid,
) -> Result<Evidence> {
    let mut rows = record.digests()?;
    rows.retain(|id, _| {
        let asked = gpu.values().any(|said| said.contains_key(id));
        runs.contains_key(id) || options.contains_key(id) || asked
    });
    Ok(Evidence {
        commit: commit.clone(),
        rows,
        runs,
        options,
        gpu,
    })
}

/// What `bin` says of the cases of the shard on each GPU `asked`
fn gpus_said(
    root: &Path,
    record: &Record,
    args: &RunArgs,
    bin: &Path,
    asked: &[AskGpu],
) -> Result<GpuSaid> {
    let cases: Vec<_> = args.shard().of_gpu(record).collect();
    (asked.iter())
        .map(|&asked| {
            let cases: Vec<_> = (cases.iter().copied())
                .filter(|case| match asked {
                    AskGpu::Named(_) => true,
                    AskGpu::Hosts => !record.is_slow(&case.id),
                })
                .collect();
            let said = gpu_said(root, &cases, args.jobs, bin.to_owned(), asked)?;
            Ok((asked.backend(), said))
        })
        .collect()
}

/// Whether the GPU `asked` takes each of `cases`, as `bin` says itself
fn gpu_said(
    root: &Path,
    cases: &[&Case],
    jobs: usize,
    bin: PathBuf,
    asked: AskGpu,
) -> Result<BTreeMap<CaseId, Said>> {
    let warpspec = Warpspec { bin };
    pool(jobs)?.install(|| {
        cases
            .par_iter()
            .map(|case| {
                let said = warpspec.gpu_report(case, &record::inputs(root, case)?, asked)?;
                Ok((case.id.clone(), said))
            })
            .collect()
    })
}

fn judge(root: &Path) -> Result<Judge> {
    let oracle = Oracle::in_tools(&tools_dir(root, None)?, TIMEOUT).map_err(Report::msg)?;
    Judge::proved(oracle)
}

fn option_runs(
    root: &Path,
    record: &Record,
    args: &RunArgs,
    bin: &Path,
) -> Result<BTreeMap<CaseId, Ran>> {
    let judge = judge(root)?;
    let rows: Vec<_> = args.shard().of_options(record).collect();
    pool(args.jobs)?.install(|| {
        rows.par_iter()
            .map(|(id, row)| {
                let inputs = row.list.inputs(root)?;
                let case = row.list.case();
                let replays = Replays::new(&judge, &case, &inputs)?;
                let ran = row.list.run(bin, &inputs, |answer, states| {
                    replays.judge_list(row, answer, states)
                })?;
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
    let judge = judge(root)?;
    let rows: Vec<_> = args.shard().of(record).collect();
    pool(args.jobs)?.install(|| {
        rows.par_iter()
            .map(|row| {
                let inputs = record::inputs(root, &row.case)?;
                let replays = Replays::new(&judge, &row.case, &inputs)?;
                let runs = (row.modes(args.scope))
                    .filter(|&mode| wanted(&row.case.id, mode))
                    .map(|mode| {
                        let run = warpspec.run(&row.case, &inputs, mode, |answer, states| {
                            replays.judge(&row.tlc, mode, answer, states)
                        })?;
                        Ok((mode, run))
                    })
                    .collect::<Result<_>>()?;
                Ok((row.case.id.clone(), runs))
            })
            .collect()
    })
}

fn check(root: &Path, args: &CheckArgs) -> Result<bool> {
    let mut shipped = shipped(root, Record::load(root)?)?.for_scope(args.run.scope);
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
    let gpus = GpuBackend::ALL.map(AskGpu::Named);
    let evidence = evidence(root, &shipped.record, &args.run, &bin, &commit, &gpus)?;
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
fn joined(paths: &[PathBuf], digests: &Digests) -> Result<Evidence> {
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
    let evidence = joined(&args.evidence, &record.digests()?)?;
    let covered = judge::cover(&record, &evidence, &Differences::load(root)?)?;
    let commit = &evidence.commit;
    let before = OpenLosses::load(root)?;
    let judged = |cell: &Cell| covered.kinds.judge(cell);
    let (open, others) = OpenLosses::of(covered.failures, &record, &before, judged)?;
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
        ..
    } = shipped(root, Record::load(root)?)?;
    let named: BTreeSet<_> = open.cells().map(|cell| cell.place().0.clone()).collect();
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
    let asked = GpuBackend::ALL.map(AskGpu::Named);
    let gpu = gpus_said(root, &record, &run, &bin, &asked)?;
    let evidence = of_rows(&record, &args.commit, runs, options, gpu)?;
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
    /// The models of the matrix that TLC ends in another way than they were written for
    dropped: usize,
    record: Record,
    differences: Differences,
    open: OpenLosses,
}

impl Shipped {
    fn for_scope(self, scope: Scope) -> Self {
        Self {
            record: self.record.for_scope(scope),
            ..self
        }
    }
}

/// `record` with the lists beside it in `results/kept-answers`. Fails where they do not agree
fn shipped(root: &Path, record: Record) -> Result<Shipped> {
    let differences = Differences::load(root)?;
    differences.check(|id| record.rows.contains_key(id) || record.options.contains_key(id))?;
    let open = OpenLosses::load(root)?;
    open.check(&record)?;
    Ok(Shipped {
        dropped: matrix::Rows::load(root)?.dropped(),
        record,
        differences,
        open,
    })
}

fn report(
    Shipped {
        dropped,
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
    if *dropped > 0 {
        println!(
            "not in the matrix: {dropped} models TLC ends in another way than they were written for"
        );
    }
    let left_out: Vec<_> = scope.leaves_out().map(|mode| mode.to_string()).collect();
    if !left_out.is_empty() {
        println!("not run: {}", left_out.join(", "));
    }
    for (backend, said) in &evidence.gpu {
        println!(
            "{backend}: asked of {} cases, which says nothing of a GPU's answers",
            said.len()
        );
    }
    for case in judge::metal_unknown(record, shard) {
        println!("Metal not asked: {case}, so a loss of it there would not be seen");
    }
    for NotAsked {
        cfg,
        baseline,
        reason,
    } in &record.not_asked
    {
        println!(
            "not asked of a GPU: {} ({baseline} in the previous release): {reason}",
            cfg.display()
        );
    }
    Ok(failures.is_empty())
}

/// Holds the record to what the release itself does, and the judge to accepting the release
/// wherever it matched TLC
fn baseline(root: &Path, args: &BaselineArgs) -> Result<bool> {
    let whole = Record::load(root)?;
    let inputs = reuse::Inputs::of(root, &whole)?;
    let record = whole.for_scope(args.run.scope);
    args.run.shard().ensure_cases(&record)?;
    let Some(path) = &args.passed else {
        return baseline_runs(root, &record, &args.run);
    };
    let wanted = Passed {
        commit: revision(root)?,
        scope: args.run.scope,
        shard: args.run.shard(),
        at: Seconds::now()?,
        inputs,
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
    let commit = release_commit(root, &record.panel.baseline)?;
    let source = &record.gpu.source;
    ensure!(
        source.commit == commit
            && *source.binary_sha256.get(GpuBackend::HOST) == sha256(&fs::read(&bin)?),
        "gpu.json is of another build than the release"
    );
    let evidence = evidence(root, record, args, &bin, &commit, &[AskGpu::Hosts])?;
    let shard = args.shard();
    let none = Differences::default();
    let mut kept = true;
    let mut matched = 0;
    for row in shard.of(record) {
        // the judge below fails on a run that should be there
        for (&mode, run) in evidence.runs.get(&row.case.id).into_iter().flatten() {
            if let Some(drift) = row.baseline_drift(mode, run) {
                kept = false;
                println!("DRIFT {} {mode}: {drift}", row.case.id);
            }
            matched += usize::from(matches!(row.was.get(mode), record::Was::MatchedTlc(_)));
        }
    }
    for (id, row) in shard.of_options(record) {
        let Some(ran) = evidence.options.get(id) else {
            continue;
        };
        if let Some(drift) = row.baseline_drift(ran) {
            kept = false;
            println!("DRIFT {id}: {drift}");
        }
        let passes = row.loss(&row.was, &none).is_none();
        matched += usize::from(passes && matches!(row.was.run, Run::Answered { .. }));
    }
    for (backend, said) in &evidence.gpu {
        for (case, now) in said {
            let was = record.gpu.was(case, *backend);
            if was.is_some() && now.was() != was {
                kept = false;
                println!("DRIFT {case} {backend}: now {now}");
            }
        }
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
            // the release cannot be asked about the other system's GPU, and about a slow case only
            // when its answers are captured
            Failure::NotAsked { case, backend } => {
                *backend != GpuBackend::HOST || record.is_slow(case)
            }
            // the record says so of the release itself
            Failure::FalseYes { .. } => true,
            // it is the check of a release build that refuses it
            Failure::MetalUnknown(_) => true,
            Failure::StaleCommit { .. }
            | Failure::OtherRow(_)
            | Failure::MissingCase(_)
            | Failure::MissingMode { .. }
            | Failure::Gpu { .. }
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
        "v{}: {matched} runs match TLC and pass the check, and {} cases were asked of {}",
        record.panel.baseline.version,
        evidence.gpu.values().map(BTreeMap::len).sum::<usize>(),
        GpuBackend::HOST
    );
    Ok(kept)
}

/// The published release binary, whose archive must have the panel's digest
fn release(baseline: &Baseline, dir: &Path) -> Result<PathBuf> {
    let system = match GpuBackend::HOST {
        GpuBackend::GpuCuda => "x86_64-unknown-linux-gnu",
        GpuBackend::GpuMetal => "aarch64-apple-darwin",
    };
    let name = format!("warpspec-v{}-{system}", baseline.version);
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
    // the panel names the Linux archive, and gpu.json the program in the other
    ensure!(
        GpuBackend::HOST == GpuBackend::GpuMetal || sha256(&bytes) == baseline.archive_sha256,
        "{name}.tar.gz is not the release the panel names"
    );
    let out = dir.join("release");
    tar::Archive::new(flate2::read::GzDecoder::new(bytes.as_slice())).unpack(&out)?;
    let bin = [out.join(&name).join("warpspec"), out.join("warpspec")]
        .into_iter()
        .find(|path| path.is_file());
    bin.ok_or_else(|| color_eyre::eyre::eyre!("{name}.tar.gz holds no warpspec"))
}

fn release_commit(root: &Path, baseline: &Baseline) -> Result<CommitSha> {
    let tag = format!("v{}^{{commit}}", baseline.version);
    (git(root, &["rev-parse", &tag])?.parse()).map_err(Report::msg)
}

/// What the release says of `cases` on the GPU this machine has
fn host_column(root: &Path, baseline: &Baseline, cases: &[&Case]) -> Result<Column> {
    let work = tempfile::tempdir()?;
    let bin = release(baseline, work.path())?;
    let binary_sha256 = sha256(&fs::read(&bin)?);
    let was = gpu_said(root, cases, 4, bin, AskGpu::Hosts)?
        .into_iter()
        .map(|(case, said)| match said.was() {
            Some(was) => Ok((case, was)),
            None => Err(color_eyre::eyre::eyre!("{case}: {said}")),
        })
        .collect::<Result<_>>()?;
    Ok(Column {
        version: baseline.version.clone(),
        commit: release_commit(root, baseline)?,
        backend: GpuBackend::HOST,
        binary_sha256,
        was,
    })
}

fn read_column(path: &Path) -> Result<Column> {
    serde_json::from_slice(&fs::read(path)?).wrap_err_with(|| format!("parsing {}", path.display()))
}

/// A case of CUDA alone is recorded as not asked on Metal, until a Mac's answer is added
fn add_gpu(root: &Path, args: &AddGpuArgs) -> Result<()> {
    let panel = Panel::load(root)?;
    let gpu_only = GpuCases::load(root, &panel)?;
    let cases: Vec<_> = panel.cases().iter().chain(gpu_only.cases()).collect();
    let mut record = GpuRecord::load(root)?;
    let columns = (args.with.iter())
        .map(|path| read_column(path))
        .collect::<Result<Vec<_>>>()?;
    // a case needs its CUDA answer before it can have a Metal one
    let (cuda, metal): (Vec<_>, Vec<_>) =
        (columns.into_iter()).partition(|column| column.backend == GpuBackend::GpuCuda);
    for column in cuda {
        record.add(column)?;
    }
    if GpuBackend::HOST == GpuBackend::GpuCuda {
        add_hosts(root, &panel.baseline, &cases, &mut record)?;
    }
    for column in metal {
        record.add(column)?;
    }
    if GpuBackend::HOST == GpuBackend::GpuMetal {
        add_hosts(root, &panel.baseline, &cases, &mut record)?;
    }
    record.check(&panel.baseline, cases.iter().map(|case| &case.id))?;
    for case in record.metal_not_asked() {
        println!("Metal not asked: {case}");
    }
    fs::write(gpu::path(root), record.text()?)?;
    Ok(())
}

/// Asks the release about the cases that have no answer for this machine's GPU
fn add_hosts(
    root: &Path,
    baseline: &Baseline,
    cases: &[&Case],
    record: &mut GpuRecord,
) -> Result<()> {
    let lacking: Vec<_> = (cases.iter().copied())
        .filter(|case| record.was(&case.id, GpuBackend::HOST).is_none())
        .collect();
    if lacking.is_empty() {
        return Ok(());
    }
    record.add(host_column(root, baseline, &lacking)?)
}

fn capture_gpu(root: &Path, args: &CaptureGpuArgs) -> Result<()> {
    let panel = Panel::load(root)?;
    let gpu_only = GpuCases::load(root, &panel)?;
    let cases: Vec<_> = panel.cases().iter().chain(gpu_only.cases()).collect();
    let column = host_column(root, &panel.baseline, &cases)?;
    if let Some(path) = &args.save {
        fs::write(path, serde_json::to_vec_pretty(&column)?)?;
    }
    if let Some(path) = &args.with {
        let record = GpuRecord::of_columns(column, read_column(path)?)?;
        record.check(&panel.baseline, cases.iter().map(|case| &case.id))?;
        fs::write(gpu::path(root), record.text()?)?;
    }
    Ok(())
}

fn capture(root: &Path, args: &CaptureArgs) -> Result<()> {
    let panel = Panel::load(root)?;
    let lists = record::option_lists(root)?;
    let [cases_dir, options_dir] = ["cases", "options"].map(|part| root.join(DIR).join(part));
    for dir in [&cases_dir, &options_dir] {
        fs::create_dir_all(dir)?;
    }
    let known = matrix::Rows::load(root)?;
    let wanted = |dir: &Path, id: &CaseId| {
        let has = || {
            dir.join(id.file()).is_file()
                || known.cases.contains_key(id)
                || known.options.contains_key(id)
        };
        let named = args.case.iter().any(|name| *name == id.to_string());
        named || args.case.is_empty() && !has()
    };
    let shard = args.shard.unwrap_or(Shards::ALL);
    let missing_cases = panel
        .cases()
        .iter()
        .filter(|one| wanted(&cases_dir, &one.id));
    let missing_cases: Vec<_> = shard.share(missing_cases).collect();
    let missing_lists = lists.iter().filter(|one| wanted(&options_dir, &one.id));
    let missing_lists: Vec<_> = shard.share(missing_lists).collect();
    let crossed = Mutex::new(matrix::Rows::load(root)?);
    let cross = |row: Crossed| crossed.lock().expect("no writer panics").add(root, row);
    let work = tempfile::tempdir()?;
    let warpspec = Warpspec {
        bin: release(&panel.baseline, work.path())?,
    };
    let judge = judge(root)?;
    let oracle = judge.oracle();
    let case = |case: &Case| -> Result<()> {
        let inputs = record::inputs(root, case)?;
        if let Some(wanted) = matrix().outcome(&case.id) {
            let ended = run::ended(oracle, case, &inputs)?;
            if ended != Some(wanted) {
                return cross(Crossed::Dropped(case.id.clone(), ended));
            }
        }
        let tlc = run::tlc(&judge, case, &inputs)?;
        let replays = Replays::new(&judge, case, &inputs)?;
        let was = PerMode::try_from_fn(|mode| {
            let run = warpspec.run(case, &inputs, mode, |answer, states| {
                replays.judge(&tlc, mode, answer, states)
            })?;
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
        if matrix().has(&case.id) {
            return cross(Crossed::Case(Box::new(row)));
        }
        write_row(&cases_dir, &case.id, &row)
    };
    let list = |list: &List| -> Result<()> {
        let inputs = list.inputs(root)?;
        let row = options::Row {
            list: list.clone(),
            tlc_revision: panel.tlc.clone(),
            inputs: inputs.digests(),
            tlc: list.tlc(oracle, &inputs)?,
            baseline: panel.baseline.version.clone(),
            was: list.run(&warpspec.bin, &inputs, |_, _| Ok(()))?,
        };
        row.check(list, &panel.tlc, &panel.baseline.version)?;
        if matrix().has(&list.id) {
            return cross(Crossed::Options(Box::new(row)));
        }
        write_row(&options_dir, &list.id, &row)
    };
    let drops = |list: &List| crossed.lock().expect("no writer panics").drops(&list.id);
    let failures: Vec<_> = pool(args.jobs)?.install(|| {
        let cases: Vec<_> = (missing_cases.par_iter())
            .filter_map(|one| case(one).err().map(|e| format!("{}: {e:#}", one.id)))
            .collect();
        // a model TLC ends in another way has no command lines either
        let lists = (missing_lists.par_iter())
            .filter(|one| !drops(one))
            .filter_map(|one| list(one).err().map(|e| format!("{}: {e:#}", one.id)));
        cases.into_par_iter().chain(lists).collect()
    });
    ensure!(failures.is_empty(), "no row for:\n{}", failures.join("\n"));
    Ok(())
}

fn write_row(dir: &Path, id: &CaseId, row: &impl Serialize) -> Result<()> {
    let mut text = serde_json::to_string_pretty(row)?;
    text.push('\n');
    Ok(fs::write(dir.join(id.file()), text)?)
}
