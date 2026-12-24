//! `gen-cpu-bfs`: the search `warpspec check` runs ([`crate::search`]), on a model of this
//! runner's own, with its answer as the runner's JSON and TLC's text

use std::num::{NonZeroU64, NonZeroUsize};
use std::path::{Path, PathBuf};
use std::time::Instant;

use color_eyre::eyre::{Report, Result, bail, eyre};
use serde_json::{Value, json};
use warpspec_abi::check_order::PrunedCheck;
use warpspec_abi::search_counts::{ClosingTotals, WorkerStop};
use warpspec_abi::trace_recovery::StorageMode;
use warpspec_abi::wire::claim::{
    BfsExit, Encoding, EngineStop, ExecutionId, ExitClaim, ExpansionFault, InitFault, InitialCheck, Predicate, Progress,
    Request, Search, SearchExit, StartupId, Stop, SuccessorCheck,
};
use warpspec_abi::wire::{CompactStats, PropertyStatus, VisitedIndex};
use warpspec_abi::{CapacityKind, INV_EVAL_ERROR, INV_OVERFLOW};

use crate::check_order::KeepCallStack;
use crate::checkpoint::{CheckpointArgs, Session};
use crate::storage::{BucketCount, Storage, Table, default_ram};
use crate::fair::LiveEngine;
use crate::generated::{
    Cause, Cutoff, GenArgs, LevelCut, Narrow, RUNTIME_OPERATORS, RaisedOn, ReplayArgs, Spec, Stopped, Wide, WithModel,
    exploring_again, fp128_refused, init_error, parse_inv_failure, peak_rss, summary, traced, unknown_totals,
    view_liveness_ok,
};
use crate::init_order::{Gate, stop_first};
use crate::liveness::LiveSpill;
use crate::search::{self, Discoveries, Properties, Tally};
use crate::spill::{SpillArgs, parse_bytes};
use crate::trace::PrunedChecks;
use crate::{HostStop, Totals};

/// Slots of the coloring liveness pass's table without `--slots`
const LIVE_SLOTS: u64 = 1 << 27;

/// The memory budget of a run with neither `--slots` nor `--compact`
#[derive(clap::Args, Clone, Debug, Default)]
pub struct AutoArgs {
    /// Without --slots or --compact: host memory the search may take before it goes on in
    /// files, in bytes with an optional K, M, G or T suffix [default: half the memory available
    /// when the run starts, else 4G]
    #[arg(long, value_name = "BYTES", value_parser = parse_bytes, conflicts_with_all = ["slots", "compact"])]
    pub auto_ram: Option<u64>,
    /// Where such a run spills, in a directory of its own removed when it ends [default: the
    /// system temp directory]
    #[arg(long, value_name = "DIR", conflicts_with_all = ["slots", "compact"])]
    pub auto_spill_dir: Option<PathBuf>,
}

impl AutoArgs {
    /// The directory and the budget, filled in
    fn config(&self) -> (PathBuf, u64) {
        (self.auto_spill_dir.clone().unwrap_or_else(std::env::temp_dir), self.auto_ram.unwrap_or_else(default_ram))
    }
}

/// One run of the command
pub struct CpuBfs<'a> {
    pub args: &'a GenArgs,
    pub threads: NonZeroUsize,
    pub slots: Option<NonZeroU64>,
    pub compact: Option<BucketCount>,
    pub spill: &'a SpillArgs,
    pub auto: &'a AutoArgs,
    /// Whether a one-word model may keep a bitmap of its states, which `--no-dense-bitmap`
    /// turns off
    pub dense: bool,
    /// `--live-spill-dir`, where the liveness pass spills without `--spill`
    pub live_dir: Option<&'a Path>,
    pub ck: &'a CheckpointArgs,
}

impl WithModel for CpuBfs<'_> {
    type Out = Result<Value>;

    fn run<P: Spec>(self) -> Result<Value> {
        if self.args.fp128 {
            P::fp128_support()?;
        }
        let live = &P::meta().live;
        let checked = live.on && !self.args.skip_liveness;
        if checked {
            view_liveness_ok::<P>()?;
        }
        // the search checks PROPERTIES of initial states and steps alone, unless a flag asks
        // for something of the pass. A model whose operators act as it searches runs once, in
        // the pass that reports a PROPERTY, where another waits for one to fail
        let asked = self.compact.is_some()
            || self.spill.spill.is_some()
            || self.ck.active()
            || self.args.liveness_engine != LiveEngine::Tarjan;
        let pass = checked && (live.checks_temporal() || P::meta().runtime.is_some() || asked);
        if pass {
            self.pass_takes()?;
        } else if self.compact.is_none() && self.spill.spill.is_some() {
            bail!("--spill without --compact spills the liveness pass's state graph, and this run has no liveness pass; --spill keeps the hot tier of the safety search's visited set in the compact set, so it needs --compact");
        }
        if self.ck.recover.is_some() && P::meta().runtime.is_some() {
            bail!("a checkpoint does not save what TLC's TLCSet, Print and PrintT did, so {RUNTIME_OPERATORS}, and it cannot resume from one; rerun it from the start");
        }
        let storage = self.storage()?;
        let run = if pass {
            place_pass::<P>(self.property_pass::<P>(), &self, &storage)
        } else {
            self.search::<P>(&storage, if checked { Properties::Checked } else { Properties::Skipped })
        };
        let mode = match (self.compact, &self.spill.spill) {
            (None, _) => StorageMode::Exact,
            (Some(_), None) => StorageMode::Compact,
            (Some(_), Some(_)) => StorageMode::Spill,
        };
        let replay = ReplayArgs { storage: mode, ..ReplayArgs::of::<P>(self.args) };
        let (trace, threads) = (self.args.trace, self.threads.get());
        // the trace search keys states as the run did, or it drops one the run kept apart
        if self.args.fp128 {
            traced::<Wide<P>>(run, trace, PrunedChecks::Checked, threads, replay)
        } else {
            traced::<P>(run, trace, PrunedChecks::Checked, threads, replay)
        }
    }
}

impl CpuBfs<'_> {
    /// Refuses what the liveness pass, which keeps its own state graph, does not take
    fn pass_takes(&self) -> Result<()> {
        if self.compact.is_some() {
            return Err(HostStop::need_skip_liveness("the liveness pass keeps its own state graph; --compact needs --skip-liveness").into());
        }
        if self.ck.active() {
            return Err(HostStop::usage(
                "checkpoints save the safety search, and the liveness pass keeps its own state graph; --checkpoint and --recover need --skip-liveness",
                Some("rerun with --skip-liveness to checkpoint the safety check"),
            )
            .into());
        }
        if self.spill.spill.is_some() && self.args.liveness_engine == LiveEngine::Coloring {
            bail!("the coloring liveness pass keeps its graph in memory; --spill without --compact spills the tarjan pass's (--liveness-engine tarjan)");
        }
        Ok(())
    }

    /// Where the search keeps what it finds
    fn storage(&self) -> Result<Storage> {
        let table = match (self.compact, self.args.fp128, self.dense) {
            (Some(_), true, _) => {
                return Err(fp128_refused(if self.spill.spill.is_some() { "the spill tier (--compact with --spill)" } else { "the compact set (--compact)" }));
            }
            (Some(buckets), false, _) => Table::Compact(buckets),
            (None, true, _) => Table::Wide,
            (None, false, true) => Table::Automatic,
            (None, false, false) => Table::Exact,
        };
        let spill = match (self.spill.config()?, self.slots, self.compact) {
            (Some(cfg), _, _) => Some((cfg.dir, cfg.ram)),
            (None, None, None) => Some(self.auto.config()),
            (None, _, _) => None,
        };
        Ok(Storage {
            checkpoint: self.ck.clone(),
            table,
            slots: self.slots,
            workers: Some(self.threads),
            spill,
            live_dir: self.live_dir.map(Path::to_path_buf),
            ..Default::default()
        })
    }

    /// Searches the model, checking `properties`
    fn search<P: Spec>(&self, storage: &Storage, properties: Properties) -> Result<Value> {
        P::ordered_support()?;
        let start = Instant::now();
        let mut seen = Discoveries::<P>::new(storage)?;
        seen.checkpoint = Session::open::<P>(self.ck, self.args.deadlock::<P>(), self.args.fp128)?;
        let claim = answer::<P>(&mut seen, self.args, storage, properties)?;
        let secs = start.elapsed().as_secs_f64();
        let index = seen.index.ok_or_else(|| eyre!("checker error: a search with no index"))?;
        let tally = seen.tally;
        let done = |at: WorkerStop, depth: u64| {
            let totals = Totals {
                init: tally.roots,
                gen_all: at.generated,
                gen_in: tally.kept,
                distinct: at.distinct,
                depth,
                widest: tally.widest,
            };
            summary::<P>("cpu", &totals, secs, self.extra(storage, index, at.distinct))
        };
        let reported = |mut out: Value, paused: bool| {
            if let Some(ck) = &seen.checkpoint {
                ck.summary(index).attach(&mut out, paused);
            }
            out
        };
        match claim.outcome() {
            SearchExit::Bfs(BfsExit::Finished { totals, .. }) => Ok(reported(done(*totals, totals.diameter), false)),
            SearchExit::Bfs(BfsExit::Paused(at)) => {
                let level = at.frontier;
                let totals = WorkerStop {
                    initial: level.initial,
                    generated: level.generated,
                    distinct: level.distinct,
                    queue: level.width.get(),
                    diameter: level.level.get(),
                };
                Ok(reported(done(totals, totals.diameter), true))
            }
            exit => match Failure::of::<P>(exit)? {
                // the pass runs the model again and reports the PROPERTY as it always has
                Failure::Property => {
                    let mut out = self.property_pass::<P>()?;
                    place(&mut out, cutoff(&claim, tally), "the search stopped with no totals")?;
                    Ok(out)
                }
                Failure::Init => Err(init_failure::<P>().unwrap_or_else(|| eyre!("checker error: Init passes when it is walked again"))),
                Failure::Stop(cause) => Err(stopped(cause, cutoff(&claim, tally))),
            },
        }
    }

    /// What a finished run measured
    fn extra(&self, storage: &Storage, index: VisitedIndex, distinct: u64) -> Value {
        let mut extra = json!({"threads": self.threads, "index": index, "peak_rss": peak_rss()});
        if let Table::Compact(buckets) = storage.table {
            let g = crate::cset::Geo::new(buckets.get());
            extra["compact"] = json!(CompactStats {
                buckets: g.nb,
                entry_bits: g.wbits.into(),
                per_bucket: g.per.into(),
                bytes: g.bytes(),
                bytes_per_state: Some(g.bytes() as f64 / distinct.max(1) as f64),
                load: Some(distinct as f64 / (g.nb * u64::from(g.per)) as f64),
            });
        }
        extra
    }

    /// The model's run under the liveness pass `--liveness-engine` names, which checks every
    /// PROPERTY
    fn property_pass<P: Spec>(&self) -> Result<Value> {
        if self.args.fp128 { self.property_pass_of::<Wide<P>>() } else { self.property_pass_of::<P>() }
    }

    fn property_pass_of<P: Spec>(&self) -> Result<Value> {
        if !P::LIVE {
            bail!("the model's build has no liveness pass to check its PROPERTIES");
        }
        let (args, threads) = (self.args, self.threads.get());
        let spill = || match self.spill.config()? {
            Some(cfg) => Ok(LiveSpill { dir: cfg.dir, ram: cfg.ram }),
            None => LiveSpill::auto(self.live_dir.map(Path::to_path_buf)),
        };
        let (decode, deadlock) = (!args.trace.no_trace, args.deadlock::<P>());
        let coloring = |cross: Option<&LiveSpill>| {
            let slots = self.slots.map_or(LIVE_SLOTS, NonZeroU64::get);
            P::narrow(Coloring { threads, slots, caps: &args.live_caps, decode, deadlock, cross })
                .unwrap_or_else(|| Err(fp128_refused("the coloring liveness pass (--liveness-engine coloring or cross)")))
        };
        match args.liveness_engine {
            LiveEngine::Tarjan => crate::liveness::run::<P>(false, threads, decode, deadlock, &spill()?),
            // the other passes expand states out of the search's order, some more than once
            LiveEngine::Coloring | LiveEngine::Cross if P::meta().runtime.is_some() => {
                Err(eyre!("{RUNTIME_OPERATORS}, which only the tarjan liveness pass runs as TLC does; use --liveness-engine tarjan"))
            }
            LiveEngine::Coloring | LiveEngine::Cross if P::meta().symmetry => {
                Err(eyre!("the coloring pass does not check liveness under SYMMETRY; use --liveness-engine tarjan"))
            }
            // its graph's nodes are states, where TLC's under a VIEW are views
            LiveEngine::Coloring | LiveEngine::Cross if P::meta().view => {
                Err(eyre!("the coloring pass does not check liveness under a VIEW; use --liveness-engine tarjan"))
            }
            LiveEngine::Coloring | LiveEngine::Cross if P::meta().live.has_safety_temporal() => {
                Err(eyre!("the coloring pass does not check safety-temporal PROPERTIES mid-BFS; use --liveness-engine tarjan"))
            }
            LiveEngine::Coloring => coloring(None),
            LiveEngine::Cross => coloring(Some(&spill()?)),
        }
    }
}

/// The coloring liveness pass on the CPU, alone or with the Tarjan pass beside it (`cross`),
/// whose table holds 64-bit keys
struct Coloring<'a> {
    threads: usize,
    slots: u64,
    caps: &'a crate::fair::LiveCaps,
    decode: bool,
    deadlock: bool,
    /// The Tarjan pass's spill, for `--liveness-engine cross`
    cross: Option<&'a LiveSpill>,
}

impl<P: Spec> Narrow<P> for Coloring<'_> {
    type Out = Result<Value>;

    fn run(self) -> Result<Value>
    where
        P: Spec<Fp = u64>,
    {
        let Self { threads, slots, caps, decode, deadlock, cross } = self;
        match cross {
            None => crate::fair::cpu::<P>(false, threads, slots, caps, decode, deadlock),
            Some(l) => crate::fair::cross::<P>(false, threads, slots, caps, decode, deadlock, l),
        }
    }
}

/// What a breadth-first search of the model answers
fn answer<P: Spec>(seen: &mut Discoveries<P>, args: &GenArgs, storage: &Storage, properties: Properties) -> Result<ExitClaim> {
    let request = Request {
        startup: StartupId::fresh(),
        execution: ExecutionId::fresh(),
        encoding: Encoding::Scalar,
        model: P::meta().name.to_owned().try_into().map_err(|e: &'static str| eyre!(e))?,
        words: u64::try_from(P::words())?.try_into()?,
        deadlock: args.deadlock::<P>(),
        liveness: match properties {
            Properties::Checked => P::meta().live.checks_temporal(),
            Properties::Skipped => false,
        },
        seen_states: false,
        search: Search::Bfs,
    };
    let exit = search::run_sized(seen, &request, storage, properties, None)?;
    Ok(ExitClaim::new(request, exit)?)
}

/// How a search that neither finished nor paused ends the run
#[derive(Debug)]
enum Failure {
    /// A PROPERTY failed, or raised
    Property,
    /// Init stopped the search
    Init,
    /// A state past Init did
    Stop(Cause),
}

impl Failure {
    /// Fails where the search gave no answer
    fn of<P: Spec>(exit: &SearchExit) -> Result<Self> {
        let exit = match exit {
            SearchExit::Bfs(exit) => exit,
            SearchExit::Stopped(stop) => return Self::engine::<P>(stop),
            SearchExit::Startup(_) | SearchExit::Continue(_) | SearchExit::Dfid(_) | SearchExit::Simulate(_) => bail!("checker error: another search's answer"),
        };
        Ok(match exit {
            BfsExit::Finished { .. } | BfsExit::Recorded(_) | BfsExit::Paused(_) => bail!("checker error: a search that did not fail"),
            BfsExit::InitFailure(init) => match &init.failure {
                InitFault::Check(InitialCheck::Property { .. } | InitialCheck::Atom { .. }) => Self::Property,
                InitFault::Check(InitialCheck::Constraint { .. } | InitialCheck::View { .. } | InitialCheck::Invariant { .. })
                | InitFault::Generation(_)
                | InitFault::Incomplete(_) => Self::Init,
            },
            BfsExit::TemporalNext(_) | BfsExit::SafetyTemporal(_) | BfsExit::Lasso(_) => Self::Property,
            BfsExit::ExpansionFailure(e) => match &e.failure {
                ExpansionFault::Deadlock => Self::Stop(Cause::Deadlock),
                ExpansionFault::Next { .. }
                | ExpansionFault::SuccessorUnassigned { .. }
                | ExpansionFault::Constraint { .. }
                | ExpansionFault::Check(
                    SuccessorCheck::View { .. } | SuccessorCheck::Constraint { .. } | SuccessorCheck::ActionConstraint { .. },
                ) => Self::Stop(Cause::Overflow),
                ExpansionFault::Check(SuccessorCheck::ActionProperty { .. }) => Self::Property,
                ExpansionFault::Check(SuccessorCheck::Invariant { which, predicate, .. }) => {
                    invariant::<P>(which.index, match predicate {
                        Predicate::Violated {} => 0,
                        Predicate::EncodingOverflow {} => INV_OVERFLOW,
                        Predicate::Raised { .. } | Predicate::Unclassified {} => INV_EVAL_ERROR,
                    })?
                }
                ExpansionFault::Check(SuccessorCheck::Unclassified { which, .. }) => invariant::<P>(which.index, INV_EVAL_ERROR)?,
            },
        })
    }

    /// A search the engine stopped with no answer of TLC's
    fn engine<P: Spec>(stop: &EngineStop) -> Result<Self> {
        match &stop.reason {
            // Init's own error is TLC's answer, which the search has no evidence to state
            Stop::Refusal { .. } if P::meta().init_error.is_some() => Ok(Self::Init),
            // nor of a pruned state whose words the model leaves out, though its code says which
            // check failed. A failed PROPERTY there is no failure Init's walk names
            Stop::Refusal { .. }
                if matches!(stop.progress, Progress::BeforeInit | Progress::InitPrefix(_))
                    && P::unkeyed_init().is_empty()
                    && P::meta().init_pruned.iter().all(|&code| !matches!(PrunedCheck::parse(code), PrunedCheck::Property { .. }))
                    && init_failure::<P>().is_some() =>
            {
                Ok(Self::Init)
            }
            Stop::Encoding { .. } => Ok(match stop.progress {
                Progress::WorkerStop(_) => Self::Stop(Cause::Overflow),
                Progress::BeforeInit
                | Progress::InitPrefix(_)
                | Progress::InitBatch(_)
                | Progress::BfsFrontier(_)
                | Progress::DfidIteration(_)
                | Progress::Unavailable => Self::Property,
            }),
            Stop::Capacity { limit } => {
                let what = match limit {
                    CapacityKind::TableFull => "table full",
                    CapacityKind::FrontierFull => "frontier full",
                    CapacityKind::CompactSetFull => "compact set full",
                    CapacityKind::FrontierOverflow => "frontier overflow",
                    CapacityKind::CandidateOverflow => "candidate overflow",
                };
                Err(HostStop::capacity(*limit, format!("checker error: {what}")).into())
            }
            Stop::Internal { message } => Err(eyre!("checker error: {}", message.as_str())),
            Stop::Refusal { reason } => Err(HostStop::unsupported(reason.as_str()).into()),
        }
    }
}

/// The cause of a run that invariant `index` stopped, `kind` saying how it failed
fn invariant<P: Spec>(index: u32, kind: u32) -> Result<Failure> {
    let code = (index + 1) | kind;
    Ok(Failure::Stop(Cause::Invariant { code, failure: parse_inv_failure::<P>(code)? }))
}

/// TLC's totals where the search stopped past Init, None where it has none
fn cutoff(claim: &ExitClaim, tally: Tally) -> Option<Cutoff> {
    let at = match (claim.unverified_totals(), claim.outcome()) {
        (ClosingTotals::Bfs(at), _) => at,
        (_, SearchExit::Stopped(EngineStop { progress: Progress::WorkerStop(at), .. })) => *at,
        (ClosingTotals::Dfid(_) | ClosingTotals::Unavailable, _) => return None,
    };
    Some(Cutoff::Level(LevelCut {
        depth: at.diameter,
        generated: at.generated,
        distinct: at.distinct,
        queue: at.queue,
        init: tally.roots,
        init_generated: at.initial,
    }))
}

/// The stop a run's trace starts from
pub(crate) fn stopped(cause: Cause, cutoff: Option<Cutoff>) -> Report {
    Report::new(Stopped {
        cause,
        other: 0,
        trace: None,
        verification_trace: None,
        recovery_regs: None,
        stack_prints: Vec::new(),
        fault: None,
        summary: cutoff.is_none().then(|| unknown_totals("the search stopped with no totals")),
        raised_on: RaisedOn::Unknown,
        pruned_state: None,
        rebuild: None,
        init_item: None,
        cutoff,
        replay: None,
        keep_call_stack: KeepCallStack::default(),
        then_deadlocked: false,
    })
}

/// The error Init stops the run with, by its walk alone, None where every initial state passes
fn init_failure<P: Spec>() -> Option<Report> {
    let walk = || stop_first::<P>(Gate::Muted(PrunedChecks::Checked)).and_then(|()| init_error::<P>());
    crate::progress::quiet(|| exploring_again::<P, _>(1, |_| walk())).err()
}

/// Gives a PROPERTY's failure on a step TLC's totals at it, or `why` there are none
fn place(out: &mut Value, cutoff: Option<Cutoff>, why: &str) -> Result<()> {
    if PropertyStatus::action(out).is_none() || warpspec_abi::wire::cutoff(out).map_err(|why| eyre!(why))?.is_some() {
        return Ok(());
    }
    match cutoff {
        Some(cutoff) => out["stopped_bfs"] = cutoff.stopped_bfs(),
        None => out["stopped_bfs_unknown"] = why.into(),
    }
    Ok(())
}

/// `run`, the liveness pass's, with TLC's totals at a stop, which the pass does not count. The
/// search runs again for them with its effects muted, and they are TLC's only where it stops on
/// the same failure
fn place_pass<P: Spec>(run: Result<Value>, bfs: &CpuBfs<'_>, storage: &Storage) -> Result<Value> {
    let again = || -> Result<(Failure, Option<Cutoff>)> {
        crate::progress::quiet(|| {
            exploring_again::<P, _>(bfs.threads.get(), |_| {
                let mut seen = Discoveries::<P>::new(storage)?;
                let claim = answer::<P>(&mut seen, bfs.args, storage, Properties::Checked)?;
                Ok((Failure::of::<P>(claim.outcome())?, cutoff(&claim, seen.tally)))
            })
        })
    };
    const OTHER: &str = "TLC meets another failure first, which warpspec ranks below this one";
    match run {
        Ok(mut out) => {
            if PropertyStatus::action(&out).is_some() {
                match again() {
                    Ok((Failure::Property, at)) => place(&mut out, at, "the search placing TLC's stop gave no totals at it")?,
                    Ok((Failure::Init | Failure::Stop(_), _)) => place(&mut out, None, OTHER)?,
                    Err(e) => place(&mut out, None, &format!("the search placing TLC's stop failed: {e:#}"))?,
                }
            }
            Ok(out)
        }
        Err(e) => {
            let mut stop = match e.downcast::<Stopped>() {
                Ok(stop) if stop.summary.is_none() && stop.cutoff.is_none() && stop.init_item.is_none() => stop,
                Ok(stop) => return Err(stop.into()),
                Err(e) => return Err(e),
            };
            match again() {
                Ok((Failure::Stop(cause), Some(at))) if cause == stop.cause => stop.cutoff = Some(at),
                Ok((Failure::Stop(cause), None)) if cause == stop.cause => {
                    stop.summary = Some(unknown_totals("the search placing TLC's stop gave no totals at it"));
                }
                Ok(_) => stop.summary = Some(unknown_totals(OTHER)),
                Err(e) => stop.summary = Some(unknown_totals(&format!("the search placing TLC's stop failed: {e:#}"))),
            }
            Err(stop.into())
        }
    }
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::*;
    use crate::generated::{TLC_MAX_SET_SIZE, TraceArgs};

    /// The command line of a run of the model named `model`
    pub(crate) fn args(model: &str) -> GenArgs {
        GenArgs {
            model: Some(model.into()),
            lib: None,
            installed: false,
            inline: false,
            skip_liveness: false,
            no_deadlock: false,
            fp128: false,
            liveness_engine: LiveEngine::default(),
            live_caps: Default::default(),
            trace: TraceArgs { trace: false, no_trace: false, trace_limit: 1 << 20, counterexample: false, max_set_size: TLC_MAX_SET_SIZE },
        }
    }

    /// The command under `args` on `threads` workers, its other flags left out
    pub(crate) fn breadth_first(args: &GenArgs, threads: usize) -> CpuBfs<'_> {
        static SPILL: SpillArgs = SpillArgs { spill: None, spill_ram: None };
        static AUTO: AutoArgs = AutoArgs { auto_ram: None, auto_spill_dir: None };
        static CHECKPOINT: CheckpointArgs = CheckpointArgs { checkpoint: None, checkpoint_interval: None, recover: None };
        let threads = threads.try_into().expect("a worker");
        CpuBfs { args, threads, slots: None, compact: None, spill: &SPILL, auto: &AUTO, dense: true, live_dir: None, ck: &CHECKPOINT }
    }
}
