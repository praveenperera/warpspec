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
    Cause, Cutoff, GenArgs, InitEffects, LevelCut, Narrow, RUNTIME_OPERATORS, RaisedOn, ReplayArgs, Spec, Stopped, Wide, WithModel,
    admit, exploring_again, fp128_refused, init_error, parse_inv_failure, peak_rss, rt_begin, summary, traced, unknown_totals,
    view_liveness_ok,
};
use crate::init_order::{Gate, stop_first};
use crate::liveness::LiveSpill;
use crate::search::{self, Discoveries, EncodingOrigin, InitEvidence, Properties, Tally};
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
            exit => match Failure::of::<P>(exit, properties, seen.encoding, self.args.fp128)? {
                // the pass runs the model again and reports the PROPERTY as it always has
                Failure::Property(prop) => {
                    let mut out = self.property_pass::<P>()?;
                    if prop.matches(&out) {
                        place(&mut out, cutoff(&claim, tally), "the search stopped with no totals")?;
                    } else {
                        place(&mut out, None, OTHER)?;
                    }
                    Ok(out)
                }
                Failure::Init => {
                    Err(init_failure_for::<P>(self.args.fp128).unwrap_or_else(|| eyre!("checker error: Init passes when it is walked again")))
                }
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
            LiveEngine::Tarjan => {
                let threads = rt_begin::<P>(threads, InitEffects::InOrder)?;
                crate::liveness::run::<P>(false, threads, decode, deadlock, &spill()?)
            }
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
    let exit = search::run_sized(seen, &request, storage, properties, InitEvidence::AllowOmittedPruned, None)?;
    admit::<P>(request, exit)
}

/// Which PROPERTY failure stopped the search
#[derive(Debug, PartialEq, Eq)]
enum PropertyFailure {
    /// A `[][A]_v` step failure on `property` (`errored` distinguishes error from violation)
    Action { errored: bool, property: String },
    /// An initial property, temporal atom, safety-temporal, lasso, or property encoding failure
    Other,
}

impl PropertyFailure {
    fn matches(&self, out: &Value) -> bool {
        match (self, PropertyStatus::action(out)) {
            (Self::Action { errored, property }, Some((out_errored, out_property))) => {
                *errored == out_errored && *property == out_property
            }
            _ => false,
        }
    }
}

/// How a search that neither finished nor paused ends the run
#[derive(Debug)]
enum Failure {
    /// A PROPERTY failed, or raised
    Property(PropertyFailure),
    /// Init stopped the search
    Init,
    /// A state past Init did
    Stop(Cause),
}

impl Failure {
    /// Fails where the search gave no answer
    fn of<P: Spec>(exit: &SearchExit, properties: Properties, encoding: Option<EncodingOrigin>, fp128: bool) -> Result<Self> {
        let exit = match exit {
            SearchExit::Bfs(exit) => exit,
            SearchExit::Stopped(stop) => return Self::engine::<P>(stop, properties, encoding, fp128),
            SearchExit::Startup(_) | SearchExit::Continue(_) | SearchExit::Dfid(_) | SearchExit::Simulate(_) => bail!("checker error: another search's answer"),
        };
        Ok(match exit {
            BfsExit::Finished { .. } | BfsExit::Recorded(_) | BfsExit::Paused(_) => bail!("checker error: a search that did not fail"),
            BfsExit::InitFailure(init) => match &init.failure {
                InitFault::Check(InitialCheck::Property { .. } | InitialCheck::Atom { .. }) => Self::Property(PropertyFailure::Other),
                InitFault::Check(InitialCheck::Constraint { .. } | InitialCheck::View { .. } | InitialCheck::Invariant { .. })
                | InitFault::Generation(_)
                | InitFault::Incomplete(_) => Self::Init,
            },
            BfsExit::TemporalNext(_)
            | BfsExit::TemporalNextStop(_)
            | BfsExit::SafetyTemporal(_)
            | BfsExit::SafetyTemporalStop(_)
            | BfsExit::Lasso(_)
            | BfsExit::LassoStop(_) => Self::Property(PropertyFailure::Other),
            BfsExit::ExpansionFailure(e) => Self::expansion_fault::<P>(&e.failure)?,
            BfsExit::ExpansionStop(e) => Self::expansion_fault::<P>(&e.failure)?,
        })
    }

    fn expansion_fault<P: Spec>(failure: &ExpansionFault) -> Result<Self> {
        Ok(match failure {
            ExpansionFault::Deadlock => Self::Stop(Cause::Deadlock),
            ExpansionFault::Next { .. }
            | ExpansionFault::SuccessorUnassigned { .. }
            | ExpansionFault::Constraint { .. }
            | ExpansionFault::Check(
                SuccessorCheck::View { .. } | SuccessorCheck::Constraint { .. } | SuccessorCheck::ActionConstraint { .. },
            ) => Self::Stop(Cause::Overflow),
            ExpansionFault::Check(SuccessorCheck::ActionProperty { which, predicate, .. }) => Self::Property(PropertyFailure::Action {
                errored: !matches!(predicate, Predicate::Violated {}),
                property: which.name.as_str().to_owned(),
            }),
            ExpansionFault::Check(SuccessorCheck::Invariant { which, predicate, .. }) => {
                invariant::<P>(which.index, match predicate {
                    Predicate::Violated {} => 0,
                    Predicate::EncodingOverflow { reason } => {
                        INV_OVERFLOW | reason.map_or(0, warpspec_abi::TrapReason::to_inv_bits)
                    }
                    Predicate::Raised { .. } | Predicate::Unclassified {} => INV_EVAL_ERROR,
                })?
            }
            ExpansionFault::Check(SuccessorCheck::Unclassified { which, .. }) => invariant::<P>(which.index, INV_EVAL_ERROR)?,
        })
    }

    /// A search the engine stopped with no answer of TLC's
    fn engine<P: Spec>(stop: &EngineStop, properties: Properties, encoding: Option<EncodingOrigin>, fp128: bool) -> Result<Self> {
        match &stop.reason {
            // Init's own error is TLC's answer, which the search has no evidence to state
            Stop::Refusal { .. } if P::meta().init_error.is_some() => Ok(Self::Init),
            // nor of a pruned state whose words the model leaves out, though its code says which
            // check failed. A failed PROPERTY there is no failure Init's walk names
            Stop::Refusal { .. }
                if matches!(stop.progress, Progress::BeforeInit | Progress::InitPrefix(_))
                    && P::unkeyed_init().is_empty()
                    && P::meta().init_pruned.iter().all(|&code| !matches!(PrunedCheck::parse(code), PrunedCheck::Property { .. }))
                    && init_failure_for::<P>(fp128).is_some() =>
            {
                Ok(Self::Init)
            }
            Stop::Fork { .. } => Ok(Self::Stop(Cause::Overflow)),
            Stop::Encoding { .. } => match encoding {
                Some(EncodingOrigin::Property) if properties == Properties::Checked && P::LIVE => {
                    Ok(Self::Property(PropertyFailure::Other))
                }
                Some(EncodingOrigin::Property) => Err(HostStop::unsupported(
                    "the model's build has no liveness pass to check a PROPERTY that left the compiled encoding",
                )
                .into()),
                Some(EncodingOrigin::Next) => Ok(Self::Stop(Cause::Overflow)),
                None => Err(eyre!("checker error: missing encoding overflow origin")),
            },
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
            Stop::Refusal { reason, .. } => Err(HostStop::unsupported(reason.as_str()).into()),
            Stop::Unsettled { reason, .. } => Err(HostStop::unsettled(reason.as_str()).into()),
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

/// [`init_failure`] using 128-bit keys when `--fp128` is set
fn init_failure_for<P: Spec>(fp128: bool) -> Option<Report> {
    if fp128 { init_failure::<Wide<P>>() } else { init_failure::<P>() }
}

const OTHER: &str = "TLC meets another failure first, which warpspec ranks below this one";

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
                Ok((Failure::of::<P>(claim.outcome(), Properties::Checked, seen.encoding, bfs.args.fp128)?, cutoff(&claim, seen.tally)))
            })
        })
    };
    match run {
        Ok(mut out) => {
            if PropertyStatus::action(&out).is_some() {
                match again() {
                    Ok((Failure::Property(prop), at)) if prop.matches(&out) => {
                        place(&mut out, at, "the search placing TLC's stop gave no totals at it")?;
                    }
                    Ok((Failure::Property(_) | Failure::Init | Failure::Stop(_), _)) => place(&mut out, None, OTHER)?,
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

#[cfg(test)]
mod tests {
    use warpspec_abi::wire::{Property, PropertyError};
    use warpspec_abi::wire::claim::UnkeyedInit;
    use warpspec_abi::StopReason;

    use super::test_support::{args, breadth_first};
    use super::*;
    use crate::generated::{
        BuildOutcome, GenSink, InitReplay, InvFailure, LiveMeta, ModelCode, Narrow, OrderedBuild, OrderedWalk,
        OverflowAction, SpecMeta,
    };

    struct PropOverflow<const INITIAL: bool>;
    type ActionPropOverflow = PropOverflow<false>;

    impl<const INITIAL: bool> Spec for PropOverflow<INITIAL> {
        const W: usize = 1;
        const LIVE: bool = true;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            const META: SpecMeta = SpecMeta {
                name: "action_prop_overflow",
                code: ModelCode::Generated(b"action_prop_overflow"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: LiveMeta {
                    on: true,
                    state_atoms: 0,
                    step_atoms: 1,
                    atom_names: &["Prop"],
                    fair: &[],
                    init: &[],
                    action: &[("Prop", 0)],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            static INIT: SpecMeta = SpecMeta {
                name: "init_prop_overflow",
                code: ModelCode::Generated(b"init_prop_overflow"),
                live: LiveMeta {
                    state_atoms: 1, step_atoms: 0, init: &[("Prop", 0)], action: &[], ..META.live
                },
                ..META
            };
            if INITIAL { &INIT } else { &META }
        }

        fn init() -> crate::generated::InitStates<Self::St> {
            static INIT: [[u64; 1]; 1] = [[0]];
            (&INIT).into()
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            if s[0] == 0 {
                sink.generated();
                sink.emit(&[1]);
                1
            } else {
                0
            }
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            (s[0] + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(s: &Self::St, t: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            u32::from(s[0] == 0 && t[0] == 1)
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            INITIAL.then_some(1)
        }

        fn step_fault(s: &Self::St, t: &Self::St) -> u32 {
            if s[0] == 0 && t[0] == 1 { warpspec_abi::FAULT_OVERFLOW } else { 0 }
        }

        fn atom_fault(s: &Self::St, t: &Self::St, k: u32) -> u32 {
            assert_eq!(k, 0);
            if INITIAL { warpspec_abi::FAULT_OVERFLOW } else { Self::step_fault(s, t) }
        }

        fn decode_var(s: &Self::St, _: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[0] as i64))
        }

        fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[0].to_string());
            Ok(())
        }

        fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
            if s[0] == 0 {
                f(0, &[1]);
            }
        }

        fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            if s[0] == 0 {
                let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[0], outcome: BuildOutcome::Kept, state: &[1] });
                OrderedWalk::Walked(1)
            } else {
                OrderedWalk::Walked(0)
            }
        }

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn simulation_stops_on_initial_property_encoding_overflow() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let args = args("init_prop_overflow");
        let sim = crate::simulate::SimArgs { num_traces: 1, depth: 1, seed: Some(1), replay: None, refuse_draws: false };
        let err = crate::generated::Simulate { args: &args, threads: 1, sim: &sim }.run::<PropOverflow<true>>().unwrap_err();
        let stop = err.downcast_ref::<HostStop>().unwrap_or_else(|| panic!("expected HostStop, got {err:#}"));
        assert_eq!(stop.reason, StopReason::LivenessAtomOverflow);
        assert_eq!(stop.atom.as_deref(), Some("Prop"));
    }

    #[test]
    fn action_property_encoding_overflow_stops_as_liveness_atom_overflow() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let err = breadth_first(&args("action_prop_overflow"), 1).run::<ActionPropOverflow>().unwrap_err();
        let stop = err.downcast_ref::<HostStop>().unwrap_or_else(|| panic!("expected HostStop, got {err:#}"));
        assert_eq!(stop.reason, StopReason::LivenessAtomOverflow, "{stop:?}");
        assert_eq!(stop.atom.as_deref(), Some("Prop"));
    }

    #[test]
    fn encoding_origin_controls_next_vs_property_routing_regardless_of_progress() {
        let unavailable = SearchExit::Stopped(EngineStop {
            reason: Stop::Encoding {
                stage: None,
                site: NonZeroU64::new(warpspec_abi::FORK_SITE).unwrap(),
                reason: None,
            },
            progress: Progress::Unavailable,
        });
        assert!(matches!(
            Failure::of::<ActionPropOverflow>(&unavailable, Properties::Skipped, Some(EncodingOrigin::Next), false).unwrap(),
            Failure::Stop(Cause::Overflow)
        ));
        assert!(matches!(
            Failure::of::<PrunedInit<false>>(&unavailable, Properties::Checked, Some(EncodingOrigin::Next), false).unwrap(),
            Failure::Stop(Cause::Overflow)
        ));
        // property overflow with --skip-liveness or !P::LIVE refuses cleanly rather than entering property_pass
        let skipped = Failure::of::<ActionPropOverflow>(&unavailable, Properties::Skipped, Some(EncodingOrigin::Property), false).unwrap_err();
        assert_eq!(skipped.downcast_ref::<HostStop>().unwrap().reason, StopReason::Unsupported);
        let no_live = Failure::of::<PrunedInit<false>>(&unavailable, Properties::Checked, Some(EncodingOrigin::Property), false).unwrap_err();
        assert_eq!(no_live.downcast_ref::<HostStop>().unwrap().reason, StopReason::Unsupported);
    }

    /// Non-VIEW model where CONSTRAINT pruned passing initial states at ordinals 0 (before kept)
    /// and 3 (after kept). When `FAIL` is true, state 2 transitions to 99 which violates `Inv`
    struct PrunedInit<const FAIL: bool>;

    impl<const FAIL: bool> Spec for PrunedInit<FAIL> {
        const W: usize = 1;
        const LIVE: bool = false;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "pruned_init",
                code: ModelCode::Generated(b"pruned_init"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 4,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[1, 2]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 0,
                    atom_names: &[],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> crate::generated::InitStates<Self::St> {
            static INIT: [[u64; 1]; 2] = [[1], [2]];
            (&INIT).into()
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            let next = match s[0] {
                1 => Some(10u64),
                2 => Some(if FAIL { 99 } else { 20 }),
                _ => None,
            };
            if let Some(t) = next {
                sink.generated();
                sink.emit(&[t]);
                1
            } else {
                0
            }
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(FAIL && s[0] == 99)
        }

        fn fingerprint(s: &Self::St) -> u64 {
            (s[0] + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(s: &Self::St, _: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[0] as i64))
        }

        fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[0].to_string());
            Ok(())
        }

        fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
            match s[0] {
                1 => f(0, &[10]),
                2 => f(0, &[if FAIL { 99 } else { 20 }]),
                _ => {}
            }
        }

        fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            let next = match s[0] {
                1 => Some(10u64),
                2 => Some(if FAIL { 99 } else { 20 }),
                _ => None,
            };
            if let Some(t) = next {
                let state = [t];
                let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[0], outcome: BuildOutcome::Kept, state: &state });
                OrderedWalk::Walked(1)
            } else {
                OrderedWalk::Walked(0)
            }
        }

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn gen_cpu_bfs_accepts_non_view_passing_pruned_initial_states() {
        let _runtime = crate::rt::test_support::runtime_alone();
        for threads in [1, 2] {
            let out = breadth_first(&args("pruned_init"), threads).run::<PrunedInit<false>>().unwrap();
            assert_eq!(out["init"], 2);
            assert_eq!(out["generated_all"], 6);
            assert_eq!(out["generated_in_model"], 4);
            assert_eq!(out["distinct"], 4);

            let err = breadth_first(&args("pruned_init"), threads).run::<PrunedInit<true>>().unwrap_err();
            let stop = err.downcast_ref::<Stopped>().unwrap_or_else(|| panic!("expected Stopped, got {err:#}"));
            assert_eq!(stop.cause, Cause::Invariant { code: 1, failure: InvFailure::Violated("Inv") });
            let cut = stop.cutoff.expect("stopped_bfs cutoff").stopped_bfs();
            assert_eq!(cut["init_generated"], 4);
            assert_eq!(cut["init"], 2);
            assert_eq!(cut["generated"], 6);
            assert_eq!(cut["distinct"], 4);
        }
        // strict claim search keeps refusing missing Init occurrences
        let storage = Storage::default();
        let mut seen = Discoveries::<PrunedInit<false>>::new(&storage).unwrap();
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: "pruned_init".to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: false,
            liveness: false,
            seen_states: false,
            search: Search::Bfs,
        };
        let exit = search::run(&mut seen, &request, &storage).unwrap();
        assert!(matches!(exit, SearchExit::Stopped(EngineStop { reason: Stop::Refusal { .. }, .. })), "{exit:?}");
    }

    /// VIEW model with 2 kept roots and 1 `UnkeyedInit::Pruned` root (`init_generated == 3`)
    struct ViewPrunedInit;

    impl Spec for ViewPrunedInit {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "view_pruned_init",
                code: ModelCode::Generated(b"view_pruned_init"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 3,
                init_error: None,
                view: true,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[0, 2]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 0,
                    atom_names: &[],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> crate::generated::InitStates<Self::St> {
            static INIT: [[u64; 1]; 2] = [[10], [20]];
            (&INIT).into()
        }

        fn unkeyed_init() -> Vec<UnkeyedInit> {
            vec![UnkeyedInit::Pruned { at: 1, state: vec![99] }]
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            sink.generated();
            sink.emit(s);
            1
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            (s[0] + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(s: &Self::St, _: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[0] as i64))
        }

        fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[0].to_string());
            Ok(())
        }

        fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
            f(0, s);
        }

        fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[0], outcome: BuildOutcome::Kept, state: s });
            OrderedWalk::Walked(1)
        }

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn view_unkeyed_pruned_roots_do_not_inflate_generated_in_model() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let out = breadth_first(&args("view_pruned_init"), 1).run::<ViewPrunedInit>().unwrap();
        assert_eq!(out["init"], 2);
        assert_eq!(out["generated_all"], 5);
        assert_eq!(out["generated_in_model"], 4);
        assert_eq!(out["distinct"], 2);
    }

    /// Two action properties `P1` and `P2`: step `0 -> 1` violates `P1`, step `0 -> 2` violates `P2`
    struct TwoActionProps;

    impl Spec for TwoActionProps {
        const W: usize = 1;
        const LIVE: bool = true;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "two_action_props",
                code: ModelCode::Generated(b"two_action_props"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: LiveMeta {
                    on: true,
                    state_atoms: 0,
                    step_atoms: 2,
                    atom_names: &["P1", "P2"],
                    fair: &[],
                    init: &[],
                    action: &[("P1", 0), ("P2", 1)],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> crate::generated::InitStates<Self::St> {
            static INIT: [[u64; 1]; 1] = [[0]];
            (&INIT).into()
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            if s[0] == 0 {
                sink.generated();
                sink.emit(&[1]);
                sink.generated();
                sink.emit(&[2]);
                2
            } else {
                0
            }
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            (s[0] + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(s: &Self::St, t: &Self::St, _: bool, bits: &mut [u64]) -> u32 {
            // bit 0 = P1 holds, bit 1 = P2 holds
            bits[0] = match (s[0], t[0]) {
                (0, 1) => 0b10,
                (0, 2) => 0b01,
                _ => 0b11,
            };
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(s: &Self::St, _: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[0] as i64))
        }

        fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[0].to_string());
            Ok(())
        }

        fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
            if s[0] == 0 {
                f(0, &[1]);
                f(0, &[2]);
            }
        }

        fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            if s[0] == 0 {
                if !visit(OrderedBuild { slot: 0, copies: 1, cursor: &[0], outcome: BuildOutcome::Kept, state: &[1] }) {
                    let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[1], outcome: BuildOutcome::Kept, state: &[2] });
                    return OrderedWalk::Walked(2);
                }
                return OrderedWalk::Walked(1);
            }
            OrderedWalk::Walked(0)
        }

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn mismatched_action_property_does_not_inherit_unrelated_stopped_bfs() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let a = args("two_action_props");
        let bfs = breadth_first(&a, 1);
        let storage = Storage::default();

        // search stops on P1 violated: matching P1 verdict gets stopped_bfs
        let p1_violated = PropertyStatus::PropertyViolated { kind: Property::Action, property: "P1".into() }.record();
        let placed = place_pass::<TwoActionProps>(Ok(p1_violated), &bfs, &storage).unwrap();
        assert!(placed.get("stopped_bfs").is_some(), "{placed}");
        assert!(placed.get("stopped_bfs_unknown").is_none(), "{placed}");

        // different property name (P2) must NOT receive P1's stopped_bfs
        let p2_violated = PropertyStatus::PropertyViolated { kind: Property::Action, property: "P2".into() }.record();
        let placed = place_pass::<TwoActionProps>(Ok(p2_violated), &bfs, &storage).unwrap();
        assert!(placed.get("stopped_bfs").is_none(), "{placed}");
        assert_eq!(placed["stopped_bfs_unknown"], OTHER);

        // different failure kind (error vs violated) on P1 must NOT receive P1 violated's stopped_bfs
        let p1_error = PropertyStatus::PropertyError {
            kind: PropertyError::Action,
            property: "P1".into(),
            raised: warpspec_abi::RaisedKind::Core,
        }
        .record();
        let placed = place_pass::<TwoActionProps>(Ok(p1_error), &bfs, &storage).unwrap();
        assert!(placed.get("stopped_bfs").is_none(), "{placed}");
        assert_eq!(placed["stopped_bfs_unknown"], OTHER);

        // non-action property failure (`PropertyFailure::Other`) never matches an action property
        assert!(!PropertyFailure::Other.matches(&PropertyStatus::PropertyViolated { kind: Property::Action, property: "P1".into() }.record()));
    }

    /// Two initial states `[0, 0]` and `[0, 1]` with identical 64-bit fingerprints and distinct
    /// 128-bit fingerprints; `[0, 1]` violates `Inv`
    struct CollideInit;

    impl Spec for CollideInit {
        const W: usize = 2;
        type St = [u64; 2];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "collide_init",
                code: ModelCode::Generated(b"collide_init"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 2,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: true,
                var_names: &["a", "b"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 0,
                    atom_names: &[],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> crate::generated::InitStates<Self::St> {
            static INIT: [[u64; 2]; 2] = [[0, 0], [0, 1]];
            (&INIT).into()
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0], w[1]]
        }

        fn successors<K: GenSink<Self::St>>(_: &Self::St, _: bool, _: &mut K) -> u32 {
            0
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(s[1] == 1)
        }

        fn fingerprint(_: &Self::St) -> u64 {
            0x1234
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            s[1] + 1
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(s: &Self::St, i: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[i] as i64))
        }

        fn fmt_var(s: &Self::St, i: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[i].to_string());
            Ok(())
        }

        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}

        fn ordered_builds(_: &Self::St, _: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            OrderedWalk::Walked(0)
        }

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn fp128_init_failure_distinguishes_colliding_64_bit_initial_states() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // under 64-bit keys, [0, 1] collides with [0, 0] so Init passes with 1 distinct state
        let narrow = args("collide_init");
        let out = breadth_first(&narrow, 1).run::<CollideInit>().unwrap();
        assert_eq!(out["distinct"], 1);
        // under --fp128, [0, 1] is distinct and must report its Init invariant violation
        let wider = GenArgs { fp128: true, ..args("collide_init") };
        let err = breadth_first(&wider, 1).run::<CollideInit>().unwrap_err();
        let stop = err.downcast_ref::<Stopped>().unwrap_or_else(|| panic!("expected Stopped, got {err:#}"));
        assert_eq!(stop.cause, Cause::Invariant { code: 1, failure: InvFailure::Violated("Inv") });
    }
}
