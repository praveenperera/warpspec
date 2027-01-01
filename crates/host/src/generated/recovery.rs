//! What TLC meets when it rebuilds the trace of a stop, found by expanding states again with their
//! effects off

use super::*;

/// The overflow site a model names for a sequence that a pruned successor's capacity cut
/// short, which the CONSTRAINT bounding the sequence sizes, so no layout flag widens it; no
/// entry of the generator's `site:` table
pub const TRUNCATED_SITE: u64 = warpspec_abi::TRUNCATED_SITE;

/// Whether Next itself fails from a state, skipping CONSTRAINT and ACTION_CONSTRAINT checks
/// that TLC does not evaluate when rebuilding a trace's last step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NextOverflow {
    /// Every failing build from the state was a pruning check, or none failed
    None,
    /// A build failed in Next itself
    Action(OverflowAction),
    /// A pruning fault occurred and the model provides no `overflow_next` callback to check
    /// whether a later build in Next also fails
    Unknown,
}

/// Why TLC fails rebuilding the counterexample trace's last step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceRebuild {
    /// TLC's printer received no matching successor of the initial state
    NullSuccessor,
    /// The worker recovered the successor the printer missed
    RecoveredNull,
    /// A later successor in the stop's action raises an error TLC raises too
    Raised(Raised),
    /// An action reached rebuilding the trace's last step generates more successors than
    /// TLC's `StateVec` cap (`1_000_000`)
    TooManyNextStates,
}

impl TraceRebuild {
    /// Its JSON name in `trace_rebuild`
    pub fn name(self) -> &'static str {
        match self {
            Self::NullSuccessor | Self::RecoveredNull => "error",
            Self::Raised(r) => r.name(),
            Self::TooManyNextStates => "too_many_next_states",
        }
    }
}

/// The overflow site a model names for a build whose primeless `\E` and `\/` fork one
/// successor past `MULT_MAX` copies, more than a run counts, which no check of the slot's
/// failed and no layout flag widens; no entry of the generator's `site:` table
pub const FORK_SITE: u64 = warpspec_abi::FORK_SITE;

/// The overflow site a model names for a successor that leaves a variable unassigned, which
/// TLC generates and then rejects with its error; no entry of the generator's `site:` table
pub const INCOMPLETE_SITE: u64 = warpspec_abi::INCOMPLETE_SITE;

/// The overflow site a model names for an error TLC raises inside an action composition
/// `A \cdot B`, which TLC reports as its general error; no entry of the generator's `site:`
/// table
pub const COMPOSED_SITE: u64 = warpspec_abi::COMPOSED_SITE;

/// The overflow site a model names for an error TLC raises on a successor it has already
/// counted as generated: one its CONSTRAINT, an ACTION_CONSTRAINT or fingerprinting it
/// raises, all of which TLC's worker evaluates after it counts the successor; no entry of the
/// generator's `site:` table
pub const GENERATED_SITE: u64 = warpspec_abi::GENERATED_SITE;

/// The registers a state's expansion starts from, taken before the model's `successors` runs,
/// which [`overflow_counts`] expands the state again from; none for a model that writes no
/// register, whose expansion reads the same registers whenever it runs
#[derive(Debug, Default)]
pub(crate) struct ExpandFrom(Option<std::collections::BTreeMap<i64, i64>>);

impl ExpandFrom {
    /// The registers now, before the expansion of a state, where the model writes them
    pub(crate) fn now<P: Spec>() -> Self {
        Self(writes_registers::<P>().then(crate::rt::snapshot))
    }

    /// `f`, which expands a state again, run from these registers and printing nothing: a
    /// register the expansion wrote is read again as it read it, and writes on where it
    /// wrote, so a slot reads what a sibling before it wrote. The registers are left as they
    /// were before
    pub(crate) fn again<T>(&self, f: impl FnOnce() -> T) -> T {
        let after = self.0.as_ref().map(|r| {
            let after = crate::rt::snapshot();
            crate::rt::restore(r);
            after
        });
        let was = crate::rt::mute(if after.is_some() { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
        crate::rt::expand_begin();
        let out = f();
        crate::rt::mute(was);
        if let Some(r) = &after {
            crate::rt::restore(r);
        }
        out
    }
}

/// Whether the build that overflowed from `s`, the first in Next's order, is a successor TLC
/// generates and then rejects, one that leaves a variable unassigned or raises an error in
/// its CONSTRAINT, an ACTION_CONSTRAINT or fingerprinting, which counts as generated where one
/// whose evaluation raised an error building it does not. It expands `s` again, so a
/// sink asks only once the model's `successors` returned, printing nothing, from the
/// registers `from` the expansion started with: a register the expansion wrote before the
/// overflow is read again as the expansion read it, so the walk meets the same build. The
/// registers are left as the expansion left them
pub(crate) fn overflow_counts<P: Spec>(s: &P::St, from: &ExpandFrom) -> bool {
    counted_build(overflow_build::<P>(s, from))
}

/// The build that overflowed from `s`, the first in Next's order, found by expanding `s` again
/// as [`overflow_counts`] does
pub(crate) fn overflow_build<P: Spec>(s: &P::St, from: &ExpandFrom) -> Option<OverflowAction> {
    // as `trace::overflow_from` names the action of a behavior's last state
    from.again(|| P::overflow_action(s, crate::trace::PrunedChecks::Unchecked))
}

/// Whether TLC counts the build `action` names as generated before it fails
pub(crate) fn counted_build(action: Option<OverflowAction>) -> bool {
    match action {
        // a site the model names for a successor TLC counted before it failed: one that
        // leaves a variable unassigned, or whose CONSTRAINT, ACTION_CONSTRAINT or
        // fingerprinting raised TLC's error
        Some(OverflowAction::Slot { site: Some(INCOMPLETE_SITE | GENERATED_SITE), .. }) => true,
        // the check ran on the successor Next built, which TLC generated
        Some(OverflowAction::Slot { fault, stage, .. }) => stage.is_pruning() && Raised::of(Some(fault)).is_some(),
        Some(OverflowAction::Unnamed) | None => false,
    }
}

/// The action of Next that overflowed from a state, as far as the model can name it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OverflowAction {
    /// The first slot, in the order `successors` tries them, whose action overflowed, what
    /// stopped it, the overflow site its failed check left when the model names one (0 for an
    /// error TLC raises too, else an entry of the generator's `site:` table, from 1), and where
    /// that check ran
    Slot { slot: u32, fault: Fault, site: Option<u64>, stage: Stage },
    /// An action overflowed, but the model does not say which: a model library's overflow
    /// event names no slot
    #[cfg_attr(not(feature = "dynamic"), allow(dead_code, reason = "only the dynamic feature loads model libraries"))]
    Unnamed,
}

impl OverflowAction {
    /// How the named slot failed, or None when the model does not name it
    pub fn failed(self) -> Option<Failed> {
        match self {
            Self::Slot { fault, site, stage, .. } => Some(Failed { fault, site, stage }),
            Self::Unnamed => None,
        }
    }
}

/// A level's expansion on one worker in TLC's order: where it stopped, or the next level
pub(crate) enum LevelRun<St> {
    Stopped(LevelStop),
    /// The level's new states in the order TLC's queue holds them, when the run keeps them,
    /// and the states it generated
    Done { next: Vec<St>, generated: u64 },
}

/// Expands `level`, the `width` states of depth `start.0` in the order of TLC's queue, on one
/// worker up to the first failure TLC meets there: a new successor or a successor the
/// CONSTRAINT prunes that fails an invariant, a successor that leaves the encoding or raises
/// TLC's error, or, with `deadlock`, a state with no successor. `start` is the depth and the
/// search's generated and distinct counts as the level started, and `new(fp)` whether a kept
/// successor's fingerprint was first found in this level. The level's new states are kept
/// when `keep`. `action_props` checks the `PROPERTY`'s `[][A]_v` conjuncts on each step too,
/// as TLC does where it checks them
fn run_level<P: Spec>(level: impl IntoIterator<Item = impl std::borrow::Borrow<P::St>>, width: u64, start: (u64, u64, u64), new: &dyn Fn(P::Fp) -> bool, keep: bool, deadlock: bool, action_props: bool) -> LevelRun<P::St> {
    let mut iter = level.into_iter().enumerate();
    let Some((first_i, first_s)) = iter.next() else {
        return LevelRun::Done { next: Vec::new(), generated: 0 };
    };
    let mut met = std::collections::HashSet::new();
    let mut step = crate::check_order::OrderedStep::<P, _, _, _>::new(
        crate::check_order::StepConfig { action_props, ..crate::check_order::StepConfig::safety_replay(deadlock, keep) },
        *first_s.borrow(),
        |fp| new(fp) && met.insert(fp),
        P::fp,
        |_, fp| fp,
    );
    for (i, item) in std::iter::once((first_i, first_s)).chain(iter) {
        let s = item.borrow();
        step.begin_state(*s, i as u32);
        let from = ExpandFrom::now::<P>();
        let n = P::successors(s, false, &mut step);
        step.finish_state(s, n, &from);
        if let Some(crate::check_order::OrderedStop::Safety(stop)) = step.stop {
            let (depth, generated, distinct) = start;
            let totals = step.totals_at_stop(depth, generated, distinct, width - 1 - i as u64);
            // the successors are at the level after the state's, TLC's levels counting Init as 1
            let replay = step.replay_seen(s, &from, depth + 1);
            return LevelRun::Stopped(LevelStop { stop, at: totals.into_progress_stop(start), replay });
        }
    }
    LevelRun::Done { next: step.next, generated: step.gen_all }
}

/// Distinct states past which `recount_from_init` gives up: it holds each one's fingerprint and a
/// level's states in memory, on one worker
const RECOUNT_STATES: u64 = 1 << 22;

/// Runs `replay`, which explores states the search already explored, as the search ran them
/// but with no effect, for a model with TLC's runtime operators: no print, and the registers
/// from `regs`, as the search had them where the replay starts, with the writes on so each
/// state reads what the search read there. A model that writes no register needs no `regs`.
/// Puts the effects and TLCGet("level") back as they were after
pub(crate) fn replay_quietly<P: Spec, R>(regs: Option<&std::collections::BTreeMap<i64, i64>>, replay: impl FnOnce() -> R) -> R {
    if P::meta().runtime.is_none() {
        return replay();
    }
    let level = crate::rt::level();
    let was = crate::rt::mute(crate::rt::Mute::All);
    if let Some(r) = regs {
        crate::rt::restore(r);
        crate::rt::mute(crate::rt::Mute::Prints);
    }
    let out = replay();
    crate::rt::mute(was);
    crate::rt::set_level(u64::try_from(level).unwrap_or(0));
    out
}

/// `replay` exploring the search's states again from Init, inside [`replay_quietly`]: a model
/// whose Init writes registers ([`init_writes_registers`]) starts from the registers Init
/// began with and writes them again on this thread alone as the replay passes each initial
/// state, so each check reads what TLC read there, and the search's registers and Init's
/// effects yet to do are as they were once it returns
fn from_init_quietly<P: Spec, R>(replay: impl FnOnce() -> R) -> R {
    replay_quietly::<P, _>(None, || {
        if init_writes_registers::<P>() {
            crate::rt::rehearse(|| {
                crate::rt::replay_from_init();
                replay()
            })
        } else {
            replay()
        }
    })
}

/// What TLC's replay meets where a search stopped on invariant code `code`, an error on a kept
/// successor, found by a one-worker search from Init in TLC's order through the replay, with
/// TLC's totals there, which count the states the replay keeps. `action_props` when the run
/// checks the `PROPERTY`'s `[][A]_v` conjuncts, which the replay checks on every step
pub(crate) fn replay_at<P: Spec>(code: u32, deadlock: bool, action_props: bool) -> (crate::check_order::ReplaySeen, Option<crate::progress::Stop>) {
    use crate::check_order::ReplaySeen;
    if writes_registers::<P>() {
        return (ReplaySeen::Unknown("the model writes TLC's registers or draws as it searches, so warpspec cannot search it again from Init to replay the step"), None);
    }
    match from_init_quietly::<P, _>(|| recount_from_init::<P>(deadlock, action_props)) {
        StopReplay::Found(LevelStop { stop: SafetyStop::Invariant(c), at, replay: Some(r) }) if c == code => (r, Some(at)),
        StopReplay::TooLarge => (ReplaySeen::Unknown("the state it replays is past the one-worker search's limit"), None),
        StopReplay::Found(_) | StopReplay::NoFailure => (ReplaySeen::Unknown("a one-worker search in TLC's order does not stop where the run did"), None),
    }
}

/// [`recount_from_init`] once its effects are off, setting TLCGet("level") as the search does
fn recount_from_init<P: Spec>(deadlock: bool, action_props: bool) -> StopReplay {
    let mut seen = std::collections::HashSet::new();
    let mut cur = Vec::new();
    crate::rt::set_level(0);
    let init = P::init();
    // Init's states in TLC's order, doing what Init wrote before each as TLC did; a pruned one
    // that fails a check is the failure `first_failure` stops at first
    for (_, item) in crate::init_order::replay::<P>(warpspec_abi::check_order::CheckMode::Bfs) {
        let crate::init_order::Item::Kept(i) = item else { continue };
        let s = &init[i];
        if seen.insert(P::fp(s)) {
            if P::invariants_hold(s) != 0 {
                return StopReplay::NoFailure;
            }
            cur.push(*s);
        }
    }
    // the levels read the registers Init left once its states were checked
    crate::rt::start_rest();
    let (mut depth, mut generated) = (0, P::meta().init_generated);
    while !cur.is_empty() {
        if seen.len() as u64 > RECOUNT_STATES {
            return StopReplay::TooLarge;
        }
        depth += 1;
        crate::rt::set_level(depth);
        let start = (depth, generated, seen.len() as u64);
        match run_level::<P>(&cur, cur.len() as u64, start, &|fp| !seen.contains(&fp), true, deadlock, action_props) {
            LevelRun::Stopped(s) => return StopReplay::Found(s),
            LevelRun::Done { next, generated: g } => {
                generated += g;
                seen.extend(next.iter().map(P::fp));
                cur = next;
            }
        }
    }
    StopReplay::NoFailure
}

/// Whether and how a run that stops on the spec looks for its counterexample
#[derive(clap::Args, Clone, Copy)]
pub struct TraceArgs {
    /// Print the shortest counterexample trace when an invariant fails, a state deadlocks or
    /// computing a successor overflows (the default): the model is explored again on the CPU,
    /// up to the failing depth
    #[arg(long, overrides_with = "no_trace")]
    pub trace: bool,
    /// Print no counterexample trace
    #[arg(long, overrides_with = "trace")]
    pub no_trace: bool,
    /// The most states the trace search may keep
    #[arg(long, default_value_t = 1 << 26)]
    pub trace_limit: u64,
    /// TLC's `-maxSetSize`, the most successors one action may generate as TLC rebuilds a
    /// trace step (its `StateVec` cap)
    #[arg(long, default_value_t = TLC_MAX_SET_SIZE, value_parser = clap::value_parser!(u64).range(1..))]
    pub max_set_size: u64,
    /// A postcondition or trace dump observes the worker counterexample
    #[arg(long)]
    pub counterexample: bool,
}

/// TLC's default `-maxSetSize`
pub const TLC_MAX_SET_SIZE: u64 = 1_000_000;

/// Whether a stop on a failed invariant must explore again for the first failure TLC meets:
/// a level reports the lowest code it saw, which is TLC's first only where the model fails
/// with one code and no pruned state is checked
pub(crate) fn settles_first_failure<P: Spec>(checks: trace::PrunedChecks) -> bool {
    warpspec_abi::check_order::invariant_needs_order(P::meta().inv_one_code, checks == trace::PrunedChecks::Checked && P::meta().pruned_checks)
}

/// What the trace step needs to place TLC's replay where an invariant raised on a kept
/// successor: whether the run checks deadlock and the `PROPERTY`'s `[][A]_v` conjuncts
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct ReplayArgs {
    pub storage: warpspec_abi::trace_recovery::StorageMode,
    pub deadlock: bool,
    pub action_props: bool,
}

impl ReplayArgs {
    /// The run's, from its arguments
    pub(crate) fn of<P: Spec>(args: &GenArgs) -> Self {
        Self { storage: warpspec_abi::trace_recovery::StorageMode::Exact, deadlock: args.deadlock::<P>(), action_props: !args.skip_liveness && P::meta().live.on && !P::meta().live.action.is_empty() }
    }
}

/// `res` with a counterexample trace attached when the run stopped on the spec
pub(crate) fn traced<P: Spec>(
    res: Result<Value>,
    t: TraceArgs,
    checks: trace::PrunedChecks,
    threads: usize,
    replay: ReplayArgs,
) -> Result<Value> {
    let e = match res {
        Err(e) if e.is::<Stopped>() => e,
        other => return other,
    };
    // the search has stopped, and what follows only explains how: no progress report shows it
    // running while its states are explored again
    crate::progress::pause();
    let mut stop = e.downcast::<Stopped>()?;
    // an overflow beside an invariant leaves the first failure unsettled. The CLI must
    // widen or stop before a trace can be attributed to that invariant
    if stop.other & ERR_ENCODING != 0 {
        return Err(Report::new(stop));
    }
    // the level reports the lowest invariant code it saw, not where it was raised; TLC
    // stops at the first state in its order that fails any invariant, which decides the
    // invariant, how TLC reports it and its exit code
    // a failure Init's ordered walk found is already TLC's first ([`check_init`])
    let mut settled_path = None;
    if stop.init_item.is_none() && matches!(stop.cause, Cause::Invariant { .. }) {
        let settled = if settles_first_failure::<P>(checks) {
            // the path to the failure is kept as it is settled, so no third search finds it
            let limit = (!t.no_trace).then_some(t.trace_limit);
            exploring_again::<P, _>(threads, |threads| trace::first_inv_event::<P>(checks, threads, limit))?
        } else {
            None
        };
        match settled {
            Some(trace::Settled { first, path }) => {
                let code = first.code();
                stop.cause = Cause::Invariant { code, failure: parse_inv_failure::<P>(code)? };
                (stop.raised_on, stop.pruned_state) = match first {
                    trace::FirstInv::Initial(_) => (RaisedOn::Initial, None),
                    trace::FirstInv::Kept(_) => (RaisedOn::Kept, None),
                    trace::FirstInv::Pruned { code, parent, level } => {
                        (RaisedOn::Pruned, after_init::<P, _>(|| trace::pruned_state_tla::<P>(&parent, code, level)))
                    }
                };
                settled_path = path;
            }
            // one failure code, on a kept successor: the search's own is TLC's first; or the
            // search found a failure the search in TLC's order never meets, as where several
            // workers keep other states of a VIEW: its own stands
            None if stop.raised_on == RaisedOn::Unknown => stop.raised_on = RaisedOn::Kept,
            None => {}
        }
    }
    // TLC expands the state again where an invariant raised on a kept successor, and the
    // first error that replay throws gives the exit; a breadth-first stop no one-worker search
    // placed is placed now, with TLC's totals there, which count the states the replay keeps.
    // Where its liveness step on the state raised first there is no replay, and the totals
    // stand at the stop
    if stop.raised_on == RaisedOn::Kept
        && stop.keep_call_stack == crate::check_order::KeepCallStack::Kept
        && let Cause::Invariant { code, failure: InvFailure::EvalError(_) } = stop.cause
        && !matches!(&stop.replay, Some((c, _)) if *c == code)
    {
        let (seen, at) = exploring_again::<P, _>(threads, |_| replay_at::<P>(code, replay.deadlock, replay.action_props));
        if let Some(at) = at {
            crate::progress::stopped(Some(at));
            if crate::progress::stop_placed() {
                stop.cutoff = None;
                // totals the diagnostics took at the stop came before the replay kept its states
                if let Some(summary) = stop.summary.as_mut()
                    && matches!(warpspec_abi::wire::cutoff(summary), Ok(Some(Ok(_))))
                    && let Some(placed) = crate::progress::last_level()
                {
                    summary["stopped_bfs"] = placed;
                }
            }
        }
        stop.replay = Some((code, seen));
    }
    let inv = match stop.cause {
        Cause::Invariant { failure, .. } => Some(failure),
        Cause::Deadlock | Cause::Overflow => None,
    };
    {
        use warpspec_abi::trace_recovery::TraceEmission;
        let budget = trace::recovery_limit::<P>(t.trace_limit);
        let limit = if t.no_trace { budget } else { t.trace_limit };
        let found = if let Some(path) = settled_path {
            path
        } else if let Some(item) = stop.init_item
            && matches!(stop.cause, Cause::Invariant { .. })
        {
            Ok(match item {
                crate::init_order::Item::Kept(i) => trace::Path {
                    target: stop.cause.target_for(stop.raised_on),
                    states: vec![P::init()[i]],
                    slots: Vec::new(),
                    end: Some(0),
                    expansion: ExpandFrom::default(),
                    pruned: None,
                    recover: Vec::new(),
                },
                crate::init_order::Item::Pruned(j) => trace::pruned_init(stop.cause.target_for(stop.raised_on), j),
            })
        } else {
            exploring_again::<P, _>(threads, |threads| {
                trace::reconstruct::<P>(stop.cause.target_for(stop.raised_on), checks, threads, limit)
            })
        };
        let retry =
            found.as_ref().is_err_and(|e| matches!(e.downcast_ref::<trace::SearchFailure>(), Some(trace::SearchFailure::Limit(_))));
        let evidence = if retry && limit < budget {
            exploring_again::<P, _>(threads, |n| {
                trace::reconstruct::<P>(stop.cause.target_for(stop.raised_on), checks, n, budget)
            })
        } else {
            found
        };
        match evidence {
            Ok(p) => {
                if let (Cause::Overflow, true, Some(last)) = (&stop.cause, replay.deadlock, p.states.last()) {
                    stop.then_deadlocked = p.expansion.again(|| trace::raised_before_any_successor::<P>(last, p.states.len()));
                }
                let emission = trace::bfs_emission::<P>(&p, inv, t, checks, &mut stop, replay.storage, retry || t.trace_limit == 0);
                if t.counterexample && writes_registers::<P>() && !matches!(emission, TraceEmission::StopUnresolved(_)) {
                    stop.recovery_regs = Some(crate::rt::snapshot());
                }
                match emission {
                    TraceEmission::StopUnresolved(reason) => return Err(crate::HostStop::unresolved_recovery(reason).into()),
                    TraceEmission::Suppressed => {}
                    TraceEmission::LimitNotice => {
                        eprintln!("no counterexample trace: the trace search passed --trace-limit ({})", t.trace_limit)
                    }
                    TraceEmission::Print { .. } => stop.trace = Some(trace::render::<P>(&p, inv, checks).map_err(trace::unsupported)?),
                }
            }
            Err(e) => {
                return Err(trace::unsupported(e).into());
            }
        }
    }
    // the exit code tells a false Assert and an evaluation error from an overflow, so a run
    // without the trace that names one still finds how it failed, and whether Next raised
    // before generating any successor (which runs the POSTCONDITIONs with deadlock checking)
    if stop.rendered().is_none() && matches!(stop.cause, Cause::Overflow) {
        let (fault, then_deadlocked) = exploring_again::<P, _>(threads, |threads| {
            trace::overflow_stop::<P>(threads, checks, replay.deadlock)
        });
        stop.fault = fault;
        stop.then_deadlocked |= then_deadlocked;
    }

    Err(Report::new(stop))
}
