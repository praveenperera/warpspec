//! Depth-first iterative deepening for generated models, TLC's `-dfid N`
//!
//! The search keeps one mark per fingerprint: the depth the state was found at, the last
//! iteration that expanded it, and whether everything below it is known. Iteration `k`
//! (`1..N`) walks depth first from each initial state, following a step only into a state
//! marked one deeper than where it stands, and so only along shortest paths, expanding the
//! states above depth `k`. Expanding a state checks Next's successors: each new one is
//! marked one deeper and checked against the invariants, and a state with no successor is a
//! deadlock. Iteration `k` therefore finds exactly the states at depth `k`, as iteration `k - 1`
//! found every state above it, and a run to `N` finds the states a breadth-first search finds
//! within `N - 1` steps of Init. This is TLC's rule: its `FPIntSet` level is the iteration that
//! found a state, and its worker revisits a state only from a stack position below that level
//!
//! A state is expanded at most once an iteration. Once every successor of a state is done when
//! it is expanded, the state is done too and no later iteration enters it, as TLC's DONE mark
//! does. TLC takes initial states and successors in a random order, which changes how many
//! states it generates when some get done (not which states it finds or whether it fails);
//! this search takes them in the order Init lists them and Next emits them, so its counts and
//! traces are the same from run to run
//!
//! When a successor fails an invariant, a state deadlocks or expanding it overflows, the stack
//! holds the path from an initial state, which is a shortest one: that is the counterexample,
//! with no second search
//!
//! TLC's worker computes Next one action at a time (`ITool.getNextStates(Action, TLCState)`)
//! and checks an action's successors only once it has all of them, so an error computing a
//! successor beats a failed check on an earlier successor of the same action, while this
//! search checks the successors in the order Next emits them. If a constraint or VIEW stops
//! the compiled walk, the unbuilt part of that action may still raise in Next. The search
//! cannot report a failed check in that action. Action IDs identify the last
//! slot TLC counts before a violation. Older models can only distinguish different names,
//! so the search stops when two slots of the same name leave the order unknown.
//! Where an invariant raised and a deeper level is left, TLC expands the state
//! again and the first check that fails there gives the exit ([`ReplayRule::Recorded`],
//! [`Search::replay`])
//!
//! [`ReplayRule::Recorded`]: warpspec_abi::check_order::ReplayRule::Recorded

use std::collections::hash_map::Entry;
use std::time::Instant;

use color_eyre::eyre::{Report, Result};
use serde_json::{Value, json};

use crate::{HostStop, Totals};
use crate::check_order::{
    Beside, DfidInitStop, PrunedCheck, REPLAY_OVERFLOW, ReplayCheck, ReplaySeen, ViolatedCheck,
    check_pre_init_eval, deadlock_on_expansion, overflow_beats_invariant, walk_init_dfid,
};
use crate::generated::{Cause, Failed, Fault, GenSink, InvFailure, OverflowAction, Raised, RaisedOn, Spec, Stage, Stopped, counted_build, parse_inv_failure, summary};
use crate::trace::{self, ExpansionSlots, FpMap, FpSet, Target};

/// Map a fingerprint to its discovery number for the standalone driver
type Marks<K> = FpMap<K, usize>;

use warpspec_abi::dfid::Traversal;
use warpspec_abi::{TrapClass, TrapReason, decode_inv_code};

/// Translate ordered row evidence into discoveries for the shared traversal
pub(crate) struct Iterations {
    walk: Traversal<()>,
    roots: Vec<()>,
    initial: warpspec_abi::search_counts::InitBatch,
    counts: warpspec_abi::search_counts::DfidCounts,
}

impl Iterations {
    pub(crate) fn begin(bound: std::num::NonZeroU64, roots: usize, generated: u64) -> Result<Self> {
        use warpspec_abi::search_counts::InitBatch;
        let initial = InitBatch { size: generated, inserted: roots as u64 };
        let counts = initial.close()
            .ok_or_else(|| color_eyre::eyre::eyre!("invalid initial vector"))?;
        let mut walk = Traversal::new(bound.get());
        for _ in 0..roots {
            walk.discover();
        }
        Ok(Self { walk, roots: vec![(); roots], initial, counts })
    }

    pub(crate) fn next(&mut self) -> Option<(usize, warpspec_abi::wire::claim::Visit)> {
        let (id, ()) = self.walk.next(&self.roots)?;
        Some((id, warpspec_abi::wire::claim::Visit::Iteration {
            depth: (self.walk.path().len() as u64).try_into().expect("entered a state"),
            limit: (self.walk.iteration() + 1).try_into().expect("limits start at two"),
            unchecked: 0,
        }))
    }

    pub(crate) fn level_start(&self) -> usize {
        self.walk.level_start()
    }

    /// The counts so far, as a progress report shows them
    pub(crate) fn progress(&self) -> crate::progress::Snapshot {
        crate::progress::Snapshot::Dfid {
            depth: self.walk.iteration() + 1,
            generated: self.counts.generated,
            distinct: self.counts.distinct,
            init: self.initial.inserted,
        }
    }

    pub(crate) fn expanded(&mut self, parent: usize, row: &warpspec_abi::wire::claim::Expansion) -> Result<()> {
        use warpspec_abi::wire::claim::Admission;
        let before = self.walk.discoveries();
        for e in &row.emissions {
            let id = match &e.candidate.admission {
                Admission::New => self.walk.discover(),
                Admission::Seen { discovery } => usize::try_from(*discovery)?,
                Admission::Pruned => continue,
                Admission::Visited | Admission::BeforeInsertion => {
                    color_eyre::eyre::bail!("unfinished depth-first row")
                }
            };
            self.walk.successor(id, ());
        }
        self.walk.expanded(parent);
        let added = self.walk.discoveries() - before;
        self.counts = self.counts.credit(row.emissions.len() as u64, added as u64)
            .ok_or_else(|| color_eyre::eyre::eyre!("depth-first count overflow"))?;
        Ok(())
    }

    pub(crate) fn finish(self) -> warpspec_abi::wire::claim::DfidExit {
        use warpspec_abi::wire::claim::{Completion, DfidExit};
        DfidExit::Finished {
            bound: self.walk.bound().try_into().expect("a nonzero request bound"),
            counts: self.counts,
            initial: self.initial,
            depth: self.walk.iteration() + u64::from(!self.walk.exhausted()),
            completion: if self.walk.exhausted() { Completion::Exhausted } else { Completion::BoundReached },
        }
    }
}

/// Collects one expansion's successors and counts
struct Collect<St> {
    out: Vec<St>,
    gen_all: u64,
    gen_in: u64,
    overflow: bool,
    /// How many kept successors Next emitted before the first that overflowed
    overflow_at: Option<usize>,
    /// How many successors, kept or pruned, Next generated before the first that overflowed
    gen_before_overflow: u64,
    /// The codes of the checks pruned successors fail, each with the number of kept
    /// successors Next emitted before it, so they keep Next's order
    pruned: Vec<(usize, u32)>,
    /// How many successors failed to compute or left the encoding
    overflows: u32,
}

impl<St> Collect<St> {
    fn new() -> Self {
        Self { out: Vec::new(), gen_all: 0, gen_in: 0, overflow: false, overflow_at: None, gen_before_overflow: 0, pruned: Vec::new(), overflows: 0 }
    }

    fn clear(&mut self) {
        self.out.clear();
        (self.gen_all, self.gen_in, self.overflow, self.overflow_at, self.gen_before_overflow, self.overflows) = (0, 0, false, None, 0, 0);
        self.pruned.clear();
    }
}

impl<St: Copy> GenSink<St> for Collect<St> {

    fn generated(&mut self) {
        self.gen_all += 1;
    }

    fn emit(&mut self, s: &St) {
        self.gen_in += 1;
        self.out.push(*s);
    }

    fn overflow(&mut self) {
        self.overflow = true;
        self.overflows = self.overflows.saturating_add(1);
        if self.overflow_at.is_none() {
            self.overflow_at = Some(self.out.len());
            // `generated` already counted the successor that failed
            self.gen_before_overflow = self.gen_all.saturating_sub(1);
        }
    }

    fn pruned(&mut self, code: u32) {
        self.pruned.push((self.out.len(), code));
    }
}

/// Why the search stopped early
enum Failure<St> {
    /// The last state of the path fails the invariant with this `invariants_hold` code;
    /// `beside` says whether a successor Next emitted before it overflowed, which may fail an
    /// invariant first in a wider layout, as a level's overflow beside its failed invariant may.
    /// For an error, what TLC's replay of the state before it met, where TLC replays it
    Invariant { code: u32, states: Vec<St>, beside: Beside, replay: Option<ReplaySeen> },
    /// A successor CONSTRAINT or ACTION_CONSTRAINT prunes from the last state of the path
    /// fails the invariant with this code, which TLC checks on it all the same; `beside` and
    /// `replay` as for `Invariant`
    PrunedInvariant { code: u32, states: Vec<St>, beside: Beside, replay: Option<ReplaySeen> },
    /// The initial state at this index of `SpecMeta::init_pruned` fails the invariant with this code
    PrunedInit(u32, usize),
    /// The last state of the path has no successor
    Deadlock(Vec<St>),
    /// Expanding the path's last state left the state encoding or raised an error
    Encoding(Vec<St>),
    /// A host stop without a search answer
    Stop(Report),
    /// The search cannot tell which failure TLC meets first expanding the path's last state
    Unsettled(&'static str),
}

/// The counts TLC reports when it stops on an error computing a successor: its depth-first
/// worker computes Next one action at a time, counting each action's successors and
/// checking them before it computes the next. The successors Next emitted before the failing
/// one stand for those earlier actions' successors. When a deeper level is left to run, TLC
/// computes the failing state's actions again to print the call stack, counting their
/// successors a second time (see [`Replay`])
struct AtFault {
    tot: Totals,
    widths: Vec<u64>,
}

/// Whether TLC computes the failing state's actions a second time, with `CallStackTool`, after
/// an error computing a successor. `DFIDModelChecker.run` does that at the top of the next
/// level's turn of its loop, so only when the level that failed, `k + 1` for iteration `k`, is
/// below `-dfid`; the last level ends the loop with no replay
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Replay {
    /// The failing level is the last, so the earlier actions' successors count once
    No,
    /// A deeper level is left, so they count twice
    CallStack,
}

impl Replay {
    /// TLC's replay of an error in iteration `k` of a run to `max_depth`
    fn of(k: u32, max_depth: u32) -> Self {
        if k.saturating_add(1) < max_depth { Self::CallStack } else { Self::No }
    }

    /// How many times TLC counts the successors computed before the error
    fn passes(self) -> u64 {
        match self {
            Self::No => 1,
            Self::CallStack => 2,
        }
    }
}

/// A failed check of one expansion, by where Next emitted its successor
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Met {
    /// The kept successor at this index of the expansion's successors
    Kept(usize),
    /// The pruned successor at this index of the failures the expansion reported
    Pruned(usize),
}

/// Where DFID stopped building actions during a pass over one state
#[derive(Clone, Copy)]
enum Boundary {
    Complete,
    Checked(Met),
    NextFailed,
}

/// Where a failed check falls in TLC's order of an expansion
enum Order {
    /// It is TLC's, with what TLC's replay met where it raised an error
    Stands(Option<ReplaySeen>),
    /// A later build blocks the check: TLC computes all of an action's successors before
    /// checking any of them, and a trap may leave that computation incomplete
    NextFirst,
    /// Which of the two TLC meets first is unknown, for the reason given
    Unknown(&'static str),
}

/// What comes first after an event of an expansion among the successors Next failed to
/// compute and the pruned ones a slot cut short
enum NextAfter {
    /// None comes after it
    Nothing,
    /// The first left warpspec's encoding, which TLC computes, and none follows
    Limit,
    /// The first slot that stopped the walk, and when it stopped
    BlocksAction { slot: u32, failure: ActionFailure },
    /// It is unknown, for the reason given
    Unknown(&'static str),
}

/// What a stopped slot establishes about TLC's getNextStates
enum ActionFailure {
    /// Next itself stopped before the action's checks
    Next(Fault),
    /// A check on a generated state can hide an error building a later state
    Incomplete,
}

/// Why the order is unknown where an error computing a successor follows a failed check in
/// another slot TLC gives the same name
const SAME_NAME: &str = "an error computing a successor follows a failed check of an earlier successor in a slot of the same name, and TLC, which computes all of an action's successors before it checks any under -dfid, meets the error first only where both are in one of its actions, which the model does not say";

/// Why the order is unknown where the model cannot name the slots of an expansion
const UNNAMED: &str = "an error computing a successor follows a failed check of an earlier successor, and the model cannot name their slots, which tell whether TLC, which computes all of an action's successors before it checks any under -dfid, meets the error first";

/// Why the order is unknown where an error computing a successor and a pruned successor fail
/// at the same place
const TIED: &str = "an error computing a successor and a failed check of a pruned successor come at the same place among the successors, and the model does not say which TLC meets first";

/// Why the order is unknown where more successors fail to compute past one left the encoding
const PAST_LIMIT: &str = "a successor left warpspec's state encoding after a failed check, and another failed to compute after it, which TLC meets first where it is in the failed check's action";

/// Why a check cannot stand when a later successor check cut the same action short
const INCOMPLETE_ACTION: &str = "incomplete depth-first action vector";

/// Why TLC's replay is unknown where the model writes TLC's registers
const REGISTERS: &str = "the model writes TLC's registers, which TLC's replay of the step reads as the search left them";

/// The name of the invariant check code `code` names
fn inv_name<P: Spec>(code: u32) -> Option<&'static str> {
    let decoded = warpspec_abi::decode_inv_code(code)?;
    P::meta().invariant_names.get(decoded.index).copied()
}

/// One expansion as the search collected it, and its slots once a second expansion named them
struct Expansion<'a, P: Spec> {
    s: &'a P::St,
    /// TLC's level of `s`
    level: u64,
    out: &'a [P::St],
    pruned: &'a [(usize, u32)],
    /// How many kept successors Next emitted before the first it failed to compute
    next_at: Option<usize>,
    /// How many successors Next failed to compute
    overflows: u32,
    slots: Option<Option<ExpansionSlots<P::St>>>,
    replay_end: Boundary,
}

impl<P: Spec> Expansion<'_, P> {
    /// Where `met` falls among the expansion's events: kept successor `i` after the pruned
    /// ones and the failure Next reported with `i` kept successors before them
    fn key(&self, met: Met) -> (usize, u8, usize) {
        match met {
            Met::Kept(i) => (i, 1, 0),
            Met::Pruned(m) => (self.pruned[m].0, 0, m),
        }
    }

    fn slots(&mut self) -> Option<&ExpansionSlots<P::St>> {
        if self.slots.is_none() {
            let named = trace::expansion_slots::<P>(self.s, self.level);
            // the search's own level, which the checks after this one read
            crate::rt::set_thread_level(Some(self.level));
            self.slots = Some(named);
        }
        self.slots.as_ref().and_then(Option::as_ref)
    }

    /// The slot that built `met`'s successor, where a second expansion names the same one
    fn slot(&mut self, met: Met) -> Option<u32> {
        let (out, pruned) = (self.out, self.pruned);
        let stopped_at_end = self.next_at == Some(out.len());
        let slots = self.slots()?;
        match met {
            Met::Kept(i) => {
                // the trace can continue into later slots after the search stopped at the
                // first overflow. Only the common prefix can name a state before that stop
                if !stopped_at_end && slots.kept.len() != out.len() {
                    return None;
                }
                let same = slots.kept.get(..out.len())?.iter().zip(out).all(|((_, a), b)| a.as_ref() == b.as_ref());
                same.then(|| slots.kept[i].0)
            }
            Met::Pruned(m) => {
                let same = slots.pruned.len() == pruned.len() && slots.pruned.iter().zip(pruned).all(|((_, a), (_, b))| a == b);
                same.then(|| slots.pruned[m].0)
            }
        }
    }

    /// The first error computing a successor, or pruned one cut short, after `met`, where
    /// none comes before it
    fn next_after(&mut self, met: Met) -> NextAfter {
        let key = self.key(met);
        // the first failure Next reported comes before kept successor `a`, beside the pruned
        // ones reported with as many kept before them
        let own = match self.next_at {
            Some(a) if a > key.0 => Some(a),
            Some(a) if a == key.0 && key.1 == 0 => return NextAfter::Unknown(TIED),
            _ => None,
        };
        let cut: Vec<(usize, u8, usize)> = (0..self.pruned.len())
            .filter(|&m| PrunedCheck::parse(self.pruned[m].1) == PrunedCheck::Truncated)
            .map(|m| self.key(Met::Pruned(m)))
            .filter(|c| *c > key)
            .collect();
        let after = cut.len() as u64 + own.map_or(0, |_| u64::from(self.overflows));
        let own_first = match (own, cut.first()) {
            (None, None) => return NextAfter::Nothing,
            (Some(_), None) => true,
            (None, Some(_)) => false,
            (Some(a), Some(c)) if a == c.0 => return NextAfter::Unknown(TIED),
            (Some(a), Some(c)) => a < c.0,
        };
        let limit = if after > 1 { NextAfter::Unknown(PAST_LIMIT) } else { NextAfter::Limit };
        if !own_first {
            return limit;
        }
        match self.action_failure() {
            Some((slot, failure)) => NextAfter::BlocksAction { slot, failure },
            None => NextAfter::Unknown(UNNAMED),
        }
    }

    /// DFIDModelChecker.doNext builds the whole action before checking each state, its
    /// constraints and its fingerprint. The compiled walk stops even on the first such check
    fn action_failure(&mut self) -> Option<(u32, ActionFailure)> {
        let action = self.slots()?.overflow?;
        let OverflowAction::Slot { slot, fault, stage, site } = action else { return None };
        let failure = match stage {
            Stage::Constraint | Stage::ActionConstraint => ActionFailure::Incomplete,
            // VIEW errors use Next with a generated site. A trap has no site to distinguish
            // a VIEW trap from a trap building the successor
            Stage::Next if counted_build(Some(action))
                || (P::meta().view && site.is_none() && fault.is_non_tlc_stop()) => ActionFailure::Incomplete,
            Stage::Next => ActionFailure::Next(fault),
        };
        Some((slot, failure))
    }

    /// Older models name slots but cannot distinguish actions with the same name
    fn same_action(&mut self, met: Met, slot: u32) -> Result<bool, &'static str> {
        let first = self.slot(met).ok_or(UNNAMED)?;
        if first == slot {
            return Ok(true);
        }
        let meta = P::meta();
        if !meta.tlc_action_ids.is_empty() {
            return Ok(meta.action_key(first) == meta.action_key(slot));
        }
        match (meta.slot_names.get(first as usize), meta.slot_names.get(slot as usize)) {
            (Some(a), Some(b)) if a != b => Ok(false),
            _ => Err(SAME_NAME),
        }
    }

    /// Where failed check `met` falls in TLC's order, where nothing before it failed to
    /// compute
    fn order(&mut self, met: Met) -> Order {
        match self.next_after(met) {
            NextAfter::Nothing | NextAfter::Limit => Order::Stands(None),
            NextAfter::Unknown(why) => Order::Unknown(why),
            NextAfter::BlocksAction { slot, failure } => match (self.same_action(met, slot), failure) {
                (Ok(false), _) => Order::Stands(None),
                (_, ActionFailure::Incomplete) => Order::Unknown(INCOMPLETE_ACTION),
                (Err(why), ActionFailure::Next(fault)) if !fault.is_non_tlc_stop() => Order::Unknown(why),
                (_, ActionFailure::Next(_)) => Order::NextFirst,
            },
        }
    }

    /// What TLC's replay meets where failed check `met` ends it with `outcome`: that, unless an
    /// error computing a later successor of the same action comes first
    fn ended(&mut self, met: Met, outcome: ReplaySeen) -> ReplaySeen {
        self.replay_end = Boundary::Checked(met);
        match self.order(met) {
            Order::Stands(_) => outcome,
            Order::NextFirst => self.next_raised(),
            Order::Unknown(why) => ReplaySeen::Unknown(why),
        }
    }

    /// TLC's replay meeting the error Next raised computing a successor, which it records as
    /// EC 1000, whatever its class
    fn next_raised(&mut self) -> ReplaySeen {
        let fault = match self.action_failure() {
            Some((_, ActionFailure::Next(fault))) => fault,
            Some((_, ActionFailure::Incomplete)) => return ReplaySeen::Unknown(INCOMPLETE_ACTION),
            None => return ReplaySeen::Unknown(UNNAMED),
        };
        self.replay_end = Boundary::NextFailed;
        match Raised::of(Some(fault)) {
            Some(raised) => ReplaySeen::Raised { check: ReplayCheck::Next, kind: Some(raised.kind()), name: None, state: None },
            None => replay_trap(fault.trap_reason()),
        }
    }

    /// Generated, kept and checked counts. TLC builds an action in full before checking
    /// any member, and discards the entire action if getNextStates throws
    fn counts(&mut self, end: Boundary, sink: &Collect<P::St>) -> Result<(u64, u64, usize), &'static str> {
        let ids = P::meta().tlc_action_ids;
        let (limit, checked) = match end {
            Boundary::Complete => return Ok((sink.gen_all, sink.gen_in, self.out.len())),
            Boundary::Checked(met) => {
                let checked = match met {
                    Met::Kept(j) => j + 1,
                    Met::Pruned(m) => self.pruned[m].0,
                };
                if ids.is_empty() || P::meta().single_action() {
                    return Ok((sink.gen_all, sink.gen_in, checked));
                }
                let id = ids[self.slot(met).ok_or(UNNAMED)? as usize];
                if Some(&id) == ids.last() {
                    return Ok((sink.gen_all, sink.gen_in, checked));
                }
                (Some(id), checked)
            }
            Boundary::NextFailed => {
                let Some(OverflowAction::Slot { slot, .. }) = self.slots().and_then(|x| x.overflow) else {
                    return Err(UNNAMED);
                };
                let id = ids.get(slot as usize).ok_or(UNNAMED)?;
                (id.checked_sub(1), self.out.len())
            }
        };
        let slots = self.slots().ok_or(UNNAMED)?;
        // successful pruned checks leave no slot in the trace
        if sink.gen_all != sink.gen_in + slots.pruned.len() as u64 + u64::from(sink.overflows) {
            return Err("the model cannot place every pruned successor in TLC's action order");
        }
        let reached = |k: u32| Some(ids[k as usize]) <= limit;
        let kept = slots.kept.iter().filter(|(k, _)| reached(*k)).count();
        let pruned = slots.pruned.iter().filter(|(k, _)| reached(*k)).count();
        Ok(((kept + pruned) as u64, kept as u64, checked.min(kept)))
    }

    /// What TLC's replay of `s` meets past kept successor `j`, whose invariant raised, against
    /// the fingerprints `marks` the search holds: TLC finds every successor up to `j` seen,
    /// computes the rest action by action and checks each it has not seen, a pruned one every
    /// time, until a check fails or Next raises (`DFIDModelChecker.doNext` with `done` clear)
    fn replay(&mut self, j: usize, marks: &Marks<P::Fp>) -> ReplaySeen {
        if crate::generated::writes_registers::<P>() {
            return ReplaySeen::Unknown(REGISTERS);
        }
        let was = crate::rt::mute(crate::rt::Mute::All);
        let met = self.replay_past(j, marks);
        crate::rt::mute(was);
        met
    }

    fn replay_past(&mut self, j: usize, marks: &Marks<P::Fp>) -> ReplaySeen {
        let n = self.out.len();
        let mut fresh: FpSet<P::Fp> = FpSet::default();
        for p in (j + 1)..=n {
            let here: Vec<usize> = (0..self.pruned.len()).filter(|&m| self.pruned[m].0 == p).collect();
            if self.next_at == Some(p) {
                if !here.is_empty() {
                    return ReplaySeen::Unknown(TIED);
                }
                return self.next_raised();
            }
            for m in here {
                let outcome = match PrunedCheck::parse(self.pruned[m].1) {
                    PrunedCheck::Invariant { code, .. } => replay_invariant::<P>(code, ReplayCheck::PrunedInvariant),
                    PrunedCheck::Truncated => return ReplaySeen::Unknown(REPLAY_OVERFLOW),
                    // the search checks no `[][A]_v` conjunct under -dfid
                    PrunedCheck::Property { .. } => continue,
                };
                return self.ended(Met::Pruned(m), outcome);
            }
            let Some(t) = self.out.get(p) else {
                break;
            };
            let fp = P::fp(t);
            if marks.contains_key(&fp) || !fresh.insert(fp) {
                continue;
            }
            let code = P::invariants_hold(t);
            if code == 0 {
                continue;
            }
            let outcome = replay_invariant::<P>(code, ReplayCheck::Invariant);
            return self.ended(Met::Kept(p), outcome);
        }
        ReplaySeen::Quiet
    }
}

fn replay_trap(trap: Option<TrapReason>) -> ReplaySeen {
    ReplaySeen::Unknown(trap.filter(|trap| !trap.is_encoding_limit())
        .map_or(REPLAY_OVERFLOW, TrapReason::description))
}

fn replay_invariant<P: Spec>(code: u32, check: ReplayCheck) -> ReplaySeen {
    match parse_inv_failure::<P>(code) {
        Ok(InvFailure::Violated(_)) => ReplaySeen::Violated(ViolatedCheck::Invariant),
        Ok(InvFailure::EvalError(name)) => ReplaySeen::Raised { check, kind: None, name: Some(name), state: None },
        Ok(InvFailure::Overflow(_)) => replay_trap(decode_inv_code(code).and_then(|decoded| decoded.trap)),
        Err(_) => ReplaySeen::Unknown(REPLAY_OVERFLOW),
    }
}

struct Search<P: Spec> {
    inline: bool,
    /// TLC's `-dfid`, the most states a behavior the run explores has
    max_depth: u32,
    /// Whether a state with no successor stops the run
    deadlock: bool,
    marks: Marks<P::Fp>,
    tot: Totals,
    /// States found at each depth
    widths: Vec<u64>,
    walk: Traversal<P::St>,
    sink: Collect<P::St>,
    /// The counts where the expansion that failed met its first error computing a successor
    at_fault: Option<AtFault>,
}

impl<P: Spec> Search<P> {
    fn new(inline: bool, max_depth: u32, deadlock: bool) -> Self {
        Self {
            inline,
            max_depth,
            deadlock,
            marks: Marks::default(),
            tot: Totals::default(),
            widths: Vec::new(),
            walk: Traversal::new(u64::from(max_depth)),
            sink: Collect::new(),
            at_fault: None,
        }
    }

    fn discover(&mut self, fp: P::Fp) -> (usize, bool) {
        match self.marks.entry(fp) {
            Entry::Occupied(o) => (*o.get(), false),
            Entry::Vacant(v) => {
                let id = *v.insert(self.walk.discover());
                self.tot.distinct += 1;
                let d = self.walk.path().len();
                if self.widths.len() <= d {
                    self.widths.resize(d + 1, 0);
                }
                self.widths[d] += 1;
                (id, true)
            }
        }
    }

    fn path(&self, last: Option<P::St>) -> Vec<P::St> {
        self.walk.path().iter().copied().chain(last).collect()
    }

    fn expand(&mut self, s: P::St, id: usize, k: u32) -> Result<(), Failure<P::St>> {
        let depth = u32::try_from(self.walk.path().len() - 1).expect("within the requested depth");
        self.sink.clear();
        // TLC's level of `s`, which Init's states start at 1
        crate::rt::set_thread_level(Some(u64::from(depth) + 1));
        let n = P::successors(&s, self.inline, &mut self.sink);
        // the first successor Next failed to compute, before the pruned ones cut short join it
        let next_at = self.sink.overflow_at;
        let pruned = std::mem::take(&mut self.sink.pruned);
        let mut failed_pruned = None;
        for (i, &(at, code)) in pruned.iter().enumerate() {
            match PrunedCheck::parse(code) {
                PrunedCheck::Invariant { code: c, .. } if failed_pruned.is_none() => failed_pruned = Some((i, at, c)),
                PrunedCheck::Truncated => {
                    self.sink.overflow = true;
                    let first = self.sink.overflow_at.get_or_insert(at);
                    *first = (*first).min(at);
                }
                _ => {}
            }
        }
        self.sink.pruned = pruned;
        // the counts before this expansion, which TLC's stop on an error computing a successor
        // goes back to
        let before = (self.tot.gen_all, self.tot.gen_in);
        self.tot.gen_all += self.sink.gen_all;
        self.tot.gen_in += self.sink.gen_in;
        // an error evaluating Next outranks the deadlock it leaves, as in the breadth-first
        // search and TLC, and a successor that fails an invariant outranks the error
        if deadlock_on_expansion(n, self.deadlock, self.sink.overflow) {
            return Err(Failure::Deadlock(self.path(None)));
        }

        let out = std::mem::take(&mut self.sink.out);
        // the new successors at or past the first that failed to compute, which TLC never finds
        let mut new_past_fault = 0;
        for (j, t) in out.iter().enumerate() {
            // a pruned successor Next emitted before this one fails first
            // an overflow at the same place may come before the pruned successor, so it is
            // taken to: that only costs a wider rerun
            let overflow_at = self.sink.overflow_at;
            if let Some((i, at, code)) = failed_pruned
                && at <= j
            {
                let beside = Beside::of(overflow_at, at, true);
                let replay = match self.in_tlc_order(&s, depth, k, &out, next_at, Met::Pruned(i), code, beside) {
                    Order::Stands(replay) => replay,
                    Order::NextFirst => {
                        self.sink.out = out;
                        self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
                        return Err(Failure::Encoding(self.path(None)));
                    }
                    Order::Unknown(why) => return Err(Failure::Unsettled(why)),
                };
                self.sink.out = out;
                self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
                return Err(Failure::PrunedInvariant { code, states: self.path(None), beside, replay });
            }

            let tf = P::fp(t);
            let (child, new) = self.discover(tf);
            if new {
                if overflow_at.is_some_and(|a| j >= a) {
                    new_past_fault += 1;
                }
                let code = P::invariants_hold(t);
                if code != 0 {
                    let beside = Beside::of(overflow_at, j, false);
                    let replay = match self.in_tlc_order(&s, depth, k, &out, next_at, Met::Kept(j), code, beside) {
                        Order::Stands(replay) => replay,
                        Order::NextFirst => {
                            self.sink.out = out;
                            self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
                            return Err(Failure::Encoding(self.path(None)));
                        }
                        Order::Unknown(why) => return Err(Failure::Unsettled(why)),
                    };
                    self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
                    return Err(Failure::Invariant { code, states: self.path(Some(*t)), beside, replay });
                }
            }

            self.walk.successor(child, *t);
        }

        if let Some((i, at, code)) = failed_pruned {
            let beside = Beside::of(self.sink.overflow_at, at, true);
            let replay = match self.in_tlc_order(&s, depth, k, &out, next_at, Met::Pruned(i), code, beside) {
                Order::Stands(replay) => replay,
                Order::NextFirst => {
                    self.sink.out = out;
                    self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
                    return Err(Failure::Encoding(self.path(None)));
                }
                Order::Unknown(why) => return Err(Failure::Unsettled(why)),
            };
            self.sink.out = out;
            self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
            return Err(Failure::PrunedInvariant { code, states: self.path(None), beside, replay });
        }
        self.sink.out = out;

        if self.sink.overflow {
            self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
            // the state still heads the stack, so the path ends at it
            return Err(Failure::Encoding(self.path(None)));
        }

        self.walk.expanded(id);
        Ok(())
    }

    /// Places failure `met`, with check code `code`, of the expansion of `s` at `depth` in
    /// iteration `k` in TLC's order, where nothing Next emitted before it failed to compute
    /// (`beside` is [`Beside::No`]; otherwise [`settled`] places it): it stands unless an
    /// error computing a later successor of the same action comes first. For an invariant's
    /// error that stands, what TLC's replay of `s` meets, which it runs only where a deeper
    /// level is left ([`Replay::of`]); `next_at` is where Next first failed to compute
    #[allow(clippy::too_many_arguments, reason = "the expansion's parts the search holds apart")]
    fn in_tlc_order(&mut self, s: &P::St, depth: u32, k: u32, out: &[P::St], next_at: Option<usize>, met: Met, code: u32, beside: Beside) -> Order {
        if beside != Beside::No {
            return Order::Stands(None);
        }
        let mut x = Expansion::<P> { s, level: u64::from(depth) + 1, out, pruned: &self.sink.pruned, next_at, overflows: self.sink.overflows, slots: None, replay_end: Boundary::Complete };
        match x.order(met) {
            Order::Stands(_) => {}
            other => return other,
        }
        let raised = match parse_inv_failure::<P>(code) {
            Ok(InvFailure::Violated(_)) => false,
            Ok(InvFailure::EvalError(_)) => true,
            Ok(InvFailure::Overflow(_)) | Err(_) => return Order::Stands(None),
        };
        let (generated, kept, checked) = match x.counts(Boundary::Checked(met), &self.sink) {
            Ok(counts) => counts,
            Err(why) => return Order::Unknown(why),
        };
        self.tot.gen_all = self.tot.gen_all - self.sink.gen_all + generated;
        self.tot.gen_in = self.tot.gen_in - self.sink.gen_in + kept;
        if !raised {
            return Order::Stands(None);
        }
        if matches!(Replay::of(k, self.max_depth), Replay::No) {
            return Order::Stands(Some(ReplaySeen::Skipped));
        }
        let seen = match met {
            Met::Pruned(_) => {
                x.replay_end = Boundary::Checked(met);
                ReplaySeen::Raised { check: ReplayCheck::PrunedInvariant, kind: None, name: inv_name::<P>(code), state: None }
            }
            Met::Kept(j) => x.replay(j, &self.marks),
        };
        let (generated, kept, visited) = match x.counts(x.replay_end, &self.sink) {
            Ok(counts) => counts,
            Err(why) => return Order::Unknown(why),
        };
        self.tot.gen_all += generated;
        self.tot.gen_in += kept;
        for t in out.iter().take(visited).skip(checked) {
            self.discover(P::fp(t));
        }
        Order::Stands(Some(seen))
    }

    /// Records [`AtFault`] for the expansion of a state at `depth` that is failing, where it
    /// met an error computing a successor: the counts were `before` it, `new_past_fault` of
    /// the new successors it found came at or past that error, and `replay` says whether TLC
    /// counts the successors before it twice
    fn note_fault(&mut self, before: (u64, u64), depth: u32, new_past_fault: u64, replay: Replay) {
        let Some(kept) = self.sink.overflow_at else {
            return;
        };
        let mut widths = self.widths.clone();
        if let Some(w) = widths.get_mut(depth as usize + 1) {
            *w -= new_past_fault;
        }
        while widths.last() == Some(&0) {
            widths.pop();
        }
        let tot = Totals {
            gen_all: before.0.saturating_add(self.sink.gen_before_overflow.saturating_mul(replay.passes())),
            gen_in: before.1.saturating_add((kept as u64).saturating_mul(replay.passes())),
            distinct: self.tot.distinct - new_past_fault,
            ..self.tot.clone()
        };
        self.at_fault = Some(AtFault { tot, widths });
    }

    /// Reports the counts so far of iteration `k`, which explores behaviors of `k + 1` states
    fn progress(&self, k: u32) {
        let init = P::init().len() as u64;
        crate::progress::publish(crate::progress::Snapshot::Dfid { depth: u64::from(k) + 1, generated: self.tot.gen_all, distinct: self.tot.distinct, init });
    }

    fn run(&mut self) -> Result<(bool, u32), Failure<P::St>> {
        // Init's states the CONSTRAINT rejects still count as generated, as in TLC
        self.tot.gen_all += P::meta().init_generated;
        let mut gen_in = 0u64;
        let roots = walk_init_dfid::<P>(|fp| self.discover(fp).1, || gen_in += 1).map_err(|stop| {
            self.tot.gen_in += gen_in;
            match stop {
                DfidInitStop::Invariant { code, state } => Failure::Invariant { code, states: vec![state], beside: Beside::No, replay: None },
                DfidInitStop::PrunedInit { code, index } => Failure::PrunedInit(code, index),
                DfidInitStop::InitStop(e) => Failure::Stop(e),
            }
        })?;
        self.tot.gen_in += gen_in;
        self.tot.init = roots.len() as u64;

        let mut iteration = 0;
        let mut steps = 0u64;
        while let Some((id, state)) = self.walk.next(&roots) {
            let k = u32::try_from(self.walk.iteration()).expect("within the requested depth");
            if iteration != k || steps.is_multiple_of(1 << 16) {
                self.progress(k);
                iteration = k;
            }
            steps = steps.saturating_add(1);
            self.expand(state, id, k)?;
        }
        Ok((self.walk.exhausted(), iteration))
    }
}

/// Searches `P` by depth-first iterative deepening over behaviors of at most `max_depth`
/// states (TLC's `-dfid max_depth`) on one thread. A failed invariant, an overflow or, when
/// `deadlock`, a deadlock stops the run as `Stopped`, with its counterexample from the stack
/// unless `trace` is off
pub fn run<P: Spec>(inline: bool, max_depth: u32, trace: bool, deadlock: bool) -> Result<Value> {
    // TLC's depth-first search computes all of Init before it checks a state
    check_pre_init_eval::<P>()?;
    let start = Instant::now();
    let mut search = Search::<P>::new(inline, max_depth, deadlock);
    crate::rt::set_thread_level(Some(0));
    let run = search.run().map_err(|f| settled(f, |path| trace::behavior_fault::<P>(path, trace::PrunedChecks::Checked)));
    let secs = start.elapsed().as_secs_f64();
    // a stop on an error computing a successor reports what TLC had counted when it met it
    let (mut tot, widths) = match (&run, search.at_fault.take()) {
        (Err(Failure::Encoding(_)), Some(at)) => (at.tot, at.widths),
        _ => (search.tot, search.widths),
    };
    tot.depth = widths.len() as u64;
    tot.widest = widths.iter().copied().max().unwrap_or(0);
    let counted = |complete: bool, iterations: Option<u32>| {
        let mut out = summary::<P>("cpu-dfid", &tot, secs, json!({"threads": 1, "inline": inline, "iterations": iterations, "widths": widths}));
        out["dfid"] = json!({"max_depth": max_depth, "complete": complete, "deadlock": deadlock});
        out
    };
    match run {
        Ok((complete, iterations)) => Ok(counted(complete, Some(iterations))),
        Err(Failure::Stop(e)) => Err(e),
        // TLC counts the states its depth-first search found before the failure too
        Err(f) => Err(stop::<P>(f, trace, counted(false, None))),
    }
}

/// Settle a build failure before returning an encoding stop or an invariant that it precedes.
fn settled<St: Copy>(f: Failure<St>, built_fault: impl FnOnce(&[St]) -> Option<Failed>) -> Failure<St> {
    let (path, beside) = match &f {
        Failure::Encoding(states) => (&states[..], Beside::No),
        Failure::Invariant { states, beside: Beside::Before, .. } => (&states[..states.len() - 1], Beside::Before),
        Failure::PrunedInvariant { states, beside: b @ (Beside::Before | Beside::Tied), .. } => (&states[..], *b),
        _ => return f,
    };
    let fault = built_fault(path).map(|failed| failed.fault);
    let trap = fault.and_then(|fault| fault.trap_reason());
    if let Some(stop) = trap.and_then(trap_stop) {
        return Failure::Stop(stop.into());
    }
    if (beside != Beside::No && trap.is_some())
        || (beside == Beside::Before && overflow_beats_invariant(fault))
    {
        return Failure::Encoding(path.to_vec());
    }
    f
}

fn trap_stop(trap: TrapReason) -> Option<HostStop> {
    match trap.class() {
        TrapClass::Unsupported => Some(HostStop::unsupported(trap.description())),
        TrapClass::Unsettled => Some(HostStop::unsettled(trap.description())),
        TrapClass::Encoding => None,
    }
}

/// The error a failure, [`settled`], stops the run with, carrying what the run counted, its counterexample
/// rendered when `trace` is on
fn stop<P: Spec>(f: Failure<P::St>, trace: bool, counted: Value) -> Report {
    /// Where the trace ends
    enum End {
        /// At the last state of the path
        Kept,
        /// At a pruned successor of the last state of the path that fails with this code
        PrunedSuccessor(u32),
        /// At the initial state at this index of `SpecMeta::init_pruned`
        PrunedInit(usize),
    }

    let mut beside = Beside::No;
    let mut replay = None;
    let invariant = |code: u32| -> Result<(Cause, Target)> {
        let failure = parse_inv_failure::<P>(code)?;
        if let Some(stop) = decode_inv_code(code).and_then(|decoded| decoded.trap).and_then(trap_stop) {
            return Err(stop.into());
        }
        Ok((Cause::Invariant { code, failure }, Target::Invariant(code)))
    };
    let (cause, target, states, end) = match f {
        Failure::Encoding(states) => (Cause::Overflow, Target::Overflow, states, End::Kept),
        Failure::Deadlock(states) => (Cause::Deadlock, Target::Deadlock, states, End::Kept),
        Failure::Invariant { code, states, beside: b, replay: r } => match invariant(code) {
            Ok((c, t)) => {
                beside = b;
                replay = r.map(|r| (code, r));
                (c, t, states, End::Kept)
            }
            Err(e) => return e,
        },
        Failure::PrunedInvariant { code, states, beside: b, replay: r } => match invariant(code) {
            Ok((c, t)) => {
                beside = b;
                replay = r.map(|r| (code, r));
                (c, t, states, End::PrunedSuccessor(code))
            }
            Err(e) => return e,
        },
        Failure::PrunedInit(code, j) => match invariant(code) {
            Ok((c, t)) => (c, t, Vec::new(), End::PrunedInit(j)),
            Err(e) => return e,
        },
        Failure::Stop(e) => return e,
        Failure::Unsettled(why) => return crate::HostStop::unsettled(format!("{}: {why}", warpspec_abi::UNSETTLED_DFID_ORDER)).into(),
    };
    let inv = match cause {
        Cause::Invariant { failure, .. } => Some(failure),
        _ => None,
    };

    // how the overflowing successor failed, which a rendered trace names on its own
    let fault = match (cause, &end) {
        (Cause::Overflow, End::Kept) if !trace => trace::behavior_fault::<P>(&states, trace::PrunedChecks::Checked),
        _ => None,
    };
    // TLC's DFID replay meets a pruned successor's invariant error again, recording EC 2111
    // as for a kept successor's, so both report as a kept successor's with the replay's record
    let raised_on = match cause {
        Cause::Invariant { code, failure: InvFailure::EvalError(_) } if crate::generated::fails_initially::<P>(1, code) => RaisedOn::Initial,
        _ => RaisedOn::Kept,
    };
    // an overflow beside the failed invariant is named, as the breadth-first search names one
    // in its level, so `warpspec check` settles it with a wider layout
    let other = if beside == Beside::No { 0 } else { crate::ERR_ENCODING };
    let mut stop = Stopped { cause, verification_trace: None, recovery_regs: None, stack_prints: Vec::new(), other, trace: None, fault, summary: Some(counted), raised_on, pruned_state: None, rebuild: None, init_item: None, cutoff: None, replay, keep_call_stack: Default::default(), then_deadlocked: false };
    if trace {
        let path = match end {
            End::Kept => trace::path_through::<P>(target, states, None),
            End::PrunedSuccessor(code) => trace::path_through::<P>(target, states, None).and_then(|p| trace::ends_pruned::<P>(p, code)),
            End::PrunedInit(j) => Ok(trace::pruned_init(target, j)),
        };
        match path.and_then(|p| trace::render::<P>(&p, inv, trace::PrunedChecks::Checked)) {
            Ok(r) => stop.trace = Some(r),
            Err(e) => eprintln!("no counterexample trace: {e}"),
        }
    }

    Report::new(stop)
}

// the tests run the fixtures model/gen holds, which only a non-sweep build in the repository lists
#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::generated::{ewd998_n3, german_control, lm_c6, pc_r2, trace_deadlock, trace_diehard, trace_hanoi, trace_mcdieharder, trace_overflow, trace_pruned, trace_pruned_init, trace_twoinv, voting};

    /// Every successor Next emits from `s`
    fn successors_of<P: Spec>(s: &P::St) -> (u32, Vec<P::St>) {
        let mut c = Collect::new();
        let n = P::successors(s, false, &mut c);
        (n, c.out)
    }

    /// Each depth's distinct states, and the successors Next generates from them
    type Levels<St> = Vec<(Vec<St>, u64)>;

    /// A plain breadth-first search's levels, at most `levels` of them; whether no state lies
    /// deeper
    fn bfs<P: Spec>(levels: usize) -> (Levels<P::St>, bool) {
        let mut seen = HashSet::new();
        let mut level: Vec<P::St> = P::init().iter().copied().filter(|s| seen.insert(P::fp(s))).collect();
        let mut out = Vec::new();
        while !level.is_empty() && out.len() < levels {
            let mut next = Vec::new();
            let mut generated = 0;
            for s in &level {
                let mut c = Collect::new();
                P::successors(s, false, &mut c);
                generated += c.gen_all;
                next.extend(c.out.into_iter().filter(|t| seen.insert(P::fp(t))));
            }

            out.push((level, generated));
            level = next;
        }

        (out, level.is_empty())
    }

    fn run_to<P: Spec>(max_depth: u32) -> Value {
        run::<P>(false, max_depth, true, P::meta().check_deadlock).unwrap_or_else(|e| panic!("{} to depth {max_depth}: {e}", P::meta().name))
    }

    /// Runs to every depth up to `cap`, or two past the diameter, and checks each against the
    /// levels of a breadth-first search: the states within `N - 1` steps of Init, the levels
    /// they fill, and whether the run knows it has them all
    fn matches_bfs<P: Spec>(cap: u32) {
        let (levels, exhausted) = bfs::<P>(cap as usize);
        let diameter = if exhausted { levels.len() as u32 } else { u32::MAX };
        for n in 1..=cap.min(diameter.saturating_add(2)) {
            let v = run_to::<P>(n);
            let within: u64 = levels.iter().take(n as usize).map(|(l, _)| l.len() as u64).sum();
            assert_eq!(v["distinct"], within, "{} distinct to depth {n}", P::meta().name);
            assert_eq!(v["depth"], diameter.min(n), "{} depth to depth {n}", P::meta().name);
            assert_eq!(v["dfid"]["complete"], n > diameter, "{} complete to depth {n}", P::meta().name);
        }
    }

    #[test]
    fn distinct_counts_are_the_bfs_levels() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // these two run out of states within the bounds, so the last runs know they are complete
        matches_bfs::<voting::Params>(u32::MAX);
        matches_bfs::<german_control::Params>(u32::MAX);
        // Hanoi's goal, which NotSolved fails on, is 31 moves deep
        matches_bfs::<trace_hanoi::Params>(31);
        matches_bfs::<lm_c6::Params>(12);
        matches_bfs::<pc_r2::Params>(8);
        matches_bfs::<ewd998_n3::Params>(6);
    }

    #[test]
    fn generated_counts_reexpand_each_iteration() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // every Hanoi move can be undone, so no state is ever done: iteration k expands each
        // state above depth k once
        type P = trace_hanoi::Params;
        let (levels, _) = bfs::<P>(usize::MAX);
        for n in [1u32, 2, 3, 6, 10] {
            let v = run_to::<P>(n);
            let expected: u64 = P::meta().init_generated + (1..n).map(|k| levels.iter().take(k as usize).map(|(_, g)| g).sum::<u64>()).sum::<u64>();
            assert_eq!(v["generated_all"], expected, "generated to depth {n}");
            assert_eq!(v["extra"]["iterations"], n.saturating_sub(1));
        }
    }

    /// The invariant code a run stopped on
    fn code(stop: &Stopped) -> u32 {
        match stop.cause {
            Cause::Invariant { code, .. } => code,
            c => panic!("an invariant, not {c:?}"),
        }
    }

    /// The counterexample a run to `max_depth` stops with
    fn stopped<P: Spec>(max_depth: u32) -> Stopped {
        let e = run::<P>(false, max_depth, true, P::meta().check_deadlock).expect_err("the run stops");
        e.downcast::<Stopped>().expect("a stop on the spec")
    }

    /// The states of a rendered trace's JSON, decoded into the model's states
    fn trace_states(stop: &Stopped) -> Vec<Value> {
        stop.rendered().expect("a trace").json["trace"].as_array().expect("trace steps").iter().map(|s| s["vars"].clone()).collect()
    }

    #[test]
    fn standalone_classifies_invariant_and_next_traps() {
        use warpspec_abi::{FaultCause, INV_OVERFLOW, StopReason};

        let _runtime = crate::rt::test_support::runtime_alone();
        type P = trace_diehard::Params;
        for (trap, reason) in [
            (TrapReason::Unsupported, Some(StopReason::Unsupported)),
            (TrapReason::SetCharge, Some(StopReason::Unsettled)),
            (TrapReason::Capacity, None),
        ] {
            let code = INV_OVERFLOW | trap.to_inv_bits() | 1;
            let init = P::init()[0];
            let invariant = Failure::Invariant { code, states: vec![init], beside: Beside::No, replay: None };
            let fault = FaultCause::Trap(trap).to_base_code();
            let failed = Some(Failed { fault: Fault::from_code(fault).unwrap(), site: None, stage: Stage::Next });
            let next = settled(Failure::Encoding(vec![init]), |_| failed);
            let before_invariant = settled(
                Failure::Invariant { code: 1, states: vec![init, init], beside: Beside::Before, replay: None },
                |path| {
                    assert_eq!(path, &[init]);
                    failed
                },
            );

            for (failure, cause) in [
                (invariant, Cause::Invariant { code, failure: InvFailure::Overflow("TypeOK") }),
                (next, Cause::Overflow),
                (before_invariant, Cause::Overflow),
            ] {
                let error = stop::<P>(failure, false, json!({}));
                if let Some(reason) = reason {
                    let stop = error.downcast::<HostStop>().expect("a typed host stop");
                    assert_eq!(stop.reason, reason);
                    assert_eq!(stop.message, trap.description());
                } else {
                    let stop = error.downcast::<Stopped>().expect("an encoding stop");
                    assert_eq!(stop.cause, cause);
                }
            }
        }
    }

    #[test]
    fn replayed_invariant_traps_keep_their_reason() {
        use warpspec_abi::INV_OVERFLOW;

        type P = trace_diehard::Params;
        for check in [ReplayCheck::Invariant, ReplayCheck::PrunedInvariant] {
            for (trap, reason) in [
                (TrapReason::Unsupported, TrapReason::Unsupported.description()),
                (TrapReason::SetCharge, TrapReason::SetCharge.description()),
                (TrapReason::Capacity, REPLAY_OVERFLOW),
            ] {
                let code = INV_OVERFLOW | trap.to_inv_bits() | 1;
                assert_eq!(replay_invariant::<P>(code, check), ReplaySeen::Unknown(reason));
            }
            assert_eq!(replay_invariant::<P>(INV_OVERFLOW | 1, check), ReplaySeen::Unknown(REPLAY_OVERFLOW));
        }
    }

    /// One kept successor from slot zero before the first failed build
    fn interrupted<P: Spec>(slot: u32, stage: Stage, fault: Fault, site: Option<u64>, overflows: u32) -> Expansion<'static, P> {
        let state = &P::init()[0];
        Expansion {
            s: state,
            level: 1,
            out: &P::init()[..1],
            pruned: &[],
            next_at: Some(1),
            overflows,
            slots: Some(Some(ExpansionSlots {
                kept: vec![(0, *state)],
                pruned: vec![],
                overflow: Some(OverflowAction::Slot { slot, fault, site, stage }),
            })),
            replay_end: Boundary::Complete,
        }
    }

    #[test]
    fn a_later_trap_blocks_checks_in_its_own_action() {
        for (slot, trap, blocks) in [
            (0, TrapReason::Unsupported, true),
            (0, TrapReason::SetCharge, true),
            (0, TrapReason::Capacity, true),
            (1, TrapReason::Capacity, false),
            (1, TrapReason::Unsupported, false),
        ] {
            let mut expansion = interrupted::<trace_diehard::Params>(slot, Stage::Next, Fault::Trap(trap), None, 1);
            assert!(match expansion.order(Met::Kept(0)) {
                Order::NextFirst => blocks,
                Order::Stands(_) => !blocks,
                Order::Unknown(_) => false,
            }, "{slot}: {trap:?}");
        }
    }

    #[test]
    fn a_successor_check_can_hide_a_later_next_error_in_the_same_action() {
        // slots zero and one belong to the same TLC action, slot two to the next
        type P = trace_deadlock::Params;
        let met = Met::Kept(0);
        const VIOLATION: ReplaySeen = ReplaySeen::Violated(ViolatedCheck::Invariant);
        for overflows in [1, 2] {
            for stage in [Stage::Constraint, Stage::ActionConstraint] {
                for fault in [Fault::Trap(TrapReason::SetOrder), Fault::Eval] {
                    for slot in [0, 1] {
                        let mut x = interrupted::<P>(slot, stage, fault, None, overflows);
                        assert!(matches!(x.order(met), Order::Unknown(INCOMPLETE_ACTION)));
                        assert_eq!(x.ended(met, VIOLATION), ReplaySeen::Unknown(INCOMPLETE_ACTION));
                    }
                    let mut later = interrupted::<P>(2, stage, fault, None, overflows);
                    assert!(matches!(later.order(met), Order::Stands(None)));
                    assert_eq!(later.ended(met, VIOLATION), VIOLATION);
                }
            }
            let mut next = interrupted::<P>(1, Stage::Next, Fault::Assert, Some(0), overflows);
            assert!(matches!(next.order(met), Order::NextFirst));
            assert_eq!(next.ended(met, VIOLATION), ReplaySeen::Raised {
                check: ReplayCheck::Next, kind: Some(warpspec_abi::RaisedKind::Assert), name: None, state: None,
            });
        }
    }

    #[test]
    fn only_a_matching_prefix_proves_the_constraint_failed_in_a_later_action() {
        type P = trace_deadlock::Params;
        let mut x = interrupted::<P>(2, Stage::Constraint, Fault::Eval, None, 1);
        // the trace visits slot three even though the search stopped in slot two
        x.slots.as_mut().and_then(Option::as_mut).unwrap().kept.push((3, P::init()[0]));
        assert!(matches!(x.order(Met::Kept(0)), Order::Stands(None)));
        x.slots.as_mut().and_then(Option::as_mut).unwrap().kept.clear();
        assert!(matches!(x.order(Met::Kept(0)), Order::Unknown(INCOMPLETE_ACTION)));
    }

    #[test]
    fn view_failures_are_not_next_errors() {
        use crate::generated::view_init_inv;

        for (fault, site) in [
            (Fault::Eval, Some(warpspec_abi::GENERATED_SITE)),
            (Fault::Trap(TrapReason::SetOrder), None),
        ] {
            let mut x = interrupted::<view_init_inv::Params>(0, Stage::Next, fault, site, 1);
            assert!(matches!(x.order(Met::Kept(0)), Order::Unknown(INCOMPLETE_ACTION)));
            assert_eq!(x.next_raised(), ReplaySeen::Unknown(INCOMPLETE_ACTION));
        }
    }

    #[test]
    fn overflow_ends_its_trace_at_the_state_and_names_the_action() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // Div divides by zero from x = 2, two steps from Init
        let stop = stopped::<trace_overflow::Params>(10);
        assert_eq!(stop.cause, Cause::Overflow);
        let r = stop.rendered().expect("a trace");
        assert_eq!(r.json["violation"], json!({"kind": "evaluation error", "name": "Div", "raised": "module", "site": 0, "stage": "next"}));
        assert_eq!(trace_states(&stop), vec![json!({"x": 0}), json!({"x": 1}), json!({"x": 2})]);
        assert!(r.text.starts_with("Error: Evaluating action Div failed computing a successor of state 3.\n"), "{}", r.text);
    }

    #[test]
    fn violation_shows_up_at_its_depth_with_a_shortest_trace() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = trace_diehard::Params;
        // DieHard's first solution takes six steps
        for n in 1..=6 {
            let v = run_to::<P>(n);
            assert_eq!(v["dfid"]["complete"], false);
        }

        let stop = stopped::<P>(7);
        assert!(matches!(stop.cause, Cause::Invariant { failure: InvFailure::Violated("NotSolved"), .. }), "{:?}", stop.cause);
        let states = trace_states(&stop);
        assert_eq!(states.len(), 7);
        assert_eq!(states[0], json!({"big": 0, "small": 0}));
        assert_eq!(states[6]["big"], 4);
        // the same counterexample however far past it the bound goes
        let deeper = stopped::<P>(40);
        assert_eq!(trace_states(&deeper), states);
        let text = &stop.rendered().expect("a trace").text;
        assert!(text.starts_with("Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n"), "{text}");

        // as long as the shortest trace the BFS driver reconstructs
        let bfs = trace::reconstruct::<P>(Target::Invariant(code(&stop)), trace::PrunedChecks::Checked, 1, 1 << 20).expect("a BFS trace");
        assert_eq!(bfs.states.len(), states.len());
    }

    #[test]
    fn mcdieharder_trace_steps_are_successors() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = trace_mcdieharder::Params;
        let stop = stopped::<P>(64);
        let path = stop.rendered().expect("a trace").json["trace"].as_array().expect("steps").len();
        let bfs = trace::reconstruct::<P>(Target::Invariant(code(&stop)), trace::PrunedChecks::Checked, 1, 1 << 20).expect("a BFS trace");
        assert_eq!(path, bfs.states.len());
    }

    #[test]
    fn deadlock_needs_the_state_expanded() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = trace_deadlock::Params;
        // the deadlocked state is two steps from Init: found by iteration 2, expanded by 3
        assert_eq!(run_to::<P>(3)["dfid"]["complete"], false);
        let stop = stopped::<P>(4);
        assert_eq!(stop.cause, Cause::Deadlock);
        let r = stop.rendered().expect("a trace");
        assert!(r.text.starts_with("Error: Deadlock reached.\nError: The behavior up to this point is:\n"), "{}", r.text);
        assert_eq!(r.json["trace"].as_array().map(Vec::len), Some(3));
        assert_eq!(r.json["trace"][2]["action"], json!("Acquire"));
        let (n, _) = successors_of::<P>(&P::load(&last_words::<P>(&stop)));
        assert_eq!(n, 0);
    }

    /// The words of a trace's last state, found again by walking its steps' slots from Init
    fn last_words<P: Spec>(stop: &Stopped) -> Vec<u64> {
        let steps = stop.rendered().expect("a trace").json["trace"].as_array().expect("steps").clone();
        let want = |s: &P::St, i: usize| P::meta().var_names.iter().enumerate().all(|(j, n)| P::decode_var(s, j).expect("decodes").to_json() == steps[i]["vars"][*n]);
        let mut cur = *P::init().iter().find(|s| want(s, 0)).expect("the trace starts in Init");
        for (i, step) in steps.iter().enumerate().skip(1) {
            let slot = step["slot"].as_u64().expect("a slot") as u32;
            let mut next = None;
            P::traced_successors(&cur, &mut |k, t| {
                if next.is_none() && k == slot && want(t, i) {
                    next = Some(*t);
                }
            });
            cur = next.unwrap_or_else(|| panic!("step {} is no successor through its slot", i + 1));
        }

        cur.as_ref()[..P::W].to_vec()
    }

    #[test]
    fn reports_the_first_failing_invariant_of_the_state() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = trace_twoinv::Params;
        let stop = stopped::<P>(2);
        let Cause::Invariant { failure: inv, .. } = stop.cause else { panic!("an invariant, not {:?}", stop.cause) };
        // the state that fails is the first successor Next emits, and its first failing
        // invariant in the cfg's order names it
        assert_eq!(parse_inv_failure::<P>(P::invariants_hold(&P::load(&last_words::<P>(&stop)))).expect("a code"), inv);
    }

    #[test]
    fn pruned_successors_fail_invariants_like_tlc() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC -dfid 10 on TracePruned stops on Inv at x = 4, a CONSTRAINT-pruned successor of
        // 0 -> 2
        type P = trace_pruned::Params;
        let stop = stopped::<P>(10);
        assert_eq!(stop.cause, Cause::Invariant { code: 1, failure: InvFailure::Violated("Inv") });
        let xs: Vec<Value> = trace_states(&stop).iter().map(|s| s["x"].clone()).collect();
        assert_eq!(xs, vec![json!(0), json!(2), json!(4)]);

        // and on PrunedStartInv at the pruned initial state x = 3
        type Q = trace_pruned_init::Params;
        let stop = stopped::<Q>(10);
        assert!(matches!(stop.cause, Cause::Invariant { failure: InvFailure::Violated("Low"), .. }), "{:?}", stop.cause);
        assert_eq!(trace_states(&stop), vec![json!({"x": 3})]);
        let text = &stop.rendered().expect("a trace").text;
        assert!(text.starts_with("Error: Invariant Low is violated by the initial state:\n"), "{text}");
    }

    #[test]
    fn no_trace_leaves_the_counterexample_out() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let e = run::<trace_diehard::Params>(false, 7, false, true).expect_err("the run stops");
        assert!(e.downcast::<Stopped>().expect("a stop").trace.is_none());
    }
}
