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
//! successor beats a failed check on an earlier successor of the same action. The generated
//! search can stop in the middle of a vector. Only on failure, recover complete actions
//! with the ordered walk and use the same vectors for TLC's call-stack replay. An error
//! on the last requested level has no replay

use std::collections::hash_map::Entry;
use std::time::Instant;

use color_eyre::eyre::{Report, Result, eyre};
use serde_json::{Value, json};

use crate::Totals;
use crate::check_order::{
    DfidInitStop, PrunedCheck, REPLAY_OVERFLOW, ReplayCheck, ReplaySeen, ViolatedCheck,
    check_pre_init_eval, classify_trap, deadlock_on_expansion, walk_init_dfid,
};
use crate::generated::{BuildOutcome, Cause, Failed, Fault, GenSink, InvFailure, OrderedWalk, OverflowAction, Raised, RaisedOn, Spec, Stage, Stopped, summary};
use crate::trace::{self, ExpansionSlots, FpMap, Target};

/// Map a fingerprint to its discovery number for the standalone driver
type Marks<K> = FpMap<K, usize>;

use warpspec_abi::dfid::Traversal;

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

/// Only an uninterrupted search owns a total. An older model may keep emitting
/// after a stop, but that cannot extend the prefix we can use
struct Collect<St> {
    out: Vec<St>,
    gen_all: u64,
    interruption: Option<Interruption>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Interruption {
    Build,
    Pruned(u32),
}

impl<St> Collect<St> {
    fn new() -> Self {
        Self { out: Vec::new(), gen_all: 0, interruption: None }
    }

    fn clear(&mut self) {
        self.out.clear();
        self.gen_all = 0;
        self.interruption = None;
    }
}

impl<St: Copy> GenSink<St> for Collect<St> {
    fn generated(&mut self) {
        if self.interruption.is_none() {
            self.gen_all += 1;
        }
    }

    fn emit(&mut self, s: &St) {
        if self.interruption.is_none() {
            self.out.push(*s);
        }
    }

    fn overflow(&mut self) {
        self.interruption.get_or_insert(Interruption::Build);
    }

    fn pruned(&mut self, code: u32) {
        self.interruption.get_or_insert(Interruption::Pruned(code));
    }
}

const INCOMPLETE: &str = "incomplete depth-first action vector";
const UNPLACED: &str = "the model cannot place every pruned successor in TLC's action order";
const SAME_NAME: &str = "a check fails on a successor and an error computing another comes after it, both in actions of one name, and the model does not say whether they are one action, whose error TLC meets first";
const PRINTS: &str = "the interrupted expansion cannot reproduce prints in TLC's action order";

/// The invariant and its classification travel together, including on call-stack replay
#[derive(Clone, Copy, Debug)]
struct Check {
    code: u32,
    failure: InvFailure,
}

impl Check {
    fn decode<P: Spec>(code: u32) -> Result<Self> {
        let decoded = warpspec_abi::decode_inv_code(code)
            .ok_or_else(|| eyre!("invalid invariant code {code:#x}"))?;
        classify_trap(decoded.trap)?;
        let &name = P::meta().invariant_names.get(decoded.index)
            .ok_or_else(|| eyre!("unknown invariant code {code:#x}"))?;
        Ok(Self { code, failure: InvFailure::from_kind(decoded.kind, name) })
    }
}

/// Why the search stopped early
#[derive(Debug)]
enum Failure<St> {
    Invariant { check: Check, states: Vec<St>, end: End, replay: Option<Box<ReplaySeen>> },
    Deadlock(Vec<St>),
    Build { states: Vec<St>, failed: Failed },
    Stop(Report),
    Unsettled(&'static str),
}

#[derive(Debug)]
enum End {
    Kept,
    PrunedSuccessor,
    PrunedInit(usize),
}

impl<St> From<Report> for Failure<St> {
    fn from(e: Report) -> Self {
        Self::Stop(e)
    }
}

enum Member<St> {
    Kept(St),
    Pruned(u32),
}

/// Which of TLC's actions a build comes from
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Home {
    Action(u32),
    /// A slot of a model that lists the names of its slots' actions but not which are one action
    Slot { slot: u32, name: &'static str },
}

impl Home {
    fn of<P: Spec>(slot: u32) -> Option<Self> {
        let meta = P::meta();
        if meta.names_builds() {
            return meta.build_action(slot).map(Self::Action);
        }
        Some(Self::Slot { slot, name: meta.slot_names.get(slot as usize)? })
    }

    /// Where it comes among the others
    fn rank(self) -> u32 {
        let (Self::Action(at) | Self::Slot { slot: at, .. }) = self;
        at
    }

    /// Whether both are one action, which slots of one name do not tell
    fn joins(self, other: Self) -> Option<bool> {
        match (self, other) {
            (Self::Slot { slot: a, name }, Self::Slot { slot: b, name: same }) if a != b && name == same => None,
            _ => Some(self == other),
        }
    }
}

/// Whether an [`Action`] has each of TLC's builds of it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Extent {
    Whole,
    /// Builds after it may be its too
    Open,
    /// The build that failed may be its too, so TLC may check none of its states
    Failing,
}

/// A complete getNextStates vector, as far as the model tells. Passing pruned copies count but
/// need no check
struct Action<St> {
    /// None for passing pruned builds the model does not place, which could be of the action
    /// before them, the one after or one between
    home: Option<Home>,
    extent: Extent,
    generated: u64,
    kept: u64,
    members: Vec<Member<St>>,
}

impl<St> Action<St> {
    fn credit(&self, totals: &mut Totals) {
        totals.gen_all += self.generated;
        totals.gen_in += self.kept;
    }
}

/// Only complete actions can contribute counts or discoveries. A failed build
/// discards its whole action, even across multiple physical slots
struct Expansion<St> {
    complete: Vec<Action<St>>,
    failed: Option<Failed>,
}

impl<St: Copy> Expansion<St> {
    fn new() -> Self {
        Self { complete: Vec::new(), failed: None }
    }

    /// The place of the last build whose action the model tells
    fn last_home(&self) -> Option<Home> {
        self.complete.iter().rev().find_map(|a| a.home)
    }

    fn action(&mut self, home: Option<Home>, copies: u32) -> Result<&mut Action<St>> {
        let last = self.last_home();
        if home.zip(last).is_some_and(|(home, last)| last.rank() > home.rank()) || copies == 0 {
            return Err(eyre!("invalid depth-first build order"));
        }
        if home.is_none() || self.complete.last().is_none_or(|a| a.home != home) {
            self.leave(home, Extent::Open);
            self.complete.push(Action { home, extent: Extent::Whole, generated: 0, kept: 0, members: Vec::new() });
        }
        let action = self.complete.last_mut().expect("the current action");
        action.generated += u64::from(copies);
        Ok(action)
    }

    /// Marks each action the next build, of `home`, may be of too
    fn leave(&mut self, home: Option<Home>, extent: Extent) {
        let Some(last) = self.last_home() else {
            self.complete.iter_mut().for_each(|a| a.extent = extent);
            return;
        };
        // an unplaced build may be of the last action or of one after it
        let next = home.unwrap_or(last);
        let mut trailing = true;
        for action in self.complete.iter_mut().rev() {
            let apart = match action.home {
                Some(own) => {
                    trailing = false;
                    own.joins(next) == Some(false)
                }
                None => !trailing,
            };
            if !apart {
                action.extent = extent;
            }
        }
    }

    fn fail(&mut self, home: Option<Home>, failed: Failed) {
        if home.is_some() && self.complete.last().is_some_and(|a| a.home == home) {
            self.complete.pop();
        }
        self.leave(home, Extent::Failing);
        self.failed = Some(failed);
    }

    fn push(&mut self, home: Option<Home>, copies: u32, outcome: BuildOutcome, state: &St) -> Result<()> {
        if outcome == BuildOutcome::Intermediate { return Ok(()); }
        let action = self.action(home, copies)?;
        // repeated kept copies have the same fingerprint, so only the first can be new
        let failed = match outcome {
            BuildOutcome::Kept => {
                action.kept += u64::from(copies);
                action.members.push(Member::Kept(*state));
                return Ok(());
            }
            BuildOutcome::Intermediate | BuildOutcome::Pruned { code: 0 } => return Ok(()),
            BuildOutcome::Pruned { code } => match PrunedCheck::from_code(code) {
                Some(PrunedCheck::Invariant { code, .. }) => {
                    action.members.push(Member::Pruned(code));
                    return Ok(());
                }
                // DFID does not check action properties
                Some(PrunedCheck::Property { .. }) => return Ok(()),
                Some(PrunedCheck::Truncated) => Failed {
                    fault: Fault::Overflow, site: Some(warpspec_abi::TRUNCATED_SITE), stage: Stage::Next,
                },
                None => return Err(eyre!("invalid pruned check {code:#x}")),
            },
            BuildOutcome::Failed { fault, site } => {
                let kind = warpspec_abi::FaultKind::from_code(fault)
                    .ok_or_else(|| eyre!("invalid build fault {fault:#x}"))?;
                Failed {
                    fault: kind.cause().into(),
                    site: (site != warpspec_abi::NO_SITE).then_some(site),
                    stage: kind.stage(),
                }
            }
            BuildOutcome::Fork => Failed {
                fault: Fault::Overflow, site: Some(warpspec_abi::FORK_SITE), stage: Stage::Next,
            },
        };
        self.fail(home, failed);
        Ok(())
    }
}

/// The ordered walk includes passing pruned states and continues after a failed
/// pruned check. Search does neither, so its prefix cannot supply action sizes
fn expansion<P: Spec>(s: &P::St, level: u64, sink: &Collect<P::St>) -> Result<Expansion<P::St>, Failure<P::St>> {
    if crate::generated::writes_registers::<P>() {
        return Err(Failure::Unsettled("the expansion writes TLC registers"));
    }
    // search may have skipped a printing branch or run one past a failed check
    // and a muted walk cannot repair either effect
    if P::meta().runtime.is_some_and(|r| r.prints) {
        return Err(Failure::Unsettled(PRINTS));
    }
    if !P::meta().names_builds() {
        return unnamed_expansion::<P>(s, level, sink);
    }
    let was = crate::rt::mute(crate::rt::Mute::All);
    crate::rt::set_thread_level(None);
    crate::rt::set_level(level);
    crate::rt::expand_begin();
    let mut row = Expansion::new();
    let mut built = 0u64;
    let mut error = None;
    let mut searched = Prefix::new(sink);
    let walk = P::ordered_builds(s, &mut |b| {
        let Some(home) = Home::of::<P>(b.slot) else {
            error = Some(Failure::Unsettled(INCOMPLETE));
            return true;
        };
        built += u64::from(b.copies);
        if !searched.meet(b.copies, b.outcome, b.state) {
            error = Some(Failure::Unsettled(INCOMPLETE));
            return true;
        }
        if let Err(e) = row.push(Some(home), b.copies, b.outcome, b.state) {
            error = Some(Failure::Stop(e));
        }
        error.is_some() || row.failed.is_some()
    });
    crate::rt::mute(was);
    crate::rt::set_thread_level(Some(level));
    if let Some(e) = error {
        return Err(e);
    }
    match walk {
        OrderedWalk::Walked(n) if n != u32::MAX && u64::from(n) == built => {
            if !searched.complete() {
                return Err(Failure::Unsettled(INCOMPLETE));
            }
            return Ok(row);
        }
        // the kept-only stand-in counts passing pruned states without naming them
        OrderedWalk::Walked(n) if n != u32::MAX && u64::from(n) > built
            && sink.interruption.is_none() && u64::from(n) == sink.gen_all => {}
        OrderedWalk::Missing => {}
        OrderedWalk::Walked(_) | OrderedWalk::Malformed => return Err(eyre!("invalid ordered depth-first walk").into()),
    }
    named_expansion::<P>(s, level, sink)
}

/// The part of an ordered walk the search made too: the builds through its first interruption.
/// Later ones belong to the walk alone
struct Prefix<'a, St> {
    sink: &'a Collect<St>,
    /// The kept states the walk has yet to meet
    kept: &'a [St],
    interrupted: Option<Interruption>,
}

impl<'a, St: AsRef<[u64]>> Prefix<'a, St> {
    fn new(sink: &'a Collect<St>) -> Self {
        Self { sink, kept: &sink.out, interrupted: None }
    }

    /// Whether the search kept the walk's next build too, where it got that far
    fn meet(&mut self, copies: u32, outcome: BuildOutcome, state: &St) -> bool {
        if self.interrupted.is_some() {
            return true;
        }
        match outcome {
            BuildOutcome::Kept => {
                let Some((same, rest)) = self.kept.split_at_checked(copies as usize) else { return false };
                if same.iter().any(|s| s.as_ref() != state.as_ref()) {
                    return false;
                }
                self.kept = rest;
            }
            BuildOutcome::Intermediate | BuildOutcome::Pruned { code: 0 } => {}
            BuildOutcome::Pruned { code } => self.interrupted = Some(Interruption::Pruned(code)),
            BuildOutcome::Failed { .. } | BuildOutcome::Fork => self.interrupted = Some(Interruption::Build),
        }
        true
    }

    /// Whether the walk met every build the search did
    fn complete(&self) -> bool {
        self.kept.is_empty() && self.interrupted == self.sink.interruption
    }
}

/// The expansion of a model whose ordered walk names no slot. Its other walks name the slots of
/// the kept builds, of the pruned ones that fail a check and of the one that raises. A pruned
/// build that passes has the action of the builds around it where those agree
fn unnamed_expansion<P: Spec>(s: &P::St, level: u64, sink: &Collect<P::St>) -> Result<Expansion<P::St>, Failure<P::St>> {
    let incomplete = || Failure::Unsettled(INCOMPLETE);
    let slots = trace::expansion_slots::<P>(s, level).ok_or_else(incomplete)?;
    let was = crate::rt::mute(crate::rt::Mute::All);
    crate::rt::set_level(level);
    crate::rt::expand_begin();
    let mut builds = Vec::new();
    let mut built = 0u64;
    let walk = P::ordered_builds(s, &mut |b| {
        built += u64::from(b.copies);
        builds.push((b.copies, b.outcome, *b.state));
        false
    });
    crate::rt::mute(was);
    crate::rt::set_thread_level(Some(level));
    if !matches!(walk, OrderedWalk::Walked(n) if u64::from(n) == built) {
        return Err(eyre!("invalid ordered depth-first walk").into());
    }
    let mut searched = Prefix::new(sink);
    let (mut kept, mut pruned) = (slots.kept.iter(), slots.pruned.iter());
    let mut homes = Vec::with_capacity(builds.len());
    for &(copies, outcome, ref state) in &builds {
        if !searched.meet(copies, outcome, state) {
            return Err(incomplete());
        }
        let slot = match outcome {
            BuildOutcome::Kept => {
                let &(slot, _) = kept.next().filter(|(_, t)| t.as_ref() == state.as_ref()).ok_or_else(incomplete)?;
                Some(slot)
            }
            BuildOutcome::Pruned { code: 0 } | BuildOutcome::Intermediate => None,
            BuildOutcome::Pruned { code } => {
                let &(slot, _) = pruned.next().filter(|(_, c)| *c == code).ok_or_else(incomplete)?;
                Some(slot)
            }
            BuildOutcome::Failed { .. } | BuildOutcome::Fork => match slots.overflow {
                Some(OverflowAction::Slot { slot, .. }) => Some(slot),
                Some(OverflowAction::Unnamed) | None => None,
            },
        };
        homes.push(slot.map(|slot| Home::of::<P>(slot).ok_or_else(incomplete)).transpose()?);
    }
    if !searched.complete() {
        return Err(incomplete());
    }
    place(&mut homes, Home::of::<P>(0), P::meta().slot_names.len().checked_sub(1).and_then(|last| Home::of::<P>(last as u32)));
    let mut row = Expansion::new();
    for (&(copies, outcome, ref state), &home) in builds.iter().zip(&homes) {
        row.push(home, copies, outcome, state)?;
        if row.failed.is_some() {
            break;
        }
    }
    Ok(row)
}

/// Gives each build of `homes` without an action the one it must have, as builds come in the
/// order of their actions, from `first` to `last`
fn place(homes: &mut [Option<Home>], first: Option<Home>, last: Option<Home>) {
    let mut before = first;
    for at in 0..homes.len() {
        if homes[at].is_none() {
            let after = homes[at..].iter().find_map(|home| *home).or(last);
            if before == after {
                homes[at] = before;
            }
        }
        before = homes[at].or(before);
    }
}

/// The expansion as the walks that name each kept build's slot tell it
fn named_expansion<P: Spec>(s: &P::St, level: u64, sink: &Collect<P::St>) -> Result<Expansion<P::St>, Failure<P::St>> {
    let slots = trace::expansion_slots::<P>(s, level);
    crate::rt::set_thread_level(Some(level));
    from_slots::<P>(sink, slots.ok_or(Failure::Unsettled(INCOMPLETE))?)
}

/// Split traces identify kept copies but neither count pruned copies nor
/// say whether the search counted a failed build
fn from_slots<P: Spec>(sink: &Collect<P::St>, slots: ExpansionSlots<P::St>) -> Result<Expansion<P::St>, Failure<P::St>> {
    let incomplete = Failure::Unsettled(INCOMPLETE);
    let home = |slot| Home::of::<P>(slot).ok_or(Failure::Unsettled(INCOMPLETE));
    let failed = match slots.overflow {
        Some(a @ OverflowAction::Slot { slot, .. }) => Some((home(slot)?, a.failed().expect("named slot"))),
        Some(OverflowAction::Unnamed) => return Err(incomplete),
        None => None,
    };
    let prefix = slots.kept.get(..sink.out.len()).ok_or(Failure::Unsettled(INCOMPLETE))?;
    if !prefix.iter().zip(&sink.out).all(|((_, a), b)| a.as_ref() == b.as_ref()) {
        return Err(incomplete);
    }
    let mut row = Expansion::new();
    for &(slot, ref state) in prefix {
        let action = home(slot)?;
        if failed.is_some_and(|(at, _)| action.rank() >= at.rank()) {
            break;
        }
        row.push(Some(action), 1, BuildOutcome::Kept, state)?;
    }
    match sink.interruption {
        None if slots.kept.len() == sink.out.len() && failed.is_none() && slots.pruned.is_empty() => {
            if sink.gen_all != sink.out.len() as u64 {
                let [only] = row.complete.as_mut_slice() else { return Err(Failure::Unsettled(UNPLACED)) };
                if !P::meta().single_action() {
                    return Err(Failure::Unsettled(UNPLACED));
                }
                only.generated = sink.gen_all;
            }
        }
        Some(Interruption::Build) => {
            let Some((at, _)) = failed else { return Err(incomplete) };
            // the failed action contributes nothing, but even one extra copy
            // could be a passing prune from an earlier action
            if at.rank() != 0 && sink.gen_all != prefix.len() as u64 {
                return Err(Failure::Unsettled(UNPLACED));
            }
        }
        Some(Interruption::Pruned(code)) => {
            let Some(&(slot, first)) = slots.pruned.first() else { return Err(incomplete) };
            let at = home(slot)?;
            if first != code || sink.gen_all != prefix.len() as u64 + 1 {
                return Err(Failure::Unsettled(UNPLACED));
            }
            // a failed build discards the whole action. Otherwise the first
            // pruned callback proves neither multiplicity nor the skipped tail
            if failed.is_none_or(|(action, _)| action.rank() > at.rank()) {
                return Err(Failure::Unsettled(match PrunedCheck::from_code(code) {
                    Some(PrunedCheck::Invariant { .. }) => UNPLACED,
                    _ => INCOMPLETE,
                }));
            }
        }
        _ => return Err(incomplete),
    }
    if let Some((at, failed)) = failed {
        row.fail(Some(at), failed);
    }
    Ok(row)
}

/// What a pass over the complete vectors met, in TLC order
#[derive(Debug)]
enum Encounter<St> {
    Checked(Check, Option<St>),
    Build(Failed),
}

/// Why a failing run leaves counts out. Only a library's model can: one compiled here tells
/// its actions apart
const UNCOUNTED: &str = "no counts of the states found: two actions have one name, and the model does not say whether they are one action, whose successors TLC counts together";

/// Which counts of the states found before a failure the model does not tell, as it does not
/// say which successors are of one action
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Uncounted {
    Nothing,
    /// TLC counts each successor of the failed check's action
    Generated,
    /// TLC counts and keeps none of the failed build's action
    Every,
}

struct Search<P: Spec> {
    inline: bool,
    /// TLC's `-dfid`, the most states a behavior the run explores has
    max_depth: u32,
    /// Whether a state with no successor stops the run
    deadlock: bool,
    marks: Marks<P::Fp>,
    tot: Totals,
    uncounted: Uncounted,
    /// States found at each depth
    widths: Vec<u64>,
    walk: Traversal<P::St>,
    sink: Collect<P::St>,
}

impl<P: Spec> Search<P> {
    fn new(inline: bool, max_depth: u32, deadlock: bool) -> Self {
        Self {
            inline,
            max_depth,
            deadlock,
            marks: Marks::default(),
            tot: Totals::default(),
            uncounted: Uncounted::Nothing,
            widths: Vec::new(),
            walk: Traversal::new(u64::from(max_depth)),
            sink: Collect::new(),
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
        self.sink.clear();
        let level = self.walk.path().len() as u64;
        crate::rt::set_thread_level(Some(level));
        let n = P::successors(&s, self.inline, &mut self.sink);
        if self.sink.interruption.is_some() {
            return self.resolve_expansion(&s, id, k, None);
        }
        if deadlock_on_expansion(n, self.deadlock, false) {
            return Err(Failure::Deadlock(self.path(None)));
        }
        // no build stopped, so every action is complete and each discovery is final
        for j in 0..self.sink.out.len() {
            let t = self.sink.out[j];
            let (child, new) = self.discover(P::fp(&t));
            if new {
                let code = P::invariants_hold(&t);
                if code != 0 {
                    return self.resolve_expansion(&s, id, k, Some((t, code)));
                }
            }
            self.walk.successor(child, t);
        }
        self.tot.gen_all += self.sink.gen_all;
        self.tot.gen_in += self.sink.out.len() as u64;
        self.walk.expanded(id);
        Ok(())
    }

    /// The first pass and call-stack replay differ only in which states are
    /// already marked. A pruned successor is never marked, so it fails again
    fn pass(&mut self, row: &Expansion<P::St>, known: Option<(P::St, u32)>) -> Result<Option<Encounter<P::St>>, Failure<P::St>> {
        for action in &row.complete {
            action.credit(&mut self.tot);
            for member in &action.members {
                let (state, code) = match *member {
                    Member::Pruned(code) => (None, code),
                    Member::Kept(t) => {
                        // the fast path already marked and checked the first failing state
                        let code = if let Some((failed, code)) = known {
                            if failed.as_ref() != t.as_ref() {
                                continue;
                            }
                            code
                        } else {
                            if !self.discover(P::fp(&t)).1 {
                                continue;
                            }
                            P::invariants_hold(&t)
                        };
                        (Some(t), code)
                    }
                };
                if code != 0 {
                    match action.extent {
                        Extent::Whole => {}
                        Extent::Open => self.uncounted = Uncounted::Generated,
                        Extent::Failing => return Err(Failure::Unsettled(SAME_NAME)),
                    }
                    return Ok(Some(Encounter::Checked(Check::decode::<P>(code)?, state)));
                }
            }
        }
        let Some(failed) = row.failed else { return Ok(None) };
        classify_trap(failed.fault.trap_reason())?;
        // a TLC error needs the complete vector, an encoding stop gives no verdict
        if (failed.stage.on_successor() && !failed.fault.is_non_tlc_stop())
            || failed.stage == Stage::Fingerprint
            || failed.site == Some(warpspec_abi::INCOMPLETE_SITE)
            || (P::meta().view && failed.site.is_none())
        {
            return Err(Failure::Unsettled(INCOMPLETE));
        }
        for action in row.complete.iter().filter(|a| a.extent == Extent::Failing) {
            self.uncounted = if action.members.is_empty() { self.uncounted.max(Uncounted::Generated) } else { Uncounted::Every };
        }
        Ok(Some(Encounter::Build(failed)))
    }

    fn resolve_expansion(&mut self, s: &P::St, id: usize, k: u32, known: Option<(P::St, u32)>) -> Result<(), Failure<P::St>> {
        let row = expansion::<P>(s, self.walk.path().len() as u64, &self.sink)?;
        let last = k.saturating_add(1) >= self.max_depth;
        let Some(first) = self.pass(&row, known)? else {
            let (None, None, Some(Interruption::Pruned(code))) = (known, row.failed, self.sink.interruption) else {
                return Err(Failure::Unsettled(INCOMPLETE));
            };
            if !matches!(PrunedCheck::from_code(code), Some(PrunedCheck::Property { .. })) {
                return Err(Failure::Unsettled(INCOMPLETE));
            }
            // the pruned successor rules out deadlock. The pass already counted
            // every action and marked its states, but traversal still needs the edges
            for action in &row.complete {
                for member in &action.members {
                    if let Member::Kept(t) = member {
                        self.walk.successor(self.marks[&P::fp(t)], *t);
                    }
                }
            }
            self.walk.expanded(id);
            return Ok(());
        };
        let (check, state) = match first {
            Encounter::Build(failed) => {
                // replay meets the same build after revisiting the same complete actions
                if !last && !failed.fault.is_non_tlc_stop() {
                    for action in &row.complete {
                        action.credit(&mut self.tot);
                    }
                }
                return Err(Failure::Build { failed, states: self.path(None) });
            }
            Encounter::Checked(check, state) => (check, state),
        };
        let replay = match check.failure {
            InvFailure::Violated(_) | InvFailure::Overflow(_) => None,
            InvFailure::EvalError(_) if last => Some(ReplaySeen::Skipped),
            InvFailure::EvalError(_) => {
                let was = crate::rt::mute(crate::rt::Mute::All);
                let seen = self.pass(&row, None);
                crate::rt::mute(was);
                Some(match seen? {
                    None => ReplaySeen::Quiet,
                    Some(Encounter::Build(failed)) => {
                        let Some(raised) = Raised::of(Some(failed.fault)) else {
                            return Err(Failure::Build { failed, states: self.path(None) });
                        };
                        ReplaySeen::Raised { check: ReplayCheck::Next, kind: Some(raised.kind()), name: None, state: None }
                    }
                    Some(Encounter::Checked(check, state)) => match check.failure {
                        InvFailure::Violated(_) => ReplaySeen::Violated(ViolatedCheck::Invariant),
                        InvFailure::EvalError(name) => ReplaySeen::Raised {
                            check: if state.is_some() { ReplayCheck::Invariant } else { ReplayCheck::PrunedInvariant },
                            kind: None, name: Some(name), state: None,
                        },
                        InvFailure::Overflow(_) => return Err(Failure::Unsettled(REPLAY_OVERFLOW)),
                    },
                })
            }
        };
        let end = if state.is_some() { End::Kept } else { End::PrunedSuccessor };
        Err(Failure::Invariant { check, states: self.path(state), end, replay: replay.map(Box::new) })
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
                DfidInitStop::Invariant { code, state } => Check::decode::<P>(code).map_or_else(Failure::Stop, |check|
                    Failure::Invariant { check, states: vec![state], end: End::Kept, replay: None }),
                DfidInitStop::PrunedInit { code, index } => Check::decode::<P>(code).map_or_else(Failure::Stop, |check|
                    Failure::Invariant { check, states: Vec::new(), end: End::PrunedInit(index), replay: None }),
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
    let run = search.run();
    let secs = start.elapsed().as_secs_f64();
    let (mut tot, widths, uncounted) = (search.tot, search.widths, search.uncounted);
    tot.depth = widths.len() as u64;
    tot.widest = widths.iter().copied().max().unwrap_or(0);
    let counted = |complete: bool, iterations: Option<u32>| {
        let mut out = summary::<P>("cpu-dfid", &tot, secs, json!({"threads": 1, "inline": inline, "iterations": iterations, "widths": widths}));
        out["dfid"] = json!({"max_depth": max_depth, "complete": complete, "deadlock": deadlock});
        let untold: &[&str] = match uncounted {
            Uncounted::Nothing => &[],
            Uncounted::Generated => &["generated_all", "generated_in_model", "generated_per_s"],
            Uncounted::Every => &["generated_all", "generated_in_model", "generated_per_s", "distinct", "distinct_per_s", "depth", "widest_level"],
        };
        for &count in untold {
            out[count] = Value::Null;
        }
        if uncounted == Uncounted::Every {
            out["extra"]["widths"] = Value::Null;
        }
        out
    };
    match run {
        Ok((complete, iterations)) => Ok(counted(complete, Some(iterations))),
        // TLC counts the states its depth-first search found before the failure too
        Err(f) => {
            if uncounted != Uncounted::Nothing {
                eprintln!("{UNCOUNTED}{}", crate::CHECK_THE_SPEC);
            }
            Err(stop::<P>(f, trace, || counted(false, None)))
        }
    }
}

/// Render only the failure selected by the action walk
fn stop<P: Spec>(f: Failure<P::St>, trace: bool, counted: impl FnOnce() -> Value) -> Report {
    let (cause, target, states, end, fault, replay) = match f {
        Failure::Build { states, failed } => (Cause::Overflow, Target::Overflow, states, End::Kept, Some(failed), None),
        Failure::Deadlock(states) => (Cause::Deadlock, Target::Deadlock, states, End::Kept, None, None),
        Failure::Invariant { check: Check { code, failure }, states, end, replay } => (
            Cause::Invariant { code, failure }, Target::Invariant(code), states, end, None, replay.map(|r| (code, *r)),
        ),
        Failure::Stop(e) => return e,
        Failure::Unsettled(why) => return crate::HostStop::unsettled(format!("{}: {why}", warpspec_abi::UNSETTLED_DFID_ORDER)).into(),
    };
    let inv = match cause {
        Cause::Invariant { failure, .. } => Some(failure),
        _ => None,
    };

    // TLC's DFID replay meets a pruned successor's invariant error again, recording EC 2111
    // as for a kept successor's, so both report as a kept successor's with the replay's record
    let raised_on = match cause {
        Cause::Invariant { code, failure: InvFailure::EvalError(_) } if crate::generated::fails_initially::<P>(1, code) => RaisedOn::Initial,
        _ => RaisedOn::Kept,
    };
    let mut stop = Stopped { cause, verification_trace: None, recovery_regs: None, stack_prints: Vec::new(), other: 0, trace: None, fault, summary: Some(counted()), raised_on, pruned_state: None, rebuild: None, init_item: None, cutoff: None, replay, keep_call_stack: Default::default(), then_deadlocked: false };
    if trace {
        let path = match end {
            End::Kept => trace::path_through::<P>(target, states, None),
            End::PrunedSuccessor => {
                let Cause::Invariant { code, .. } = cause else { unreachable!("a pruned check") };
                trace::path_through::<P>(target, states, None).and_then(|p| trace::ends_pruned::<P>(p, code))
            }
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
#[path = "."]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::generated::{ewd998_n3, german_control, lm_c6, pc_r2, trace_deadlock, trace_diehard, trace_hanoi, trace_mcdieharder, trace_overflow, trace_pruned, trace_pruned_init, trace_twoinv, voting};

    use crate::generated::{CpuDfid, InitReplay, LiveMeta, ModelCode, Narrow, OrderedBuild, Registry, SpecMeta};
    use crate::rt::RuntimeMeta;
    use warpspec_abi::{INV_EVAL_ERROR, INV_OVERFLOW, StopReason, TrapReason};

    crate::models! {
        ordered_div => "../tests/fixtures/ordered/ordered_div.rs",
    }

    /// A generated search returns at its first callback failure. Its ordered walk
    /// can still reach the rest of the slot and the other slots of the same action
    #[derive(Clone, Copy)]
    enum Event {
        Kept(u32),
        Pruned(u32),
        Fault(Fault, Stage, u64),
    }

    use Event::{Kept, Pruned};

    thread_local! {
        static BUILDS: std::cell::RefCell<Vec<(u32, Event)>> = const { std::cell::RefCell::new(Vec::new()) };
    }

    struct Script<const PRINTING: bool = false>;

    impl<const PRINTING: bool> Spec for Script<PRINTING> {
        type St = [u64; 2];
        type Fp = u64;
        const W: usize = 2;

        fn meta() -> &'static SpecMeta {
            const META: SpecMeta = SpecMeta {
                name: "script",
                code: ModelCode::Generated(b"script"),
                check_deadlock: true,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: false,
                dense_key_bits: 0,
                var_names: &["x"],
                slot_names: &["A", "A", "B", "B", "C"],
                tlc_action_ids: &[0, 0, 1, 1, 2],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[0]),
                pruned_checks: true,
                live: LiveMeta {
                    on: false, state_atoms: 0, step_atoms: 0, atom_names: &[], fair: &[],
                    init: &[], action: &[], checks: &[], tableau: None, solutions: &[], safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            static PRINTING_META: SpecMeta = SpecMeta {
                runtime: Some(RuntimeMeta { prints: true, one_worker: false, recovery: None, start: || {} }),
                ..META
            };
            if PRINTING { &PRINTING_META } else { &META }
        }
        fn init() -> &'static [Self::St] { &[[0, 0]] }
        fn load(w: &[u64]) -> Self::St { [w[0], w[1]] }
        fn fp(s: &Self::St) -> u64 { s[0] + 1 }
        fn fingerprint(s: &Self::St) -> u64 { Self::fp(s) }
        fn fingerprint_hi(s: &Self::St) -> u64 { Self::fp(s) }
        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> { Some(v.run()) }
        fn slot_of(fp: u64, cap: u64) -> u64 { fp % cap }
        fn invariants_hold(s: &Self::St) -> u32 { s[1].try_into().unwrap() }

        fn successors<K: GenSink<Self::St>>(_: &Self::St, _: bool, sink: &mut K) -> u32 {
            BUILDS.with_borrow(|events| {
                let mut n = 0;
                for &(_, event) in events {
                    if let Event::Fault(..) = event {
                        sink.overflow();
                        break;
                    }
                    n += 1;
                    sink.generated();
                    match event {
                        Kept(code) => sink.emit(&[u64::from(n), u64::from(code)]),
                        Pruned(0) => {}
                        Pruned(code) => {
                            sink.pruned(code);
                            break;
                        }
                        Event::Fault(..) => unreachable!(),
                    }
                }
                n
            })
        }

        fn ordered_builds(_: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            BUILDS.with_borrow(|events| {
                let mut n = 0;
                for &(slot, event) in events {
                    n += 1;
                    let (outcome, code) = match event {
                        Kept(code) => (BuildOutcome::Kept, code),
                        Pruned(code) => (BuildOutcome::Pruned { code }, 0),
                        Event::Fault(fault, stage, site) => (BuildOutcome::Failed { fault: fault.code() | stage.flag(), site }, 0),
                    };
                    let state = [u64::from(n), u64::from(code)];
                    if visit(OrderedBuild { slot, copies: 1, outcome, state: &state, cursor: &[] }) {
                        break;
                    }
                }
                OrderedWalk::Walked(n)
            })
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 { unreachable!() }
        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 { unreachable!() }
        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 { unreachable!() }
        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> { unreachable!() }
        fn step_fault(_: &Self::St, _: &Self::St) -> u32 { unreachable!() }
        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 { unreachable!() }
        fn decode_var(_: &Self::St, _: usize) -> Result<trace::Val> { unreachable!() }
        fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> { unreachable!() }
        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) { unreachable!() }
        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) { unreachable!() }
        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<trace::Val> { unreachable!() }
        fn decode_init_pruned_var(_: usize, _: usize) -> Result<trace::Val> { unreachable!() }
        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> { unreachable!() }
        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> { unreachable!() }
        fn overflow_action(_: &Self::St, _: trace::PrunedChecks) -> Option<OverflowAction> { unreachable!() }
        fn decode_overflow_var(_: &Self::St, _: trace::PrunedChecks, _: usize) -> Result<trace::Val> { unreachable!() }
    }

    fn scripted(events: &[(u32, Event)], depth: u32) -> Report {
        BUILDS.with_borrow_mut(|row| *row = events.to_vec());
        run::<Script>(false, depth, false, true).unwrap_err()
    }

    fn counted(events: &[(u32, Event)], depth: u32, generated: u64, distinct: u64) -> Stopped {
        let stop = scripted(events, depth).downcast::<Stopped>().unwrap();
        let summary = stop.summary.as_ref().unwrap();
        assert_eq!(summary["generated_all"], generated);
        assert_eq!(summary["distinct"], distinct);
        stop
    }

    const BOOM: Event = Event::Fault(Fault::Assert, Stage::Next, 0);
    const RAISED: u32 = INV_EVAL_ERROR | 1;
    const PROPERTY: u32 = warpspec_abi::PRUNED_PROPERTY | 1;

    #[test]
    fn an_unnamed_build_takes_the_action_the_builds_around_it_share() {
        let at = |id: Option<u32>| id.map(Home::Action);
        let placed = |ids: &[Option<u32>], first, last| {
            let mut homes: Vec<_> = ids.iter().copied().map(at).collect();
            place(&mut homes, at(first), at(last));
            homes.into_iter().map(|home| home.map(Home::rank)).collect::<Vec<_>>()
        };
        let (a, b, c) = (Some(0), Some(1), Some(2));
        assert_eq!(placed(&[None, a, None, a], a, c), [a; 4]);
        assert_eq!(placed(&[b, None, None, b, c, None], a, c), [b, b, b, b, c, c]);
        // before action 1 comes action 0 too, and after it action 2
        assert_eq!(placed(&[None, b], a, c), [None, b]);
        assert_eq!(placed(&[a, b, None], a, c), [a, b, None]);
        assert_eq!(placed(&[a, None, c, None], a, c), [a, None, c, c]);
        assert_eq!(placed(&[None, None], a, a), [a, a]);
        assert_eq!(placed(&[None], None, None), [None]);
    }

    /// The first failure or stop of a pass, or why it cannot tell which that is
    type Met = Result<Option<Encounter<[u64; 2]>>, &'static str>;

    /// What a pass over `builds` meets, each in a slot or none of a model that names its slots'
    /// actions, and which counts it cannot tell
    fn met_by_name(builds: &[(Option<u32>, Event)]) -> (Met, Uncounted) {
        let mut row = Expansion::new();
        for (n, &(slot, event)) in (1..).zip(builds) {
            let home = slot.map(|slot| Home::Slot { slot, name: ["Next", "Next", "Other"][slot as usize] });
            let (outcome, code) = match event {
                Kept(code) => (BuildOutcome::Kept, code),
                Pruned(code) => (BuildOutcome::Pruned { code }, 0),
                Event::Fault(fault, stage, site) => (BuildOutcome::Failed { fault: fault.code() | stage.flag(), site }, 0),
            };
            row.push(home, 1, outcome, &[n, u64::from(code)]).unwrap();
        }
        let mut search = Search::<Script>::new(false, 2, true);
        let met = search.pass(&row, None).map_err(|failure| match failure {
            Failure::Unsettled(why) => why,
            failure => panic!("{failure:?}"),
        });
        (met, search.uncounted)
    }

    #[test]
    fn slots_of_one_name_hide_only_what_their_actions_decide() {
        let (first, second, other) = (Some(0), Some(1), Some(2));
        let checked = |builds: &[_], uncounted| {
            let (met, untold) = met_by_name(builds);
            assert!(matches!(met, Ok(Some(Encounter::Checked(Check { code: 1, .. }, _)))), "{met:?}");
            assert_eq!(untold, uncounted);
        };
        // TLC counts the later slot's successor if it is of the same action
        checked(&[(first, Kept(1)), (second, Kept(0))], Uncounted::Generated);
        checked(&[(first, Kept(1)), (None, Pruned(0)), (other, Kept(0))], Uncounted::Generated);
        checked(&[(first, Kept(0)), (second, Kept(1))], Uncounted::Nothing);
        checked(&[(first, Kept(1)), (other, Kept(0))], Uncounted::Nothing);
        checked(&[(first, Kept(0)), (None, Pruned(0)), (other, Kept(1))], Uncounted::Nothing);
        checked(&[(first, Kept(1)), (other, BOOM)], Uncounted::Nothing);
        // the error comes first only if it is in the failed check's action
        for builds in [&[(first, Kept(1)), (second, BOOM)][..], &[(first, Kept(1)), (None, BOOM)]] {
            let (met, _) = met_by_name(builds);
            assert!(matches!(met, Err(SAME_NAME)), "{met:?}");
        }
        for (builds, uncounted) in [
            (&[(first, Kept(0)), (second, BOOM)][..], Uncounted::Every),
            (&[(first, Kept(0)), (None, Pruned(0)), (other, BOOM)], Uncounted::Generated),
            (&[(first, Kept(0)), (other, BOOM)], Uncounted::Nothing),
            (&[(first, Kept(0)), (first, BOOM)], Uncounted::Nothing),
        ] {
            let (met, untold) = met_by_name(builds);
            assert!(matches!(met, Ok(Some(Encounter::Build(_)))), "{met:?}");
            assert_eq!(untold, uncounted);
        }
    }

    #[test]
    fn interrupted_printing_search_cannot_use_a_muted_walk() {
        let _runtime = crate::rt::test_support::runtime_alone();
        for first in [Pruned(PROPERTY), Pruned(1), Kept(1), BOOM] {
            BUILDS.with_borrow_mut(|row| *row = vec![(0, first), (2, Kept(0))]);
            let mut search = Search::<Script<true>>::new(false, 2, true);
            assert!(matches!(search.run(), Err(Failure::Unsettled(PRINTS))));
        }
        BUILDS.with_borrow_mut(|row| *row = vec![(0, Kept(0))]);
        let v = run::<Script<true>>(false, 2, false, true).unwrap();
        assert_eq!(v["generated_all"], 2);
        assert_eq!(v["distinct"], 2);
    }

    #[test]
    fn constraint_encoding_stops_are_not_tlc_errors() {
        let _runtime = crate::rt::test_support::runtime_alone();
        for stage in [Stage::Constraint, Stage::ActionConstraint] {
            for fault in [Fault::Overflow, Fault::Trap(TrapReason::Capacity)] {
                let limit = Event::Fault(fault, stage, warpspec_abi::NO_SITE);
                for first in [Kept(1), Pruned(1)] {
                    let stop = counted(&[(0, first), (1, limit)], 3, 1, 1);
                    assert_eq!(stop.cause, Cause::Overflow);
                    assert_eq!(stop.fault, Some(Failed { fault, stage, site: None }));
                }
                let replay = counted(&[(0, Kept(RAISED)), (2, limit)], 3, 3, 2);
                assert_eq!(replay.cause, Cause::Overflow);
                assert_eq!(replay.fault, Some(Failed { fault, stage, site: None }));
            }
            for (fault, site) in [
                (Fault::Module, 0),
                (Fault::Overflow, warpspec_abi::INCOMPLETE_SITE),
                (Fault::Overflow, warpspec_abi::GENERATED_SITE),
            ] {
                BUILDS.with_borrow_mut(|row| *row = vec![(0, Event::Fault(fault, stage, site))]);
                let mut search = Search::<Script>::new(false, 2, true);
                assert!(matches!(search.run(), Err(Failure::Unsettled(INCOMPLETE))));
            }
        }
    }

    #[test]
    fn skipped_pruned_property_keeps_new_and_seen_edges() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // the second iteration must follow the already seen edge from Init
        BUILDS.with_borrow_mut(|row| *row = vec![(0, Pruned(PROPERTY)), (2, Kept(0))]);
        let v = run::<Script>(false, 3, false, true).unwrap();
        assert_eq!(v["generated_all"], 7);
        assert_eq!(v["generated_in_model"], 4);
        assert_eq!(v["distinct"], 2);
        assert_eq!(v["extra"]["widths"], json!([1, 1]));
        assert_eq!(v["dfid"]["complete"], true);

        BUILDS.with_borrow_mut(|row| *row = vec![(0, Pruned(PROPERTY))]);
        let v = run::<Script>(false, 3, false, true).unwrap();
        assert_eq!(v["generated_all"], 2);
        assert_eq!(v["distinct"], 1);
        assert_eq!(v["dfid"]["complete"], true);
    }

    #[test]
    fn skipped_pruned_property_does_not_hide_a_later_failure() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let stop = counted(&[(0, Pruned(PROPERTY)), (2, Kept(1))], 2, 3, 2);
        assert_eq!(code(&stop), 1);
        let stop = counted(&[(0, Pruned(PROPERTY)), (2, BOOM)], 2, 2, 1);
        assert_eq!(stop.fault.unwrap().fault, Fault::Assert);
    }

    #[test]
    fn split_traces_cannot_resume_past_a_skipped_property() {
        let prefix = Collect {
            out: Vec::new(), gen_all: 1, interruption: Some(Interruption::Pruned(PROPERTY)),
        };
        let slots = ExpansionSlots {
            kept: vec![(2, [2, 0])], pruned: vec![(0, PROPERTY)], overflow: None,
        };
        assert!(matches!(from_slots::<Script>(&prefix, slots), Err(Failure::Unsettled(INCOMPLETE))));
    }

    #[test]
    fn a_passing_prune_is_not_a_counted_failed_build() {
        let mut prefix = Collect::new();
        prefix.generated();
        prefix.emit(&[1, 0]);
        prefix.generated();
        prefix.overflow();
        let slots = || ExpansionSlots {
            kept: vec![(0, [1, 0])],
            pruned: vec![],
            overflow: Some(OverflowAction::Slot { slot: 2, fault: Fault::Assert, stage: Stage::Next, site: Some(0) }),
        };
        assert!(matches!(from_slots::<Script>(&prefix, slots()), Err(Failure::Unsettled(UNPLACED))));

        // with no unplaced copy, the earlier action is complete
        prefix.gen_all = 1;
        let row = from_slots::<Script>(&prefix, slots()).unwrap();
        assert_eq!(row.complete.len(), 1);
        assert_eq!(row.complete[0].generated, 1);
        assert!(matches!(row.failed, Some(Failed { fault: Fault::Assert, .. })));
    }

    #[test]
    fn one_pruned_callback_does_not_prove_one_copy() {
        let mut prefix = Collect::new();
        prefix.generated();
        prefix.emit(&[1, 0]);
        prefix.generated();
        prefix.pruned(1);
        let slots = ExpansionSlots {
            kept: vec![(0, [1, 0])], pruned: vec![(4, 1)], overflow: None,
        };
        assert!(matches!(from_slots::<Script>(&prefix, slots), Err(Failure::Unsettled(UNPLACED))));

        // the ordered event supplies both copies even though search stopped at the first
        let mut row = Expansion::new();
        row.push(Some(Home::Action(0)), 1, BuildOutcome::Kept, &[1, 0]).unwrap();
        row.push(Some(Home::Action(2)), 2, BuildOutcome::Pruned { code: 1 }, &[2, 0]).unwrap();
        let mut search = Search::<Script>::new(false, 2, true);
        assert!(matches!(search.pass(&row, None), Ok(Some(Encounter::Checked(Check { code: 1, .. }, None)))));
        assert_eq!((search.tot.gen_all, search.tot.gen_in), (3, 1));
    }

    #[test]
    fn a_failed_build_discards_even_checked_members_of_its_action() {
        let _runtime = crate::rt::test_support::runtime_alone();
        for first in [Kept(1), Pruned(1)] {
            for slot in [0, 1] {
                let stop = counted(&[(0, first), (slot, BOOM)], 2, 1, 1);
                assert_eq!(stop.cause, Cause::Overflow);
                assert_eq!(stop.fault, Some(Failed { fault: Fault::Assert, stage: Stage::Next, site: Some(0) }));
            }
            let stop = counted(&[(0, first), (2, BOOM)], 2, 2, if matches!(first, Kept(_)) { 2 } else { 1 });
            assert_eq!(code(&stop), 1);
        }
        let stop = counted(&[(0, Pruned(1)), (1, Kept(0)), (1, Pruned(0))], 2, 4, 1);
        assert_eq!(code(&stop), 1);
    }

    #[test]
    fn post_generation_faults_cannot_complete_the_action() {
        let _runtime = crate::rt::test_support::runtime_alone();
        for cut in [
            Event::Fault(Fault::Module, Stage::Constraint, 0),
            Event::Fault(Fault::Module, Stage::ActionConstraint, 0),
            Event::Fault(Fault::Module, Stage::Next, warpspec_abi::GENERATED_SITE),
        ] {
            for events in [
                vec![(0, cut), (0, BOOM)],
                vec![(0, Kept(1)), (1, cut)],
                vec![(0, Pruned(1)), (0, cut)],
                vec![(0, cut), (1, Kept(1))],
                vec![(0, Kept(RAISED)), (2, cut)],
            ] {
                let stop = scripted(&events, 3).downcast::<crate::HostStop>().unwrap();
                assert_eq!(stop.reason, StopReason::Unsettled);
            }
            assert_eq!(code(&counted(&[(0, Kept(1)), (2, cut)], 3, 2, 2)), 1);
        }
    }

    #[test]
    fn only_complete_actions_count_on_the_first_pass_and_replay() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let stop = counted(&[(0, Pruned(0)), (0, Kept(1)), (2, BOOM), (4, Pruned(1))], 2, 3, 2);
        assert_eq!(code(&stop), 1);
        for (depth, generated) in [(2, 2), (3, 3)] {
            let stop = counted(&[(0, Kept(0)), (2, Kept(1)), (3, BOOM)], depth, generated, 2);
            assert_eq!(stop.fault.unwrap().fault, Fault::Assert);
        }
        let stop = counted(&[(0, Kept(RAISED)), (2, Pruned(1)), (3, BOOM)], 3, 3, 2);
        assert!(matches!(stop.replay, Some((RAISED, ReplaySeen::Raised { check: ReplayCheck::Next, .. }))));
        let stop = counted(&[(0, Kept(RAISED)), (0, Kept(1))], 3, 5, 3);
        assert_eq!(stop.replay, Some((RAISED, ReplaySeen::Violated(ViolatedCheck::Invariant))));
        let stop = counted(&[(0, Pruned(RAISED)), (0, Kept(1)), (2, BOOM)], 3, 5, 1);
        assert!(matches!(stop.replay, Some((RAISED, ReplaySeen::Raised { check: ReplayCheck::PrunedInvariant, .. }))));
    }

    #[test]
    fn a_later_pruned_check_cannot_fill_a_gap_in_a_split_trace() {
        let prefix = Collect {
            out: vec![[2, 1]], gen_all: 3, interruption: Some(Interruption::Build),
        };
        let slots = ExpansionSlots {
            kept: vec![(0, [2, 1])],
            pruned: vec![(4, 1)],
            overflow: Some(OverflowAction::Slot { slot: 2, fault: Fault::Assert, stage: Stage::Next, site: Some(0) }),
        };
        assert!(matches!(from_slots::<Script>(&prefix, slots), Err(Failure::Unsettled(UNPLACED))));
    }

    #[test]
    fn traps_retain_their_class_on_build_check_and_replay() {
        let _runtime = crate::rt::test_support::runtime_alone();
        for (trap, reason) in [(TrapReason::Unsupported, StopReason::Unsupported), (TrapReason::SetCharge, StopReason::Unsettled)] {
            let code = INV_OVERFLOW | trap.to_inv_bits() | 1;
            for event in [Event::Fault(Fault::Trap(trap), Stage::Next, warpspec_abi::NO_SITE), Kept(code), Pruned(code)] {
                for events in [vec![(0, event)], vec![(0, Kept(RAISED)), (2, event)]] {
                    let stop = scripted(&events, 3).downcast::<crate::HostStop>().unwrap();
                    assert_eq!(stop.reason, reason);
                    assert_eq!(stop.message, trap.description());
                }
            }
        }
        let trap = Fault::Trap(TrapReason::Capacity);
        let limit = Event::Fault(trap, Stage::Next, warpspec_abi::NO_SITE);
        for first in [Kept(1), Pruned(1)] {
            let stop = counted(&[(0, first), (1, limit)], 2, 1, 1);
            assert_eq!(stop.fault.unwrap().fault, trap);
            assert_eq!(stop.cause, Cause::Overflow);
        }
    }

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
    fn overflow_ends_its_trace_at_the_state_and_names_the_action() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // the old snapshot counts an extra copy without saying which action generated it
        let mut legacy = Search::<trace_overflow::Params>::new(false, 10, true);
        assert!(matches!(legacy.run(), Err(Failure::Unsettled(UNPLACED))));
        let args = crate::bfs::test_support::args("ordered_div");
        let stop = Models::with("ordered_div", CpuDfid { args: &args, max_depth: 10 })
            .unwrap().unwrap_err().downcast::<Stopped>().unwrap();
        assert_eq!(stop.cause, Cause::Overflow);
        assert_eq!(stop.summary.as_ref().unwrap()["generated_all"], 3);
        let r = stop.rendered().expect("a trace");
        assert_eq!(r.json["violation"], json!({"kind": "evaluation error", "name": "Up", "raised": "module", "site": 0, "stage": "next"}));
        assert_eq!(trace_states(&stop), vec![json!({"x": 0}), json!({"x": 1})]);
        assert!(r.text.starts_with("Error: Evaluating action Up failed computing a successor of state 2.\n"), "{}", r.text);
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
        assert_eq!(crate::generated::parse_inv_failure::<P>(P::invariants_hold(&P::load(&last_words::<P>(&stop)))).expect("a code"), inv);
    }

    #[test]
    fn pruned_successors_fail_invariants_like_tlc() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // the old snapshot names the pruned slot but not its multiplicity
        let mut legacy = Search::<trace_pruned::Params>::new(false, 10, false);
        assert!(matches!(legacy.run(), Err(Failure::Unsettled(UNPLACED))));
        type P = crate::search::test_support::pruned::Params;
        let stop = stopped::<P>(10);
        assert_eq!(stop.cause, Cause::Invariant { code: 1, failure: InvFailure::Violated("Inv") });
        assert_eq!(stop.summary.as_ref().unwrap()["generated_all"], 3);
        let xs: Vec<Value> = trace_states(&stop).iter().map(|s| s["x"].clone()).collect();
        assert_eq!(xs, vec![json!(0), json!(2)]);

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
