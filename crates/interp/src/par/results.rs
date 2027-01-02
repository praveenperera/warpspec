//! What workers hand the coordinator: bytes and the ranges of states in them, never a value or
//! a handle of the worker that made it

use std::ops::Range;

use crate::action::Act;
use crate::check::{Breach, CheckError, Checks, NextCause};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::live::{ReadAhead, StepRow};
use crate::load::Program;
use crate::startup::{ActionPart, Invariant, Ordinal};

/// One of TLC's actions, by its place among those startup split Next into. Every machine of the
/// run splits it alike, so the coordinator finds the action's name and arguments in its own
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ActionId(u32);

impl ActionId {
    pub(super) fn of(split: u64) -> Self {
        ActionId(u32::try_from(split).expect("the actions of one Next fit in memory"))
    }

    /// The action, as the coordinator `m` split it
    pub(crate) fn act<'a>(self, m: &'a Machine<'_>) -> R<&'a Act> {
        let action = m.actions.get().and_then(|all| all.get(self.0 as usize));
        action
            .map(|planned| &planned.act)
            .ok_or_else(|| Fault::Internal("a worker's action is not one startup split".into()))
    }
}

#[derive(Clone, Debug)]
pub(crate) struct SendBroken {
    pub in_compose: bool,
    pub action: Option<ActionId>,
    pub message: CheckError,
    pub cause: NextCause,
    /// The successor left incomplete, by variable, and its action
    pub partial: Option<(Vec<Option<Range<usize>>>, ActionId)>,
}

#[derive(Clone, Debug)]
pub(crate) enum SendFault {
    Unsupported(String),
    MaybeEval(String),
    Memory(String),
    Limit,
}

#[derive(Clone, Debug)]
pub(crate) enum SuccEntry {
    Kept {
        state: Range<usize>,
        derived_key: Option<Range<usize>>,
        hash: u64,
        action: ActionId,
        inv_breach: Option<(Ordinal<Invariant>, Breach)>,
        /// Result of action-property evaluation; stored as `Result` so an action-property
        /// error never preempts an invariant breach on the same newly discovered successor.
        act_prop: Result<Option<(Ordinal<ActionPart>, Breach)>, SendFault>,
        ahead: StepRow,
    },
    Pruned {
        state: Range<usize>,
        action: ActionId,
        inv_breach: Option<(Ordinal<Invariant>, Breach)>,
        act_prop: Result<Option<(Ordinal<ActionPart>, Breach)>, SendFault>,
    },
    ConstraintBroken {
        action: ActionId,
        message: CheckError,
        cause: NextCause,
        vars: Vec<Option<Range<usize>>>,
    },
}

/// What a worker writes of one parent's successors
#[derive(Clone, Debug, Default)]
pub(crate) struct Successors {
    /// The bytes every range in `entries` and in the parent's error is of
    pub buf: Vec<u8>,
    pub entries: Vec<SuccEntry>,
    pub composed: Composed,
    pub ahead: ReadAhead,
}

/// The intermediate states of top-level `\cdot` a parent's walk had counted at each successor,
/// kept where that count grows: a worker can walk past the successor the search stops at, into
/// compositions TLC never starts
#[derive(Clone, Debug, Default)]
pub(crate) struct Composed(pub(super) Vec<ComposedFrom>);

/// The intermediate states counted at successor `entry` and those after it, up to the next growth
#[derive(Clone, Copy, Debug)]
pub(super) struct ComposedFrom {
    entry: usize,
    count: u64,
}

impl Composed {
    /// Notes the `count` at successor `entry`, the next one the walk reached
    pub(super) fn note(&mut self, entry: usize, count: u64) {
        if count > self.0.last().map_or(0, |from| from.count) {
            self.0.push(ComposedFrom { entry, count });
        }
    }

    /// The intermediate states TLC has counted once it generates successor `entry`
    pub(crate) fn at(&self, entry: usize) -> u64 {
        let reached = self.0.partition_point(|from| from.entry <= entry);
        reached.checked_sub(1).map_or(0, |i| self.0[i].count)
    }
}

impl Successors {
    pub(super) fn capacity(&self) -> usize {
        self.buf.capacity()
            + self.entries.capacity() * size_of::<SuccEntry>()
            + self.composed.0.capacity() * size_of::<ComposedFrom>()
            + self.ahead.capacity()
    }
}

/// A parent the coordinator expands itself: the worker interned a string it lacks, or reached a
/// state one evaluation can change for the next ([`Carried`](super::Carried))
pub(super) struct HandBack;

/// What a worker made of one parent
pub(super) type ParentOutcome = Result<ParentResult, HandBack>;

/// One parent's successors as far as its worker walked, and how that walk ended
#[derive(Debug)]
pub(crate) struct ParentResult {
    pub out: Successors,
    pub end: WalkEnd,
}

/// How a worker's walk of one parent's successors ended, after generating `count` of them
#[derive(Debug)]
pub(crate) enum WalkEnd {
    Whole {
        count: u64,
    },
    /// TLC would report this error
    Broken {
        count: u64,
        error: SendBroken,
    },
    /// The worker has no answer for the rest of the walk
    Refused(SendFault),
}

impl ParentResult {
    /// A parent `fault` stopped before its first successor
    pub(super) fn refused(out: Successors, fault: SendFault) -> Self {
        Self {
            out,
            end: WalkEnd::Refused(fault),
        }
    }

    /// Whether the search stops at this parent, so it reaches no later one
    pub(super) fn stops(&self, prog: &Program, checks: Checks) -> bool {
        let ends_here = match self.end {
            WalkEnd::Whole { count } => count == 0 && prog.check_deadlock && checks == Checks::All,
            WalkEnd::Broken { .. } | WalkEnd::Refused(_) => true,
        };
        ends_here
            || self.out.entries.iter().any(|e| match e {
                SuccEntry::Kept { act_prop, .. } => !matches!(act_prop, Ok(None)),
                SuccEntry::Pruned {
                    inv_breach,
                    act_prop,
                    ..
                } => inv_breach.is_some() || !matches!(act_prop, Ok(None)),
                SuccEntry::ConstraintBroken { .. } => true,
            })
    }
}

/// States as the workers read them: the bytes, and where each state is in them
#[derive(Default)]
pub(crate) struct Encoded {
    pub buf: Vec<u8>,
    pub ranges: Vec<Range<usize>>,
}

/// The most bytes of buffers a window leaves the next one, so a few states with many successors
/// do not hold what they needed for the rest of the search
pub(super) const SPARE_BYTES: usize = 8 << 20;

/// The buffers of windows already committed, which later ones write to again
#[derive(Default)]
pub(super) struct Spare {
    pub(super) states: Encoded,
    pub(super) successors: Vec<Successors>,
    /// The capacity of `successors`
    pub(super) bytes: usize,
}

#[derive(Clone, Debug)]
pub(crate) enum InvResult {
    Ok(Option<(Ordinal<Invariant>, Breach)>),
    Fault(SendFault),
    InternedFresh,
}

/// What a worker made of one member of Init's first choice
pub(crate) enum InitMember {
    /// Its initial states, in Init's order, in one flat buffer, each with whether every
    /// invariant holds on it
    States {
        buf: Vec<u8>,
        states: Vec<(Range<usize>, bool)>,
    },
    /// Not walked to the end exactly as the coordinator would walk it: it met an error, a
    /// limit, a string or model value the coordinator has not interned, a set whose filter
    /// fingerprinting marks, more states than a worker holds for one member, or a state an
    /// invariant may fail on, after which the check may need none of its states
    GiveUp,
    /// Left for a later window, as the window's states filled its budget while it was walked;
    /// never the window's first member, so every window takes at least one
    Deferred,
}
