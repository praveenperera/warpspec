//! The shortest counterexample search, independent of the backend that computes successors
//!
//! A search that stopped on a failed invariant, a deadlock or an overflow records no parents, so the
//! trace explores the model again breadth first, only to the depth where it stopped, keeping
//! each level's states with their parent and the slot that built them. The backend expands
//! states in level order and reports each state's successors in the order Next emits them;
//! the first occurrence of each fingerprint is kept, in that order, so the trace is the one
//! every backend finds, the CPU runner's `host/src/trace.rs` included, and the one TLC's
//! single-worker search prints wherever the shortest path is unique. A path may end past its
//! last state at a successor the CONSTRAINT prunes, or at a pruned initial state, which TLC
//! checks but never explores

#[cfg(kani)]
use kani_keys::{HashSet, Index};
use std::collections::HashMap;
#[cfg(not(kani))]
use std::collections::HashSet;
use std::fmt;
use std::hash::{BuildHasherDefault, Hasher};
use warpspec_abi::{
    RaisedKind,
    check_order::CheckMode,
    search_counts::{
        BreadthFirst, ClosingTotals, ExpansionDelta, InitEnd, InitPrefix, InitTail, VisitEnd,
        WorkerStop,
    },
};

/// The most states a trace search keeps unless told otherwise, the runner's `--trace-limit`
pub const DEFAULT_LIMIT: u64 = 1 << 26;

/// The operation that raised before the fingerprint lookup completed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BeforeInsertion {
    /// Configured state constraint by index
    Constraint(u32),
    /// Configured action constraint by index
    ActionConstraint(u32),
    /// Fingerprint or VIEW
    View,
}

/// A concrete candidate before lookup, or after lookup with its discovery identity
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Candidate<K = u128> {
    /// A counted intermediate with no successor state.
    Intermediate,
    /// The raw state is distinct from the key, including under VIEW and symmetry
    Kept { state: Vec<u64>, key: K, code: u32 },
    /// No lookup, including when all checks pass
    Pruned { state: Vec<u64>, code: u32 },
    /// A constraint or fingerprint raised before lookup
    BeforeInsertion {
        check: BeforeInsertion,
        state: Vec<u64>,
        site: u64,
        raised: RaisedKind,
    },
    /// A failed build, with any words already assigned
    Fault {
        state: Vec<Option<u64>>,
        site: u64,
        raised: RaisedKind,
    },
    /// A build exceeded its encoding or hit a compiled trap
    Overflow {
        state: Vec<Option<u64>>,
        site: u64,
        reason: Option<warpspec_abi::TrapReason>,
    },
    /// A generated state with unassigned words
    Incomplete(Vec<Option<u64>>),
    /// A state the constraints keep whose fingerprint or invariants trapped. It has no key: any
    /// it came with may be another state's, so no search looks it up or goes past it
    Trapped(Vec<u64>),
}

/// Whether an invariant `code` names no invariant, which marks a state whose fingerprint or
/// invariants trapped ([`Candidate::Trapped`])
pub const fn trapped(code: u32) -> bool {
    code == warpspec_abi::INV_OVERFLOW
}

/// The result of looking up a kept key in discovery order
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Admission {
    /// First representative
    New,
    /// Index of the first representative, roots first
    Seen(u64),
}

/// A single physical emission before deduplication
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Build {
    /// Physical slot, not the TLC action number
    pub slot: u32,
    /// Family cursor immediately before the build
    pub cursor: Vec<u64>,
    /// Zero-based copy within this build
    pub copy: u32,
    /// Concrete result
    pub result: Candidate,
}

/// All emissions of one parent, including successful prunes and failed builds
pub type Row = Vec<Build>;

/// Checked initial emission
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Initial {
    /// Zero-based position before pruning and deduplication
    pub ordinal: u64,
    /// Raw result and admission
    pub result: Candidate<Admission>,
}

/// The physical and interpreter coordinates of one emission
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    /// Discovery index of the parent
    pub parent: u64,
    /// Zero-based position in this parent's full stream
    pub occurrence: u64,
    /// TLC action index
    pub action: u32,
    /// Zero-based emission within the TLC action, for interpreter replay
    pub action_index: u64,
    /// Physical slot
    pub slot: u32,
    /// Family cursor before the build
    pub cursor: Vec<u64>,
    /// Copy within this build
    pub copy: u32,
    /// Concrete result, even when not inserted
    pub result: Candidate<Admission>,
}

impl Edge {
    /// The logical replay position and the exact physical build that emitted it
    pub fn claim_occurrence(&self) -> warpspec_abi::wire::claim::Occurrence {
        warpspec_abi::wire::claim::Occurrence {
            action: self.action,
            emission: self.action_index,
            slot: self.slot,
            cursor: self.cursor.clone(),
            copy: self.copy,
        }
    }
}

/// Why serial reconstruction stopped
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderedEnd {
    /// Last initial emission failed
    Init,
    /// Last emission in the last row failed
    Successor,
    /// Last row generated nothing
    Deadlock,
}

/// The checked BFS prefix and the exact path into it, including the failing emission. Only
/// the ordered search builds one, so its indices always point into its own rows
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderedPath {
    /// All checked Init occurrences, indexed by ordinal
    roots: Vec<Initial>,
    /// Dequeues indexed by discovery number, then by parent-local occurrence
    rows: Vec<Vec<Edge>>,
    /// Index into roots
    initial: usize,
    /// (Parent discovery, emission index) pairs into rows
    steps: Vec<(usize, usize)>,
    /// First stop in serial order
    pub end: OrderedEnd,
    /// Search counts at the stop, excluding speculative work
    pub counts: WorkerStop,
}

impl OrderedPath {
    /// The exact transitions, including a pruned or failed last build
    pub fn edges(&self) -> impl Iterator<Item = &Edge> {
        self.steps.iter().map(|&(p, i)| &self.rows[p][i])
    }

    /// Every checked Init occurrence, indexed by ordinal
    pub fn roots(&self) -> &[Initial] {
        &self.roots
    }

    /// Every expanded state's checked emissions, indexed by discovery number, then by
    /// parent-local occurrence
    pub fn rows(&self) -> &[Vec<Edge>] {
        &self.rows
    }

    /// The index into `roots` of the initial state the path starts at
    pub fn initial(&self) -> usize {
        self.initial
    }

    /// The initial state the path starts at
    pub fn root(&self) -> &Initial {
        &self.roots[self.initial]
    }

    /// The path's steps as (parent discovery, emission index) pairs into `rows`
    pub fn steps(&self) -> &[(usize, usize)] {
        &self.steps
    }
}

/// What stopped the run, which the trace leads to
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A state whose invariant code (0 when every invariant holds) is this nonzero code, or
    /// a state the CONSTRAINT prunes that fails with it
    Invariant(u32),
    /// A state Next generates no successor from
    Deadlock,
    /// A state one of whose successors holds a value outside the state encoding
    Overflow,
}

/// States with the facts a search needs about each, as an `Expand` returns them
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct States {
    /// `words` words per state, back to back
    pub words: Vec<u64>,
    /// Each state's key: its 64-bit fingerprint, or its 128-bit one where the model keys on
    /// 128 bits, never cut to 64
    pub fingerprints: Vec<u128>,
    /// Each state's invariant code: 0, or the code of the first invariant that fails. A state
    /// whose code is [`trapped`] has no key, whatever `fingerprints` holds for it
    pub codes: Vec<u32>,
}

impl States {
    pub fn len(&self) -> usize {
        self.fingerprints.len()
    }

    pub fn is_empty(&self) -> bool {
        self.fingerprints.is_empty()
    }
}

/// A successor the CONSTRAINT or ACTION_CONSTRAINT prunes that fails an invariant, which TLC
/// checks though it never explores it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrunedKid {
    /// Its parent, by index into the run
    pub parent: u32,
    /// The slot that built it, or `NO_SLOT` from a backend that names slots only along a path
    /// once it is found
    pub slot: u32,
    /// The invariant code it fails with
    pub code: u32,
    /// How many kept successors of `parent` Next emitted before this pruned successor, so
    /// kept successor `j` (0-based within `parent`) precedes this pruned successor iff
    /// `j < after_kids`
    pub after_kids: u32,
    /// The slot's family cursor before the build, which builds it again from the parent;
    /// empty where `slot` is `NO_SLOT`
    pub it: Vec<u64>,
}

/// The successors of the first `done` states of a run
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Expansion {
    /// How many states of the run, from its first, this expanded: at least one, and fewer
    /// than all only when their successors would not fit in the backend's memory at once
    pub done: usize,
    /// The first expanded state, by index into the run, from which Next generates nothing
    pub dead: Option<usize>,
    /// The first expanded state, by index into the run, one of whose successors holds a value
    /// outside the encoding (a sequence a pruned successor cuts short included), with the
    /// slot that first builds one and the overflow site its failed check left, when the
    /// backend reads it
    pub over: Option<(usize, u32, Option<u64>)>,
    /// The pruned successors that fail an invariant, grouped by parent in the run's order
    /// and in the order Next emits them within a parent
    pub pruned: Vec<PrunedKid>,
    /// Every successor the CONSTRAINT keeps, grouped by parent in the run's order and in the
    /// order Next emits them within a parent
    pub kids: States,
    /// Each kid's parent, by index into the run
    pub parents: Vec<u32>,
    /// The slot that built each kid, or `NO_SLOT` from a backend that names slots only along
    /// a path once it is found
    pub slots: Vec<u32>,
}

/// Whether a trapped successor of slot `trap` comes before its parent's overflow at slot
/// `over`. Next runs the slots in order, but nothing orders the builds of one slot, so there the
/// trapped one counts as first
fn trap_precedes_overflow(trap: u32, over: u32) -> bool {
    trap <= over
}

/// Bounds from the count pass over every expansion used to find a trace
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RecoveryCounts {
    /// Largest number generated by any one parent, before pruning
    pub maximum: u32,
    /// Some generated successor was absent from the emitted edges
    pub pruned: bool,
    /// Some build failed, possibly later in the action TLC must finish
    pub failed: bool,
}

/// A backend's successor function, run over many states at once
pub trait Expand {
    type Error: fmt::Display;

    /// Complete Init stream in enumeration order, or None for display-only expanders
    fn ordered_init(&mut self) -> Result<Option<Vec<Candidate>>, Self::Error> {
        Ok(None)
    }

    /// Complete rows for a nonempty prefix of the supplied parents
    fn ordered_expand(&mut self, _states: &[u64]) -> Result<Option<Vec<Row>>, Self::Error> {
        Ok(None)
    }

    /// TLC action by physical slot, absent on display-only expanders
    fn action_ids(&self) -> &[u32] {
        &[]
    }

    /// Whether the model checks deadlock (`CHECK_DEADLOCK`), so an empty row stops the
    /// ordered walk; no default, so no expander reports deadlocks the model does not check
    fn check_deadlock(&self) -> bool;

    /// Trace recovery bounds when the backend counts builds before pruning
    fn recovery_counts(&self) -> Option<RecoveryCounts> {
        None
    }

    /// Words per state
    fn words(&self) -> usize;

    /// Init's states that satisfy the CONSTRAINT, in Init's order
    fn init(&mut self) -> Result<States, Self::Error>;

    /// The successors of `states` (`words` words each, at least one and at most `max_run`
    /// states), or of as many of its first states as fit at once
    fn expand(&mut self, states: &[u64]) -> Result<Expansion, Self::Error>;

    /// `expand` for a display search, which holds the keys `seen` already: the backend may
    /// leave out a successor whose key `seen` holds, counting only the successors it returns
    /// in a pruned successor's `after_kids`, and may give such a successor any invariant code
    /// that is not [`trapped`], as the search never checks it again
    fn expand_unseen(
        &mut self,
        states: &[u64],
        seen: &(dyn Seen + Sync),
    ) -> Result<Expansion, Self::Error> {
        let _ = seen;
        self.expand(states)
    }

    /// Called before a search expands the first state of each level, with the level's depth
    /// from 0 for Init's states
    fn level(&mut self, depth: usize) {
        let _ = depth;
    }

    /// Called when the search drops ancestor path history (for example once `Keep::Settle`
    /// passes its limit or `Keep::Frontier` begins) and keeps only the frontier from then on
    fn drop_paths(&mut self) {}

    /// Every invariant code kept initial state `i` (by index into `init`'s states) fails, in
    /// the cfg's order, where the backend checks each as TLC's `-continue` does on an initial
    /// state; None where it knows only `codes[i]`, the first
    fn init_failures(&self, i: usize) -> Option<&[u32]> {
        let _ = i;
        None
    }

    /// The most states `expand` takes at once
    fn max_run(&self) -> usize;

    /// The checks Init's states the CONSTRAINT prunes fail, each 0 or its invariant code, in
    /// the order of the model's `init_pruned`
    fn init_pruned(&self) -> &[u32];

    /// The place in Init's order of each kept initial state, then each `init_pruned` entry;
    /// empty when the places are the entries' own indices
    fn init_at(&self) -> &[u32] {
        &[]
    }
}

/// A state the CONSTRAINT prunes that a path ends in, which no level of the search holds
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrunedEnd {
    /// The successor slot `slot` builds from the path's last state with its family cursor at
    /// `it`
    Successor { slot: u32, it: Vec<u64> },
    /// The initial state at this index of the model's `init_pruned`, the path having no
    /// state before it
    Init(usize),
}

/// How a path ends
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    /// At its last state, which fails or which the walk stopped at
    Last,
    /// At its last state, whose successor slot (the first) first holds a value outside the
    /// encoding, with the overflow site its failed check left (the second), when known: 0
    /// for an error TLC raises too, else an entry of the generator's `site:` table
    Overflow(u32, Option<u64>),
    /// Past its states, at a state the CONSTRAINT prunes that fails an invariant
    Pruned(PrunedEnd),
}

/// A path from an initial state to a failing state: the shortest under `reconstruct`, the
/// random walk's own under `label`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    /// The states, `words` words each, from an initial state to the last one the search
    /// keeps; empty only for a path that ends at a pruned initial state
    pub states: Vec<Vec<u64>>,
    /// The slot that takes `states[i]` to `states[i + 1]`
    pub slots: Vec<u32>,
    pub end: End,
}

impl Path {
    /// The states the trace shows, the pruned one it ends in included
    pub fn len(&self) -> usize {
        self.states.len() + usize::from(matches!(self.end, End::Pruned(_)))
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// Why no trace was found
#[derive(Debug)]
pub enum Error<E> {
    /// The backend omitted or contradicted occurrence evidence
    Evidence(&'static str),
    /// The search needed more states than `--trace-limit`
    Limit(u64),
    /// Every reachable state was explored without reaching the reported failure
    Unreached(u64),
    /// No action of Next takes a given path's state `i` (from 0) to the next one, or under an
    /// invariant target, no successor of its last state fails with the target's code
    Broken(usize),
    /// The backend failed
    Expand(E),
}

impl<E: fmt::Display> fmt::Display for Error<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Evidence(message) => f.write_str(message),
            Error::Limit(limit) => {
                write!(f, "the trace search passed --trace-limit ({limit} states)")
            }
            Error::Unreached(total) => write!(
                f,
                "the trace search explored {total} states without reaching the failure the run reported"
            ),
            Error::Broken(i) => write!(
                f,
                "no action of Next takes trace state {} to the state after it",
                i + 1
            ),
            Error::Expand(e) => write!(f, "{e}"),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> std::error::Error for Error<E> {}

const TRAPPED_STEP: &str =
    "the trace reached a state whose fingerprint or invariants trapped before its next step";

/// The first successor of an expansion that trapped, by index into `kids`
fn first_trapped(kids: &States) -> Option<usize> {
    kids.codes.iter().position(|&code| trapped(code))
}

/// The path through `states` (`words` words each, from an initial state), each a successor
/// the CONSTRAINT keeps of the one before, as a random walk reached them, to where `target`
/// says the walk failed. Each step's slot is the first that builds the next state, as the CPU
/// runner names it (host/src/trace.rs `path_through`). Under an invariant code the path goes on
/// to the first successor of its last state that fails with it, as the walk checked every
/// successor of the state it failed at, or failing none, to the first pruned successor that
/// does; at an overflow it names the slot that overflowed from its last state; at a deadlock
/// it ends at its last state. Nothing past a trapped successor of a state is read, so a step
/// or failure that is not met before it is refused
pub fn label<X: Expand>(
    x: &mut X,
    mut states: Vec<Vec<u64>>,
    target: Target,
) -> Result<Path, Error<X::Error>> {
    let w = x.words().max(1);
    let n = states.len();
    if n == 0 {
        return Err(Error::Broken(0));
    }
    if let Some(i) = states.iter().position(|s| s.len() != w) {
        return Err(Error::Broken(i));
    }
    let flat = states.concat();
    let mut slots = Vec::with_capacity(n);
    let mut start = 0;
    // the last state is expanded apart below, for how the walk ended there
    while start + 1 < n {
        let len = x.max_run().max(1).min(n - 1 - start);
        let out = x
            .expand(&flat[start * w..(start + len) * w])
            .map_err(Error::Expand)?;
        assert!(
            (1..=len).contains(&out.done),
            "a backend expanded {} of {len} states",
            out.done
        );
        let mut trapped_parent = None;
        for k in 0..out.kids.len() {
            let i = start + out.parents[k] as usize;
            if trapped(out.kids.codes[k]) {
                trapped_parent = Some(i);
            }
            if trapped_parent == Some(i) {
                if slots.len() == i {
                    return Err(Error::Evidence(TRAPPED_STEP));
                }
                continue;
            }
            // the kids come grouped by parent, so the first match is the first slot's
            if slots.len() == i && out.kids.words[k * w..(k + 1) * w] == *states[i + 1] {
                slots.push(out.slots[k]);
            }
        }
        start += out.done;
        if slots.len() < start {
            return Err(Error::Broken(slots.len()));
        }
    }
    let end = match target {
        Target::Deadlock => End::Last,
        Target::Overflow => {
            let out = x.expand(&flat[(n - 1) * w..]).map_err(Error::Expand)?;
            let trap = first_trapped(&out.kids);
            match (out.over, trap) {
                (Some((0, slot, _)), Some(k)) if trap_precedes_overflow(out.slots[k], slot) => {
                    return Err(Error::Evidence(TRAPPED_STEP));
                }
                (Some((0, slot, site)), _) => End::Overflow(slot, site),
                _ => return Err(Error::Broken(n - 1)),
            }
        }
        Target::Invariant(code) => {
            let out = x.expand(&flat[(n - 1) * w..]).map_err(Error::Expand)?;
            // pick whichever failing successor (kept or pruned) Next emitted first
            let trap = first_trapped(&out.kids);
            let read = trap.unwrap_or(out.kids.len());
            let kept = (0..read).find(|&k| out.kids.codes[k] == code);
            let pruned = out
                .pruned
                .into_iter()
                .find(|p| p.code == code && p.after_kids as usize <= read);
            match (kept, pruned) {
                (Some(k), Some(p)) if (p.after_kids as usize) <= k => {
                    End::Pruned(PrunedEnd::Successor {
                        slot: p.slot,
                        it: p.it,
                    })
                }
                (Some(k), _) => {
                    states.push(out.kids.words[k * w..(k + 1) * w].to_vec());
                    slots.push(out.slots[k]);
                    End::Last
                }
                (None, Some(p)) => End::Pruned(PrunedEnd::Successor {
                    slot: p.slot,
                    it: p.it,
                }),
                (None, None) if trap.is_some() => return Err(Error::Evidence(TRAPPED_STEP)),
                (None, None) => return Err(Error::Broken(n - 1)),
            }
        }
    };
    Ok(Path { states, slots, end })
}

/// The path to the initial state at index `j` of the model's `init_pruned`, which fails an
/// invariant before any state is explored
pub fn pruned_init(j: usize) -> Path {
    Path {
        states: Vec::new(),
        slots: Vec::new(),
        end: End::Pruned(PrunedEnd::Init(j)),
    }
}

/// Finds a shortest path to a state that fails as `target` says, keeping at most `limit`
/// states and buffering at most `limit` successors of a level, under the CPU runner's rules
/// so both find a trace, or pass the limit, on the same models. A state failing with the
/// reported invariant code ends the path even when another invariant fails at the same
/// depth: the run may have stopped on it before it saw the rest of its level. When both kept
/// and pruned successors fail with the code in the same level, whichever Next emitted first
/// (in level and per-parent emission order) wins, matching TLC
pub fn reconstruct<X: Expand>(
    x: &mut X,
    target: Target,
    limit: u64,
) -> Result<Path, Error<X::Error>> {
    let want = move |code: u32| matches!(target, Target::Invariant(w) if code == w);
    let goal = match target {
        Target::Deadlock => Goal::Deadlock,
        Target::Overflow => Goal::Overflow,
        Target::Invariant(_) => Goal::Invariant {
            kept: Some(&want),
            pruned: Some(&want),
        },
    };
    let r = single(x, goal, limit)?;
    Ok(r.path.expect("a search that keeps its paths has one"))
}

/// The first state, kept or pruned, that fails any invariant in TLC's order, with the code
/// it fails with
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FirstInvariant {
    pub path: Path,
    pub code: u32,
}

/// `reconstruct` for the first failure of any invariant in TLC's order, whatever its code:
/// a run's level reports the lowest code it saw, while TLC stops at the first state, in its
/// level and per-parent emission order, that fails any invariant. `is_invariant` tells a
/// pruned successor's invariant code from the model's other pruned codes
pub fn reconstruct_first_invariant<X: Expand>(
    x: &mut X,
    is_invariant: &dyn Fn(u32) -> bool,
    limit: u64,
) -> Result<FirstInvariant, Error<X::Error>> {
    let want = |code: u32| code != 0 && is_invariant(code);
    let r = single(
        x,
        Goal::Invariant {
            kept: Some(&want),
            pruned: Some(&want),
        },
        limit,
    )?;
    let code = r.code.expect("an invariant search ends at a failing state");
    let path = r.path.expect("a search that keeps its paths has one");
    Ok(FirstInvariant { path, code })
}

/// `reconstruct_goals` for one goal under `Keep::Paths(limit)`
fn single<X: Expand>(x: &mut X, goal: Goal<'_>, limit: u64) -> Result<Reached, Error<X::Error>> {
    let mut found = reconstruct_goals(x, &[goal], Keep::Paths(limit))?;
    match found.pop().expect("one result per goal") {
        Ok(r) => Ok(r),
        Err(Missed::Limit(limit)) => Err(Error::Limit(limit)),
        Err(Missed::Unreached(total)) => Err(Error::Unreached(total)),
    }
}

/// What one goal of a display search looks for
#[derive(Clone, Copy)]
pub enum Goal<'a> {
    /// The first state, in level order, from which Next generates nothing
    Deadlock,
    /// The first state, in level order, one of whose successors holds a value outside the
    /// encoding
    Overflow,
    /// The first state, in level and per-parent emission order, whose invariant code passes
    /// `kept` where the search keeps it (an initial state included) or `pruned` where the
    /// CONSTRAINT or ACTION_CONSTRAINT prunes it; None admits no state of that kind. A kept
    /// initial state passes when any code [`Expand::init_failures`] lists for it does
    Invariant {
        kept: Option<&'a dyn Fn(u32) -> bool>,
        pruned: Option<&'a dyn Fn(u32) -> bool>,
    },
}

impl Goal<'_> {
    fn scans(&self) -> bool {
        !matches!(self, Goal::Invariant { .. })
    }

    fn kept(&self, code: u32) -> bool {
        matches!(self, Goal::Invariant { kept: Some(want), .. } if want(code))
    }

    fn pruned(&self, code: u32) -> bool {
        matches!(self, Goal::Invariant { pruned: Some(want), .. } if want(code))
    }
}

/// How much of the explored model a display search keeps
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Keep {
    /// Every level, for a path to each goal; a goal still open once the search holds more
    /// than this many states, or buffers more successors of one level, misses with
    /// [`Missed::Limit`]
    Paths(u64),
    /// Every level while the search holds at most this many states and buffers at most this
    /// many successors of one level, then only the frontier: a goal reached after that has
    /// no path but is still reached
    Settle(u64),
    /// Only the frontier: no goal has a path (but a pruned initial state's), and no limit
    /// applies
    Frontier,
}

/// The last state a search keeps on the way to a goal: the failing state, or the parent
/// of the pruned or overflowing successor the goal ends at
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Last {
    pub state: Vec<u64>,
    /// Its level, from 0 for Init's states
    pub depth: usize,
    /// Its place in its level, in the search's order
    pub place: usize,
}

/// A goal a display search reached
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reached {
    /// How the path ends, as [`Path::end`]
    pub end: End,
    /// The invariant code the goal ends at, for an invariant goal
    pub code: Option<u32>,
    /// Where it ends; None only for a pruned initial state, which no level holds
    pub last: Option<Last>,
    /// The path to it; None where [`Keep`] gave the levels up before the goal was reached
    pub path: Option<Path>,
}

/// Why a goal of a display search was not reached
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Missed {
    /// The search needed more states than this limit
    Limit(u64),
    /// Every reachable state, this many, was explored without reaching the goal
    Unreached(u64),
}

impl fmt::Display for Missed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Missed::Limit(limit) => Error::<String>::Limit(limit).fmt(f),
            Missed::Unreached(total) => Error::<String>::Unreached(total).fmt(f),
        }
    }
}

impl std::error::Error for Missed {}

/// The keys a display search holds, so a backend can skip work on a successor it has
/// already seen, such as checking its invariants
pub trait Seen {
    /// Whether an earlier level already holds a state with this key; such a successor never
    /// counts against the current level's buffered limit and may be omitted from the expansion
    fn contains(&self, key: u128) -> bool;

    /// Whether an earlier batch of the current level already holds a state with this key; such
    /// a successor still counts against the current level's buffered limit, so the backend
    /// keeps emitting it, but its invariants need not be checked again
    fn in_level(&self, key: u128) -> bool;
}

/// One breadth-first search for every goal in `goals` at once, which runs to the depth of
/// the deepest; a result per goal, in order. Each goal's state is the first that
/// [`reconstruct`] would find for it alone, under the same limits
pub fn reconstruct_goals<X: Expand>(
    x: &mut X,
    goals: &[Goal<'_>],
    keep: Keep,
) -> Result<Vec<Result<Reached, Missed>>, Error<X::Error>> {
    let limit = match keep {
        Keep::Paths(limit) | Keep::Settle(limit) => limit,
        Keep::Frontier => u64::MAX,
    };
    let mut visit = DisplaySearch {
        goals,
        found: vec![None; goals.len()],
        done: vec![None; goals.len()],
        keep,
        trapped: false,
    };
    match walk(x, limit, &mut visit) {
        Ok(()) => {}
        Err(Error::Unreached(total)) => {
            for done in visit.done.iter_mut().filter(|d| d.is_none()) {
                *done = Some(Err(Missed::Unreached(total)));
            }
        }
        Err(e) => return Err(e),
    }
    Ok(visit
        .done
        .into_iter()
        .map(|d| d.expect("a finished search settles every goal"))
        .collect())
}

#[derive(Clone, Copy)]
enum Origin {
    Init(usize),
    Step {
        parent: usize,
        slot: u32,
        occurrence: usize,
    },
}

// both key widths already contain fingerprints
#[derive(Default)]
struct IdHash(u64);

impl Hasher for IdHash {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = self.0.rotate_left(8) ^ u64::from(*b);
        }
    }
    fn write_u64(&mut self, key: u64) {
        self.0 = key
    }
    fn write_u128(&mut self, key: u128) {
        self.0 = key as u64 ^ (key >> 64) as u64
    }
}

/// Visited keys for a display search: 64-bit by default (matching GPU and narrow CPU models)
/// and promoted to 128-bit only if a wide fingerprint is inserted
enum Keys {
    Narrow(HashSet<u64, BuildHasherDefault<IdHash>>),
    Wide(HashSet<u128, BuildHasherDefault<IdHash>>),
}

impl Default for Keys {
    fn default() -> Self {
        Self::Narrow(HashSet::default())
    }
}

impl Keys {
    fn contains(&self, key: &u128) -> bool {
        match self {
            Self::Narrow(set) => u64::try_from(*key).is_ok_and(|k| set.contains(&k)),
            Self::Wide(set) => set.contains(key),
        }
    }

    fn insert(&mut self, key: u128) -> bool {
        match self {
            Self::Narrow(set) => {
                if let Ok(k) = u64::try_from(key) {
                    return set.insert(k);
                }
                let mut wide: HashSet<u128, BuildHasherDefault<IdHash>> =
                    HashSet::with_capacity_and_hasher(set.len() + 1, BuildHasherDefault::default());
                wide.extend(set.drain().map(u128::from));
                let inserted = wide.insert(key);
                *self = Self::Wide(wide);
                inserted
            }
            Self::Wide(set) => set.insert(key),
        }
    }

    fn absorb(&mut self, other: &mut Self) {
        match (self, other) {
            (Self::Narrow(a), Self::Narrow(b)) => a.extend(b.drain()),
            (Self::Wide(a), Self::Wide(b)) => a.extend(b.drain()),
            (Self::Wide(a), Self::Narrow(b)) => a.extend(b.drain().map(u128::from)),
            (this @ Self::Narrow(_), Self::Wide(b)) => {
                let Self::Narrow(a) = std::mem::take(this) else {
                    unreachable!();
                };
                let mut wide: HashSet<u128, BuildHasherDefault<IdHash>> =
                    HashSet::with_capacity_and_hasher(
                        a.len() + b.len(),
                        BuildHasherDefault::default(),
                    );
                wide.extend(a.into_iter().map(u128::from));
                wide.extend(b.drain());
                *this = Self::Wide(wide);
            }
        }
    }
}

struct Display {
    seen: Keys,
    fresh: Keys,
    /// Each discovered successor's parent and slot, while the search keeps its paths
    parents: Vec<usize>,
    slots: Vec<u32>,
    /// Whether every level is kept, so `parents` and `slots` cover every successor
    paths: bool,
    roots: usize,
    /// States discovered so far, roots included
    count: usize,
    /// The discovery index of the first state `words` holds, past 0 once levels are dropped
    base: usize,
    /// The first discovery index of the level being expanded, and its depth
    level_start: usize,
    depth: usize,
    /// Levels started so far
    levels: usize,
}

impl Default for Display {
    fn default() -> Self {
        Self {
            seen: Keys::default(),
            fresh: Keys::default(),
            parents: Vec::new(),
            slots: Vec::new(),
            paths: true,
            roots: 0,
            count: 0,
            base: 0,
            level_start: 0,
            depth: 0,
            levels: 0,
        }
    }
}

impl Display {
    /// Gives up the paths: the levels before the one being expanded are dropped at the next
    /// level
    fn drop_paths(&mut self) {
        self.paths = false;
        self.parents = Vec::new();
        self.slots = Vec::new();
    }
}

#[cfg(not(kani))]
type Index<K> = HashMap<K, u32, BuildHasherDefault<IdHash>>;

#[derive(Default)]
struct Evidence {
    narrow: Index<u64>,
    wide: Index<u128>,
    origins: Vec<Origin>,
}

// discovery order is dequeue order, even across partial backend batches
struct Queue<H = Evidence> {
    width: usize,
    words: Vec<u64>,
    history: H,
    level_end: usize,
    held: u64,
    limit: u64,
}

impl Queue<Display> {
    fn discover(&mut self, key: u128, state: &[u64], parent: usize, slot: u32) -> bool {
        // same-level duplicates count against the limit but need no second parent
        if self.history.seen.contains(&key) {
            return false;
        }
        self.held = self.held.saturating_add(1);
        if !self.history.fresh.insert(key) {
            return false;
        }
        self.words.extend_from_slice(state);
        if self.history.paths {
            self.history.parents.push(parent);
            self.history.slots.push(slot);
        }
        self.history.count += 1;
        true
    }

    /// The state at discovery index `id`, which must not be dropped
    fn state(&self, id: usize) -> &[u64] {
        let at = (id - self.history.base) * self.width;
        &self.words[at..at + self.width]
    }
}

/// The keys a display search holds as it expands a batch: earlier levels' and the level it
/// is discovering
struct SeenView<'a> {
    seen: &'a Keys,
    fresh: &'a Keys,
}

impl Seen for SeenView<'_> {
    fn contains(&self, key: u128) -> bool {
        self.seen.contains(&key)
    }

    fn in_level(&self, key: u128) -> bool {
        self.fresh.contains(&key)
    }
}

impl Queue {
    fn insert<E>(
        &mut self,
        key: u128,
        state: &[u64],
        origin: Origin,
    ) -> Result<Admission, Error<E>> {
        let id = u32::try_from(self.history.origins.len())
            .map_err(|_| Error::Evidence("ordered index overflow"))?;
        // partition by value so a zero high word always uses the same table
        let first = match u64::try_from(key) {
            Ok(low) => *self.history.narrow.entry(low).or_insert(id),
            Err(_) => *self.history.wide.entry(key).or_insert(id),
        };
        if first != id {
            return Ok(Admission::Seen(first.into()));
        }
        self.words.extend_from_slice(state);
        self.history.origins.push(origin);
        Ok(Admission::New)
    }

    fn chain(&self, mut at: Origin) -> (usize, Vec<(usize, u32, usize)>) {
        let mut steps = Vec::new();
        loop {
            match at {
                Origin::Init(i) => {
                    steps.reverse();
                    return (i, steps);
                }
                Origin::Step {
                    parent,
                    slot,
                    occurrence,
                } => {
                    steps.push((parent, slot, occurrence));
                    at = self.history.origins[parent];
                }
            }
        }
    }
}

// display searches have goals and level-wide limits; verification stops at
// the first serial failure and cannot consume the display buffers
trait Visit<X: Expand> {
    type History: Default;
    fn advance(q: &mut Queue<Self::History>) -> usize;
    type Output;
    fn seed(&mut self, x: &mut X, q: &mut Queue<Self::History>) -> Result<(), Error<X::Error>>;
    fn batch(
        &mut self,
        x: &mut X,
        q: &mut Queue<Self::History>,
        start: usize,
        len: usize,
    ) -> Result<usize, Error<X::Error>>;
    fn finish(
        &mut self,
        x: &mut X,
        q: &mut Queue<Self::History>,
        level_done: bool,
    ) -> Result<Option<Self::Output>, Error<X::Error>>;
}

fn walk<X: Expand, V: Visit<X>>(
    x: &mut X,
    limit: u64,
    visit: &mut V,
) -> Result<V::Output, Error<X::Error>> {
    let mut q = Queue {
        width: x.words().max(1),
        words: vec![],
        history: V::History::default(),
        level_end: 0,
        held: 0,
        limit,
    };
    visit.seed(x, &mut q)?;
    let mut start = 0;
    let mut depth = 0;
    loop {
        let level_done = start == q.level_end;
        if let Some(path) = visit.finish(x, &mut q, level_done)? {
            return Ok(path);
        }
        if level_done {
            q.level_end = V::advance(&mut q);
            q.held = 0;
            if start == q.level_end {
                return Err(Error::Unreached(start as u64));
            }
            x.level(depth);
            depth += 1;
        }
        let len = x.max_run().max(1).min(q.level_end - start);
        let done = visit.batch(x, &mut q, start, len)?;
        if !(1..=len).contains(&done) {
            return Err(Error::Evidence("invalid expanded prefix"));
        }
        start += done;
    }
}

/// Where a goal's state was met: the state (or the parent of the successor it ends at) by
/// discovery index with its level and place there, how its path ends and its code
#[derive(Clone)]
struct Hit {
    id: usize,
    depth: usize,
    place: usize,
    end: End,
    code: Option<u32>,
}

/// What a goal's search does at the end of a batch
enum Judged {
    Wait,
    OverLimit,
    Resolve,
}

struct DisplaySearch<'a, 'g> {
    goals: &'a [Goal<'g>],
    found: Vec<Option<Hit>>,
    done: Vec<Option<Result<Reached, Missed>>>,
    keep: Keep,
    /// Whether the search ended at a trapped successor, past which nothing is read
    trapped: bool,
}

impl DisplaySearch<'_, '_> {
    /// Records `hit` for each open goal not yet met that `test` admits
    fn meet(&mut self, test: impl Fn(&Goal<'_>) -> bool, hit: impl Fn() -> Hit) {
        for (g, goal) in self.goals.iter().enumerate() {
            if self.done[g].is_none() && self.found[g].is_none() && test(goal) {
                self.found[g] = Some(hit());
            }
        }
    }

    fn reached(q: &Queue<Display>, hit: Hit, path: bool) -> Reached {
        if let End::Pruned(PrunedEnd::Init(j)) = hit.end {
            return Reached {
                end: hit.end,
                code: hit.code,
                last: None,
                path: Some(pruned_init(j)),
            };
        }
        let last = Last {
            state: q.state(hit.id).to_vec(),
            depth: hit.depth,
            place: hit.place,
        };
        let path = path.then(|| {
            let mut at = hit.id;
            let mut states = Vec::new();
            let mut slots = Vec::new();
            loop {
                states.push(q.state(at).to_vec());
                let Some(index) = at.checked_sub(q.history.roots) else {
                    break;
                };
                slots.push(q.history.slots[index]);
                at = q.history.parents[index];
            }
            states.reverse();
            slots.reverse();
            Path {
                states,
                slots,
                end: hit.end.clone(),
            }
        });
        Reached {
            end: hit.end,
            code: hit.code,
            last: Some(last),
            path,
        }
    }

    /// What goal `g` does now, under the CPU runner's limits while the paths are kept
    fn judge(&self, g: usize, q: &Queue<Display>, level_done: bool) -> Judged {
        let found = self.found[g].as_ref();
        if !q.history.paths {
            return match found {
                Some(_) => Judged::Resolve,
                None => Judged::Wait,
            };
        }
        let scan = self.goals[g].scans();
        if scan && found.is_none() && !level_done {
            return Judged::Wait;
        }
        if (!scan || found.is_none()) && q.held > q.limit {
            return Judged::OverLimit;
        }
        if !level_done && !scan {
            return Judged::Wait;
        }
        let pruned_end =
            found.is_some_and(|h| matches!(h.end, End::Pruned(PrunedEnd::Successor { .. })));
        if q.history.count as u64 > q.limit && !(pruned_end || scan && found.is_some()) {
            return Judged::OverLimit;
        }
        match found {
            Some(_) => Judged::Resolve,
            None => Judged::Wait,
        }
    }
}

impl<X: Expand> Visit<X> for DisplaySearch<'_, '_> {
    type Output = ();
    type History = Display;
    fn advance(q: &mut Queue<Display>) -> usize {
        let h = &mut q.history;
        h.seen.absorb(&mut h.fresh);
        if !h.paths {
            // only the level about to be expanded is needed
            let cut = (q.level_end - h.base) * q.width;
            q.words.drain(..cut);
            h.base = q.level_end;
        }
        if h.levels > 0 {
            h.depth += 1;
        }
        h.levels += 1;
        h.level_start = q.level_end;
        h.count
    }

    fn seed(&mut self, x: &mut X, q: &mut Queue<Self::History>) -> Result<(), Error<X::Error>> {
        if self.keep == Keep::Frontier {
            q.history.drop_paths();
            x.drop_paths();
        }
        let init = x.init().map_err(Error::Expand)?;
        if init.words.len() != init.len() * q.width || init.codes.len() != init.len() {
            return Err(Error::Evidence("invalid Init states"));
        }
        let mut order: Vec<_> = (0..init.len() + x.init_pruned().len()).collect();
        if !x.init_at().is_empty() {
            if x.init_at().len() != order.len() {
                return Err(Error::Evidence("invalid Init positions"));
            }
            order.sort_by_key(|&i| x.init_at()[i]);
        }
        for i in order {
            if i >= init.len() {
                let j = i - init.len();
                let code = x.init_pruned()[j];
                self.meet(
                    |g| g.pruned(code),
                    || Hit {
                        id: 0,
                        depth: 0,
                        place: 0,
                        end: End::Pruned(PrunedEnd::Init(j)),
                        code: Some(code),
                    },
                );
            } else {
                if !q.history.seen.insert(init.fingerprints[i]) {
                    continue;
                }
                let id = q.history.roots;
                q.history.roots += 1;
                q.history.count += 1;
                q.words
                    .extend_from_slice(&init.words[i * q.width..(i + 1) * q.width]);
                let codes = x
                    .init_failures(i)
                    .unwrap_or(std::slice::from_ref(&init.codes[i]));
                for (g, goal) in self.goals.iter().enumerate() {
                    if self.done[g].is_none()
                        && self.found[g].is_none()
                        && let Some(&code) = codes.iter().find(|&&c| goal.kept(c))
                    {
                        self.found[g] = Some(Hit {
                            id,
                            depth: 0,
                            place: id,
                            end: End::Last,
                            code: Some(code),
                        });
                    }
                }
            }
        }
        q.held = 0;
        Ok(())
    }

    fn batch(
        &mut self,
        x: &mut X,
        q: &mut Queue<Display>,
        start: usize,
        len: usize,
    ) -> Result<usize, Error<X::Error>> {
        let w = q.width;
        let from = (start - q.history.base) * w;
        let view = SeenView {
            seen: &q.history.seen,
            fresh: &q.history.fresh,
        };
        let out = x
            .expand_unseen(&q.words[from..from + len * w], &view)
            .map_err(Error::Expand)?;
        let n = out.kids.len();
        if !(1..=len).contains(&out.done)
            || out.kids.words.len() != n * w
            || out.kids.codes.len() != n
            || out.parents.len() != n
            || out.slots.len() != n
            || out.dead.is_some_and(|i| i >= out.done)
            || out.over.is_some_and(|(i, ..)| i >= out.done)
        {
            return Err(Error::Evidence("invalid expansion"));
        }
        let (level_start, depth) = (q.history.level_start, q.history.depth);
        let parent_hit = |i: usize, end: End, code: Option<u32>| Hit {
            id: start + i,
            depth,
            place: start + i - level_start,
            end,
            code,
        };
        // past the limit a search that keeps its paths buffers no more of the level, but goes on
        // reading it for the parent a scan ends at
        let truncates = matches!(self.keep, Keep::Paths(_));
        let mut pruned = out.pruned.into_iter().peekable();
        let mut k = 0;
        for i in 0..out.done {
            let first = k;
            if out.dead == Some(i) {
                self.meet(
                    |g| matches!(g, Goal::Deadlock),
                    || parent_hit(i, End::Last, None),
                );
            }
            let over = out.over.filter(|&(parent, ..)| parent == i);
            loop {
                let full = truncates && q.held > q.limit;
                if pruned
                    .peek()
                    .is_some_and(|p| p.parent as usize == i && p.after_kids as usize == k - first)
                {
                    let p = pruned.next().expect("peeked");
                    if full {
                        continue;
                    }
                    let end = End::Pruned(PrunedEnd::Successor {
                        slot: p.slot,
                        it: p.it,
                    });
                    self.meet(
                        |g| g.pruned(p.code),
                        || parent_hit(i, end.clone(), Some(p.code)),
                    );
                } else if out.parents.get(k).is_some_and(|&p| p as usize == i) {
                    if trapped(out.kids.codes[k]) {
                        self.trapped = true;
                        break;
                    }
                    if full {
                        k += 1;
                        continue;
                    }
                    let id = q.history.count;
                    if q.discover(
                        out.kids.fingerprints[k],
                        &out.kids.words[k * w..(k + 1) * w],
                        start + i,
                        out.slots[k],
                    ) {
                        let code = out.kids.codes[k];
                        let place = id - q.level_end;
                        self.meet(
                            |g| g.kept(code),
                            || Hit {
                                id,
                                depth: depth + 1,
                                place,
                                end: End::Last,
                                code: Some(code),
                            },
                        );
                    }
                    k += 1;
                } else {
                    break;
                }
            }
            if let Some((_, slot, site)) = over
                && !(self.trapped && trap_precedes_overflow(out.slots[k], slot))
            {
                self.meet(
                    |g| matches!(g, Goal::Overflow),
                    || parent_hit(i, End::Overflow(slot, site), None),
                );
            }
            if self.trapped {
                return Ok(i + 1);
            }
        }
        if pruned.next().is_some() {
            return Err(Error::Evidence("invalid pruned position"));
        }
        if k != n {
            return Err(Error::Evidence("successors out of parent order"));
        }
        Ok(out.done)
    }

    fn finish(
        &mut self,
        x: &mut X,
        q: &mut Queue<Display>,
        level_done: bool,
    ) -> Result<Option<()>, Error<X::Error>> {
        let mut over = false;
        for g in 0..self.goals.len() {
            if self.done[g].is_some() {
                continue;
            }
            // a goal met before a trapped successor ends there, as nothing later is read, while
            // the rest of the level could still have met any other
            let settled = if self.trapped {
                self.found[g].is_some()
            } else {
                level_done
            };
            match (self.judge(g, q, settled), self.keep) {
                (Judged::Wait, _) => {}
                (Judged::Resolve, _) => {
                    let hit = self.found[g].take().expect("a resolved goal was met");
                    self.done[g] = Some(Ok(Self::reached(q, hit, q.history.paths)));
                }
                (Judged::OverLimit, Keep::Paths(limit)) => {
                    self.done[g] = Some(Err(Missed::Limit(limit)));
                }
                (Judged::OverLimit, Keep::Settle(_) | Keep::Frontier) => {
                    over = true;
                    if let Some(hit) = self.found[g].take() {
                        self.done[g] = Some(Ok(Self::reached(q, hit, false)));
                    }
                }
            }
        }
        if self.trapped && self.done.iter().any(Option::is_none) {
            return Err(Error::Evidence(
                "the trace search reached a state whose fingerprint or invariants trapped",
            ));
        }
        let open_scan =
            (0..self.goals.len()).any(|g| self.done[g].is_none() && self.goals[g].scans());
        if over && (level_done || !open_scan) {
            // the rest of the search keeps only its frontier, which no limit bounds
            q.history.drop_paths();
            q.limit = u64::MAX;
            x.drop_paths();
        }
        Ok(self.done.iter().all(Option::is_some).then_some(()))
    }
}

/// Find the first serial stop, retaining every checked occurrence for verification
pub fn reconstruct_ordered<X: Expand>(
    x: &mut X,
    limit: u64,
) -> Result<OrderedPath, Error<X::Error>> {
    walk(x, limit, &mut Recording::default())
}

/// Every checked occurrence of a search that meets no stop
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderedGraph {
    /// Every Init occurrence, indexed by ordinal
    pub roots: Vec<Initial>,
    /// Every state's emissions, indexed by discovery number, then by parent-local occurrence
    pub rows: Vec<Vec<Edge>>,
    /// The search's closing counts, None where no state was expanded
    pub counts: Option<WorkerStop>,
}

/// The whole search in serial order, retaining every checked occurrence of up to `limit`
/// states, or None where a check stops it
pub fn reconstruct_graph<X: Expand>(
    x: &mut X,
    limit: u64,
) -> Result<Option<OrderedGraph>, Error<X::Error>> {
    let mut recording = Recording::default();
    match walk(x, limit, &mut recording) {
        Ok(_) => Ok(None),
        Err(Error::Unreached(_)) => Ok(Some(OrderedGraph {
            roots: recording.roots,
            rows: recording.rows,
            counts: recording.counts,
        })),
        Err(e) => Err(e),
    }
}

#[derive(Default)]
struct Recording {
    roots: Vec<Initial>,
    rows: Vec<Vec<Edge>>,
    bfs: Option<BreadthFirst>,
    counts: Option<WorkerStop>,
    stop: Option<(Origin, OrderedEnd, WorkerStop)>,
}

impl Candidate {
    fn admit<E>(self, q: &mut Queue, at: Origin) -> Result<Candidate<Admission>, Error<E>> {
        let width = match &self {
            Self::Intermediate if matches!(at, Origin::Step { .. }) => {
                return Ok(Candidate::Intermediate);
            }
            Self::Intermediate => return Err(Error::Evidence("intermediate in Init")),
            Self::Kept { state, .. }
            | Self::Pruned { state, .. }
            | Self::BeforeInsertion { state, .. }
            | Self::Trapped(state) => state.len(),
            Self::Fault { state, .. } | Self::Overflow { state, .. } | Self::Incomplete(state) => {
                state.len()
            }
        };
        if width != q.width {
            return Err(Error::Evidence("wrong occurrence width"));
        }
        if matches!(at, Origin::Init(_))
            && matches!(
                &self,
                Self::BeforeInsertion {
                    check: BeforeInsertion::ActionConstraint(_),
                    ..
                }
            )
        {
            return Err(Error::Evidence("action constraint in Init"));
        }
        if matches!(&self, Self::Incomplete(words) if words.iter().all(Option::is_some)) {
            return Err(Error::Evidence("incomplete state has no unassigned words"));
        }
        Ok(match self {
            Self::Kept { state, key, code } => {
                let key = q.insert(key, &state, at)?;
                Candidate::Kept { state, key, code }
            }
            Self::Pruned { state, code } => Candidate::Pruned { state, code },
            Self::BeforeInsertion {
                check,
                state,
                site,
                raised,
            } => Candidate::BeforeInsertion {
                check,
                state,
                site,
                raised,
            },
            Self::Fault {
                state,
                site,
                raised,
            } => Candidate::Fault {
                state,
                site,
                raised,
            },
            Self::Overflow {
                state,
                site,
                reason,
            } => Candidate::Overflow {
                state,
                site,
                reason,
            },
            Self::Intermediate => unreachable!(),
            Self::Incomplete(state) => Candidate::Incomplete(state),
            Self::Trapped(state) => Candidate::Trapped(state),
        })
    }
}

impl Candidate<Admission> {
    fn failure(&self) -> Option<VisitEnd> {
        match self {
            Self::Intermediate => None,
            Self::Kept {
                key: Admission::Seen(_),
                ..
            }
            | Self::Kept { code: 0, .. }
            | Self::Pruned { code: 0, .. } => None,
            Self::Kept { .. } => Some(VisitEnd::Inserted),
            Self::Incomplete(_) => Some(VisitEnd::Incomplete),
            Self::Pruned { .. }
            | Self::BeforeInsertion { .. }
            | Self::Fault { .. }
            | Self::Overflow { .. }
            | Self::Trapped(_) => Some(VisitEnd::Settled),
        }
    }

    fn init_end(&self) -> InitEnd {
        match self {
            Self::Incomplete(_) => InitEnd::Incomplete,
            Self::Fault { .. } | Self::Overflow { .. } => InitEnd::Generation,
            Self::Intermediate
            | Self::Kept { .. }
            | Self::Pruned { .. }
            | Self::BeforeInsertion { .. }
            | Self::Trapped(_) => InitEnd::Check,
        }
    }
}

impl<X: Expand> Visit<X> for Recording {
    type Output = OrderedPath;
    type History = Evidence;
    fn advance(q: &mut Queue) -> usize {
        q.history.origins.len()
    }

    fn seed(&mut self, x: &mut X, q: &mut Queue<Self::History>) -> Result<(), Error<X::Error>> {
        let roots = x
            .ordered_init()
            .map_err(Error::Expand)?
            .ok_or(Error::Evidence("missing ordered Init"))?;
        for (i, c) in roots.into_iter().enumerate() {
            let origin = Origin::Init(i);
            let result = c.admit(q, origin)?;
            let failure = result.failure();
            let end = result.init_end();
            self.roots.push(Initial {
                ordinal: i as u64,
                result,
            });
            if failure.is_some() {
                let Some(ClosingTotals::Bfs(counts)) = InitTail::Immediate.close(
                    CheckMode::Bfs,
                    i as u64 + u64::from(end == InitEnd::Check),
                    q.history.origins.len() as u64,
                    end,
                ) else {
                    return Err(Error::Evidence("invalid Init counts"));
                };
                self.stop = Some((origin, OrderedEnd::Init, counts));
                return Ok(());
            }
        }
        self.bfs = BreadthFirst::begin(InitPrefix {
            emitted: self.roots.len() as u64,
            inserted: q.history.origins.len() as u64,
        });
        Ok(())
    }

    fn batch(
        &mut self,
        x: &mut X,
        q: &mut Queue,
        start: usize,
        len: usize,
    ) -> Result<usize, Error<X::Error>> {
        let rows = x
            .ordered_expand(&q.words[start * q.width..(start + len) * q.width])
            .map_err(Error::Expand)?
            .ok_or(Error::Evidence("missing ordered builds"))?;
        let done = rows.len();
        if done > len {
            return Err(Error::Evidence("extra expansion rows"));
        }
        for (i, row) in rows.into_iter().enumerate() {
            let parent = start + i;
            let before = q.history.origins.len();
            let mut edges = Vec::new();
            let mut end = VisitEnd::Settled;
            let mut stop = (row.is_empty() && x.check_deadlock())
                .then(|| (q.history.origins[parent], OrderedEnd::Deadlock));
            let mut action_index = 0u64;
            let mut last = None;
            let mut complete = 0;
            let mut copies = HashMap::new();
            for (j, b) in row.into_iter().enumerate() {
                let action = *x
                    .action_ids()
                    .get(b.slot as usize)
                    .ok_or(Error::Evidence("unknown physical slot"))?;
                if action == warpspec_abi::NO_SLOT || last.is_some_and(|a| a > action) {
                    return Err(Error::Evidence("actions out of order"));
                }
                let key = match &b.result {
                    Candidate::Kept { key, .. } => Some(*key),
                    _ => None,
                };
                let (next, first, original) = copies
                    .entry((b.slot, b.cursor.clone()))
                    .or_insert((0, j, key));
                if b.copy != *next || b.copy >= warpspec_abi::MULT_MAX || key != *original {
                    return Err(Error::Evidence("invalid build copy"));
                }
                *next += 1;
                if last != Some(action) {
                    action_index = 0;
                    last = Some(action);
                }
                let origin = Origin::Step {
                    parent,
                    slot: b.slot,
                    occurrence: j,
                };
                let result = b.result.admit(q, origin)?;
                if b.copy != 0 {
                    let prior: &Edge = &edges[*first];
                    if !matches!(
                        (&prior.result, &result),
                        (Candidate::Intermediate, Candidate::Intermediate)
                    ) && !matches!((&prior.result, &result), (Candidate::Kept { state: a, code: ca, .. }, Candidate::Kept { state: b, code: cb, key: Admission::Seen(_), .. })
                        | (Candidate::Pruned { state: a, code: ca }, Candidate::Pruned { state: b, code: cb }) if a == b && ca == cb)
                    {
                        return Err(Error::Evidence("inconsistent build copies"));
                    }
                }
                let failure = result.failure();
                complete += u64::from(result.init_end() == InitEnd::Check);
                let emitted = !matches!(result, Candidate::Intermediate);
                edges.push(Edge {
                    parent: parent as u64,
                    occurrence: j as u64,
                    action,
                    action_index,
                    slot: b.slot,
                    cursor: b.cursor,
                    copy: b.copy,
                    result,
                });
                action_index += u64::from(emitted);
                if let Some(placement) = failure {
                    end = placement;
                    stop = Some((origin, OrderedEnd::Successor));
                    break;
                }
            }
            self.rows.push(edges);
            let delta = ExpansionDelta::from_visit(
                complete,
                0,
                (q.history.origins.len() - before) as u64,
                end,
            )
            .ok_or(Error::Evidence("invalid expansion counts"))?;
            let counts = self
                .bfs
                .as_mut()
                .and_then(|b| b.expand(delta))
                .ok_or(Error::Evidence("invalid BFS prefix"))?;
            self.counts = Some(counts);
            if let Some((origin, kind)) = stop {
                self.stop = Some((origin, kind, counts));
                break;
            }
            if q.history.origins.len() as u64 > q.limit {
                return Err(Error::Limit(q.limit));
            }
        }
        Ok(done)
    }

    fn finish(
        &mut self,
        _: &mut X,
        q: &mut Queue,
        _: bool,
    ) -> Result<Option<OrderedPath>, Error<X::Error>> {
        if q.history.origins.len() as u64 > q.limit {
            return Err(Error::Limit(q.limit));
        }
        let Some((origin, end, counts)) = self.stop.take() else {
            return Ok(None);
        };
        let (initial, chain) = q.chain(origin);
        Ok(Some(OrderedPath {
            roots: std::mem::take(&mut self.roots),
            rows: std::mem::take(&mut self.rows),
            initial,
            steps: chain.into_iter().map(|(p, _, j)| (p, j)).collect(),
            end,
            counts,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// x counts up from its initial values by 1 (slot 0) or 2 (slot 1) to `top`, which
    /// deadlocks; the invariant `x # bad` fails with code 1. The fingerprint is x itself
    struct Counter {
        init: Vec<u64>,
        top: u64,
        bad: u64,
        run: usize,
        calls: usize,
        /// How many times each successor is emitted, as a slot TLC counts more than once
        copies: usize,
        /// The successor the CONSTRAINT prunes, and the one slot that prunes it when given
        prune: Option<(u64, Option<u32>)>,
        /// The state whose slot 1 overflows
        over: Option<u64>,
        /// The successor that trapped, which comes with state 0's fingerprint
        trap: Option<u64>,
        /// The state whose expansion fails
        raises: Option<u64>,
        init_pruned: Vec<u32>,
        init_at: Vec<u32>,
    }

    impl Expand for Counter {
        type Error = String;

        fn check_deadlock(&self) -> bool {
            true
        }

        fn words(&self) -> usize {
            1
        }

        fn init(&mut self) -> Result<States, String> {
            Ok(States {
                words: self.init.clone(),
                fingerprints: self.init.iter().map(|&x| x.into()).collect(),
                codes: self
                    .init
                    .iter()
                    .map(|&x| u32::from(x == self.bad))
                    .collect(),
            })
        }

        fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
            self.calls += 1;
            assert!(states.len() <= self.run);
            // a backend may stop short of the run; this one takes at most 3 states a call
            let states = &states[..states.len().min(3)];
            let mut e = Expansion {
                done: states.len(),
                ..Expansion::default()
            };
            for (i, &x) in states.iter().enumerate() {
                if self.raises == Some(x) {
                    return Err(format!("expanded {x}"));
                }
                if x >= self.top {
                    e.dead.get_or_insert(i);
                    continue;
                }
                let mut kept_of_parent = 0u32;
                for (slot, step) in [(0, 1), (1, 2)].repeat(self.copies) {
                    let t = (x + step).min(self.top);
                    if slot == 1 && self.over == Some(x) {
                        e.over.get_or_insert((i, slot, Some(7)));
                        continue;
                    }
                    if let Some((p, by)) = self.prune
                        && t == p
                        && by.is_none_or(|k| k == slot)
                    {
                        if t == self.bad {
                            e.pruned.push(PrunedKid {
                                parent: i as u32,
                                slot,
                                code: 1,
                                after_kids: kept_of_parent,
                                it: vec![x],
                            });
                        }
                        continue;
                    }
                    kept_of_parent += 1;
                    e.kids.words.push(t);
                    let trap = self.trap == Some(t);
                    e.kids.fingerprints.push(if trap { 0 } else { t.into() });
                    e.kids.codes.push(if trap {
                        warpspec_abi::INV_OVERFLOW
                    } else {
                        u32::from(t == self.bad)
                    });
                    e.parents.push(i as u32);
                    e.slots.push(slot);
                }
            }
            Ok(e)
        }

        fn max_run(&self) -> usize {
            self.run
        }

        fn init_pruned(&self) -> &[u32] {
            &self.init_pruned
        }

        fn init_at(&self) -> &[u32] {
            &self.init_at
        }
    }

    fn counter(init: &[u64], top: u64, bad: u64, run: usize) -> Counter {
        Counter {
            init: init.to_vec(),
            top,
            bad,
            run,
            calls: 0,
            copies: 1,
            prune: None,
            over: None,
            trap: None,
            raises: None,
            init_pruned: Vec::new(),
            init_at: Vec::new(),
        }
    }

    #[test]
    fn a_search_stops_at_a_trapped_successor_unless_its_goal_came_first() {
        let find = |trap, bad, target| {
            let mut c = Counter {
                trap: Some(trap),
                ..counter(&[0], 9, bad, 2)
            };
            reconstruct(&mut c, target, 100)
        };
        // 0 steps to 1, then to 2
        let before = find(2, 1, Target::Invariant(1)).unwrap();
        assert_eq!(
            (before.states, before.end),
            (vec![vec![0], vec![1]], End::Last)
        );
        for (trap, bad, target) in [
            (1, 2, Target::Invariant(1)),
            (2, 3, Target::Invariant(1)),
            (2, 99, Target::Deadlock),
        ] {
            assert!(
                matches!(find(trap, bad, target), Err(Error::Evidence(_))),
                "{trap} {bad}"
            );
        }
    }

    /// Whether the trap and what follows it come in one batch or two
    #[test]
    fn a_search_reads_no_deadlock_or_overflow_past_a_trapped_successor() {
        // 0 steps to 1, which traps, and 9 deadlocks
        for run in [1, 2] {
            let dead = |init: &[u64], limit| {
                let mut c = Counter {
                    trap: Some(1),
                    copies: 2,
                    ..counter(init, 9, 99, run)
                };
                reconstruct(&mut c, Target::Deadlock, limit)
            };
            let after = dead(&[0, 9], 100);
            assert!(matches!(after, Err(Error::Evidence(_))), "{run} {after:?}");
            assert_eq!(dead(&[9, 0], 100).unwrap().states, [[9]], "{run}");
            // past the limit the level's successors are no longer kept, yet still end it: 4
            // emits four over a limit of 3
            let past = dead(&[4, 0, 9], 3);
            assert!(matches!(past, Err(Error::Evidence(_))), "{run} {past:?}");
            assert_eq!(dead(&[4, 9, 0], 3).unwrap().states, [[9]], "{run}");

            // slot 0 builds x + 1 and slot 1 x + 2, which overflows from `over`
            let over = |init: &[u64], trap, over| {
                let mut c = Counter {
                    trap: Some(trap),
                    over: Some(over),
                    ..counter(init, 9, 99, run)
                };
                reconstruct(&mut c, Target::Overflow, 100)
            };
            for init in [&[0][..], &[0, 4]] {
                let same = over(init, 1, 0);
                assert!(matches!(same, Err(Error::Evidence(_))), "{run} {same:?}");
            }
            let later = over(&[0, 4], 1, 4);
            assert!(matches!(later, Err(Error::Evidence(_))), "{run} {later:?}");
            let first = over(&[4, 0], 1, 4).unwrap();
            assert_eq!(
                (first.states, first.end),
                (vec![vec![4]], End::Overflow(1, Some(7))),
                "{run}"
            );
        }
    }

    #[test]
    fn an_overflow_precedes_a_trapped_successor_of_a_later_slot_only() {
        for (slot, met) in [(0, false), (1, false), (2, true)] {
            let mut x = Script(Expansion {
                done: 1,
                over: Some((0, 1, Some(7))),
                kids: kids(&[(5, warpspec_abi::INV_OVERFLOW)]),
                parents: vec![0],
                slots: vec![slot],
                ..Expansion::default()
            });
            for found in [
                reconstruct(&mut x, Target::Overflow, 100),
                label(&mut x, vec![vec![0]], Target::Overflow),
            ] {
                match found {
                    Ok(path) => assert!(met && path.end == End::Overflow(1, Some(7)), "{slot}"),
                    Err(e) => assert!(!met && matches!(e, Error::Evidence(_)), "{slot} {e}"),
                }
            }
        }
    }

    /// 4 steps to 5, which fails, and 0 to 1, which traps. The level's later batches would
    /// raise if they were read
    #[test]
    fn a_goal_met_before_a_trap_resolves_at_the_trapped_prefix() {
        let want = |code| code == 1;
        let invariant = Goal::Invariant {
            kept: Some(&want),
            pruned: None,
        };
        for run in [1, 2] {
            for keep in [Keep::Paths(100), Keep::Settle(100), Keep::Frontier] {
                let search = |goals: &[Goal<'_>]| {
                    let mut c = Counter {
                        trap: Some(1),
                        raises: Some(7),
                        ..counter(&[4, 0, 7, 8], 9, 5, run)
                    };
                    reconstruct_goals(&mut c, goals, keep)
                };
                let met = search(&[invariant]).unwrap().pop().unwrap().unwrap();
                assert_eq!(met.last.unwrap().state, [5], "{run} {keep:?}");
                assert_eq!(
                    met.path.map(|p| p.states),
                    (keep != Keep::Frontier).then(|| vec![vec![4], vec![5]]),
                    "{run} {keep:?}"
                );
                let open = search(&[invariant, Goal::Deadlock]);
                assert!(matches!(open, Err(Error::Evidence(_))), "{run} {open:?}");
            }
        }
    }

    #[test]
    fn a_walk_is_not_labeled_past_a_trapped_successor() {
        const TRAPPED: u32 = warpspec_abi::INV_OVERFLOW;
        let states = |xs: &[u64]| xs.iter().map(|&x| vec![x]).collect::<Vec<_>>();
        let script = |of: &[(u64, u32)], pruned_after: Option<u32>| {
            Script(Expansion {
                done: 1,
                kids: kids(of),
                parents: vec![0; of.len()],
                slots: (0..of.len() as u32).collect(),
                pruned: pruned_after
                    .into_iter()
                    .map(|after_kids| PrunedKid {
                        parent: 0,
                        slot: 9,
                        code: 1,
                        after_kids,
                        it: vec![0],
                    })
                    .collect(),
                ..Expansion::default()
            })
        };
        // the failure the walk reported comes only after the trap
        for (of, pruned) in [
            (&[(5, TRAPPED), (6, 1)][..], None),
            (&[(5, TRAPPED)], Some(1)),
        ] {
            let e = label(&mut script(of, pruned), states(&[0]), Target::Invariant(1));
            assert!(matches!(e, Err(Error::Evidence(_))), "{e:?}");
        }
        let kept = label(
            &mut script(&[(6, 1), (5, TRAPPED)], None),
            states(&[0]),
            Target::Invariant(1),
        )
        .unwrap();
        assert_eq!((kept.states, kept.end), (states(&[0, 6]), End::Last));
        let pruned = label(
            &mut script(&[(5, TRAPPED)], Some(0)),
            states(&[0]),
            Target::Invariant(1),
        )
        .unwrap();
        assert!(matches!(pruned.end, End::Pruned(_)));

        // a step to the trapped state's own words, then one to a state built after it
        for to in [5, 6] {
            let e = label(
                &mut script(&[(4, 0), (5, TRAPPED), (6, 0)], None),
                states(&[0, to]),
                Target::Deadlock,
            );
            assert!(matches!(e, Err(Error::Evidence(_))), "{to} {e:?}");
        }
        let before = label(
            &mut script(&[(4, 0), (5, TRAPPED), (6, 0)], None),
            states(&[0, 4]),
            Target::Deadlock,
        )
        .unwrap();
        assert_eq!(before.slots, [0]);
        // only the parent that trapped is cut: 1 steps to the trapped 2 before 3, while 3, 4
        // and 6 meet no trap
        let mut c = Counter {
            trap: Some(2),
            ..counter(&[0], 9, 99, 2)
        };
        let next = label(&mut c, states(&[0, 1, 3]), Target::Deadlock);
        assert!(matches!(next, Err(Error::Evidence(_))), "{next:?}");
        let next = label(&mut c, states(&[3, 4, 6]), Target::Deadlock).unwrap();
        assert_eq!(next.slots, [0, 1]);
    }

    /// Init's state 0, whose expansion is the one given
    struct Script(Expansion);

    impl Expand for Script {
        type Error = String;

        fn check_deadlock(&self) -> bool {
            true
        }

        fn words(&self) -> usize {
            1
        }

        fn init(&mut self) -> Result<States, String> {
            Ok(kids(&[(0, 0)]))
        }

        fn expand(&mut self, _: &[u64]) -> Result<Expansion, String> {
            Ok(self.0.clone())
        }

        fn max_run(&self) -> usize {
            1
        }

        fn init_pruned(&self) -> &[u32] {
            &[]
        }
    }

    fn kids(of: &[(u64, u32)]) -> States {
        States {
            words: of.iter().map(|&(x, _)| x).collect(),
            fingerprints: of.iter().map(|&(x, _)| x.into()).collect(),
            codes: of.iter().map(|&(_, code)| code).collect(),
        }
    }

    #[test]
    fn ends_at_a_failing_pruned_state_only_where_no_kept_one_fails() {
        let states = |xs: &[u64]| xs.iter().map(|&x| vec![x]).collect::<Vec<_>>();
        // 3 is pruned wherever it is built: 1 builds it first, with slot 1
        for run in [1, 2, 64] {
            let mut c = Counter {
                prune: Some((3, None)),
                ..counter(&[0], 9, 3, run)
            };
            let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
            assert_eq!(p.states, states(&[0, 1]), "run {run}");
            assert_eq!(p.slots, vec![0]);
            let at = PrunedEnd::Successor {
                slot: 1,
                it: vec![1],
            };
            assert_eq!(p.end, End::Pruned(at.clone()));
            assert_eq!(p.len(), 3);
            // a walk through 0 and 1 ends at the same pruned successor
            let q = label(&mut c, states(&[0, 1]), Target::Invariant(1)).unwrap();
            assert_eq!((q.slots, q.end), (vec![0], End::Pruned(at)));
        }
        // pruned only when slot 1 builds it, 3 is kept from 2 at the same depth, but 1 comes
        // first in the level, so its pruned successor is the one TLC meets first
        for run in [1, 2, 64] {
            let mut c = Counter {
                prune: Some((3, Some(1))),
                ..counter(&[0], 9, 3, run)
            };
            let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
            assert_eq!(p.states, states(&[0, 1]), "run {run}");
            let at = PrunedEnd::Successor {
                slot: 1,
                it: vec![1],
            };
            assert_eq!(p.end, End::Pruned(at), "run {run}");
        }
        // pruned only when slot 0 builds it, 3 is kept from 1's slot 1 before 2's slot 0
        // prunes it
        let mut c = Counter {
            prune: Some((3, Some(0))),
            ..counter(&[0], 9, 3, 2)
        };
        let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
        assert_eq!((p.states, p.end), (states(&[0, 1, 3]), End::Last));
        // a pruned initial state that fails ends the path before any state, unless a kept one
        // fails too
        let mut c = Counter {
            init_pruned: vec![0, 1],
            ..counter(&[0], 9, 3, 2)
        };
        let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
        assert_eq!(p, pruned_init(1));
        assert_eq!(p.len(), 1);
        let mut c = Counter {
            init_pruned: vec![1],
            ..counter(&[0, 3], 9, 3, 2)
        };
        let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
        assert_eq!((p.states, p.end), (states(&[3]), End::Last));
        // when init_at places the pruned initial failure before the kept one, the pruned one wins
        let mut c = Counter {
            init_pruned: vec![1],
            init_at: vec![1, 2, 0],
            ..counter(&[0, 3], 9, 3, 2)
        };
        let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
        assert_eq!(p, pruned_init(0));
    }

    /// `PrunedFirst`: from x = 0, slot 0 builds x = 1, which the CONSTRAINT prunes, and slot 1
    /// x = 2, which it keeps, both failing `Inv`; with `family` slot 0 builds both, the pruned
    /// one first
    struct TwoFailures {
        after_kids: u32,
        family: bool,
    }

    impl Expand for TwoFailures {
        type Error = String;

        fn check_deadlock(&self) -> bool {
            true
        }

        fn words(&self) -> usize {
            1
        }

        fn init(&mut self) -> Result<States, String> {
            Ok(States {
                words: vec![0],
                fingerprints: vec![0],
                codes: vec![0],
            })
        }

        fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
            let mut e = Expansion {
                done: states.len(),
                ..Expansion::default()
            };
            for (i, &x) in states.iter().enumerate() {
                if x != 0 {
                    continue;
                }
                e.pruned.push(PrunedKid {
                    parent: i as u32,
                    slot: 0,
                    code: 1,
                    after_kids: self.after_kids,
                    it: vec![0],
                });
                e.kids.words.push(2);
                e.kids.fingerprints.push(2);
                e.kids.codes.push(1);
                e.parents.push(i as u32);
                e.slots.push(u32::from(!self.family));
            }
            Ok(e)
        }

        fn max_run(&self) -> usize {
            64
        }

        fn init_pruned(&self) -> &[u32] {
            &[]
        }
    }

    #[test]
    fn impossible_pruned_position_rejects_the_whole_batch() {
        let mut graph = TwoFailures {
            family: false,
            after_kids: 2,
        };
        assert!(matches!(
            reconstruct(&mut graph, Target::Invariant(1), 100),
            Err(Error::Evidence(_))
        ));
    }

    /// TLC meets the pruned x = 1 of slot 0 before the kept x = 2 of slot 1 and ends its trace
    /// there, as the CPU runner does; where one slot builds both, the kept successors emitted
    /// before the pruned one (`after_kids`) order them the same way
    #[test]
    fn a_pruned_failure_of_an_earlier_slot_beats_a_later_kept_one() {
        for family in [false, true] {
            let p = reconstruct(
                &mut TwoFailures {
                    family,
                    after_kids: 0,
                },
                Target::Invariant(1),
                100,
            )
            .unwrap();
            assert_eq!(p.states, vec![vec![0]], "family {family}");
            assert_eq!(
                p.end,
                End::Pruned(PrunedEnd::Successor {
                    slot: 0,
                    it: vec![0],
                }),
                "family {family}"
            );
        }
    }

    #[test]
    fn ends_at_the_first_state_that_overflows() {
        let states = |xs: &[u64]| xs.iter().map(|&x| vec![x]).collect::<Vec<_>>();
        for run in [1, 2, 64] {
            // level 2 is [3, 4], and 4's slot 1 overflows
            let mut c = Counter {
                over: Some(4),
                ..counter(&[0], 9, 100, run)
            };
            let p = reconstruct(&mut c, Target::Overflow, 100).unwrap();
            assert_eq!(p.states, states(&[0, 2, 4]), "run {run}");
            assert_eq!((p.slots, p.end), (vec![1, 1], End::Overflow(1, Some(7))));
            let q = label(&mut c, states(&[0, 2, 4]), Target::Overflow).unwrap();
            assert_eq!(q.end, End::Overflow(1, Some(7)));
            assert!(matches!(
                label(&mut c, states(&[0, 2]), Target::Overflow),
                Err(Error::Broken(1))
            ));
        }
    }

    #[test]
    fn finds_the_first_shortest_path_in_level_order() {
        // level 2 is [3, 4], 3 first as 1's new successor, so 5 is 3 + 2 rather than 4 + 1
        let mut c = counter(&[0], 9, 5, 1);
        let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
        assert_eq!(p.states, vec![vec![0], vec![1], vec![3], vec![5]]);
        assert_eq!(p.slots, vec![0, 1, 1]);
        // the result does not depend on how many states a run expands at once
        for run in [2, 3, 64] {
            let q = reconstruct(&mut counter(&[0], 9, 5, run), Target::Invariant(1), 100).unwrap();
            assert_eq!(q, p, "run {run}");
        }
    }

    #[test]
    fn labels_a_walk_with_the_first_slot_of_each_step() {
        let states = |xs: &[u64]| xs.iter().map(|&x| vec![x]).collect::<Vec<_>>();
        // each emitted twice, so the first copy's slot names the step
        for run in [1, 2, 64] {
            let mut c = counter(&[0], 9, 5, run);
            c.copies = 2;
            // under an invariant code the walk goes on to the successor that failed
            let p = label(&mut c, states(&[0, 1, 3]), Target::Invariant(1)).unwrap();
            assert_eq!(p.states, states(&[0, 1, 3, 5]), "run {run}");
            assert_eq!(p.slots, vec![0, 1, 1], "run {run}");
            let d = label(&mut c, states(&[1, 3, 5, 7, 9]), Target::Deadlock).unwrap();
            assert_eq!((d.states.len(), d.slots), (5, vec![1, 1, 1, 1]));
        }
        // 0 never steps to 4, and 3 has no successor failing code 2
        let mut c = counter(&[0], 9, 5, 4);
        assert!(matches!(
            label(&mut c, states(&[0, 1, 4]), Target::Deadlock),
            Err(Error::Broken(1))
        ));
        assert!(matches!(
            label(&mut c, states(&[0, 1, 3]), Target::Invariant(2)),
            Err(Error::Broken(2))
        ));
        assert!(matches!(
            label(&mut c, Vec::new(), Target::Deadlock),
            Err(Error::Broken(0))
        ));
    }

    #[test]
    fn initial_failures_and_deadlocks() {
        let p = reconstruct(&mut counter(&[3, 7, 7], 9, 7, 4), Target::Invariant(1), 10).unwrap();
        assert_eq!(p.states, vec![vec![7]]);
        assert!(p.slots.is_empty());

        // level 4 is [8, 9], and 9 deadlocks: 1 -> 3 -> 5 -> 7 -> 9
        let d = reconstruct(&mut counter(&[1], 9, 100, 1), Target::Deadlock, 100).unwrap();
        assert_eq!(d.states.last(), Some(&vec![9]));
        assert_eq!(d.states.len(), 5);
    }

    #[test]
    fn applies_the_limit_as_the_cpu_runner_does() {
        // a deadlock later in a level is still found once the level's successors pass the
        // limit: 1, 2, 5 and 6 are four successors over a limit of 3, and 9 deadlocks
        let d = reconstruct(&mut counter(&[0, 4, 9], 9, 100, 1), Target::Deadlock, 3).unwrap();
        assert_eq!(d.states, vec![vec![9]]);
        let e = reconstruct(&mut counter(&[0, 4, 9], 9, 6, 1), Target::Invariant(1), 3);
        assert!(matches!(e, Err(Error::Limit(3))), "{e:?}");
        // successors added after the level's states count only once the level is done
        let d = reconstruct(&mut counter(&[0, 9], 9, 100, 1), Target::Deadlock, 2).unwrap();
        assert_eq!(d.states, vec![vec![9]]);
        // a failure in a level whose states pass the limit is not reached, even when it is
        // the level's first new state: 0 -> [1, 2] holds three states
        let e = reconstruct(&mut counter(&[0], 9, 1, 1), Target::Invariant(1), 2).unwrap_err();
        assert!(matches!(e, Error::Limit(2)), "{e}");
        let p = reconstruct(&mut counter(&[0], 9, 1, 1), Target::Invariant(1), 3).unwrap();
        assert_eq!(p.states, vec![vec![0], vec![1]]);
        // every copy of a successor counts before they are deduplicated: 0 -> [1, 2, 1, 2]
        let twice = || Counter {
            copies: 2,
            ..counter(&[0], 9, 1, 1)
        };
        let e = reconstruct(&mut twice(), Target::Invariant(1), 3).unwrap_err();
        assert!(matches!(e, Error::Limit(3)), "{e}");
        let p = reconstruct(&mut twice(), Target::Invariant(1), 4).unwrap();
        assert_eq!(p.states, vec![vec![0], vec![1]]);
        assert_eq!(p.slots, vec![0]);
    }

    #[test]
    fn settle_mixed_goals_keeps_scanning_goal_path_until_level_done() {
        // level 0 is [0, 4, 9] expanded one state per batch; 0 and 4 emit 4 successors
        // (> limit 3) before 9 is expanded and deadlocks on the same level
        let inv = |c: u32| c == 1;
        let alone_dead = reconstruct_goals(
            &mut counter(&[0, 4, 9], 9, 100, 1),
            &[Goal::Deadlock],
            Keep::Settle(3),
        )
        .unwrap()
        .pop()
        .unwrap()
        .unwrap();
        assert_eq!(
            alone_dead.path.as_ref().map(|p| &p.states),
            Some(&vec![vec![9]])
        );

        let mixed = reconstruct_goals(
            &mut counter(&[0, 4, 9], 9, 100, 1),
            &[
                Goal::Invariant {
                    kept: Some(&inv),
                    pruned: None,
                },
                Goal::Deadlock,
            ],
            Keep::Settle(3),
        )
        .unwrap();
        assert!(matches!(mixed[0], Err(Missed::Unreached(_))));
        let dead = mixed[1].as_ref().unwrap();
        assert_eq!(dead.path.as_ref().map(|p| &p.states), Some(&vec![vec![9]]));

        // when the invariant also fails later on the same over-limit level, Deadlock still
        // keeps its path while Invariant drops its path just as when run alone
        let alone_inv = reconstruct_goals(
            &mut counter(&[0, 4, 9], 9, 6, 1),
            &[Goal::Invariant {
                kept: Some(&inv),
                pruned: None,
            }],
            Keep::Settle(3),
        )
        .unwrap()
        .pop()
        .unwrap()
        .unwrap();
        assert!(alone_inv.path.is_none());

        let both = reconstruct_goals(
            &mut counter(&[0, 4, 9], 9, 6, 1),
            &[
                Goal::Invariant {
                    kept: Some(&inv),
                    pruned: None,
                },
                Goal::Deadlock,
            ],
            Keep::Settle(3),
        )
        .unwrap();
        assert!(both[0].as_ref().unwrap().path.is_none());
        assert_eq!(
            both[1].as_ref().unwrap().path.as_ref().map(|p| &p.states),
            Some(&vec![vec![9]])
        );
    }

    #[test]
    fn expand_unseen_keeps_trace_limit_independent_of_batch_size() {
        // 0 -> {1, 2, 3, 4}, each of {1..=4} -> {10, 11}, state 11 fails invariant 1;
        // level 2 receives 8 non-earlier-level emissions across its 4 parents (> limit 7),
        // so both a non-skipping GPU expander and an expand_unseen host expander must hit
        // Error::Limit(7) regardless of batch size (1 vs 4)
        struct FanIn {
            run: usize,
            skip_seen: bool,
        }

        impl Expand for FanIn {
            type Error = String;

            fn check_deadlock(&self) -> bool {
                false
            }

            fn words(&self) -> usize {
                1
            }

            fn max_run(&self) -> usize {
                self.run
            }

            fn init(&mut self) -> Result<States, String> {
                Ok(States {
                    words: vec![0],
                    fingerprints: vec![0],
                    codes: vec![0],
                })
            }

            fn init_pruned(&self) -> &[u32] {
                &[]
            }

            fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
                struct Nothing;
                impl Seen for Nothing {
                    fn contains(&self, _: u128) -> bool {
                        false
                    }
                    fn in_level(&self, _: u128) -> bool {
                        false
                    }
                }
                self.expand_unseen(states, &Nothing)
            }

            fn expand_unseen(
                &mut self,
                states: &[u64],
                seen: &(dyn Seen + Sync),
            ) -> Result<Expansion, String> {
                let mut e = Expansion {
                    done: states.len(),
                    ..Expansion::default()
                };
                for (i, &s) in states.iter().enumerate() {
                    let kids: &[u64] = match s {
                        0 => &[1, 2, 3, 4],
                        1..=4 => &[10, 11],
                        _ => &[],
                    };
                    for &k in kids {
                        if self.skip_seen && seen.contains(u128::from(k)) {
                            continue;
                        }
                        let code = if self.skip_seen && seen.in_level(u128::from(k)) {
                            0
                        } else {
                            u32::from(k == 11)
                        };
                        e.kids.words.push(k);
                        e.kids.fingerprints.push(u128::from(k));
                        e.kids.codes.push(code);
                        e.parents.push(i as u32);
                        e.slots.push(0);
                    }
                }
                Ok(e)
            }
        }

        for skip_seen in [false, true] {
            for run in [1, 4] {
                let err = reconstruct(&mut FanIn { run, skip_seen }, Target::Invariant(1), 7)
                    .unwrap_err();
                assert!(
                    matches!(err, Error::Limit(7)),
                    "skip_seen={skip_seen}, run={run}: {err:?}"
                );
                let path = reconstruct(&mut FanIn { run, skip_seen }, Target::Invariant(1), 8)
                    .unwrap_or_else(|e| panic!("skip_seen={skip_seen}, run={run}: {e}"));
                assert_eq!(path.states, vec![vec![0], vec![1], vec![11]]);
            }
        }
    }

    #[test]
    fn keys_stay_narrow_for_64bit_and_promote_for_wide() {
        let mut a = Keys::default();
        let mut b = Keys::default();
        assert!(a.insert(1));
        assert!(!a.insert(1));
        assert!(b.insert(u128::from(u64::MAX)));
        a.absorb(&mut b);
        assert!(matches!(a, Keys::Narrow(_)));
        assert!(a.contains(&1));
        assert!(a.contains(&u128::from(u64::MAX)));

        let wide = (1u128 << 64) | 7;
        assert!(!a.contains(&wide));
        assert!(a.insert(wide));
        assert!(matches!(a, Keys::Wide(_)));
        assert!(a.contains(&1));
        assert!(a.contains(&u128::from(u64::MAX)));
        assert!(a.contains(&wide));
    }

    #[test]
    fn stops_at_the_limit_and_when_nothing_fails() {
        let e = reconstruct(&mut counter(&[0], 50, 40, 8), Target::Invariant(1), 10).unwrap_err();
        assert_eq!(
            e.to_string(),
            "the trace search passed --trace-limit (10 states)"
        );
        let e = reconstruct(&mut counter(&[0], 5, 100, 8), Target::Invariant(1), 100).unwrap_err();
        assert!(matches!(e, Error::Unreached(6)), "{e}");
    }

    /// One parent emits both a failing pruned successor and a failing kept successor in the
    /// configured order, either across distinct slots or interleaved inside one slot
    struct SameParentOrder {
        pruned_first: bool,
        same_slot: bool,
    }

    impl Expand for SameParentOrder {
        type Error = String;

        fn check_deadlock(&self) -> bool {
            true
        }

        fn words(&self) -> usize {
            1
        }

        fn init(&mut self) -> Result<States, String> {
            Ok(States {
                words: vec![0],
                fingerprints: vec![0],
                codes: vec![0],
            })
        }

        fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
            let mut e = Expansion {
                done: states.len(),
                ..Expansion::default()
            };
            let (pruned_slot, kept_slot) = if self.same_slot {
                (0, 0)
            } else if self.pruned_first {
                (0, 1)
            } else {
                (1, 0)
            };
            let after_kids = if self.pruned_first { 0 } else { 1 };
            for (i, &x) in states.iter().enumerate() {
                if x != 0 {
                    continue;
                }
                e.kids.words.push(2);
                e.kids.fingerprints.push(2);
                e.kids.codes.push(1);
                e.parents.push(i as u32);
                e.slots.push(kept_slot);
                e.pruned.push(PrunedKid {
                    parent: i as u32,
                    slot: pruned_slot,
                    code: 1,
                    after_kids,
                    it: vec![1],
                });
            }
            Ok(e)
        }

        fn max_run(&self) -> usize {
            4
        }

        fn init_pruned(&self) -> &[u32] {
            &[]
        }
    }

    /// Init's state 0 emits, in order, an optional pruned successor failing with code 7, the
    /// kept successor 1 failing with code 2, and the kept successor 2 failing with code 1;
    /// Init holds a kept state failing with `init_code` and pruned states failing with
    /// `init_pruned`
    struct MixedCodes {
        pruned_first: bool,
        init_code: u32,
        init_pruned: Vec<u32>,
    }

    impl Expand for MixedCodes {
        type Error = String;

        fn check_deadlock(&self) -> bool {
            true
        }

        fn words(&self) -> usize {
            1
        }

        fn init(&mut self) -> Result<States, String> {
            Ok(States {
                words: vec![0],
                fingerprints: vec![0],
                codes: vec![self.init_code],
            })
        }

        fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
            let mut e = Expansion {
                done: states.len(),
                ..Expansion::default()
            };
            for (i, &x) in states.iter().enumerate() {
                if x != 0 {
                    continue;
                }
                if self.pruned_first {
                    e.pruned.push(PrunedKid {
                        parent: i as u32,
                        slot: 0,
                        code: 7,
                        after_kids: 0,
                        it: vec![3],
                    });
                }
                for (t, code) in [(1, 2), (2, 1)] {
                    e.kids.words.push(t);
                    e.kids.fingerprints.push(t.into());
                    e.kids.codes.push(code);
                    e.parents.push(i as u32);
                    e.slots.push(t as u32);
                }
            }
            Ok(e)
        }

        fn max_run(&self) -> usize {
            4
        }

        fn init_pruned(&self) -> &[u32] {
            &self.init_pruned
        }
    }

    #[test]
    fn first_invariant_follows_emission_order_across_codes() {
        let any = |c: u32| c != 0;
        let mut kept = MixedCodes {
            pruned_first: false,
            init_code: 0,
            init_pruned: Vec::new(),
        };
        // the lowest code is the later successor's, which a search for it still reaches
        let low = reconstruct(&mut kept, Target::Invariant(1), 100).unwrap();
        assert_eq!(low.states, vec![vec![0], vec![2]]);
        let f = reconstruct_first_invariant(&mut kept, &any, 100).unwrap();
        assert_eq!(
            (f.code, f.path.states, f.path.slots, f.path.end),
            (2, vec![vec![0], vec![1]], vec![1], End::Last)
        );

        let mut pruned = MixedCodes {
            pruned_first: true,
            init_code: 0,
            init_pruned: Vec::new(),
        };
        let f = reconstruct_first_invariant(&mut pruned, &any, 100).unwrap();
        assert_eq!(
            (f.code, f.path.states, f.path.end),
            (
                7,
                vec![vec![0]],
                End::Pruned(PrunedEnd::Successor {
                    slot: 0,
                    it: vec![3],
                })
            )
        );
        // a pruned code the caller does not count as an invariant's is passed over
        let f = reconstruct_first_invariant(&mut pruned, &|c| c != 7, 100).unwrap();
        assert_eq!((f.code, f.path.states), (2, vec![vec![0], vec![1]]));

        // without `init_at`, Init's kept states come before its pruned ones
        let mut init = MixedCodes {
            pruned_first: false,
            init_code: 1,
            init_pruned: vec![0, 2],
        };
        let f = reconstruct_first_invariant(&mut init, &any, 100).unwrap();
        assert_eq!((f.code, f.path.states), (1, vec![vec![0]]));
        init.init_pruned = vec![1];
        let f = reconstruct_first_invariant(&mut init, &any, 100).unwrap();
        assert_eq!((f.code, f.path.states), (1, vec![vec![0]]));
        init.init_code = 0;
        init.init_pruned = vec![0, 2, 1];
        let f = reconstruct_first_invariant(&mut init, &any, 100).unwrap();
        assert_eq!((f.code, f.path.end), (2, End::Pruned(PrunedEnd::Init(1))));
    }

    #[test]
    fn pruned_first_and_kept_first_in_same_parent_follow_emission_order() {
        for same_slot in [false, true] {
            let mut pruned_first = SameParentOrder {
                pruned_first: true,
                same_slot,
            };
            let p = reconstruct(&mut pruned_first, Target::Invariant(1), 100).unwrap();
            assert_eq!(
                (p.states, p.end),
                (
                    vec![vec![0]],
                    End::Pruned(PrunedEnd::Successor {
                        slot: 0,
                        it: vec![1],
                    })
                ),
                "same_slot={same_slot}"
            );
            let q = label(&mut pruned_first, vec![vec![0]], Target::Invariant(1)).unwrap();
            assert_eq!(
                (q.states, q.end),
                (
                    vec![vec![0]],
                    End::Pruned(PrunedEnd::Successor {
                        slot: 0,
                        it: vec![1],
                    })
                ),
                "label pruned_first same_slot={same_slot}"
            );

            let mut kept_first = SameParentOrder {
                pruned_first: false,
                same_slot,
            };
            let p = reconstruct(&mut kept_first, Target::Invariant(1), 100).unwrap();
            assert_eq!(
                (p.states, p.slots, p.end),
                (vec![vec![0], vec![2]], vec![0], End::Last),
                "same_slot={same_slot}"
            );
            let q = label(&mut kept_first, vec![vec![0]], Target::Invariant(1)).unwrap();
            assert_eq!(
                (q.states, q.slots, q.end),
                (vec![vec![0], vec![2]], vec![0], End::Last),
                "label kept_first same_slot={same_slot}"
            );
        }
    }

    fn one(code: u32) -> impl Fn(u32) -> bool {
        move |c| c == code
    }

    #[test]
    fn one_search_reaches_each_goal_as_its_own_search_does() {
        let want = one(1);
        let goals = [
            Goal::Deadlock,
            Goal::Invariant {
                kept: Some(&want),
                pruned: Some(&want),
            },
            Goal::Overflow,
        ];
        let found =
            reconstruct_goals(&mut counter(&[0], 9, 3, 2), &goals, Keep::Paths(100)).unwrap();
        let dead = reconstruct(&mut counter(&[0], 9, 3, 2), Target::Deadlock, 100).unwrap();
        let inv = reconstruct(&mut counter(&[0], 9, 3, 2), Target::Invariant(1), 100).unwrap();
        let [dead_r, inv_r, over_r] = <[_; 3]>::try_from(found).unwrap();
        let (dead_r, inv_r) = (dead_r.unwrap(), inv_r.unwrap());
        assert_eq!(dead_r.path.as_ref(), Some(&dead));
        assert_eq!(dead.states.last(), Some(&vec![9]));
        // 0 -> 1 -> 3 and 0 -> 2 -> 3 both reach x = 3 at depth 2; 1 comes first
        assert_eq!(inv_r.path.as_ref(), Some(&inv));
        assert_eq!(
            (inv.states, inv.slots),
            (vec![vec![0], vec![1], vec![3]], vec![0, 1])
        );
        assert_eq!((inv_r.code, inv_r.end), (Some(1), End::Last));
        assert_eq!(
            inv_r.last,
            Some(Last {
                state: vec![3],
                depth: 2,
                place: 0
            })
        );
        // nothing overflows, which leaves the others their paths
        assert_eq!(over_r, Err(Missed::Unreached(10)));
    }

    #[test]
    fn settles_a_goal_past_the_limit_without_its_path() {
        struct TrackDrop {
            inner: Counter,
            dropped: usize,
        }
        impl Expand for TrackDrop {
            type Error = String;
            fn check_deadlock(&self) -> bool {
                self.inner.check_deadlock()
            }
            fn words(&self) -> usize {
                self.inner.words()
            }
            fn init(&mut self) -> Result<States, String> {
                self.inner.init()
            }
            fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
                self.inner.expand(states)
            }
            fn max_run(&self) -> usize {
                self.inner.max_run()
            }
            fn init_pruned(&self) -> &[u32] {
                self.inner.init_pruned()
            }
            fn drop_paths(&mut self) {
                self.dropped += 1;
            }
        }
        let want = one(1);
        let goal = [Goal::Invariant {
            kept: Some(&want),
            pruned: Some(&want),
        }];
        let run = |keep| {
            let mut x = TrackDrop {
                inner: counter(&[0], 30, 7, 2),
                dropped: 0,
            };
            let res = reconstruct_goals(&mut x, &goal, keep)
                .unwrap()
                .pop()
                .unwrap();
            (res, x.dropped)
        };
        let (whole, dropped) = run(Keep::Paths(1000));
        let whole = whole.unwrap();
        assert_eq!(dropped, 0);
        let last = Some(Last {
            state: vec![7],
            depth: 4,
            place: 0,
        });
        assert_eq!((whole.code, &whole.last), (Some(1), &last));
        assert_eq!(whole.path.as_ref().map(Path::len), Some(5));
        // under the same limit Settle keeps the path and never drops history
        assert_eq!(run(Keep::Settle(1000)), (Ok(whole.clone()), 0));
        // past a limit Paths misses the goal, while Settle and Frontier drop paths and reach it
        assert_eq!(run(Keep::Paths(4)), (Err(Missed::Limit(4)), 0));
        for keep in [Keep::Settle(4), Keep::Frontier] {
            let (r, dropped) = run(keep);
            let r = r.unwrap();
            assert_eq!(dropped, 1, "{keep:?}");
            assert_eq!(
                (r.code, r.last, r.path),
                (Some(1), last.clone(), None),
                "{keep:?}"
            );
        }
    }

    #[test]
    fn kept_and_pruned_goals_admit_only_their_own_states() {
        // 3 is pruned wherever it is built, and fails
        let pruned_three = || Counter {
            prune: Some((3, None)),
            ..counter(&[0], 9, 3, 2)
        };
        let want = one(1);
        let kept_only = [Goal::Invariant {
            kept: Some(&want),
            pruned: None,
        }];
        let r = reconstruct_goals(&mut pruned_three(), &kept_only, Keep::Paths(100)).unwrap();
        assert!(matches!(r[0], Err(Missed::Unreached(_))), "{r:?}");
        let pruned_only = [Goal::Invariant {
            kept: None,
            pruned: Some(&want),
        }];
        let r = reconstruct_goals(&mut pruned_three(), &pruned_only, Keep::Paths(100))
            .unwrap()
            .pop()
            .unwrap()
            .unwrap();
        let at = PrunedEnd::Successor {
            slot: 1,
            it: vec![1],
        };
        assert_eq!((r.end, r.code), (End::Pruned(at), Some(1)));
        assert_eq!(r.last.map(|l| (l.state, l.depth)), Some((vec![1], 1)));
    }

    /// Two initial states whose keys share their low 64 bits, each with one successor, 3 from
    /// 1 and 4 from 2, where 4 fails
    struct WideKeys {
        /// The batch hands back successors out of their parents' order
        shuffled: bool,
    }

    impl Expand for WideKeys {
        type Error = String;

        fn check_deadlock(&self) -> bool {
            false
        }

        fn words(&self) -> usize {
            1
        }

        fn init(&mut self) -> Result<States, String> {
            Ok(States {
                words: vec![1, 2],
                fingerprints: vec![(1 << 64) | 7, (2 << 64) | 7],
                codes: vec![0, 0],
            })
        }

        fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
            let mut e = Expansion {
                done: states.len(),
                ..Expansion::default()
            };
            for (i, &x) in states.iter().enumerate() {
                if x > 2 {
                    continue;
                }
                e.kids.words.push(x + 2);
                e.kids.fingerprints.push((u128::from(x + 2) << 64) | 7);
                e.kids.codes.push(u32::from(x == 2));
                e.parents.push(i as u32);
                e.slots.push(0);
            }
            if self.shuffled {
                e.parents.reverse();
            }
            Ok(e)
        }

        fn max_run(&self) -> usize {
            8
        }

        fn init_pruned(&self) -> &[u32] {
            &[]
        }
    }

    #[test]
    fn keeps_every_bit_of_a_wide_key() {
        let p = reconstruct(&mut WideKeys { shuffled: false }, Target::Invariant(1), 100).unwrap();
        assert_eq!(p.states, vec![vec![2], vec![4]]);
    }

    #[test]
    fn refuses_successors_out_of_their_parents_order() {
        let e = reconstruct(&mut WideKeys { shuffled: true }, Target::Invariant(1), 100);
        assert!(matches!(e, Err(Error::Evidence(_))), "{e:?}");
    }

    /// One initial state failing invariants 1 and 2, of which `codes` holds the first
    struct EveryInitFailure;

    impl Expand for EveryInitFailure {
        type Error = String;

        fn check_deadlock(&self) -> bool {
            false
        }

        fn words(&self) -> usize {
            1
        }

        fn init(&mut self) -> Result<States, String> {
            Ok(States {
                words: vec![5],
                fingerprints: vec![5],
                codes: vec![1],
            })
        }

        fn init_failures(&self, i: usize) -> Option<&[u32]> {
            (i == 0).then_some(&[1, 2])
        }

        fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
            Ok(Expansion {
                done: states.len(),
                ..Expansion::default()
            })
        }

        fn max_run(&self) -> usize {
            1
        }

        fn init_pruned(&self) -> &[u32] {
            &[]
        }
    }

    #[test]
    fn an_initial_state_reaches_every_invariant_it_fails() {
        let p = reconstruct(&mut EveryInitFailure, Target::Invariant(2), 100).unwrap();
        assert_eq!((p.states, p.end), (vec![vec![5]], End::Last));
        let e = reconstruct(&mut EveryInitFailure, Target::Invariant(3), 100);
        assert!(matches!(e, Err(Error::Unreached(1))), "{e:?}");
    }
}

#[cfg(kani)]
#[path = "kani_keys.rs"]
mod kani_keys;
