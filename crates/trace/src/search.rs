//! The shortest counterexample search, independent of the backend that computes successors
//!
//! A search that stopped on a failed invariant, a deadlock or an overflow records no parents, so the
//! trace explores the model again breadth first, only to the depth where it stopped, keeping
//! each level's states with their parent and the slot that built them. The backend expands
//! states in level order and reports each state's successors in the order Next emits them;
//! the first occurrence of each fingerprint is kept, in that order, so the trace is the one
//! the CPU runner's `host/src/trace.rs` finds, and the one TLC's single-worker search prints
//! wherever the shortest path is unique. A path may end past its last state at a successor
//! the CONSTRAINT prunes, or at a pruned initial state, which TLC checks but never explores

use std::collections::{HashMap, HashSet};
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
    /// A build exceeded its encoding
    Overflow { state: Vec<Option<u64>>, site: u64 },
    /// A generated state with unassigned words
    Incomplete(Vec<Option<u64>>),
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
    /// Logical cursor used by interpreter replay, independent of physical family layout
    pub fn replay_cursor(&self) -> &[u64] {
        if self.action_index == 0 {
            &[]
        } else {
            std::slice::from_ref(&self.action_index)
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

/// The checked BFS prefix and the exact path into it, including the failing emission
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderedPath {
    /// All checked Init occurrences, indexed by ordinal
    pub roots: Vec<Initial>,
    /// Dequeues indexed by discovery number, then by parent-local occurrence
    pub rows: Vec<Vec<Edge>>,
    /// Index into roots
    pub initial: usize,
    /// (Parent discovery, emission index) pairs into rows
    pub steps: Vec<(usize, usize)>,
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
    pub fingerprints: Vec<u64>,
    /// Each state's invariant code: 0, or the code of the first invariant that fails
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
    /// The slot that built it
    pub slot: u32,
    /// The invariant code it fails with
    pub code: u32,
    /// How many kept successors of `parent` Next emitted before this pruned successor, so
    /// kept successor `j` (0-based within `parent`) precedes this pruned successor iff
    /// `j < after_kids`
    pub after_kids: u32,
    /// The slot's family cursor before the build, which builds it again from the parent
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
    /// The slot that built each kid
    pub slots: Vec<u32>,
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

    /// Whether an empty row stops the ordered walk
    fn check_deadlock(&self) -> bool {
        true
    }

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

/// The path through `states` (`words` words each, from an initial state), each a successor
/// the CONSTRAINT keeps of the one before, as a random walk reached them, to where `target`
/// says the walk failed. Each step's slot is the first that builds the next state, as the CPU
/// runner names it (host/src/trace.rs `path_through`). Under an invariant code the path goes on
/// to the first successor of its last state that fails with it, as the walk checked every
/// successor of the state it failed at, or failing none, to the first pruned successor that
/// does; at an overflow it names the slot that overflowed from its last state; at a deadlock
/// it ends at its last state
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
        for k in 0..out.kids.len() {
            let i = start + out.parents[k] as usize;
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
            match out.over {
                Some((0, k, site)) => End::Overflow(k, site),
                _ => return Err(Error::Broken(n - 1)),
            }
        }
        Target::Invariant(code) => {
            let out = x.expand(&flat[(n - 1) * w..]).map_err(Error::Expand)?;
            // pick whichever failing successor (kept or pruned) Next emitted first
            let kept = (0..out.kids.len()).find(|&k| out.kids.codes[k] == code);
            let pruned = out.pruned.into_iter().find(|p| p.code == code);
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
        Target::Invariant(_) => Goal::Invariant(&want),
    };
    search(x, goal, limit).map(|s| s.path)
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
    let s = search(x, Goal::Invariant(&want), limit)?;
    let code = s.code.expect("an invariant search ends at a failing state");
    Ok(FirstInvariant { path: s.path, code })
}

/// What a search looks for
#[derive(Clone, Copy)]
enum Goal<'a> {
    Deadlock,
    Overflow,
    /// A state whose invariant code passes the test
    Invariant(&'a dyn Fn(u32) -> bool),
}

/// A search's path, with the invariant code it ends at for an invariant goal
struct Searched {
    path: Path,
    code: Option<u32>,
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

type Keys = HashSet<u64, BuildHasherDefault<IdHash>>;

#[derive(Default)]
struct Display {
    seen: Keys,
    fresh: Keys,
    parents: Vec<usize>,
    slots: Vec<u32>,
    roots: usize,
}

#[derive(Default)]
struct Evidence {
    narrow: HashMap<u64, u32, BuildHasherDefault<IdHash>>,
    wide: HashMap<u128, u32, BuildHasherDefault<IdHash>>,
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
    fn discover(&mut self, key: u64, state: &[u64], parent: usize, slot: u32) -> bool {
        // same-level duplicates count against the limit but need no second parent
        if self.history.seen.contains(&key) {
            return false;
        }
        self.held = self.held.saturating_add(1);
        if !self.history.fresh.insert(key) {
            return false;
        }
        self.words.extend_from_slice(state);
        self.history.parents.push(parent);
        self.history.slots.push(slot);
        true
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

// display searches have a target and level-wide limits; verification stops at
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
        q: &Queue<Self::History>,
        level_done: bool,
    ) -> Result<Option<Self::Output>, Error<X::Error>>;
}

fn walk<X: Expand, V: Visit<X>>(
    x: &mut X,
    limit: u64,
    mut visit: V,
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
    loop {
        let level_done = start == q.level_end;
        if let Some(path) = visit.finish(&q, level_done)? {
            return Ok(path);
        }
        if level_done {
            q.level_end = V::advance(&mut q);
            q.held = 0;
            if start == q.level_end {
                return Err(Error::Unreached(start as u64));
            }
        }
        let len = x.max_run().max(1).min(q.level_end - start);
        let done = visit.batch(x, &mut q, start, len)?;
        if !(1..=len).contains(&done) {
            return Err(Error::Evidence("invalid expanded prefix"));
        }
        start += done;
    }
}

struct DisplaySearch<'a> {
    goal: Goal<'a>,
    found: Option<(usize, End, Option<u32>)>,
}

fn search<X: Expand>(x: &mut X, goal: Goal<'_>, limit: u64) -> Result<Searched, Error<X::Error>> {
    walk(x, limit, DisplaySearch { goal, found: None })
}

impl DisplaySearch<'_> {
    fn hit(&self, code: u32) -> bool {
        self.found.is_none() && matches!(self.goal, Goal::Invariant(want) if want(code))
    }
}

impl<X: Expand> Visit<X> for DisplaySearch<'_> {
    type Output = Searched;
    type History = Display;
    fn advance(q: &mut Queue<Display>) -> usize {
        let h = &mut q.history;
        h.seen.extend(h.fresh.drain());
        h.roots + h.parents.len()
    }

    fn seed(&mut self, x: &mut X, q: &mut Queue<Self::History>) -> Result<(), Error<X::Error>> {
        let init = x.init().map_err(Error::Expand)?;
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
                if self.hit(code) {
                    self.found = Some((0, End::Pruned(PrunedEnd::Init(j)), Some(code)));
                }
            } else {
                if !q.history.seen.insert(init.fingerprints[i]) {
                    continue;
                }
                let id = q.history.roots;
                q.history.roots += 1;
                q.words
                    .extend_from_slice(&init.words[i * q.width..(i + 1) * q.width]);
                if self.hit(init.codes[i]) {
                    self.found = Some((id, End::Last, Some(init.codes[i])));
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
        let out = x
            .expand(&q.words[start * w..(start + len) * w])
            .map_err(Error::Expand)?;
        match (self.goal, out.dead, out.over) {
            (Goal::Deadlock, Some(i), _) => self.found = Some((start + i, End::Last, None)),
            (Goal::Overflow, _, Some((i, k, site))) => {
                self.found = Some((start + i, End::Overflow(k, site), None))
            }
            _ => {}
        }
        let mut pruned = out.pruned.into_iter().peekable();
        let mut k = 0;
        for i in 0..out.done {
            let parent = start + i;
            let first = k;
            loop {
                if q.held > q.limit {
                    return Ok(out.done);
                }
                if pruned
                    .peek()
                    .is_some_and(|p| p.parent as usize == i && p.after_kids as usize == k - first)
                {
                    let p = pruned.next().unwrap();
                    if self.hit(p.code) {
                        self.found = Some((
                            parent,
                            End::Pruned(PrunedEnd::Successor {
                                slot: p.slot,
                                it: p.it,
                            }),
                            Some(p.code),
                        ));
                    }
                } else if out.parents.get(k).is_some_and(|&p| p as usize == i) {
                    let id = q.history.roots + q.history.parents.len();
                    if q.discover(
                        out.kids.fingerprints[k],
                        &out.kids.words[k * w..(k + 1) * w],
                        parent,
                        out.slots[k],
                    ) && self.hit(out.kids.codes[k])
                    {
                        self.found = Some((id, End::Last, Some(out.kids.codes[k])));
                    }
                    k += 1;
                } else {
                    break;
                }
            }
        }
        if pruned.next().is_some() {
            return Err(Error::Evidence("invalid pruned position"));
        }
        Ok(out.done)
    }

    fn finish(
        &mut self,
        q: &Queue<Display>,
        level_done: bool,
    ) -> Result<Option<Searched>, Error<X::Error>> {
        let scan = !matches!(self.goal, Goal::Invariant(_));
        if scan && self.found.is_none() && !level_done {
            return Ok(None);
        }
        if (!scan || self.found.is_none()) && q.held > q.limit {
            return Err(Error::Limit(q.limit));
        }
        if !level_done && !scan {
            return Ok(None);
        }
        let pruned_end = matches!(
            self.found,
            Some((_, End::Pruned(PrunedEnd::Successor { .. }), _))
        );
        if (q.history.roots + q.history.parents.len()) as u64 > q.limit
            && !(pruned_end || scan && self.found.is_some())
        {
            return Err(Error::Limit(q.limit));
        }
        let Some((id, end, code)) = self.found.take() else {
            return Ok(None);
        };
        if let End::Pruned(PrunedEnd::Init(j)) = end {
            return Ok(Some(Searched {
                path: pruned_init(j),
                code,
            }));
        }
        let mut at = id;
        let mut states = Vec::new();
        let mut slots = Vec::new();
        loop {
            states.push(q.words[at * q.width..(at + 1) * q.width].to_vec());
            let Some(index) = at.checked_sub(q.history.roots) else {
                break;
            };
            slots.push(q.history.slots[index]);
            at = q.history.parents[index];
        }
        states.reverse();
        slots.reverse();
        Ok(Some(Searched {
            path: Path { states, slots, end },
            code,
        }))
    }
}

/// Find the first serial stop, retaining every checked occurrence for verification
pub fn reconstruct_ordered<X: Expand>(
    x: &mut X,
    limit: u64,
) -> Result<OrderedPath, Error<X::Error>> {
    walk(x, limit, Recording::default())
}

#[derive(Default)]
struct Recording {
    roots: Vec<Initial>,
    rows: Vec<Vec<Edge>>,
    bfs: Option<BreadthFirst>,
    stop: Option<(Origin, OrderedEnd, WorkerStop)>,
}

impl Candidate {
    fn admit<E>(self, q: &mut Queue, at: Origin) -> Result<Candidate<Admission>, Error<E>> {
        let width = match &self {
            Self::Kept { state, .. }
            | Self::Pruned { state, .. }
            | Self::BeforeInsertion { state, .. } => state.len(),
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
            Self::Overflow { state, site } => Candidate::Overflow { state, site },
            Self::Incomplete(state) => Candidate::Incomplete(state),
        })
    }
}

impl Candidate<Admission> {
    fn failure(&self) -> Option<VisitEnd> {
        match self {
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
            | Self::Overflow { .. } => Some(VisitEnd::Settled),
        }
    }

    fn init_end(&self) -> InitEnd {
        match self {
            Self::Incomplete(_) => InitEnd::Incomplete,
            Self::Fault { .. } | Self::Overflow { .. } => InitEnd::Generation,
            Self::Kept { .. } | Self::Pruned { .. } | Self::BeforeInsertion { .. } => {
                InitEnd::Check
            }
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
            let mut action_start = 0;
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
                    action_start = j;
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
                    if !matches!((&prior.result, &result),
                        (Candidate::Kept { state: a, code: ca, .. }, Candidate::Kept { state: b, code: cb, key: Admission::Seen(_), .. })
                        | (Candidate::Pruned { state: a, code: ca }, Candidate::Pruned { state: b, code: cb }) if a == b && ca == cb)
                    {
                        return Err(Error::Evidence("inconsistent build copies"));
                    }
                }
                let failure = result.failure();
                complete += u64::from(result.init_end() == InitEnd::Check);
                edges.push(Edge {
                    parent: parent as u64,
                    occurrence: j as u64,
                    action,
                    action_index: (j - action_start) as u64,
                    slot: b.slot,
                    cursor: b.cursor,
                    copy: b.copy,
                    result,
                });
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

    fn finish(&mut self, q: &Queue, _: bool) -> Result<Option<OrderedPath>, Error<X::Error>> {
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
        init_pruned: Vec<u32>,
        init_at: Vec<u32>,
    }

    impl Expand for Counter {
        type Error = String;

        fn words(&self) -> usize {
            1
        }

        fn init(&mut self) -> Result<States, String> {
            Ok(States {
                words: self.init.clone(),
                fingerprints: self.init.clone(),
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
                    e.kids.fingerprints.push(t);
                    e.kids.codes.push(u32::from(t == self.bad));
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
            init_pruned: Vec::new(),
            init_at: Vec::new(),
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
                    e.kids.fingerprints.push(t);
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
}
