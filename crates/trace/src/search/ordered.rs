//! Admission, serial failure counts and witness coordinates.
use super::*;
use std::convert::Infallible;
use warpspec_abi::{
    RaisedKind,
    check_order::{CheckMode, Fate},
    search_counts::{
        BreadthFirst, ClosingTotals, ExpansionDelta, InitEnd, InitPrefix, InitTail, VisitEnd,
        WorkerStop,
    },
};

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

/// The checks of a model's PROPERTIES, each called where TLC makes it in the serial search.
/// What one answers is the failure the search ends at
pub trait Properties {
    /// The check that failed and how
    type Failure;

    /// TLC adds the new initial `state` to its liveness graph, before the state's invariants
    fn found(&mut self, state: &[u64]) -> Option<Self::Failure>;

    /// The initial predicates on an initial state whose invariants hold, a new one or one the
    /// constraints prune
    fn initial(&mut self, state: &[u64], fate: Fate) -> Option<Self::Failure>;

    /// The `[][A]_v` conjuncts on a step to a successor the constraints keep and whose
    /// invariants hold, or that the search saw before. A pruned successor's own code names them
    fn step(&mut self, source: &[u64], state: &[u64], fate: Fate) -> Option<Self::Failure>;

    /// TLC's liveness step on `source`, an initial state or another, once every successor in
    /// `row` passed
    fn expanded(&mut self, source: &[u64], initial: bool, row: &[Edge]) -> Option<Self::Failure>;
}

/// A search whose PROPERTIES are checked elsewhere, or that has none
struct Unchecked;

impl Properties for Unchecked {
    type Failure = Infallible;

    fn found(&mut self, _: &[u64]) -> Option<Infallible> {
        None
    }

    fn initial(&mut self, _: &[u64], _: Fate) -> Option<Infallible> {
        None
    }

    fn step(&mut self, _: &[u64], _: &[u64], _: Fate) -> Option<Infallible> {
        None
    }

    fn expanded(&mut self, _: &[u64], _: bool, _: &[Edge]) -> Option<Infallible> {
        None
    }
}

/// The states TLC's liveness step on `source` goes to: the distinct kept successors in `row`,
/// in generation order, then `source` itself where it is not among them. Distinct words are
/// distinct states only without a VIEW or SYMMETRY
pub fn next_states<'a>(source: &'a [u64], row: &'a [Edge]) -> Vec<&'a [u64]> {
    let mut seen = HashSet::new();
    row.iter()
        .filter_map(|e| match &e.result {
            Candidate::Kept { state, .. } => Some(state.as_slice()),
            _ => None,
        })
        .chain([source])
        .filter(|state| seen.insert(*state))
        .collect()
}

/// Why serial reconstruction stopped, `F` a failure of the [`Properties`] it checked
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderedEnd<F = Infallible> {
    /// Last initial emission failed
    Init,
    /// Last emission in the last row failed
    Successor,
    /// Last row generated nothing
    Deadlock,
    /// A PROPERTY's check failed on the last initial emission, the last emission in the last
    /// row, or the last row once it passed
    Property(F),
}

/// A successor the last row generates after the one the search stopped on
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LaterBuild {
    /// State words
    pub state: Vec<u64>,
    /// What the search had made of the state when it stopped
    pub standing: LaterStanding,
}

/// What a stopped search had made of a state it never checked
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LaterStanding {
    /// The constraints exclude it
    Pruned,
    /// No discovery stands for it
    New,
    /// An earlier discovery stands for it, whose words can differ under a VIEW or SYMMETRY
    Seen {
        discovery: u64,
        representative: Vec<u64>,
    },
}

/// The checked BFS prefix and the exact path into it, including the failing emission. Only
/// the ordered search builds one, so its indices always point into its own rows
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderedPath<F = Infallible> {
    /// All checked Init occurrences, indexed by ordinal
    roots: Vec<Initial>,
    /// Dequeues indexed by discovery number, then by parent-local occurrence
    rows: Vec<Vec<Edge>>,
    /// Index into roots
    initial: usize,
    /// (Parent discovery, emission index) pairs into rows
    steps: Vec<(usize, usize)>,
    /// What the last row generates past a failed successor
    later: Vec<LaterBuild>,
    /// First stop in serial order
    pub end: OrderedEnd<F>,
    /// Search counts at the stop, excluding speculative work
    pub counts: WorkerStop,
}

impl<F> OrderedPath<F> {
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

    /// The state the last row expands, and whether it is an initial one. None where the search
    /// stopped in Init
    pub fn expanded(&self) -> Option<(&[u64], bool)> {
        let last = self.rows.len().checked_sub(1)?;
        let roots = self.roots.iter().map(|r| (&r.result, true));
        let steps = self.rows.iter().flatten().map(|e| (&e.result, false));
        roots
            .chain(steps)
            .filter_map(|(result, initial)| match result {
                Candidate::Kept {
                    state,
                    key: Admission::New,
                    ..
                } => Some((state.as_slice(), initial)),
                _ => None,
            })
            .nth(last)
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

    /// The successors the last row generates after the one that failed, up to a build that
    /// fails or traps, none of which the search checked
    pub fn later(&self) -> &[LaterBuild] {
        &self.later
    }
}

/// Find the first serial stop, retaining every checked occurrence for verification
pub fn reconstruct_ordered<X: Expand>(
    x: &mut X,
    limit: u64,
) -> Result<OrderedPath, Error<X::Error>> {
    reconstruct_checked(x, limit, &mut Unchecked)
}

/// [`reconstruct_ordered`] for a search that also makes the checks of `properties`
pub fn reconstruct_checked<X: Expand, P: Properties>(
    x: &mut X,
    limit: u64,
    properties: &mut P,
) -> Result<OrderedPath<P::Failure>, Error<X::Error>> {
    walk(x, limit, &mut Recording::new(properties))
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
    let mut unchecked = Unchecked;
    let mut recording = Recording::new(&mut unchecked);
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

struct Recording<'p, P: Properties> {
    properties: &'p mut P,
    roots: Vec<Initial>,
    rows: Vec<Vec<Edge>>,
    bfs: Option<BreadthFirst>,
    counts: Option<WorkerStop>,
    later: Vec<LaterBuild>,
    stop: Option<(Origin, OrderedEnd<P::Failure>, WorkerStop)>,
}

impl<'p, P: Properties> Recording<'p, P> {
    fn new(properties: &'p mut P) -> Self {
        Self {
            properties,
            roots: Vec::new(),
            rows: Vec::new(),
            bfs: None,
            counts: None,
            later: Vec::new(),
            stop: None,
        }
    }

    /// The first check `root` fails, in TLC's order
    fn init_failure(&mut self, root: &Candidate<Admission>) -> Option<OrderedEnd<P::Failure>> {
        let (state, fate) = match root {
            Candidate::Kept {
                state,
                key: Admission::New,
                ..
            } => (state, Fate::Kept),
            Candidate::Pruned { state, .. } => (state, Fate::Pruned),
            _ => return root.failure().map(|_| OrderedEnd::Init),
        };
        if fate == Fate::Kept
            && let Some(failure) = self.properties.found(state)
        {
            return Some(OrderedEnd::Property(failure));
        }
        if root.failure().is_some() {
            return Some(OrderedEnd::Init);
        }
        self.properties
            .initial(state, fate)
            .map(OrderedEnd::Property)
    }

    /// The first check the successor `to` of `source` fails, in TLC's order, and how it leaves
    /// the search's counts
    fn step_failure(
        &mut self,
        source: &[u64],
        to: &Candidate<Admission>,
    ) -> Option<(VisitEnd, OrderedEnd<P::Failure>)> {
        if let Some(end) = to.failure() {
            return Some((end, OrderedEnd::Successor));
        }
        let Candidate::Kept { state, key, .. } = to else {
            return None;
        };
        let (fate, end) = match key {
            Admission::New => (Fate::Kept, VisitEnd::Inserted),
            Admission::Seen(_) => (Fate::Seen, VisitEnd::Settled),
        };
        let failure = self.properties.step(source, state, fate)?;
        Some((end, OrderedEnd::Property(failure)))
    }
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

impl Queue {
    /// What the search made of the builds past its stop, which it discovers none of
    fn later(&self, builds: impl Iterator<Item = Candidate>) -> Vec<LaterBuild> {
        builds
            .filter(|b| !matches!(b, Candidate::Intermediate))
            .map_while(|b| match b {
                Candidate::Kept { state, key, .. } => {
                    let standing = match self.discovery(key) {
                        Some(id) => LaterStanding::Seen {
                            discovery: id.into(),
                            representative: self.state(id as usize).to_vec(),
                        },
                        None => LaterStanding::New,
                    };
                    Some(LaterBuild { state, standing })
                }
                Candidate::Pruned { state, .. } => Some(LaterBuild {
                    state,
                    standing: LaterStanding::Pruned,
                }),
                Candidate::Intermediate
                | Candidate::BeforeInsertion { .. }
                | Candidate::Fault { .. }
                | Candidate::Overflow { .. }
                | Candidate::Incomplete(_)
                | Candidate::Trapped(_) => None,
            })
            .collect()
    }
}

impl<X: Expand, P: Properties> Visit<X> for Recording<'_, P> {
    type Output = OrderedPath<P::Failure>;
    type History = Evidence;
    fn advance(q: &mut Queue) -> usize {
        q.history.origins.len()
    }

    fn seed(
        &mut self,
        x: Replay<'_, X>,
        q: &mut Queue<Self::History>,
    ) -> Result<(), Error<X::Error>> {
        for (i, c) in x.ordered_init()?.enumerate() {
            let origin = Origin::Init(i);
            let result = c.admit(q, origin)?;
            let failure = self.init_failure(&result);
            let end = result.init_end();
            self.roots.push(Initial {
                ordinal: i as u64,
                result,
            });
            if let Some(failure) = failure {
                let Some(ClosingTotals::Bfs(counts)) = InitTail::Immediate.close(
                    CheckMode::Bfs,
                    i as u64 + u64::from(end == InitEnd::Check),
                    q.history.origins.len() as u64,
                    end,
                ) else {
                    return Err(Error::Evidence("invalid Init counts"));
                };
                self.stop = Some((origin, failure, counts));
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
        mut x: Replay<'_, X>,
        q: &mut Queue,
        start: usize,
        len: usize,
    ) -> Result<usize, Error<X::Error>> {
        let rows = x.ordered(&q.words[start * q.width..(start + len) * q.width], len)?;
        let mut done = 0;
        for (i, row) in rows.enumerate() {
            done += 1;
            let parent = start + i;
            let before = q.history.origins.len();
            let mut edges = Vec::new();
            let mut end = VisitEnd::Settled;
            let mut stop = row
                .dead()
                .then(|| (q.history.origins[parent], OrderedEnd::Deadlock));
            let mut action_index = 0u64;
            let mut last = None;
            let mut complete = 0;
            let mut copies = HashMap::new();
            let mut builds = row.into_builds().into_iter().enumerate();
            for (j, b) in builds.by_ref() {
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
                let failure = self.step_failure(q.state(parent), &result);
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
                if let Some((placement, kind)) = failure {
                    end = placement;
                    stop = Some((origin, kind));
                    break;
                }
            }
            if stop.is_none() {
                let source = q.history.origins[parent];
                let initial = matches!(source, Origin::Init(_));
                stop = self
                    .properties
                    .expanded(q.state(parent), initial, &edges)
                    .map(|failure| (source, OrderedEnd::Property(failure)));
            }
            self.rows.push(edges);
            if let Some((_, OrderedEnd::Successor)) = stop {
                self.later = q.later(builds.map(|(_, b)| b.result));
            }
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
            later: std::mem::take(&mut self.later),
            end,
            counts,
        }))
    }
}
