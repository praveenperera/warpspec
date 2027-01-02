//! TLC product decisions over borrowed observations. The engines own graph traversal,
//! storage, cancellation and error reporting

use crate::tlc_schedule::Fair;
use std::ops::Range;

/// Selects the first accepting component the search completes, from the initial pairs in
/// order along each state's edges in the engine's order, or every one. TLC follows a
/// state's successors in its fingerprint table's order instead, so where several fair
/// accepting components exist the one selected is any of them, each a valid counterexample
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Order {
    /// Stop at the first, searching a pruned component before its predecessors
    First,
    /// Collect every one, queueing pruned components for later
    All,
}
impl Order {
    /// Whether the search has its final answer
    pub fn done(self, found: bool) -> bool {
        self == Self::First && found
    }
}

/// Groups where TLC can discard a parallel edge, in generation order
pub fn competing(
    dst: &[u32],
    mut edges: Range<usize>,
    s: u32,
    tableau: bool,
) -> impl Iterator<Item = (Parallel, u32, Range<usize>)> + '_ {
    std::iter::from_fn(move || {
        while let Some(a) = edges.next() {
            let t = dst[a];
            while edges.start < edges.end && dst[edges.start] == t {
                edges.start += 1
            }
            let policy = Parallel::view(tableau, s, t);
            if edges.start - a > 1 && policy != Parallel::All {
                return Some((policy, t, a..edges.start));
            }
        }
        None
    })
}

/// Exclusive bound that leaves the top index bit for component search
pub const MAX_NODES: u64 = 1 << 31;

/// A signed atom in the tableau's literal encoding
#[derive(Clone, Copy)]
pub struct Literal(u32);
/// Where the product reads an atom
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Site {
    /// Representative state
    State,
    /// Concrete state reached by an edge
    Reached,
    /// Transition
    Step,
}
impl Literal {
    /// Reads a literal produced by [crate::lit]
    pub fn decode(raw: u32) -> Self {
        Self(raw)
    }
    /// Index within the atom's column
    pub fn atom(self) -> u32 {
        self.0 >> 2
    }
    /// Required truth value
    pub fn positive(self) -> bool {
        self.0 & 1 != 0
    }
    /// Only state atoms can make a check use TLC's tableau edge policy
    pub fn tableau(self, contains: impl FnOnce(u32) -> bool) -> bool {
        self.0 & 2 == 0 && contains(self.atom())
    }
    /// Use a reached state only when the recorder retained its atoms
    pub fn site(self, recorded: bool, contains: impl FnOnce(u32) -> bool) -> Site {
        if self.0 & 2 != 0 {
            Site::Step
        } else if recorded && contains(self.atom()) {
            Site::Reached
        } else {
            Site::State
        }
    }
    /// Tests the signed atom
    pub fn holds(self, bit: impl FnOnce(u32) -> bool) -> bool {
        bit(self.atom()) == self.positive()
    }
}

/// Which parallel edges TLC can retain for one target
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Parallel {
    /// An unexplored target without a tableau
    All,
    /// An already explored target without a tableau
    First,
    /// The first concrete arrival satisfying the target tableau node
    FirstArrival,
}
impl Parallel {
    /// Exploration order is state id order; the source itself is not yet explored
    pub fn view(tableau: bool, s: u32, t: u32) -> Self {
        if tableau {
            Self::FirstArrival
        } else if t < s {
            Self::First
        } else {
            Self::All
        }
    }
    /// Earlier edges are contiguous in Next order, including steps rejected by
    /// source literals: TLC selects the edge before reading its step atoms
    pub fn keeps(
        self,
        dst: &[u32],
        start: usize,
        e: usize,
        arrives: bool,
        reached: impl FnMut(usize) -> bool,
    ) -> bool {
        if !arrives {
            return false;
        }
        let mut earlier = (start..e).rev().take_while(|&f| dst[f] == dst[e]);
        match self {
            Self::All => true,
            Self::First => earlier.next().is_none(),
            Self::FirstArrival => !earlier.any(reached),
        }
    }
    /// Tests all interchangeable arrivals against the first, ignoring fairness on refused steps
    pub fn agrees(
        self,
        edges: Range<usize>,
        arrives: impl FnMut(&usize) -> bool,
        step: impl Fn(usize) -> bool,
        same_actions: impl Fn(usize, usize) -> bool,
    ) -> bool {
        if self == Self::All || edges.len() < 2 {
            return true;
        }
        let mut edges = edges.filter(arrives);
        let Some(first) = edges.next() else {
            return true;
        };
        let ok = step(first);
        edges.all(|e| step(e) == ok && (!ok || same_actions(first, e)))
    }
}

/// One state's set of reachable tableau nodes
pub struct Pairs<'a>(&'a [u64]);
impl<'a> Pairs<'a> {
    /// Words per state, including an empty tableau
    pub fn width(nodes: usize) -> usize {
        nodes.div_ceil(64).max(1)
    }
    /// Selects a state row of the packed mask
    pub fn row(mask: &'a [u64], width: usize, state: usize) -> Self {
        Self(&mask[state * width..(state + 1) * width])
    }
    /// Marks a pair once and reports whether it was new
    pub fn insert(mask: &mut [u64], width: usize, state: u32, q: usize) -> bool {
        let word = &mut mask[state as usize * width + q / 64];
        let bit = 1u64 << (q % 64);
        let new = *word & bit == 0;
        *word |= bit;
        new
    }
    /// Whether this row already contains the tableau node
    pub fn contains(&self, q: usize) -> bool {
        self.0.get(q / 64).is_some_and(|w| w >> (q % 64) & 1 != 0)
    }
    /// A timely source reaches a new pair in time only before its view is explored
    pub fn timely_successor(&self, s: u32, t: u32, q: usize) -> bool {
        t > s && !self.contains(q)
    }
    /// TLC expands late arrivals from the concrete state, which must be the representative
    pub fn expandable(&self, q: usize, own: impl FnOnce() -> bool) -> bool {
        self.contains(q) || own()
    }
    /// Number of product nodes in this row
    pub fn count(&self) -> u64 {
        self.0.iter().map(|w| u64::from(w.count_ones())).sum()
    }
    /// Product id in state-major, then tableau order
    #[inline]
    pub fn held(&self, base: u32, q: usize) -> Option<u32> {
        let (word, b) = (q / 64, q % 64);
        let w = *self.0.get(word)?;
        if w >> b & 1 == 0 {
            return None;
        }
        let rank = (w & ((1u64 << b) - 1)).count_ones()
            + self.0[..word].iter().map(|x| x.count_ones()).sum::<u32>();
        Some(base.checked_add(rank).expect("bounded product index"))
    }
    /// Tableau nodes in rank order
    pub fn nodes(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(i, &word)| {
            let mut w = word;
            std::iter::from_fn(move || {
                if w == 0 {
                    return None;
                }
                let q = i * 64 + w.trailing_zeros() as usize;
                w &= w - 1;
                Some(q)
            })
        })
    }
}

/// A resumable edge-major, then tableau-major position
#[derive(Clone, Copy)]
pub struct Cursor {
    edge: usize,
    index: usize,
}
impl Cursor {
    /// Restores a suspended search
    pub fn resume(edge: usize, index: usize) -> Self {
        Self { edge, index }
    }
    /// Position for a spill frame
    pub fn position(self) -> (usize, usize) {
        (self.edge, self.index)
    }
    /// Starts with the first allowed step
    pub fn first(mut edges: Range<usize>, step: impl FnMut(&usize) -> bool) -> Self {
        Self::resume(edges.find(step).unwrap_or(edges.end), 0)
    }
    /// Advances in recorded order, skipping disallowed steps once per graph edge
    #[inline]
    pub fn next<Q: Copy>(
        &mut self,
        end: usize,
        succ: &[Q],
        step: impl Fn(usize) -> bool,
    ) -> Option<(usize, Q)> {
        while self.edge < end {
            if let Some(&q) = succ.get(self.index) {
                self.index += 1;
                return Some((self.edge, q));
            }
            self.index = 0;
            self.edge += 1;
            while self.edge < end && !step(self.edge) {
                self.edge += 1
            }
        }
        None
    }
}

/// Promises and fairness obligations for a single check
pub struct Rules {
    accept: Vec<Vec<bool>>,
    fair: Vec<Fair>,
}
impl Rules {
    /// Indexes each promise by tableau node, preserving witness order
    pub fn new(
        nodes: usize,
        sets: impl IntoIterator<Item = impl IntoIterator<Item = usize>>,
        fair: impl IntoIterator<Item = Fair>,
    ) -> Self {
        let accept = sets
            .into_iter()
            .map(|set| {
                let mut v = vec![false; nodes];
                for q in set {
                    v[q] = true
                }
                v
            })
            .collect();
        Self {
            accept,
            fair: fair.into_iter().collect(),
        }
    }
    /// A repeated view disappears from the printed cycle. A concrete stutter must
    /// preserve the selected tableau transition and every fairness credit it earned
    pub fn check_view_hops(
        &self,
        states: &[u32],
        mut from: u32,
        hops: &[(u32, usize)],
        stutter: impl Fn(usize, usize, usize) -> Option<usize>,
        taken: impl Fn(usize, usize) -> bool,
    ) -> Result<(), &'static str> {
        for &(to, edge) in hops {
            if states[from as usize] == states[to as usize]
                && !stutter(from as usize, to as usize, edge).is_some_and(|same| {
                    self.fair
                        .iter()
                        .all(|f| !taken(edge, f.step) || taken(same, f.step))
                })
            {
                return Err("a VIEW cycle needs a non-stuttering step within one view");
            }
            from = to;
        }
        Ok(())
    }
    /// Only cyclic components can witness a behavior
    pub fn component(&self, size: usize, looped: bool) -> Option<States<'_>> {
        (size > 1 || size == 1 && looped).then(|| States {
            rules: self,
            seen: vec![false; self.accept.len()],
            required: self.fair.iter().map(|f| !f.strong).collect(),
        })
    }
    /// A cycle visits promises in order, then witnesses fairness. Strong fairness
    /// with no internal action is already satisfied after pruning
    pub fn cycle(&self, mut taken: impl FnMut(usize) -> bool) -> Cycle<'_> {
        Cycle {
            sought: None,
            outstanding: self
                .accept
                .iter()
                .map(|a| Need::Promise(a))
                .chain(
                    self.fair
                        .iter()
                        .filter_map(|f| match (f.strong, taken(f.step)) {
                            (true, false) => None,
                            (true, true) => Some(Need::Action(f.step)),
                            (false, yes) => Some(Need::Weak {
                                enabled: f.enabled,
                                step: yes.then_some(f.step),
                            }),
                        }),
                )
                .map(Some)
                .collect(),
        }
    }
}

/// State evidence accumulated over one cyclic component
pub struct States<'a> {
    rules: &'a Rules,
    seen: Vec<bool>,
    required: Vec<bool>,
}
impl<'a> States<'a> {
    /// A promise needs one visit; strong fairness needs one enabling state,
    /// weak fairness needs continuous enablement
    pub fn visit(&mut self, q: usize, enabled: impl Fn(usize) -> bool) {
        for (seen, set) in self.seen.iter_mut().zip(&self.rules.accept) {
            *seen |= set[q]
        }
        for (required, f) in self.required.iter_mut().zip(&self.rules.fair) {
            if f.strong {
                *required |= enabled(f.enabled)
            } else {
                *required &= enabled(f.enabled)
            }
        }
    }
    /// Missing promises reject the component before any edge sweep
    pub fn actions(self) -> Option<Actions<'a>> {
        self.seen.into_iter().all(|v| v).then(|| Actions {
            open: self.required.iter().filter(|&&r| r).count(),
            required: self.required,
            fair: &self.rules.fair,
        })
    }
}
/// Remaining obligations after the state sweep
pub struct Actions<'a> {
    fair: &'a [Fair],
    required: Vec<bool>,
    open: usize,
}
/// Result of the internal edge sweep
#[derive(Debug, PartialEq, Eq)]
pub enum Judgment {
    /// All obligations have witnesses
    Accept,
    /// An unmet weak obligation rules out every subcycle
    Reject,
    /// Search again without states enabling these strong obligations
    Prune(Pruned),
}
/// Enablement atoms excluded from the next component search
#[derive(Debug, PartialEq, Eq)]
pub struct Pruned(Vec<usize>);
impl Pruned {
    /// Only states disabling all untaken strong actions can remain
    pub fn retains(&self, enabled: impl Fn(usize) -> bool) -> bool {
        !self.0.iter().copied().any(enabled)
    }
}
impl Actions<'_> {
    /// Whether another internal edge could change the result
    pub fn pending(&self) -> bool {
        self.open != 0
    }
    /// Credits every outstanding action taken on this internal edge
    pub fn credit(&mut self, taken: impl Fn(usize) -> bool) {
        for (required, f) in self.required.iter_mut().zip(self.fair) {
            if *required && taken(f.step) {
                *required = false;
                self.open -= 1
            }
        }
    }
    /// Judges the component once its internal edges are exhausted
    pub fn judge(self) -> Judgment {
        if !self.pending() {
            return Judgment::Accept;
        }
        let mut prune = Vec::with_capacity(self.required.len());
        for (required, f) in self.required.into_iter().zip(self.fair) {
            if required {
                if !f.strong {
                    return Judgment::Reject;
                }
                prune.push(f.enabled)
            }
        }
        Judgment::Prune(Pruned(prune))
    }
}

/// A witness sought on a concrete cycle
#[derive(Clone, Copy)]
pub enum Need<'a> {
    /// Tableau acceptance set
    Promise(&'a [bool]),
    /// Strong fairness action
    Action(usize),
    /// A disabling state or an available internal action
    Weak {
        /// Enablement atom
        enabled: usize,
        /// Action atom if present in the component
        step: Option<usize>,
    },
    /// Any internal edge to make a nonempty cycle
    AnyEdge,
    /// Return to the starting product node
    Return(u32),
}
impl Need<'_> {
    /// Tests the node alone
    pub fn node(&self, v: u32, q: usize, enabled: impl FnOnce(usize) -> bool) -> bool {
        match self {
            Self::Promise(set) => set[q],
            Self::Weak { enabled: a, .. } => !enabled(*a),
            Self::Return(start) => v == *start,
            _ => false,
        }
    }
    /// Tests only the chosen edge, not a parallel alternative
    pub fn edge(&self, taken: impl FnOnce(usize) -> bool) -> bool {
        match self {
            Self::Action(a) | Self::Weak { step: Some(a), .. } => taken(*a),
            Self::AnyEdge => true,
            _ => false,
        }
    }
}

/// A stutter changes no behavior state
pub fn cost(s: u32, t: u32) -> u32 {
    u32::from(s != t)
}
/// Distances are stored plus one; retain the first predecessor on ties
pub fn improves(old: u32, new: u32) -> bool {
    old == 0 || new < old
}

/// Shortest witness so far, with the exact last edge for action witnesses
#[derive(Default)]
pub struct Best(Option<Endpoint>);
struct Endpoint {
    score: u32,
    node: u32,
    past: Option<(u32, usize)>,
}
impl Best {
    /// Further settled nodes cannot improve this score
    pub fn done(&self, distance: u32) -> bool {
        self.0.as_ref().is_some_and(|b| distance >= b.score)
    }
    /// Includes the way back for the last need, keeping the first tie
    pub fn offer(&mut self, distance: u32, rest: u32, node: u32, past: Option<(u32, usize)>) {
        let score = distance.saturating_add(rest);
        if self.0.as_ref().is_none_or(|b| score < b.score) {
            self.0 = Some(Endpoint { score, node, past })
        }
    }
    /// Endpoint and optional final action edge
    pub fn finish(self) -> Option<(u32, Option<(u32, usize)>)> {
        let Endpoint { node, past, .. } = self.0?;
        Some((node, past))
    }
}

/// Ordered obligations that the walk has not yet witnessed
pub struct Cycle<'a> {
    outstanding: Vec<Option<Need<'a>>>,
    sought: Option<usize>,
}

/// A witness and the return distances to include when choosing its path
pub type Target<'a, 'b> = (Need<'a>, Option<&'b [u32]>);

impl<'a> Cycle<'a> {
    /// Take an internal step if no witness required one, then return to the start
    pub fn close(
        start: u32,
        walked: bool,
        back: &[u32],
    ) -> impl Iterator<Item = (Need<'a>, Option<&[u32]>)> {
        (!walked)
            .then_some((Need::AnyEdge, Some(back)))
            .into_iter()
            .chain([(Need::Return(start), None)])
    }
    /// Credits all promises and actions witnessed by this visit, including
    /// incidental ones on the way to a different witness
    pub fn visit(
        &mut self,
        v: u32,
        q: usize,
        enabled: impl Fn(usize) -> bool,
        edge: Option<impl Fn(usize) -> bool>,
    ) {
        for slot in &mut self.outstanding {
            if let Some(need) = slot
                && (need.node(v, q, &enabled)
                    || edge.as_ref().is_some_and(|taken| need.edge(taken)))
            {
                *slot = None;
            }
        }
    }
    /// Selects the first unmet obligation, with return distances only for the last one.
    /// Refuses to repeat a search whose path did not witness its target
    pub fn target<'b>(&mut self, back: &'b [u32]) -> Result<Option<Target<'a, 'b>>, &'static str> {
        if self.sought.is_some_and(|i| self.outstanding[i].is_some()) {
            return Err("a liveness cycle path missed its required witness");
        }
        let mut remaining = self
            .outstanding
            .iter()
            .enumerate()
            .filter_map(|(i, slot)| slot.map(|need| (i, need)));
        Ok(remaining.next().map(|(i, need)| {
            self.sought = Some(i);
            (need, remaining.next().is_none().then_some(back))
        }))
    }
}

/// A concrete witness. Each state carries its incoming label except the initial state
pub struct ViewWitness<S, L> {
    /// Concrete states in order, without the duplicated closing target
    pub path: Vec<(S, Option<L>)>,
    /// Index of the concrete state the final step reaches
    pub first: usize,
    /// The closing action, or none for stuttering
    pub back: Option<L>,
}

impl<S, L> ViewWitness<S, L> {
    /// The concrete state of each node of `stem` and then of `cycle`, as often as the witness
    /// went round it, with the step out of the node (none where the view stays the same), and
    /// where among them the concrete cycle starts. `stem` and `cycle` are the views of the
    /// product walk whose [`normalize_walk`] the witness replays
    pub fn along(&self, stem: &[u32], cycle: &[u32]) -> (Vec<(&S, Option<&L>)>, usize) {
        let moves = |walk: &[u32]| walk.windows(2).filter(|w| w[0] != w[1]).count();
        let entry = match stem {
            [] => 0,
            [.., last] => moves(stem) + usize::from(*last != cycle[0]),
        };
        let round = moves(cycle) + usize::from(cycle[cycle.len() - 1] != cycle[0]);
        let (turns, skipped) = match round {
            0 => (1, 0),
            n => ((self.path.len() - entry) / n, (self.first - entry) / n),
        };
        let mut views = stem.to_vec();
        for _ in 0..turns {
            views.extend_from_slice(cycle);
        }
        let mut at = 0;
        let nodes = views
            .iter()
            .zip(views.iter().skip(1).chain([&cycle[0]]))
            .map(|(from, to)| {
                // the last step returns to the cycle's first state, where the walk may stay
                let (state, _) = self.path.get(at).unwrap_or(&self.path[self.first]);
                let step = (from != to).then(|| {
                    at += 1;
                    match self.path.get(at) {
                        Some((_, label)) => label.as_ref(),
                        None => self.back.as_ref(),
                    }
                });
                (state, step.flatten())
            })
            .collect();
        (nodes, stem.len() + skipped * cycle.len())
    }
}

/// Lift a normalized view walk to a concrete cycle at the same product position.
/// A first trip may be transient, so only a repeated concrete cycle entry closes it
pub fn replay_view<S, L, E>(
    stem: &[u32],
    cycle: &[u32],
    initial: S,
    same: impl Fn(&S, &S) -> bool,
    step: impl Fn(&S, u32) -> Result<(L, S), E>,
    validate: impl Fn(u32, u32, &S, &S) -> Result<(), E>,
    exhausted: impl FnOnce() -> E,
) -> Result<ViewWitness<S, L>, E> {
    let mut path = vec![(initial, None)];
    let mut from = stem.first().copied().unwrap_or(cycle[0]);
    for &to in stem.iter().chain(cycle).skip(1).take(stem.len()) {
        let s = &path.last().unwrap().0;
        let (label, t) = step(s, to)?;
        validate(from, to, s, &t)?;
        path.push((t, Some(label)));
        from = to;
    }
    if cycle.len() == 1 {
        let s = &path.last().unwrap().0;
        validate(from, from, s, s)?;
        return Ok(ViewWitness {
            path,
            first: stem.len(),
            back: None,
        });
    }
    // a lossy view may hide an unbounded counter
    for _ in 0..64 {
        for (offset, &to) in cycle
            .iter()
            .enumerate()
            .skip(1)
            .chain(std::iter::once((0, &cycle[0])))
        {
            let s = &path.last().unwrap().0;
            let (label, t) = step(s, to)?;
            validate(from, to, s, &t)?;
            if offset == 0
                && let Some(first) = (stem.len()..path.len())
                    .step_by(cycle.len())
                    .find(|&i| same(&path[i].0, &t))
            {
                return Ok(ViewWitness {
                    path,
                    first,
                    back: Some(label),
                });
            }
            path.push((t, Some(label)));
            from = to;
        }
    }
    Err(exhausted())
}

/// Remove consecutive repeated views without changing the cycle entry
pub fn normalize_walk(stem: &mut Vec<u32>, cycle: &mut Vec<u32>) {
    cycle.dedup();
    while cycle.len() > 1 && cycle[0] == cycle[cycle.len() - 1] {
        cycle.pop();
    }
    stem.dedup();
    if stem.last() == cycle.first() {
        stem.pop();
    }
}

/// A pass needs agreement across the whole graph. A violation instead needs
/// a concrete witness and must not depend on aliases in unrelated components
#[derive(Default)]
pub enum ViewAgreement {
    /// Every observed alias preserved the temporal predicates
    #[default]
    Consistent,
    /// At least one alias changed a predicate or prevented its evaluation
    Unproven,
}

impl ViewAgreement {
    /// An arrival that leaves every tableau node cannot affect this check's
    /// future. A check without tableau predicates has no such exit condition
    pub fn live_in<'a>(
        mut nodes: impl Iterator<Item = &'a [u32]>,
        tableau: impl Fn(u32) -> bool,
        arrival: &[u64],
    ) -> bool {
        nodes.any(|lits| {
            lits.iter().all(|&raw| {
                let lit = Literal::decode(raw);
                !lit.tableau(&tableau)
                    || lit.holds(|k| arrival[k as usize / 64] >> (k % 64) & 1 != 0)
            })
        })
    }

    /// A later match cannot restore an earlier loss of information
    pub fn observe(&mut self, agrees: bool) {
        if !agrees {
            *self = Self::Unproven;
        }
    }

    /// Require a complete proof before accepting a graph with no counterexample
    pub fn require_pass(&self) -> Result<(), &'static str> {
        match self {
            Self::Consistent => Ok(()),
            Self::Unproven => {
                Err("merged states could not be shown to agree on temporal predicates")
            }
        }
    }
}

#[cfg(any(test, kani))]
mod decisions {
    use super::*;

    pub fn agreement(live: u8, matches: u8) -> bool {
        let mut agreement = ViewAgreement::default();
        assert!(agreement.require_pass().is_ok());
        for i in 0..4 {
            let node = [crate::lit(false, i, true)];
            if ViewAgreement::live_in([node.as_slice()].into_iter(), |_| true, &[live.into()]) {
                agreement.observe(matches & (1 << i) != 0);
            }
            let prefix = (1 << (i + 1)) - 1;
            assert!(agreement.require_pass().is_ok() == (live & prefix & !matches == 0));
        }
        agreement.require_pass().is_ok()
    }

    fn row(w: &[u64; 4], s: usize) -> u128 {
        u128::from(w[2 * s]) | (u128::from(w[2 * s + 1]) << 64)
    }

    pub fn rank(words: &[u64; 4], state: usize, q: usize) -> u32 {
        (row(words, state) & ((1u128 << q) - 1)).count_ones()
    }

    pub fn insert(mut words: [u64; 4], state: usize, q: usize, base: u32) -> bool {
        let before = row(&words, state);
        let other = row(&words, 1 - state);
        let bit = 1u128 << q;
        let present = before & bit != 0;
        let id = base + rank(&words, state, q);
        assert!(Pairs::row(&words, 2, state).held(base, q) == present.then_some(id));
        let new = Pairs::insert(&mut words, 2, state as u32, q);
        assert!(new != present);
        assert!(row(&words, state) == before | bit);
        assert!(row(&words, 1 - state) == other);
        assert!(Pairs::row(&words, 2, state).held(base, q) == Some(id));
        assert!(!Pairs::insert(&mut words, 2, state as u32, q));
        new
    }

    pub struct Component {
        pub promises: [u8; 2],
        pub enabled: [u8; 2],
        pub strong: u8,
        // Each edge names its endpoints by their union, and its taken step atoms.
        pub edges: [(u8, u8); 4],
    }

    impl Component {
        pub fn rules(&self, promises: usize, clauses: usize) -> Rules {
            let sets = self.promises[..promises]
                .iter()
                .map(|mask| (0..3).filter(move |q| mask & (1 << q) != 0));
            let fair = (0..clauses).map(|i| Fair {
                strong: self.strong & (1 << i) != 0,
                enabled: i,
                step: 1 - i,
            });
            Rules::new(3, sets, fair)
        }

        /// Promises decide only whether the edge sweep starts, never what it owes
        #[cfg(kani)]
        pub fn gate(&self, nodes: u8, promises: usize, clauses: usize) -> bool {
            self.gate_with(&self.rules(promises, clauses), nodes, promises, clauses)
        }

        pub fn gate_with(&self, rules: &Rules, nodes: u8, promises: usize, clauses: usize) -> bool {
            let mut states = rules.component(nodes.count_ones() as usize, true).unwrap();
            for q in 0..3 {
                if nodes & (1 << q) != 0 {
                    states.visit(q, |i| self.enabled[i] & (1 << q) != 0);
                }
            }
            let actions = states.actions();
            let visited = self.promises[..promises]
                .iter()
                .all(|mask| mask & nodes != 0);
            assert!(actions.is_some() == visited);
            if let Some(actions) = actions {
                assert!(actions.required.len() == clauses && actions.fair.len() == clauses);
                let mut open = 0;
                for i in 0..clauses {
                    let owed = if self.strong & (1 << i) != 0 {
                        self.enabled[i] & nodes != 0
                    } else {
                        self.enabled[i] & nodes == nodes
                    };
                    assert!(actions.required[i] == owed);
                    open += usize::from(owed);
                }
                assert!(actions.open == open);
            }
            visited
        }

        pub fn check(&self, nodes: u8, promises: usize, clauses: usize) -> Judgment {
            self.check_with(&self.rules(promises, clauses), nodes, promises, clauses)
        }

        pub fn check_with(
            &self,
            rules: &Rules,
            nodes: u8,
            promises: usize,
            clauses: usize,
        ) -> Judgment {
            let internal = |ends: u8| ends != 0 && ends & !nodes == 0;
            let looped = self
                .edges
                .iter()
                .any(|&(ends, _)| internal(ends) && ends.is_power_of_two());
            let size = nodes.count_ones() as usize;
            let cyclic = size > 1 || self.edges.iter().any(|&(ends, _)| ends == nodes);
            if !cyclic {
                assert!(rules.component(size, looped).is_none());
                return Judgment::Reject;
            }
            assert!(size > 1 || looped);
            // A lone node is looped here, which the solver must see as a constant.
            let mut states = rules.component(size, looped || size == 1).unwrap();
            for q in 0..3 {
                if nodes & (1 << q) != 0 {
                    states.visit(q, |i| self.enabled[i] & (1 << q) != 0);
                }
            }
            let actions = states.actions();
            let visited = self.promises[..promises]
                .iter()
                .all(|mask| mask & nodes != 0);
            assert!(actions.is_some() == visited);
            let Some(mut actions) = actions else {
                return Judgment::Reject;
            };
            for &(ends, taken) in &self.edges {
                if internal(ends) {
                    actions.credit(|step| taken & (1 << step) != 0);
                }
            }
            let result = actions.judge();
            let mut reject = false;
            let mut prune = 0u8;
            for i in 0..clauses {
                let witnessed = self.edges.iter().any(|&(ends, taken)| {
                    ends != 0 && ends | nodes == nodes && taken & (2 >> i) != 0
                });
                if !witnessed {
                    if self.strong & (1 << i) == 0 {
                        reject |= self.enabled[i] & nodes == nodes;
                    } else if self.enabled[i] & nodes != 0 {
                        prune |= 1 << i;
                    }
                }
            }
            match &result {
                Judgment::Accept => assert!(!reject && prune == 0),
                Judgment::Reject => assert!(reject),
                Judgment::Prune(mask) => {
                    assert!(!reject && prune != 0);
                    for bits in 0..4 {
                        assert!(mask.retains(|i| bits & (1 << i) != 0) == (bits & prune == 0));
                    }
                    assert!(mask.0.len() == prune.count_ones() as usize);
                    assert!(mask.0.iter().all(|&i| i < clauses));
                }
            }
            result
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::{Judgment, decisions::*};

    #[kani::proof]
    #[kani::unwind(5)]
    fn alias_agreement() {
        let live = kani::any();
        let matches = kani::any();
        let pass = agreement(live, matches);
        kani::cover!(pass && live == 15);
        kani::cover!(pass && live == 0 && matches == 0);
        kani::cover!(!pass && live == 15 && matches == 14);
    }

    #[kani::proof]
    #[kani::unwind(4)]
    fn pair_rank() {
        let base: u32 = kani::any();
        let words = kani::any();
        let q = kani::any::<usize>() % 128;
        let state = kani::any::<usize>() % 2;
        let offset = rank(&words, state, q);
        kani::assume(base <= u32::MAX - offset);
        let new = insert(words, state, q, base);
        kani::cover!(new && q == 0 && base == u32::MAX);
        kani::cover!(!new && q == 63);
        kani::cover!(new && q == 64);
        kani::cover!(new && q == 127 && state == 1 && offset == 127 && base == u32::MAX - 127);
    }

    fn component() -> Component {
        let c = Component {
            promises: kani::any(),
            enabled: kani::any(),
            strong: kani::any(),
            edges: kani::any(),
        };
        for &(ends, _) in &c.edges {
            kani::assume(ends < 7);
        }
        c
    }

    // A concrete node mask, and promises apart from fairness, bound the solver's memory.
    fn promises(nodes: u8) {
        for count in 0..3 {
            let result = component().check(nodes, count, 0);
            kani::cover!(result == Judgment::Accept);
        }
    }

    fn fairness(nodes: u8) {
        for clauses in 1..3 {
            let result = component().check(nodes, 0, clauses);
            kani::cover!(result == Judgment::Accept);
            kani::cover!(result == Judgment::Reject);
            kani::cover!(matches!(&result, Judgment::Prune(p) if p.0.len() == clauses));
        }
    }

    fn gate(nodes: u8) {
        for count in 1..3 {
            for clauses in 1..3 {
                let open = component().gate(nodes, count, clauses);
                kani::cover!(open);
                kani::cover!(!open);
            }
        }
    }

    macro_rules! per_component {
        ($($name:ident: $nodes:literal,)*) => {$(
            mod $name {
                #[kani::proof]
                #[kani::unwind(6)]
                fn promises() {
                    super::promises($nodes);
                }

                #[kani::proof]
                #[kani::unwind(6)]
                fn fairness() {
                    super::fairness($nodes);
                }

                #[kani::proof]
                #[kani::unwind(6)]
                fn gate() {
                    super::gate($nodes);
                }
            }
        )*};
    }

    per_component! {
        node_a: 0b001,
        node_b: 0b010,
        nodes_ab: 0b011,
        node_c: 0b100,
        nodes_ac: 0b101,
        nodes_bc: 0b110,
        nodes_abc: 0b111,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lit;

    #[test]
    fn only_live_aliases_must_agree_on_every_prefix() {
        for live in 0..16 {
            for matches in 0..16 {
                decisions::agreement(live, matches);
            }
        }
    }

    #[test]
    fn every_pair_position_preserves_both_rows_and_rank() {
        for state in 0..2 {
            for q in 0..128 {
                for words in [
                    [0; 4],
                    [u64::MAX; 4],
                    [1, 2, 3, 4],
                    [u64::MAX, 0, 0, u64::MAX],
                ] {
                    for base in [0, u32::MAX - decisions::rank(&words, state, q)] {
                        decisions::insert(words, state, q, base);
                    }
                }
            }
        }
    }

    /// `gate` reads no edge, so it runs once for all sixteen choices of taken steps
    fn check_induced_subset(nodes: u8) {
        let fairness_rules: [[Rules; 2]; 4] = std::array::from_fn(|strong| {
            let base = decisions::Component {
                promises: [7, 7],
                enabled: [0, 0],
                strong: strong as u8,
                edges: [(0, 0); 4],
            };
            [base.rules(2, 1), base.rules(2, 2)]
        });
        for a in 0..8 {
            for b in 0..8 {
                let mut c = decisions::Component {
                    promises: [a, b],
                    enabled: [a, b],
                    strong: 0,
                    edges: [(1, 0), (2, 0), (4, 0), (0, 0)],
                };
                for promises in 0..=2 {
                    c.check(nodes, promises, 0);
                }
                c.promises = [7, 7];
                for strong in 0..4 {
                    c.strong = strong;
                    for clauses in 1..=2 {
                        c.gate_with(
                            &fairness_rules[strong as usize][clauses - 1],
                            nodes,
                            2,
                            clauses,
                        );
                    }
                    for taken in 0..16 {
                        c.edges = [
                            (1, taken & 3),
                            (3, taken >> 2),
                            (6, taken & 3),
                            (5, taken >> 2),
                        ];
                        for clauses in 1..=2 {
                            c.check_with(
                                &fairness_rules[strong as usize][clauses - 1],
                                nodes,
                                2,
                                clauses,
                            );
                        }
                    }
                }
            }
        }
    }

    macro_rules! induced_subsets {
        ($($name:ident: $nodes:literal,)*) => {
            mod induced_subsets_match_promise_and_fairness_quantifiers {
                $(#[test]
                fn $name() {
                    super::check_induced_subset($nodes);
                })*

                #[test]
                fn every_nonempty_subset_has_a_test() {
                    assert!((1..8).eq([$($nodes),*]));
                }
            }
        };
    }

    induced_subsets! {
        node_a: 0b001,
        node_b: 0b010,
        nodes_ab: 0b011,
        node_c: 0b100,
        nodes_ac: 0b101,
        nodes_bc: 0b110,
        nodes_abc: 0b111,
    }

    #[test]
    fn view_groups_and_late_expansion_follow_exploration_order() {
        let dst = [1, 1, 2, 3, 3];
        let groups: Vec<_> = competing(&dst, 0..5, 3, false)
            .map(|(_, t, r)| (t, r))
            .collect();
        assert_eq!(groups, [(1, 0..2)]);
        assert_eq!(competing(&dst, 0..5, 3, true).count(), 2);
        let row = Pairs::row(&[1], 1, 0);
        assert!(!row.timely_successor(2, 2, 1));
        assert!(row.timely_successor(2, 3, 1));
        assert!(!row.timely_successor(2, 3, 0));
        assert!(row.expandable(0, || false));
        assert!(!row.expandable(1, || false));
        assert!(row.expandable(1, || true));
    }

    #[test]
    fn view_without_tableau_waits_for_exploration() {
        for (target, keep_second) in [(3, false), (4, true), (5, true)] {
            let policy = Parallel::view(false, 4, target);
            let dst = [target, target, target];
            assert!(policy.keeps(&dst, 1, 1, true, |_| panic!()));
            assert_eq!(policy.keeps(&dst, 1, 2, true, |_| panic!()), keep_second);
            assert_eq!(
                policy.agrees(1..3, |_| true, |e| e == 1, |_, _| true),
                keep_second
            );
        }
    }

    #[test]
    fn tableau_selects_first_arrival_before_testing_steps() {
        for t in [1, 2, 3] {
            let policy = Parallel::view(true, 2, t);
            let dst = [0, t, t, t];
            assert!(policy.keeps(&dst, 0, 1, true, |_| true));
            assert!(!policy.keeps(&dst, 0, 2, false, |_| false));
            assert!(policy.keeps(&dst, 0, 2, true, |_| false));
            assert!(!policy.keeps(&dst, 0, 3, true, |e| e == 1));
            assert!(!policy.agrees(1..4, |&e| e != 2, |e| e == 3, |_, _| true));
            assert!(!policy.agrees(1..4, |_| true, |_| true, |_, _| false));
            assert!(policy.agrees(1..4, |_| true, |_| false, |_, _| panic!()));
            assert!(policy.agrees(1..4, |&e| e == 3, |_| true, |_, _| false));
        }
    }

    #[test]
    fn rank_and_enumeration_agree_across_words_and_rows() {
        let width = Pairs::width(131);
        let mut mask = vec![0; 2 * width];
        assert!(Pairs::insert(&mut mask, width, 0, 64));
        let nodes = [0, 2, 63, 64, 130];
        for q in nodes.into_iter().rev() {
            assert!(Pairs::insert(&mut mask, width, 1, q));
            assert!(!Pairs::insert(&mut mask, width, 1, q));
        }
        let row = Pairs::row(&mask, width, 1);
        assert_eq!(row.count(), 5);
        assert_eq!(row.nodes().collect::<Vec<_>>(), nodes);
        for (rank, q) in nodes.into_iter().enumerate() {
            assert_eq!(row.held(1, q), Some(1 + rank as u32))
        }
        for q in [1, 65, 128, 192] {
            assert_eq!(row.held(1, q), None)
        }
        assert_eq!(Pairs::row(&mask, width, 0).held(0, 64), Some(0));
    }

    const WEAK: Fair = Fair {
        strong: false,
        enabled: 2,
        step: 3,
    };
    const STRONG: Fair = Fair {
        strong: true,
        enabled: 4,
        step: 5,
    };

    #[test]
    fn promises_require_a_cycle_and_every_acceptance_set() {
        let rules = Rules::new(3, [[0, 1], [1, 2]], []);
        assert!(rules.component(1, false).is_none());
        let mut states = rules.component(1, true).unwrap();
        states.visit(0, |_| false);
        assert!(states.actions().is_none());
        let mut states = rules.component(1, true).unwrap();
        states.visit(1, |_| false);
        assert_eq!(states.actions().unwrap().judge(), Judgment::Accept);
    }

    #[test]
    fn strong_prunes_only_when_enabled_and_weak_rejection_takes_precedence() {
        let rules = Rules::new(2, [[0], [1]], [STRONG, WEAK]);
        let judge = |second: bool, taken: &[usize]| {
            let mut states = rules.component(2, false).unwrap();
            states.visit(0, |_| true);
            states.visit(1, |a| a == 2 && second);
            let mut actions = states.actions().unwrap();
            for &atom in taken {
                actions.credit(|a| a == atom)
            }
            actions.judge()
        };
        assert_eq!(judge(true, &[]), Judgment::Reject);
        assert_eq!(judge(true, &[3, 3]), Judgment::Prune(Pruned(vec![4])));
        assert_eq!(judge(false, &[]), Judgment::Prune(Pruned(vec![4])));
        assert_eq!(judge(false, &[5]), Judgment::Accept);
        assert_eq!(judge(true, &[3, 5]), Judgment::Accept);
        let mut states = rules.component(2, false).unwrap();
        for q in 0..2 {
            states.visit(q, |_| false)
        }
        assert_eq!(states.actions().unwrap().judge(), Judgment::Accept);
    }

    #[test]
    fn cycle_credits_only_the_chosen_action_and_accounts_for_return_distance() {
        let rules = Rules::new(2, [[1]], [WEAK, STRONG]);
        let mut cycle = rules.cycle(|_| true);
        let back = [2, 1];
        cycle.visit(0, 0, |_| true, None::<fn(usize) -> bool>);
        assert!(matches!(
            cycle.target(&back).unwrap(),
            Some((Need::Promise(_), None))
        ));
        cycle.visit(1, 1, |_| false, Some(|a| a == 3));
        assert!(matches!(
            cycle.target(&back).unwrap(),
            Some((Need::Action(5), Some([2, 1])))
        ));
        cycle.visit(0, 0, |_| true, Some(|a| a == 5));
        assert!(cycle.target(&back).unwrap().is_none());
        let mut cycle = rules.cycle(|_| false);
        cycle.visit(1, 1, |_| false, None::<fn(usize) -> bool>);
        assert!(cycle.target(&back).unwrap().is_none());
    }

    #[test]
    fn a_path_missing_its_witness_stops_instead_of_repeating() {
        let rules = Rules::new(2, [[1]], []);
        let mut cycle = rules.cycle(|_| false);
        assert!(matches!(
            cycle.target(&[1, 2]),
            Ok(Some((Need::Promise(_), _)))
        ));
        cycle.visit(0, 0, |_| false, Some(|_| false));
        assert!(cycle.target(&[1, 2]).is_err());
    }

    #[test]
    fn cursor_preserves_successor_order_and_first_shortest_witness() {
        let mut c = Cursor::first(2..6, |&e| e % 2 != 0);
        let steps: Vec<_> = std::iter::from_fn(|| c.next(6, &[4, 2], |e| e % 2 != 0)).collect();
        assert_eq!(steps, [(3, 4), (3, 2), (5, 4), (5, 2)]);
        let mut best = Best::default();
        best.offer(1, 4, 3, None);
        best.offer(2, 1, 4, Some((5, 7)));
        best.offer(3, 0, 6, None);
        assert!(best.done(3));
        assert_eq!(best.finish(), Some((4, Some((5, 7)))));
        assert!(!improves(2, 2));
    }

    #[test]
    fn literal_sites_distinguish_representatives_and_arrivals() {
        let state = Literal::decode(lit(false, 7, false));
        assert!(state.holds(|a| a != 7));
        assert!(state.site(true, |a| a == 7) == Site::Reached);
        assert!(state.site(false, |_| true) == Site::State);
        let step = Literal::decode(lit(true, 7, true));
        assert!(step.site(true, |_| true) == Site::Step);
        assert!(!step.tableau(|_| true));
    }

    /// The nodes [`ViewWitness::along`] gives for a walk over states `(view, count)`, where the
    /// count rises on each entry to view 1 until `bound`
    fn replayed(stem: &[u32], cycle: &[u32], bound: u32) -> (Vec<(u32, u32, Option<u32>)>, usize) {
        let (mut short_stem, mut short_cycle) = (stem.to_vec(), cycle.to_vec());
        normalize_walk(&mut short_stem, &mut short_cycle);
        let first = stem.first().copied().unwrap_or(cycle[0]);
        let witness = replay_view(
            &short_stem,
            &short_cycle,
            (first, 0),
            |a, b| a == b,
            |&(_, n), to| Ok((to, (to, if to == 1 { bound.min(n + 1) } else { n }))),
            |_, _, _, _| Ok(()),
            || "the replay closes no cycle",
        )
        .unwrap();
        let (nodes, close) = witness.along(stem, cycle);
        let nodes = nodes
            .into_iter()
            .map(|(&(view, n), step)| (view, n, step.copied()));
        (nodes.collect(), close)
    }

    #[test]
    fn a_replayed_walk_keeps_every_node_of_the_product_walk() {
        // one turn closes, and a step within a view stays where it is
        assert_eq!(
            replayed(&[0, 0], &[1, 1, 2], 1),
            (
                vec![
                    (0, 0, None),
                    (0, 0, Some(1)),
                    (1, 1, None),
                    (1, 1, Some(2)),
                    (2, 1, Some(1)),
                ],
                2
            )
        );
        // the cycle ends in the view it starts in, so its last node is at the state it returns to
        assert_eq!(
            replayed(&[1], &[1, 2, 1], 0),
            (
                vec![(1, 0, None), (1, 0, Some(2)), (2, 0, Some(1)), (1, 0, None)],
                1
            )
        );
        // a cycle that never leaves its view
        assert_eq!(
            replayed(&[0], &[1, 1], 1),
            (vec![(0, 0, Some(1)), (1, 1, None), (1, 1, None)], 1)
        );
        // the first two turns meet new states, and the concrete cycle starts at the third
        assert_eq!(
            replayed(&[], &[1, 2], 2),
            (
                vec![
                    (1, 0, Some(2)),
                    (2, 0, Some(1)),
                    (1, 1, Some(2)),
                    (2, 1, Some(1)),
                    (1, 2, Some(2)),
                    (2, 2, Some(1)),
                ],
                4
            )
        );
    }
}
