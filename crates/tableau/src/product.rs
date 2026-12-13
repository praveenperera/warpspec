//! TLC product decisions over borrowed observations. The engines own graph traversal,
//! storage, cancellation and error reporting

use crate::tlc_schedule::Fair;
use std::ops::Range;

/// Selects the first completed component for VIEW and simulation, or searches
/// all components. A second VIEW pass collects components relative to the first
pub enum Search<T> {
    /// Stop at the first accepting component in completion order
    First,
    /// Find all accepting nodes
    All,
    /// Collect all components and record reachability to the selected one
    Compare(T),
}
impl<T> Search<T> {
    /// Initial search for a check
    pub fn check(view: bool, simulation: bool) -> Self {
        if view || simulation {
            Self::First
        } else {
            Self::All
        }
    }
    /// Search order and optional reachability target
    pub fn split(self) -> (Order, Option<T>) {
        match self {
            Self::First => (Order::First, None),
            Self::All => (Order::All, None),
            Self::Compare(target) => (Order::All, Some(target)),
        }
    }
}

/// Order in which to process strong fairness subcomponents
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Order {
    /// Search a pruned component before its predecessors
    First,
    /// Queue pruned components for later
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

/// Reachability evidence used to test whether TLC can choose a different component
pub enum Relation {
    /// Result of the search towards the selected component
    ReachesFirst(bool),
    /// A node reached by the search from the selected component
    FromFirst,
}
/// A different accepting component can finish first if it cannot reach the
/// selected component or the selected component can reach it
pub fn competes(accepting: bool, selected: bool, relation: Relation) -> bool {
    accepting && !selected && !matches!(relation, Relation::ReachesFirst(true))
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
        let mut prune = Vec::new();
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

/// The shortest-stem search includes the entire last distance group
pub struct StemLimit {
    remaining: usize,
    farthest: u32,
}
impl StemLimit {
    /// Starts with every target outstanding
    pub fn new(targets: usize) -> Self {
        Self {
            remaining: targets,
            farthest: 0,
        }
    }
    /// Records the distance of a newly settled target
    pub fn settle(&mut self, distance: u32) {
        self.remaining -= 1;
        self.farthest = distance
    }
    /// Stops only beyond the farthest settled target
    pub fn past(&self, distance: u32) -> bool {
        self.remaining == 0 && distance > self.farthest
    }
}

/// Whether a settled edge can extend a shortest stem
pub fn tight(from: u32, to: u32, s: u32, t: u32) -> bool {
    to == from + cost(s, t)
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lit;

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
        assert!(competes(true, false, Relation::FromFirst));
        assert!(!competes(true, false, Relation::ReachesFirst(true)));
        assert!(competes(true, false, Relation::ReachesFirst(false)));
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
        let mut limit = StemLimit::new(1);
        limit.settle(3);
        assert!(!limit.past(3));
        assert!(limit.past(4));
        assert!(tight(2, 2, 1, 1));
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
}
