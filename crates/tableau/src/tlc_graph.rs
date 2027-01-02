//! TLC's liveness graph of one solution with a tableau (`TableauDiskGraph`), as its
//! `LiveCheck.TableauLiveChecker` builds it during the search: a node per pair of a kept state
//! and a particle consistent with it, recorded from the initial states and from each expanded
//! state's successors
//!
//! The graph decides what TLC evaluates again. When an expansion reaches a new pair whose
//! state is already expanded, TLC expands the pair at once
//! (`TableauLiveChecker.addNextState(tool, s, fp, tnode, oos, dgraph)`): it evaluates the
//! solution's state checks on the state, its action checks on the stuttering step and the
//! particle's successors on the state, then runs Next on the state again, with the CONSTRAINT,
//! ACTION_CONSTRAINT and VIEW, its action checks on each kept step and the particle's
//! successors on each kept successor, reaching further pairs the same way. Those evaluations
//! repeat what they print, write and read, and add no state to the search's counts
//!
//! A pair whose particle accepts every behavior, met on such an expansion's stuttering step of
//! a solution with an empty possible error model, is TLC's safety-temporal violation: the
//! expansion of the state that reached it finishes, and TLC reports the shortest path of pairs
//! to the pair that stepped to it
//!
//! The generalized Büchi automaton ([`crate::gba`]) still decides which behaviors violate a
//! check; this graph only decides evaluation and the safety-temporal stop

use std::collections::{HashMap, HashSet, VecDeque};
use std::num::NonZeroU32;

use crate::tlc_schedule::{Particle, Solution};

/// What expanding a pair evaluates, given to [`TlcGraph`] by the engine that evaluates it
pub trait Expand {
    /// A state as the engine evaluates it: its values and its level
    type State: Clone;
    /// Why an evaluation failed
    type Err;

    /// Admits one more pair into the graph
    fn grow(&mut self) -> Result<(), Self::Err>;
    /// Why the run stops when the graph needs a particle or pair number that `u32` cannot hold
    fn full(&mut self) -> Self::Err;
    /// `TBGraphNode.isConsistent`: whether particle `p` holds on `s`, of graph state `at`
    fn consistent(&mut self, p: u32, at: u32, s: &Self::State) -> Result<bool, Self::Err>;
    /// `OrderOfSolution.checkState` on `s`, of graph state `at`
    fn check_state(&mut self, at: u32, s: &Self::State) -> Result<(), Self::Err>;
    /// `OrderOfSolution.checkAction` on the step from `s` to `t`
    fn check_action(
        &mut self,
        from: u32,
        to: u32,
        s: &Self::State,
        t: &Self::State,
    ) -> Result<(), Self::Err>;
    /// How many actions Next splits into (`Tool.getActions`)
    fn actions(&mut self) -> Result<usize, Self::Err>;
    /// The successors action `action` gives from `s` (`Tool.getNextStates`), every one
    /// generated before any is checked
    fn next_states(
        &mut self,
        action: usize,
        s: &Self::State,
    ) -> Result<Vec<Self::State>, Self::Err>;
    /// The graph state successor `t` of `s` is, where the CONSTRAINT and the
    /// ACTION_CONSTRAINT keep it (`isInModel`, `isInActions`, then its fingerprint)
    fn kept(&mut self, s: &Self::State, t: &Self::State) -> Result<Option<u32>, Self::Err>;
    /// A successor can start a revisit, even if another expansion reached its pair first
    fn candidate(&mut self, _index: usize) -> Result<(), Self::Err> {
        Ok(())
    }
    /// A top-level revisit starts, including all its depth-first expansions
    fn enter(&mut self) {}
    /// Records the depth at which a pair starts its recursive expansion
    fn begin_pair(&mut self, _pair: u32, _s: &Self::State) {}
    /// Ends the recursive expansion of one pair
    fn end_pair(&mut self, _pair: u32) {}
    /// The step starts again, in another order of its successors
    fn reorder(&mut self) {}
    /// An earlier expansion already reached this pair
    fn reached(&mut self, _pair: u32, _s: &Self::State, _root: bool) -> Result<(), Self::Err> {
        Ok(())
    }
}

/// A step that failed
pub struct Failed<E> {
    /// The failure met in the order the successors were given in
    pub met: E,
    /// Whether the step fails alike in every order TLC may take it in
    pub every_order: bool,
}

/// The order of a step: the state's pairs, each with every successor in turn
struct Order {
    pairs: Vec<u32>,
    succs: Vec<usize>,
}

/// How many orders of a failed step are tried before the answer is that they may differ
const ORDERS: usize = 720;

/// Every permutation of `items`, as given first
fn permutations<T: Copy>(items: &[T]) -> Vec<Vec<T>> {
    if items.is_empty() {
        return vec![Vec::new()];
    }
    let mut all = Vec::new();
    for (i, &first) in items.iter().enumerate() {
        let rest: Vec<T> = [&items[..i], &items[i + 1..]].concat();
        for mut tail in permutations(&rest) {
            tail.insert(0, first);
            all.push(tail);
        }
    }
    all
}

/// Whether this transition discovered its target pair
enum Target {
    New(u32),
    Known(u32),
}

/// One pair of the graph
#[derive(Clone, Copy)]
struct Pair {
    state: u32,
    particle: u32,
    /// The pair of the same state recorded before this one
    earlier: Option<Link>,
}

/// A pair's number, one up, so that no link takes no more room than a link
#[derive(Clone, Copy)]
struct Link(NonZeroU32);

impl Link {
    fn to(pair: u32) -> Option<Self> {
        pair.checked_add(1).and_then(NonZeroU32::new).map(Link)
    }

    fn pair(self) -> u32 {
        self.0.get() - 1
    }
}

/// What reporting a safety-temporal violation needs of a graph, kept only for a solution that
/// can have one: its possible error model is empty
#[derive(Default)]
struct SafetyPaths {
    /// The initial pairs in the order TLC added them (`addInitNode`)
    initial: Vec<u32>,
    /// The pairs each pair steps to, in the order TLC first added the steps
    steps: Vec<Vec<u32>>,
    /// The pair whose stuttering step met an accepting particle (`errorGraphNode`)
    error: Option<u32>,
}

impl SafetyPaths {
    fn step(&mut self, from: u32, to: u32) {
        let from = from as usize;
        if self.steps.len() <= from {
            self.steps.resize_with(from + 1, Vec::new);
        }
        self.steps[from].push(to);
    }

    /// Drops the repeated steps of `pair`, whose one expansion ended
    /// (`GraphNode.addTransition` adds a step once)
    fn close(&mut self, pair: u32) {
        if let Some(steps) = self.steps.get_mut(pair as usize) {
            let mut seen = HashSet::with_capacity(steps.len());
            steps.retain(|&to| seen.insert(to));
            steps.shrink_to_fit();
        }
    }

    /// `TableauDiskGraph.getPath`: the shortest path of pairs from an initial pair to `to`,
    /// breadth first over the initial pairs and each pair's steps in TLC's order
    fn to(&self, to: u32) -> Vec<u32> {
        let mut parent: HashMap<u32, Option<u32>> = HashMap::new();
        let mut queue = VecDeque::new();
        let mut found = None;
        for &p in &self.initial {
            if p == to {
                found = Some(p);
                parent.insert(p, None);
                break;
            }
            if parent.insert(p, None).is_none() {
                queue.push_back(p);
            }
        }
        'bfs: while found.is_none()
            && let Some(p) = queue.pop_front()
        {
            for &q in self.steps.get(p as usize).into_iter().flatten() {
                if q == to {
                    parent.entry(q).or_insert(Some(p));
                    found = Some(q);
                    break 'bfs;
                }
                if let std::collections::hash_map::Entry::Vacant(e) = parent.entry(q) {
                    e.insert(Some(p));
                    queue.push_back(q);
                }
            }
        }
        let mut pairs = Vec::new();
        let mut at = found;
        while let Some(p) = at {
            pairs.push(p);
            at = parent.get(&p).copied().flatten();
        }
        pairs.reverse();
        pairs
    }
}

/// TLC's liveness graph of one solution (`TableauDiskGraph`)
pub struct TlcGraph {
    particles: Vec<Particle>,
    init: usize,
    pairs: Vec<Pair>,
    /// Each state's last recorded pair, which links to the ones before it
    latest: Vec<Option<Link>>,
    done: Vec<bool>,
    safety: Option<SafetyPaths>,
}

/// Where an expansion of a pair stands
enum Stage<S> {
    /// At the particle's `k`th successor on the stuttering step
    Stutter { k: usize },
    /// About to run action `action`
    Action { action: usize },
    /// At the `i`th successor of an action, its particle successor `k`; `at` is the kept
    /// successor's graph state and whether it was expanded, once its checks ran
    Succ {
        action: usize,
        states: Vec<S>,
        i: usize,
        k: usize,
        at: Option<(u32, bool)>,
    },
}

/// One expansion of a pair in progress
struct Frame<S> {
    s: S,
    state: u32,
    pair: u32,
    stage: Stage<S>,
}

/// The number of the pair or particle at `at`, or how many there are, where `u32` holds it
fn number<X: Expand>(x: &mut X, at: usize) -> Result<u32, X::Err> {
    u32::try_from(at).map_err(|_| x.full())
}

impl TlcGraph {
    /// The graph of `solution`, empty
    pub fn of(solution: &Solution) -> Self {
        Self::new(
            solution.particles.clone(),
            solution.init_particles,
            !solution.safety_checks.is_empty(),
        )
    }

    /// The empty graph of a solution with `particles`, the first `init` of them initial, where
    /// `safety` says that reaching an accepting one violates a check
    pub fn new(particles: Vec<Particle>, init: usize, safety: bool) -> Self {
        TlcGraph {
            particles,
            init,
            pairs: Vec::new(),
            latest: Vec::new(),
            done: Vec::new(),
            safety: safety.then(SafetyPaths::default),
        }
    }

    /// The particles, in TLC's order
    pub fn particles(&self) -> &[Particle] {
        &self.particles
    }

    /// How many pairs the graph holds
    pub fn len(&self) -> usize {
        self.pairs.len()
    }

    /// Whether the graph holds no pair
    pub fn is_empty(&self) -> bool {
        self.pairs.is_empty()
    }

    /// Whether `state` was expanded
    pub fn done(&self, state: u32) -> bool {
        self.done.get(state as usize).copied().unwrap_or(false)
    }

    /// How many pairs of `state` the graph holds
    pub fn pairs_of(&self, state: u32) -> usize {
        self.latest_first(state).count()
    }

    /// The pairs of `state`, the last recorded first
    fn latest_first(&self, state: u32) -> impl Iterator<Item = u32> + '_ {
        let latest = self.latest.get(state as usize).copied().flatten();
        std::iter::successors(latest, |link| self.pairs[link.pair() as usize].earlier)
            .map(Link::pair)
    }

    fn pair(&self, state: u32, particle: u32) -> Option<u32> {
        self.latest_first(state)
            .find(|&pair| self.pairs[pair as usize].particle == particle)
    }

    /// Records the pair of `state` and `particle`, which is not in the graph yet
    fn record<X: Expand>(&mut self, x: &mut X, state: u32, particle: u32) -> Result<u32, X::Err> {
        let id = number(x, self.pairs.len())?;
        let Some(link) = Link::to(id) else {
            return Err(x.full());
        };
        x.grow()?;
        let s = state as usize;
        if self.latest.len() <= s {
            self.latest.resize(s + 1, None);
        }
        let earlier = self.latest[s].replace(link);
        self.pairs.push(Pair {
            state,
            particle,
            earlier,
        });
        Ok(id)
    }

    /// Adds the step from pair `from` to the pair of `state` and `particle`
    /// (`GraphNode.addTransition`), recording that pair if it is new; returns its target and
    /// whether this step discovered it
    fn step<X: Expand>(
        &mut self,
        x: &mut X,
        from: u32,
        state: u32,
        particle: u32,
    ) -> Result<Target, X::Err> {
        let (to, new) = match self.pair(state, particle) {
            Some(to) => (to, false),
            None => (self.record(x, state, particle)?, true),
        };
        if let Some(safety) = &mut self.safety {
            safety.step(from, to);
        }
        Ok(if new {
            Target::New(to)
        } else {
            Target::Known(to)
        })
    }

    /// `TableauLiveChecker.addInitState`: records initial state `state` with each initial
    /// particle consistent with it, testing them in order
    pub fn add_init<X: Expand>(
        &mut self,
        x: &mut X,
        state: u32,
        s: &X::State,
    ) -> Result<(), X::Err> {
        for p in 0..number(x, self.init)? {
            if x.consistent(p, state, s)? && self.pair(state, p).is_none() {
                let id = self.record(x, state, p)?;
                if let Some(safety) = &mut self.safety {
                    safety.initial.push(id);
                }
            }
        }
        Ok(())
    }

    /// The rest of `TableauLiveChecker.addNextState` once the particles were tested on the
    /// successors: marks `state` expanded and steps each of its pairs to each successor of
    /// `succs` (its graph state and itself, in the order TLC holds them, the stuttering step
    /// among them) on each successor particle `consistent` says holds there, expanding each
    /// new pair of an expanded state as it is met. Returns the safety-temporal violation's
    /// trace of graph states, consecutive repeats dropped, where the expansion met one
    pub fn add_next<X: Expand>(
        &mut self,
        x: &mut X,
        state: u32,
        succs: &[(u32, X::State)],
        consistent: impl Fn(usize, u32) -> bool,
    ) -> Result<Option<Vec<u32>>, X::Err> {
        let order = Order {
            pairs: self.recorded(state),
            succs: (0..succs.len()).collect(),
        };
        self.add_next_in(x, state, succs, &consistent, &order)
    }

    /// [`Self::add_next`], which tells whether a failure is TLC's in every order its fingerprints
    /// may give the successors and the state's pairs: another order meets one `alike`. A failed
    /// step leaves the graph as it was before it
    pub fn add_next_any_order<X: Expand>(
        &mut self,
        x: &mut X,
        state: u32,
        succs: &[(u32, X::State)],
        consistent: impl Fn(usize, u32) -> bool,
        alike: impl Fn(&X::Err, &X::Err) -> bool,
    ) -> Result<Option<Vec<u32>>, Failed<X::Err>> {
        let before = self.len();
        let met = match self.add_next(x, state, succs, &consistent) {
            Ok(trace) => return Ok(trace),
            Err(met) => met,
        };
        self.rewind(state, before);
        // only a successor that is expanded again tells one order from another
        let own = self.recorded(state);
        let again = |i: &usize| {
            let i = *i;
            let at = succs[i].0;
            self.done(at)
                && own.iter().any(|&from| {
                    let t0 = self.pairs[from as usize].particle as usize;
                    let next = &self.particles[t0].next;
                    (next.iter()).any(|&t1| consistent(i, t1) && self.pair(at, t1).is_none())
                })
        };
        let (moved, still): (Vec<usize>, Vec<usize>) = (0..succs.len()).partition(again);
        let orders = [moved.len(), own.len()]
            .iter()
            .flat_map(|&n| 1..=n)
            .try_fold(1usize, |all, n| all.checked_mul(n))
            .filter(|&all| all <= ORDERS);
        if orders.is_none() {
            return Err(Failed {
                met,
                every_order: false,
            });
        }
        let successors = permutations(&moved);
        let orders = permutations(&own).into_iter().flat_map(|pairs| {
            successors.iter().map(move |moved| Order {
                pairs: pairs.clone(),
                succs: moved.clone(),
            })
        });
        // the first order is the one that failed
        for mut order in orders.skip(1) {
            order.succs.extend(&still);
            x.reorder();
            let ended = self.add_next_in(x, state, succs, &consistent, &order);
            self.rewind(state, before);
            if !matches!(&ended, Err(other) if alike(&met, other)) {
                return Err(Failed {
                    met,
                    every_order: false,
                });
            }
        }
        Err(Failed {
            met,
            every_order: true,
        })
    }

    /// The pairs of `state` in the order TLC recorded them, as `getNodesByLoc` gives them
    fn recorded(&self, state: u32) -> Vec<u32> {
        let mut pairs: Vec<u32> = self.latest_first(state).collect();
        pairs.reverse();
        pairs
    }

    /// Drops what a step from `state` added to the first `before` pairs
    fn rewind(&mut self, state: u32, before: usize) {
        for pair in self.pairs.drain(before..).rev() {
            self.latest[pair.state as usize] = pair.earlier;
        }
        let own = self.recorded(state);
        if let Some(safety) = &mut self.safety {
            safety.error = None;
            safety.steps.truncate(before);
            for from in own {
                if let Some(steps) = safety.steps.get_mut(from as usize) {
                    steps.clear();
                }
            }
        }
    }

    fn add_next_in<X: Expand>(
        &mut self,
        x: &mut X,
        state: u32,
        succs: &[(u32, X::State)],
        consistent: &impl Fn(usize, u32) -> bool,
        order: &Order,
    ) -> Result<Option<Vec<u32>>, X::Err> {
        let s0 = state as usize;
        if self.done.len() <= s0 {
            self.done.resize(s0 + 1, false);
        }
        self.done[s0] = true;
        let first = self.len();
        for &from in &order.pairs {
            let t0 = self.pairs[from as usize].particle;
            for &i in &order.succs {
                let (s1, succ) = &succs[i];
                let done = self.done(*s1);
                for k in 0..self.particles[t0 as usize].next.len() {
                    let t1 = self.particles[t0 as usize].next[k];
                    if !consistent(i, t1) {
                        continue;
                    }
                    let target = self.step(x, from, *s1, t1)?;
                    if !done {
                        continue;
                    }
                    match target {
                        Target::New(new) => {
                            x.candidate(i)?;
                            x.enter();
                            self.expand(x, succ.clone(), *s1, t1, new)?;
                        }
                        // a recursive expansion can reach another candidate before its turn
                        Target::Known(id) if id as usize >= first => {
                            x.candidate(i)?;
                            x.reached(id, succ, true)?;
                        }
                        Target::Known(_) => {}
                    }
                }
            }
            self.close(from);
        }
        Ok(self.violation())
    }

    fn close(&mut self, pair: u32) {
        if let Some(safety) = &mut self.safety {
            safety.close(pair);
        }
    }

    /// The path of graph states to the pair whose expansion met a safety-temporal violation,
    /// consecutive repeats dropped (`printErrorTrace`), if one did
    fn violation(&mut self) -> Option<Vec<u32>> {
        let safety = self.safety.as_mut()?;
        let error = safety.error.take()?;
        let path = safety.to(error).into_iter();
        let mut states: Vec<u32> = path.map(|p| self.pairs[p as usize].state).collect();
        states.dedup();
        Some(states)
    }

    /// `TableauLiveChecker.addNextState(tool, s, fp, tnode, oos, dgraph)`: expands the new
    /// pair `pair` of the expanded state `state`, which is `s`, and each new pair of an
    /// expanded state it reaches, depth first in TLC's order
    fn expand<X: Expand>(
        &mut self,
        x: &mut X,
        s: X::State,
        state: u32,
        particle: u32,
        pair: u32,
    ) -> Result<(), X::Err> {
        /// What one turn of an expansion does to the stack
        enum Turn<S> {
            Stay,
            Pop,
            Push(S, u32, u32, u32),
        }
        let mut stack = vec![self.begin(x, s, state, particle, pair)?];
        while let Some(f) = stack.last_mut() {
            let particle = self.pairs[f.pair as usize].particle as usize;
            let (s, state, pair) = (&f.s, f.state, f.pair);
            let turn = match &mut f.stage {
                Stage::Stutter { k } => match self.particles[particle].next.get(*k).copied() {
                    None => {
                        f.stage = Stage::Action { action: 0 };
                        Turn::Stay
                    }
                    Some(t1) => {
                        *k += 1;
                        if !x.consistent(t1, state, s)? {
                            Turn::Stay
                        } else if self.particles[t1 as usize].accepting
                            && let Some(safety) = &mut self.safety
                            && safety.error.is_none()
                        {
                            // the expansion of this pair ends; the ones it is nested in go on
                            safety.error = Some(pair);
                            Turn::Pop
                        } else {
                            match self.step(x, pair, state, t1)? {
                                Target::New(new) => Turn::Push(s.clone(), state, t1, new),
                                Target::Known(id) => {
                                    x.reached(id, s, false)?;
                                    Turn::Stay
                                }
                            }
                        }
                    }
                },
                Stage::Action { action } => {
                    if *action >= x.actions()? {
                        Turn::Pop
                    } else {
                        let action = *action;
                        let states = x.next_states(action, s)?;
                        f.stage = Stage::Succ {
                            action,
                            states,
                            i: 0,
                            k: 0,
                            at: None,
                        };
                        Turn::Stay
                    }
                }
                Stage::Succ {
                    action,
                    states,
                    i,
                    k,
                    at,
                } => match states.get(*i) {
                    None => {
                        f.stage = Stage::Action {
                            action: *action + 1,
                        };
                        Turn::Stay
                    }
                    Some(s2) => {
                        let reached = match *at {
                            Some(at) => Some(at),
                            None => match x.kept(s, s2)? {
                                None => None,
                                Some(state2) => {
                                    x.check_action(state, state2, s, s2)?;
                                    *at = Some((state2, self.done(state2)));
                                    *at
                                }
                            },
                        };
                        match (reached, self.particles[particle].next.get(*k).copied()) {
                            (None, _) | (Some(_), None) => {
                                (*i, *k, *at) = (*i + 1, 0, None);
                                Turn::Stay
                            }
                            (Some((state2, done2)), Some(t1)) => {
                                *k += 1;
                                if !x.consistent(t1, state2, s2)? {
                                    Turn::Stay
                                } else {
                                    match self.step(x, pair, state2, t1)? {
                                        Target::New(new) if done2 => {
                                            Turn::Push(s2.clone(), state2, t1, new)
                                        }
                                        Target::Known(id) if done2 => {
                                            x.reached(id, s2, false)?;
                                            Turn::Stay
                                        }
                                        _ => Turn::Stay,
                                    }
                                }
                            }
                        }
                    }
                },
            };
            match turn {
                Turn::Stay => {}
                Turn::Pop => {
                    x.end_pair(pair);
                    self.close(pair);
                    stack.pop();
                }
                Turn::Push(s, state, particle, pair) => {
                    let frame = self.begin(x, s, state, particle, pair)?;
                    stack.push(frame);
                }
            }
        }
        Ok(())
    }

    /// Starts expanding pair `pair` of `state`, which is `s`: the solution's state checks on
    /// it, then its action checks on the stuttering step where the particle has successors
    fn begin<X: Expand>(
        &self,
        x: &mut X,
        s: X::State,
        state: u32,
        particle: u32,
        pair: u32,
    ) -> Result<Frame<X::State>, X::Err> {
        x.begin_pair(pair, &s);
        x.check_state(state, &s)?;
        if !self.particles[particle as usize].next.is_empty() {
            x.check_action(state, state, &s, &s)?;
        }
        Ok(Frame {
            s,
            state,
            pair,
            stage: Stage::Stutter { k: 0 },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tf::Tf;
    use crate::tlc_schedule::build_solutions;

    /// A graph of states `0..succ.len()` with one state atom whose value on each state is
    /// `atom`, Next stepping from each state to `succ`, every successor kept
    struct Model<'a> {
        atom: &'a [bool],
        succ: &'a [&'a [u32]],
        particles: Vec<Particle>,
        /// The error each state's checks raise
        raises: [Option<&'static str>; 4],
        /// What the expansions evaluated, in order
        log: Vec<String>,
    }

    impl Expand for Model<'_> {
        type State = u32;
        type Err = String;

        fn grow(&mut self) -> Result<(), String> {
            Ok(())
        }

        fn full(&mut self) -> String {
            "full".into()
        }

        fn consistent(&mut self, p: u32, _: u32, s: &u32) -> Result<bool, String> {
            self.log.push(format!("p{p}@{s}"));
            let p = &self.particles[p as usize];
            Ok(p.lits
                .iter()
                .all(|&l| self.atom[*s as usize] == (l & 1 != 0))
                && !p.blocked)
        }

        fn check_state(&mut self, _: u32, s: &u32) -> Result<(), String> {
            self.log.push(format!("state@{s}"));
            self.raises[*s as usize].map_or(Ok(()), |error| Err(error.into()))
        }

        fn check_action(&mut self, _: u32, _: u32, s: &u32, t: &u32) -> Result<(), String> {
            self.log.push(format!("action@{s}>{t}"));
            Ok(())
        }

        fn actions(&mut self) -> Result<usize, String> {
            Ok(1)
        }

        fn next_states(&mut self, _: usize, s: &u32) -> Result<Vec<u32>, String> {
            self.log.push(format!("next@{s}"));
            Ok(self.succ[*s as usize].to_vec())
        }

        fn kept(&mut self, _: &u32, t: &u32) -> Result<Option<u32>, String> {
            Ok(Some(*t))
        }
    }

    /// The solution of the negation of `prop` over one state atom
    fn graph(prop: Tf) -> TlcGraph {
        let s = build_solutions(&[], &[prop.neg()], &[], 1, &mut || Ok(())).unwrap();
        let sol = s.solutions.into_iter().next().unwrap();
        TlcGraph::of(&sol)
    }

    /// Runs the search over `model` in breadth-first order, each state stepping to its
    /// successors in order and then to itself, and returns the first safety-temporal trace
    fn search(g: &mut TlcGraph, model: &mut Model<'_>) -> Option<Vec<u32>> {
        model.particles = g.particles().to_vec();
        g.add_init(model, 0, &0).unwrap();
        let (mut seen, mut queue) = (vec![0u32], VecDeque::from([0u32]));
        while let Some(s) = queue.pop_front() {
            let mut succs: Vec<(u32, u32)> = Vec::new();
            for &t in model.succ[s as usize] {
                if !seen.contains(&t) {
                    seen.push(t);
                    queue.push_back(t);
                }
                if !succs.iter().any(|&(u, _)| u == t) {
                    succs.push((t, t));
                }
            }
            if !succs.iter().any(|&(u, _)| u == s) {
                succs.push((s, s));
            }
            let bits: Vec<Vec<bool>> = succs
                .iter()
                .map(|&(_, t)| {
                    (0..g.particles().len() as u32)
                        .map(|p| model.consistent(p, t, &t).unwrap())
                        .collect()
                })
                .collect();
            if let Some(trace) = g
                .add_next(model, s, &succs, |i, p| bits[i][p as usize])
                .unwrap()
            {
                return Some(trace);
            }
        }
        None
    }

    #[test]
    fn a_number_past_u32_stops_instead_of_wrapping() {
        let mut g = graph(Tf::always(Tf::State(0, true)));
        let mut model = Model {
            atom: &[true],
            succ: &[&[0]],
            particles: g.particles().to_vec(),
            raises: [None; 4],
            log: Vec::new(),
        };
        let max = u32::MAX as usize;
        assert_eq!(number(&mut model, max), Ok(u32::MAX));
        assert_eq!(number(&mut model, max + 1), Err("full".into()));
        // a count that wraps to 0 must not pass for a graph without initial particles
        g.init = max + 1;
        assert_eq!(g.add_init(&mut model, 0, &0), Err("full".into()));
        assert!(model.log.is_empty() && g.is_empty());
    }

    #[test]
    fn a_new_pair_of_an_expanded_state_runs_next_on_it_again() {
        // [](P => <>[]P) over 0 -> 1 -> 2 -> 0 with P on 0 only: expanding 0 meets the
        // stuttering step to 0 with a new particle, so Next runs on 0 again right there
        let p = Tf::State(0, true);
        let prop = Tf::always(Tf::or(vec![p.neg(), Tf::eventually(Tf::always(p.clone()))]));
        let mut g = graph(prop);
        let succ: [&[u32]; 3] = [&[1], &[2], &[0]];
        let mut model = Model {
            atom: &[true, false, false],
            succ: &succ,
            particles: Vec::new(),
            raises: [None; 4],
            log: Vec::new(),
        };
        assert_eq!(search(&mut g, &mut model), None);
        let nexts: Vec<&str> = model
            .log
            .iter()
            .filter(|l| l.starts_with("next@"))
            .map(String::as_str)
            .collect();
        assert_eq!(nexts, ["next@0"], "{:?}", model.log);
    }

    #[test]
    fn an_accepting_particle_on_a_revisit_reports_the_shortest_path_to_its_pair() {
        // [](x = 0): ~Prop = <>(x # 0); 0 -> 1 -> 2 with x = 0 on 0 only. Expanding 1 steps
        // its waiting pair to 1 again, which TLC expands at once and whose stutter meets the
        // empty accepting particle
        let x0 = Tf::State(0, true);
        let mut g = graph(Tf::always(x0));
        let succ: [&[u32]; 3] = [&[1], &[2], &[2]];
        let mut model = Model {
            atom: &[true, false, false],
            succ: &succ,
            particles: Vec::new(),
            raises: [None; 4],
            log: Vec::new(),
        };
        assert_eq!(search(&mut g, &mut model), Some(vec![0, 1]));
    }

    #[test]
    fn a_revisit_through_earlier_states_reports_their_path_again() {
        // AtMost(1): ~([](x => [](~x => []~x))) = <>(x /\ <>(~x /\ <>x)) over two states that
        // step to each other and themselves, x on 1 only
        let x = Tf::State(0, true);
        let prop = Tf::always(Tf::or(vec![
            x.neg(),
            Tf::always(Tf::or(vec![x.clone(), Tf::always(x.neg())])),
        ]));
        let mut g = graph(prop);
        let succ: [&[u32]; 2] = [&[0, 1], &[0, 1]];
        let mut model = Model {
            atom: &[false, true],
            succ: &succ,
            particles: Vec::new(),
            raises: [None; 4],
            log: Vec::new(),
        };
        assert_eq!(search(&mut g, &mut model), Some(vec![0, 1, 0, 1]));
    }

    #[test]
    fn a_failed_step_tells_whether_every_order_of_its_successors_fails_alike() {
        // [](P => <>[]P) over 0 -> {1, 2} -> 3 -> {1, 2} with P on 3 only, so expanding 3 expands
        // 1 and 2 again for the particles that follow P
        let p = Tf::State(0, true);
        let prop = Tf::always(Tf::or(vec![p.neg(), Tf::eventually(Tf::always(p.clone()))]));
        let succ: [&[u32]; 4] = [&[1, 2], &[3], &[3], &[1, 2]];
        for (raises, want) in [
            ([None, Some("one"), Some("one"), None], Some(("one", true))),
            ([None, Some("one"), Some("two"), None], Some(("one", false))),
            ([None, Some("one"), None, None], Some(("one", true))),
            ([None; 4], None),
        ] {
            let mut g = graph(prop.clone());
            let mut model = Model {
                atom: &[false, false, false, true],
                succ: &succ,
                particles: g.particles().to_vec(),
                raises: [None; 4],
                log: Vec::new(),
            };
            g.add_init(&mut model, 0, &0).unwrap();
            let mut last = None;
            for s in 0..4u32 {
                let succs: Vec<(u32, u32)> = (succ[s as usize].iter().chain([&s]))
                    .map(|&t| (t, t))
                    .collect();
                let holds = |i: usize, p: u32| {
                    let particle = &model.particles[p as usize];
                    let atom = model.atom[succs[i].0 as usize];
                    particle.lits.iter().all(|&l| atom == (l & 1 != 0)) && !particle.blocked
                };
                let bits: Vec<Vec<bool>> = (0..succs.len())
                    .map(|i| {
                        (0..g.particles().len() as u32)
                            .map(|p| holds(i, p))
                            .collect()
                    })
                    .collect();
                if s == 3 {
                    model.raises = raises;
                }
                let held = |i: usize, p: u32| bits[i][p as usize];
                let (before, same) = (g.len(), |a: &String, b: &String| a == b);
                last = match g.add_next_any_order(&mut model, s, &succs, held, same) {
                    Ok(trace) => trace.map(|_| panic!("a violation")),
                    Err(failed) => {
                        assert_eq!(g.len(), before, "a failed step leaves the graph as it was");
                        Some((failed.met, failed.every_order))
                    }
                };
            }
            let want = want.map(|(met, every_order)| (met.to_owned(), every_order));
            assert_eq!(last, want, "{raises:?}");
        }
    }

    #[test]
    fn fairness_leaves_no_empty_error_model() {
        let x0 = Tf::State(0, true);
        let fair = crate::tlc_schedule::Fair {
            strong: false,
            enabled: 1,
            step: 0,
        };
        let s = build_solutions(&[fair], &[Tf::always(x0).neg()], &[], 2, &mut || Ok(())).unwrap();
        assert!(s.solutions[0].safety_checks.is_empty());
        assert!(s.solutions[0].particles.iter().any(|p| p.accepting));
    }
}
