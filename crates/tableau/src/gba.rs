//! Generalized Büchi automata for liveness checks, built from a [`Tf`] as in Gerth, Peled,
//! Vardi and Wolper (1995), and the mid-search tracker TLC uses for safety-temporal checks
//!
//! The automaton decides which behaviors violate a check: the product of its nodes with the
//! state graph is searched for an accepting fair cycle. Its node order follows from the
//! formula's own order (`Ord` on [`Tf`]), so equal formulas give equal tableaux and every
//! engine that builds one from the same [`Tf`] meets the same lassos

use std::collections::{BTreeSet, HashMap};

use crate::tf::Tf;
use crate::tlc_schedule::to_dnf;

/// Why a tableau could not be built
pub type R<T> = Result<T, String>;

/// A literal as the host reads it: `atom << 2 | step << 1 | positive`
pub fn lit(step: bool, atom: usize, pos: bool) -> u32 {
    ((atom as u32) << 2) | (u32::from(step) << 1) | u32::from(pos)
}

/// One tableau node: whether a behavior may start in it, the literals that must hold at its
/// position (state literals on the state, step literals on the step out of it), and the nodes
/// that may follow it
#[derive(Debug)]
pub struct TNode {
    pub init: bool,
    pub lits: Vec<u32>,
    pub succ: Vec<usize>,
}

/// A generalized Büchi automaton for one check: an accepting run visits every set in `accept`
/// infinitely often
#[derive(Debug)]
pub struct Tableau {
    pub nodes: Vec<TNode>,
    pub accept: Vec<Vec<usize>>,
    /// Index of the empty accepting sink node (`old = {}, next = {}`), matching TLC's
    /// `TBGraphNode.isAccepting()` for safety-temporal properties when the spec has no fairness
    pub safety_sink: Option<usize>,
}

/// The most tableau nodes one check may have
pub const MAX_NODES: usize = 4096;

/// The tableau of `f`, by the expansion of Gerth, Peled, Vardi and Wolper with `<>x` read as
/// `TRUE U x` and `[]x` as `FALSE R x`
pub fn tableau(f: &Tf) -> R<Tableau> {
    tableau_with(f, &mut || Ok(()))
}

/// [`tableau`], calling `tick` at each step of the build, which a caller with a deadline
/// stops through by returning its error. A temporal formula TLC checks without a tableau
/// ([`Tf::tableau_free`]) gets [`promise_automaton`], which accepts the same behaviors in
/// nodes linear in its `[]<>` and `<>[]` parts where the expansion takes one node per subset
/// of its pending `<>`s
pub fn tableau_with(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Tableau> {
    // a constant keeps the expansion, whose empty accepting sink the safety tracker reads
    if f.tableau_free() && !f.non_temporal() {
        promise_automaton(f, tick)
    } else {
        expansion(f, tick)
    }
}

/// The expansion of Gerth, Peled, Vardi and Wolper, comparing each finished node with every
/// earlier one
fn expansion(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Tableau> {
    #[derive(Clone)]
    struct P {
        incoming: BTreeSet<usize>,
        new: BTreeSet<Tf>,
        old: BTreeSet<Tf>,
        next: BTreeSet<Tf>,
    }
    // node i of `done` has id i + 1; id 0 stands for the start
    let mut done: Vec<P> = Vec::new();
    let mut stack = vec![P {
        incoming: BTreeSet::from([0]),
        new: BTreeSet::from([f.clone()]),
        old: BTreeSet::new(),
        next: BTreeSet::new(),
    }];
    while let Some(mut q) = stack.pop() {
        tick()?;
        let Some(eta) = q.new.pop_first() else {
            let mut same = None;
            for (i, r) in done.iter().enumerate() {
                tick()?;
                if r.old == q.old && r.next == q.next {
                    same = Some(i);
                    break;
                }
            }
            if let Some(i) = same {
                done[i].incoming.extend(q.incoming);
            } else {
                if done.len() >= MAX_NODES {
                    return Err(format!(
                        "the tableau of a liveness check has more than {MAX_NODES} nodes"
                    ));
                }
                let next = q.next.clone();
                done.push(q);
                stack.push(P {
                    incoming: BTreeSet::from([done.len()]),
                    new: next,
                    old: BTreeSet::new(),
                    next: BTreeSet::new(),
                });
            }
            continue;
        };
        if q.old.contains(&eta) {
            stack.push(q);
            continue;
        }
        match &eta {
            Tf::Bool(false) => {}
            Tf::Bool(true) => {
                q.old.insert(eta);
                stack.push(q);
            }
            Tf::State(a, p) | Tf::Step(a, p) => {
                let negated = match &eta {
                    Tf::State(..) => Tf::State(*a, !p),
                    _ => Tf::Step(*a, !p),
                };
                if !q.old.contains(&negated) {
                    q.old.insert(eta);
                    stack.push(q);
                }
            }
            Tf::And(xs) => {
                for x in xs {
                    if !q.old.contains(x) {
                        q.new.insert(x.clone());
                    }
                }
                q.old.insert(eta);
                stack.push(q);
            }
            Tf::Or(xs) => {
                for x in xs {
                    let mut q1 = q.clone();
                    if !q1.old.contains(x) {
                        q1.new.insert(x.clone());
                    }
                    q1.old.insert(eta.clone());
                    stack.push(q1);
                }
            }
            Tf::Eventually(x) => {
                // x now, or <>x from the next position on
                let mut q1 = q.clone();
                if !q1.old.contains(&**x) {
                    q1.new.insert((**x).clone());
                }
                q1.old.insert(eta.clone());
                stack.push(q1);
                q.next.insert(eta.clone());
                q.old.insert(eta);
                stack.push(q);
            }
            Tf::Always(x) => {
                if !q.old.contains(&**x) {
                    q.new.insert((**x).clone());
                }
                q.next.insert(eta.clone());
                q.old.insert(eta);
                stack.push(q);
            }
        }
    }
    let mut nodes: Vec<TNode> = done
        .iter()
        .map(|p| TNode {
            init: p.incoming.contains(&0),
            lits: p
                .old
                .iter()
                .filter_map(|x| match x {
                    Tf::State(a, b) => Some(lit(false, *a, *b)),
                    Tf::Step(a, b) => Some(lit(true, *a, *b)),
                    _ => None,
                })
                .collect(),
            succ: Vec::new(),
        })
        .collect();
    for (j, p) in done.iter().enumerate() {
        for &i in &p.incoming {
            if i > 0 {
                nodes[i - 1].succ.push(j);
            }
        }
    }
    let mut evs = BTreeSet::new();
    f.eventualities(&mut evs);
    let mut accept = Vec::new();
    for ev in &evs {
        let Tf::Eventually(x) = ev else {
            unreachable!()
        };
        let set: Vec<usize> = (0..done.len())
            .filter(|&j| !done[j].old.contains(ev) || done[j].old.contains(&**x))
            .collect();
        // a set holding every node constrains nothing
        if set.len() < done.len() && !accept.contains(&set) {
            accept.push(set);
        }
    }
    let state_only = nodes.iter().all(|n| n.lits.iter().all(|&l| l & 2 == 0));
    let safety_sink = if state_only {
        done.iter()
            .position(|p| p.old.is_empty() && p.next.is_empty())
    } else {
        None
    };
    Ok(Tableau {
        nodes,
        accept,
        safety_sink,
    })
}

/// The automaton of a formula TLC checks without a tableau: each term of its disjunctive
/// normal form a conjunction of `[]<>A` and `<>[]B` with A and B free of temporal operators.
/// A term's nodes are its free nodes, which hold no literal or the literals of one cube of
/// one of its A, then, when it has a `<>[]B`, the same nodes conjoined with each cube of the
/// conjunction of its B. Every node may start a behavior, each free node may step to any node
/// of its term, and each `<>[]B` node only to the term's `<>[]B` nodes. A run accepts when it
/// meets a node of each A's cubes infinitely often and settles in the `<>[]B` nodes, so its
/// acceptance sets are the expansion's, one for each eventuality: the nodes of the other
/// terms and those of the term that keep the promise
fn promise_automaton(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Tableau> {
    /// One node: its term, the literals it holds, the `[]<>A` whose promise it keeps, and
    /// whether it is a `<>[]B` node
    struct Node {
        term: usize,
        lits: BTreeSet<Tf>,
        keeps: Option<Tf>,
        settled: bool,
    }
    // a cube's literals, or None where it holds a literal and its negation
    let literals = |cube: &[Tf]| -> Option<BTreeSet<Tf>> {
        let mut out = BTreeSet::new();
        for t in cube {
            let negated = match t {
                Tf::State(a, p) => Tf::State(*a, !p),
                Tf::Step(a, p) => Tf::Step(*a, !p),
                Tf::Bool(true) => continue,
                other => unreachable!("a cube of a formula free of temporal operators: {other:?}"),
            };
            if out.contains(&negated) {
                return None;
            }
            out.insert(t.clone());
        }
        Some(out)
    };
    let mut nodes: Vec<Node> = Vec::new();
    let mut terms: Vec<BTreeSet<Tf>> = Vec::new();
    for (term, parts) in to_dnf(f, tick)?.into_iter().enumerate() {
        let mut evs = BTreeSet::new();
        // the free nodes: the one with no literal, then those of each A's cubes
        let mut free: Vec<(BTreeSet<Tf>, Option<Tf>)> = vec![(BTreeSet::new(), None)];
        let mut settle: Vec<Tf> = Vec::new();
        for part in parts {
            part.eventualities(&mut evs);
            match part {
                Tf::Always(ev) if matches!(&*ev, Tf::Eventually(_)) => {
                    let Tf::Eventually(a) = &*ev else {
                        unreachable!()
                    };
                    for cube in to_dnf(a, tick)? {
                        if let Some(lits) = literals(&cube) {
                            free.push((lits, Some((*ev).clone())));
                        }
                    }
                }
                Tf::Eventually(b) if matches!(&*b, Tf::Always(_)) => {
                    let Tf::Always(b) = *b else { unreachable!() };
                    settle.push(*b);
                }
                other => {
                    unreachable!("a term of a formula TLC checks without a tableau: {other:?}")
                }
            }
        }
        terms.push(evs);
        let first = nodes.len();
        let too_many =
            || format!("the tableau of a liveness check has more than {MAX_NODES} nodes");
        for (lits, keeps) in &free {
            tick()?;
            if nodes.len() >= MAX_NODES {
                return Err(too_many());
            }
            nodes.push(Node {
                term,
                lits: lits.clone(),
                keeps: keeps.clone(),
                settled: false,
            });
        }
        if !settle.is_empty() {
            for cube in to_dnf(&Tf::and(settle), tick)? {
                let Some(b) = literals(&cube) else { continue };
                for (lits, keeps) in &free {
                    tick()?;
                    let mut both: Vec<Tf> = b.iter().cloned().collect();
                    both.extend(lits.iter().cloned());
                    if let Some(lits) = literals(&both) {
                        if nodes.len() >= MAX_NODES {
                            return Err(too_many());
                        }
                        nodes.push(Node {
                            term,
                            lits,
                            keeps: keeps.clone(),
                            settled: true,
                        });
                    }
                }
            }
        }
        debug_assert!(nodes[first..].iter().all(|n| n.term == term));
    }
    let mut out: Vec<TNode> = Vec::with_capacity(nodes.len());
    for n in &nodes {
        let succ = (0..nodes.len())
            .filter(|&j| nodes[j].term == n.term && (nodes[j].settled || !n.settled))
            .collect();
        tick()?;
        out.push(TNode {
            init: true,
            lits: n
                .lits
                .iter()
                .map(|x| match x {
                    Tf::State(a, b) => lit(false, *a, *b),
                    Tf::Step(a, b) => lit(true, *a, *b),
                    _ => unreachable!("a node holds literals only"),
                })
                .collect(),
            succ,
        });
    }
    let mut evs = BTreeSet::new();
    f.eventualities(&mut evs);
    let mut accept = Vec::new();
    for ev in &evs {
        let Tf::Eventually(x) = ev else {
            unreachable!()
        };
        let set: Vec<usize> = (0..nodes.len())
            .filter(|&j| {
                let n = &nodes[j];
                !terms[n.term].contains(ev)
                    || match &**x {
                        Tf::Always(_) => n.settled,
                        _ => n.keeps.as_ref() == Some(ev),
                    }
            })
            .collect();
        // a set holding every node constrains nothing
        if set.len() < nodes.len() && !accept.contains(&set) {
            accept.push(set);
        }
    }
    Ok(Tableau {
        nodes: out,
        accept,
        // a `[]` is always pending, so no node is the empty sink
        safety_sink: None,
    })
}

/// Tracks one safety-temporal check's product with the explored state graph during BFS,
/// matching TLC's `TableauLiveChecker` accepting-sink detection (`LiveCheck.java:638-980`).
///
/// Applicable only when `fair` is empty (`OrderOfSolution.hasEmptyPEM()`) and the check's
/// tableau has an empty accepting sink (`safety_sink = Some(sink)`).
pub struct SafetyTracker {
    sink: usize,
    init_nodes: Vec<usize>,
    lits: Vec<Vec<u32>>,
    succs: Vec<Vec<usize>>,
    done: Vec<bool>,
    recorded_for: Vec<Vec<usize>>,
    parent: HashMap<(u32, usize), Option<(u32, usize)>>,
    adj: Vec<Vec<u32>>,
}

impl SafetyTracker {
    /// Builds a tracker from a tableau's nodes (`(init, lits, succs)`) and its accepting sink.
    pub fn new(nodes: &[(bool, &[u32], &[usize])], sink: usize) -> Self {
        let mut init_nodes = Vec::new();
        let mut lits = Vec::with_capacity(nodes.len());
        let mut succs = Vec::with_capacity(nodes.len());
        for (idx, (init, ls, ss)) in nodes.iter().enumerate() {
            if *init {
                init_nodes.push(idx);
            }
            lits.push(ls.to_vec());
            succs.push(ss.to_vec());
        }
        Self {
            sink,
            init_nodes,
            lits,
            succs,
            done: Vec::new(),
            recorded_for: Vec::new(),
            parent: HashMap::new(),
            adj: Vec::new(),
        }
    }

    /// Builds a tracker directly from a [`Tableau`] with a `safety_sink`.
    pub fn from_tableau(t: &Tableau) -> Option<Self> {
        let sink = t.safety_sink?;
        let mut init_nodes = Vec::new();
        let mut lits = Vec::with_capacity(t.nodes.len());
        let mut succs = Vec::with_capacity(t.nodes.len());
        for (idx, n) in t.nodes.iter().enumerate() {
            if n.init {
                init_nodes.push(idx);
            }
            lits.push(n.lits.clone());
            succs.push(n.succ.clone());
        }
        Some(Self {
            sink,
            init_nodes,
            lits,
            succs,
            done: Vec::new(),
            recorded_for: Vec::new(),
            parent: HashMap::new(),
            adj: Vec::new(),
        })
    }

    fn ensure(&mut self, state: u32) {
        let need = state as usize + 1;
        if self.done.len() < need {
            self.done.resize(need, false);
            self.recorded_for.resize_with(need, Vec::new);
            self.adj.resize_with(need, Vec::new);
        }
    }

    fn consistent(&self, tidx: usize, atom_holds: impl Fn(u32) -> bool) -> bool {
        self.lits[tidx].iter().all(|&l| {
            debug_assert_eq!(
                l & 2,
                0,
                "safety-temporal tableau holds only state literals"
            );
            atom_holds(l >> 2) == (l & 1 != 0)
        })
    }

    fn is_recorded(&self, state: u32, tidx: usize) -> bool {
        self.parent.contains_key(&(state, tidx))
    }

    fn record(&mut self, state: u32, tidx: usize, from: Option<(u32, usize)>) {
        self.ensure(state);
        self.parent.insert((state, tidx), from);
        self.recorded_for[state as usize].push(tidx);
    }

    /// Records initial state `state` (`LiveCheck.TableauLiveChecker.addInitState`).
    pub fn add_init(&mut self, state: u32, atom_holds: impl Fn(u32) -> bool) {
        self.ensure(state);
        for i in 0..self.init_nodes.len() {
            let tidx = self.init_nodes[i];
            if self.consistent(tidx, &atom_holds) && !self.is_recorded(state, tidx) {
                self.record(state, tidx, None);
            }
        }
    }

    /// Expands state `s0` with its kept successors `succs` (without needing stutter
    /// pre-appended; `s0` is added as stuttering if absent), matching
    /// `LiveCheck.TableauLiveChecker.addNextState`.
    ///
    /// Returns `Some(trace)` (finite sequence of state ids from an initial state to the
    /// violating state, consecutive duplicates dropped) if the accepting sink is reached.
    pub fn add_next(
        &mut self,
        s0: u32,
        succs: &[u32],
        state_bit: impl Fn(u32, u32) -> bool,
    ) -> Option<Vec<u32>> {
        self.ensure(s0);
        self.done[s0 as usize] = true;
        // Distinct successors in generation order, plus stuttering s0 at the end if absent.
        let mut next_states: Vec<u32> = Vec::with_capacity(succs.len() + 1);
        for &s1 in succs {
            self.ensure(s1);
            if !next_states.contains(&s1) {
                next_states.push(s1);
            }
        }
        // Store the non-stutter distinct successors for `expand_done` (which checks self-loop first).
        self.adj[s0 as usize] = next_states.iter().copied().filter(|&s1| s1 != s0).collect();
        if !next_states.contains(&s0) {
            next_states.push(s0);
        }

        let tidxs = self.recorded_for[s0 as usize].clone();
        for tidx0 in tidxs {
            for &s1 in &next_states {
                let s1_done = self.done[s1 as usize];
                let n_succ = self.succs[tidx0].len();
                for k in 0..n_succ {
                    let tidx1 = self.succs[tidx0][k];
                    if self.consistent(tidx1, |a| state_bit(s1, a)) && !self.is_recorded(s1, tidx1)
                    {
                        self.record(s1, tidx1, Some((s0, tidx0)));
                        if s1_done && let Some(err) = self.expand_done(s1, tidx1, &state_bit) {
                            return Some(self.trace(err));
                        }
                    }
                }
            }
        }
        None
    }

    /// Mirrors `LiveCheck.TableauLiveChecker.addNextState(tool, s, fp, tnode, oos, dgraph)`
    /// iteratively (depth-first, exact order) when a new `(s, tnode)` pair is reached for a
    /// state `s` that is already done.
    fn expand_done(
        &mut self,
        start_s: u32,
        start_t: usize,
        state_bit: &impl Fn(u32, u32) -> bool,
    ) -> Option<(u32, usize)> {
        enum Frame {
            SelfLoop {
                s: u32,
                t: usize,
                k: usize,
            },
            Succs {
                s: u32,
                t: usize,
                si: usize,
                k: usize,
            },
        }
        let mut stack = vec![Frame::SelfLoop {
            s: start_s,
            t: start_t,
            k: 0,
        }];
        while let Some(top) = stack.last_mut() {
            match top {
                Frame::SelfLoop { s, t, k } => {
                    let (s, t, idx) = (*s, *t, *k);
                    if idx >= self.succs[t].len() {
                        *top = Frame::Succs { s, t, si: 0, k: 0 };
                        continue;
                    }
                    *k += 1;
                    let t1 = self.succs[t][idx];
                    if self.consistent(t1, |a| state_bit(s, a)) {
                        if t1 == self.sink {
                            return Some((s, t));
                        }
                        if !self.is_recorded(s, t1) {
                            self.record(s, t1, Some((s, t)));
                            stack.push(Frame::SelfLoop { s, t: t1, k: 0 });
                        }
                    }
                }
                Frame::Succs { s, t, si, k } => {
                    let (s, t, s_idx, k_idx) = (*s, *t, *si, *k);
                    let adj_len = self.adj[s as usize].len();
                    if s_idx >= adj_len {
                        stack.pop();
                        continue;
                    }
                    let succ_len = self.succs[t].len();
                    if k_idx >= succ_len {
                        *si += 1;
                        *k = 0;
                        continue;
                    }
                    *k += 1;
                    let s1 = self.adj[s as usize][s_idx];
                    let t1 = self.succs[t][k_idx];
                    if self.consistent(t1, |a| state_bit(s1, a)) && !self.is_recorded(s1, t1) {
                        self.record(s1, t1, Some((s, t)));
                        if self.done[s1 as usize] {
                            stack.push(Frame::SelfLoop { s: s1, t: t1, k: 0 });
                        }
                    }
                }
            }
        }
        None
    }

    fn trace(&self, err_node: (u32, usize)) -> Vec<u32> {
        let mut states = Vec::new();
        let mut cur = Some(err_node);
        while let Some(node) = cur {
            states.push(node.0);
            cur = self.parent.get(&node).copied().flatten();
        }
        states.reverse();
        states.dedup();
        states
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether some run of `t` accepts the lasso `stem` then `cycle` repeated, each position a
    /// pair of (state atom 0, step atom 0) values
    fn accepts(t: &Tableau, stem: &[Pos], cycle: &[Pos]) -> bool {
        let pos: Vec<Pos> = stem.iter().chain(cycle).copied().collect();
        let n = pos.len();
        let loop_to = stem.len();
        let holds = |q: usize, i: usize| {
            t.nodes[q].lits.iter().all(|&l| {
                let atom_val = if l & 2 != 0 { pos[i].1 } else { pos[i].0 };
                atom_val == (l & 1 != 0)
            })
        };
        // product of positions and nodes; search a reachable accepting cycle
        let id = |i: usize, q: usize| i * t.nodes.len() + q;
        let succ = |i: usize, q: usize| -> Vec<(usize, usize)> {
            let j = if i + 1 == n { loop_to } else { i + 1 };
            t.nodes[q]
                .succ
                .iter()
                .filter(|&&r| holds(r, j))
                .map(|&r| (j, r))
                .collect()
        };
        let total = n * t.nodes.len();
        let mut reach = vec![false; total];
        let mut stack: Vec<(usize, usize)> = (0..t.nodes.len())
            .filter(|&q| t.nodes[q].init && holds(q, 0))
            .map(|q| (0, q))
            .collect();
        while let Some((i, q)) = stack.pop() {
            if std::mem::replace(&mut reach[id(i, q)], true) {
                continue;
            }
            stack.extend(succ(i, q));
        }
        // a node on the cycle part that reaches itself through nodes covering every set
        for i in loop_to..n {
            for q in 0..t.nodes.len() {
                if !reach[id(i, q)] {
                    continue;
                }
                // nodes reachable from (i, q) that reach back to it form its SCC
                let mut fwd = vec![false; total];
                let mut st = succ(i, q);
                while let Some((j, r)) = st.pop() {
                    if std::mem::replace(&mut fwd[id(j, r)], true) {
                        continue;
                    }
                    st.extend(succ(j, r));
                }
                if !fwd[id(i, q)] {
                    continue;
                }
                let scc: Vec<(usize, usize)> = (loop_to..n)
                    .flat_map(|j| (0..t.nodes.len()).map(move |r| (j, r)))
                    .filter(|&(j, r)| {
                        fwd[id(j, r)] && {
                            let mut back = vec![false; total];
                            let mut st = succ(j, r);
                            let mut ok = false;
                            while let Some((a, b)) = st.pop() {
                                if (a, b) == (i, q) {
                                    ok = true;
                                    break;
                                }
                                if std::mem::replace(&mut back[id(a, b)], true) {
                                    continue;
                                }
                                st.extend(succ(a, b));
                            }
                            ok
                        }
                    })
                    .collect();
                if t.accept
                    .iter()
                    .all(|set| scc.iter().any(|&(_, r)| set.contains(&r)))
                {
                    return true;
                }
            }
        }
        false
    }

    /// A position of a lasso: whether P holds there, and whether the step after it is A
    type Pos = (bool, bool);

    #[test]
    fn tableaux_accept_exactly_their_lassos() {
        let p = Tf::State(0, true);
        let a = Tf::Step(0, true);
        let cases: Vec<(Tf, &[Pos], &[Pos], bool)> = vec![
            // <>P
            (
                Tf::eventually(p.clone()),
                &[(false, false)],
                &[(true, false)],
                true,
            ),
            (Tf::eventually(p.clone()), &[], &[(false, false)], false),
            // []<>P
            (
                Tf::always(Tf::eventually(p.clone())),
                &[(true, false)],
                &[(false, false)],
                false,
            ),
            (
                Tf::always(Tf::eventually(p.clone())),
                &[],
                &[(false, false), (true, false)],
                true,
            ),
            // <>[]P
            (
                Tf::eventually(Tf::always(p.clone())),
                &[(false, false)],
                &[(true, false)],
                true,
            ),
            (
                Tf::eventually(Tf::always(p.clone())),
                &[],
                &[(true, false), (false, false)],
                false,
            ),
            // ~(P ~> Q) with Q = <<A>>-free: <>(P /\ []~P) is unsatisfiable
            (
                Tf::eventually(Tf::and(vec![p.clone(), Tf::always(p.neg())])),
                &[(true, false)],
                &[(false, false)],
                false,
            ),
            // []<><<A>>
            (
                Tf::always(Tf::eventually(a.clone())),
                &[],
                &[(false, false), (false, true)],
                true,
            ),
            (
                Tf::always(Tf::eventually(a.clone())),
                &[(false, true)],
                &[(false, false)],
                false,
            ),
            // P is checked at the first position only
            (p.clone(), &[(true, false)], &[(false, false)], true),
            (p.clone(), &[(false, false)], &[(true, false)], false),
        ];
        for (k, (f, stem, cycle, want)) in cases.iter().enumerate() {
            let t = tableau(f).unwrap();
            assert_eq!(accepts(&t, stem, cycle), *want, "case {k}: {f:?}");
        }
    }

    #[test]
    fn promise_automata_accept_the_expansions_lassos() {
        let p = Tf::State(0, true);
        let a = Tf::Step(0, true);
        let ae = |x: Tf| Tf::eventually(Tf::always(x));
        let ea = |x: Tf| Tf::always(Tf::eventually(x));
        let formulas = [
            ea(p.clone()),
            Tf::and(vec![ea(p.clone()), ea(p.neg())]),
            Tf::and(vec![ea(p.clone()), ae(a.clone())]),
            Tf::or(vec![ae(p.clone()), ea(a.clone())]),
            Tf::and(vec![
                Tf::or(vec![ea(p.clone()), ea(a.clone())]),
                ae(p.neg()),
            ]),
            ea(Tf::or(vec![p.clone(), a.clone()])),
            ea(Tf::and(vec![p.neg(), a.clone()])),
            Tf::and(vec![ae(Tf::and(vec![p.clone(), a.clone()])), ea(a.neg())]),
            Tf::and(vec![ae(p.clone()), ae(p.neg())]),
            Tf::and(vec![
                ae(Tf::or(vec![p.clone(), a.clone()])),
                ea(p.neg()),
                ea(a.neg()),
            ]),
            ea(Tf::Bool(false)),
            ae(Tf::Bool(true)),
        ];
        let all: Vec<Pos> = vec![(false, false), (false, true), (true, false), (true, true)];
        // every sequence of `len` positions
        let seqs = |len: usize| -> Vec<Vec<Pos>> {
            (0..all.len().pow(len as u32))
                .map(|mut k| {
                    (0..len)
                        .map(|_| {
                            let x = all[k % all.len()];
                            k /= all.len();
                            x
                        })
                        .collect()
                })
                .collect()
        };
        for f in &formulas {
            assert!(f.tableau_free(), "{f:?}");
            let fast = tableau(f).unwrap();
            let full = expansion(f, &mut || Ok(())).unwrap();
            assert_eq!(fast.safety_sink, full.safety_sink, "{f:?}");
            for s in 0..=2 {
                for c in 1..=3 {
                    for stem in seqs(s) {
                        for cycle in seqs(c) {
                            assert_eq!(
                                accepts(&fast, &stem, &cycle),
                                accepts(&full, &stem, &cycle),
                                "{f:?} on {stem:?} then {cycle:?}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn many_infinitely_often_promises_take_one_node_each() {
        // ~(\E n \in 1..12 : <>[](hr = n)): the expansion takes a node per subset of the
        // twelve pending promises, past the cap
        let f = Tf::and(
            (0..12)
                .map(|i| Tf::always(Tf::eventually(Tf::State(i, false))))
                .collect(),
        );
        let t = tableau(&f).unwrap();
        assert_eq!(t.nodes.len(), 13);
        assert_eq!(t.accept.len(), 12);
        assert!(t.accept.iter().all(|set| set.len() == 1));
    }

    #[test]
    fn promise_automaton_stops_at_max_nodes_before_product_blowup() {
        // 65 free nodes (64 `[]<>` promises + 1 empty) times 128 settle cubes (2^7) would build
        // 8,385 nodes (> MAX_NODES = 4,096); enforcing the cap per insertion stops at once.
        let mut parts: Vec<Tf> = (0..64)
            .map(|i| Tf::always(Tf::eventually(Tf::State(i, true))))
            .collect();
        for i in 0..7 {
            let a = Tf::State(100 + 2 * i, true);
            let b = Tf::State(100 + 2 * i + 1, true);
            parts.push(Tf::eventually(Tf::always(Tf::or(vec![a, b]))));
        }
        let f = Tf::and(parts);
        let mut ticks = 0usize;
        let err = tableau_with(&f, &mut || {
            ticks += 1;
            Ok(())
        })
        .expect_err("past MAX_NODES must stop");
        assert!(err.contains("more than"), "{err}");
        // stops well before completing the full 65 * 128 = 8,320 settled-product iterations
        assert!(ticks < 6000, "expected early stop, took {ticks} ticks");
    }

    #[test]
    fn safety_sink_and_tracker_match_tlc() {
        // L :: [](x = 0) -> ~Prop = <>(x # 0) -> has safety sink
        let p_eq0 = Tf::State(0, true);
        let neg_box = Tf::always(p_eq0.clone()).neg();
        let tab = tableau(&neg_box).unwrap();
        assert!(tab.safety_sink.is_some());

        // Init x=0 (atom 0 = true), Next: 0 -> 1 -> 2 (atom 0 = false on 1, 2)
        let mut tr = SafetyTracker::from_tableau(&tab).unwrap();
        let bits = [true, false, false];
        tr.add_init(0, |a| bits[0] && a == 0);
        // Expanding 0 -> [1]: does NOT fire yet (1 is not done yet!)
        assert_eq!(tr.add_next(0, &[1], |s, _| bits[s as usize]), None);
        // Expanding 1 -> [2]: fires on 1! Trace is [0, 1]
        assert_eq!(
            tr.add_next(1, &[2], |s, _| bits[s as usize]),
            Some(vec![0, 1])
        );

        // [](x = 0 => <>FALSE) -> ~Prop = <>(x = 0 /\ []TRUE) -> NO safety sink (TLC exits 13)
        let neg_box_true = Tf::eventually(Tf::and(vec![p_eq0.clone(), Tf::always(Tf::Bool(true))]));
        let tab_bt = tableau(&neg_box_true).unwrap();
        assert_eq!(tab_bt.safety_sink, None);

        // Github1389Counting-like AtMost(1): ~([](x => [](~x => []~x))) = <>(x /\ <>(~x /\ <>x))
        let x = Tf::State(0, true);
        let at_most_1_neg = Tf::eventually(Tf::and(vec![
            x.clone(),
            Tf::eventually(Tf::and(vec![x.neg(), Tf::eventually(x.clone())])),
        ]));
        let tab_cnt = tableau(&at_most_1_neg).unwrap();
        assert!(tab_cnt.safety_sink.is_some());
        let mut tr_cnt = SafetyTracker::from_tableau(&tab_cnt).unwrap();
        // s0: x=false, s1: x=true, transitions s0 -> {s0, s1}, s1 -> {s0, s1}
        let xbits = [false, true];
        tr_cnt.add_init(0, |a| xbits[0] && a == 0);
        assert_eq!(tr_cnt.add_next(0, &[0, 1], |s, _| xbits[s as usize]), None);
        // Expanding s1 triggers recursive expand_done through s0 -> s1 -> sink: [0, 1, 0, 1]
        assert_eq!(
            tr_cnt.add_next(1, &[0, 1], |s, _| xbits[s as usize]),
            Some(vec![0, 1, 0, 1])
        );
    }
}
