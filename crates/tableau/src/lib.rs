//! Temporal formulas in negation normal form and their tableaux for the tier-0 interpreter
//! (`warpspec-interp`), the generator's own (`gen/src/liveness.rs`) item for item, so the two
//! build the same automaton for a liveness check and their product searches meet the same
//! lassos; a change to one belongs in the other
//!
//! A formula is over numbered atoms: state atoms, read on a state, and step atoms, read on the
//! step out of it. Its tableau is a generalized Büchi automaton built as in Gerth, Peled,
//! Vardi and Wolper (1995), whose node order follows from the formula's own order (`Ord` on
//! [`Tf`]), so equal formulas give equal tableaux

use std::collections::{BTreeSet, HashMap};

/// Why a tableau could not be built
pub type R<T> = Result<T, String>;

/// A temporal formula in negation normal form over the model's atoms
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tf {
    Bool(bool),
    /// A state atom, or its negation
    State(usize, bool),
    /// A step atom, or its negation
    Step(usize, bool),
    And(Vec<Tf>),
    Or(Vec<Tf>),
    Always(Box<Tf>),
    Eventually(Box<Tf>),
}

impl Tf {
    /// The conjunction of `xs`, flattened and with constants folded
    pub fn and(xs: Vec<Tf>) -> Tf {
        let mut out: Vec<Tf> = Vec::new();
        for x in xs {
            match x {
                Tf::Bool(true) => {}
                Tf::Bool(false) => return Tf::Bool(false),
                Tf::And(ys) => out.extend(ys),
                x => out.push(x),
            }
        }
        out.sort();
        out.dedup();
        match out.len() {
            0 => Tf::Bool(true),
            1 => out.pop().unwrap(),
            _ => Tf::And(out),
        }
    }

    /// The disjunction of `xs`, flattened and with constants folded
    pub fn or(xs: Vec<Tf>) -> Tf {
        let mut out: Vec<Tf> = Vec::new();
        for x in xs {
            match x {
                Tf::Bool(false) => {}
                Tf::Bool(true) => return Tf::Bool(true),
                Tf::Or(ys) => out.extend(ys),
                x => out.push(x),
            }
        }
        out.sort();
        out.dedup();
        match out.len() {
            0 => Tf::Bool(false),
            1 => out.pop().unwrap(),
            _ => Tf::Or(out),
        }
    }

    pub fn always(x: Tf) -> Tf {
        match x {
            // [][]P is []P; TLC (`LNAll.simplify`) never folds []TRUE or []FALSE to a Boolean
            x @ Tf::Always(_) => x,
            x => Tf::Always(Box::new(x)),
        }
    }

    pub fn eventually(x: Tf) -> Tf {
        match x {
            // <><>P is <>P; TLC (`LNEven.simplify`) never folds <>TRUE or <>FALSE to a Boolean
            x @ Tf::Eventually(_) => x,
            x => Tf::Eventually(Box::new(x)),
        }
    }

    /// The negation, in negation normal form
    pub fn neg(&self) -> Tf {
        match self {
            Tf::Bool(b) => Tf::Bool(!b),
            Tf::State(a, p) => Tf::State(*a, !p),
            Tf::Step(a, p) => Tf::Step(*a, !p),
            Tf::And(xs) => Tf::or(xs.iter().map(Tf::neg).collect()),
            Tf::Or(xs) => Tf::and(xs.iter().map(Tf::neg).collect()),
            Tf::Always(x) => Tf::eventually(x.neg()),
            Tf::Eventually(x) => Tf::always(x.neg()),
        }
    }

    /// The formula with the atoms whose value is a constant replaced by it, and renumbered
    /// through `st` and `sp`
    pub fn fold(&self, st: &[Result<usize, bool>], sp: &[Result<usize, bool>]) -> Tf {
        match self {
            Tf::Bool(b) => Tf::Bool(*b),
            Tf::State(a, p) => match st[*a] {
                Ok(i) => Tf::State(i, *p),
                Err(b) => Tf::Bool(b == *p),
            },
            Tf::Step(a, p) => match sp[*a] {
                Ok(i) => Tf::Step(i, *p),
                Err(b) => Tf::Bool(b == *p),
            },
            Tf::And(xs) => Tf::and(xs.iter().map(|x| x.fold(st, sp)).collect()),
            Tf::Or(xs) => Tf::or(xs.iter().map(|x| x.fold(st, sp)).collect()),
            Tf::Always(x) => Tf::always(x.fold(st, sp)),
            Tf::Eventually(x) => Tf::eventually(x.fold(st, sp)),
        }
    }

    pub fn atoms(&self, st: &mut BTreeSet<usize>, sp: &mut BTreeSet<usize>) {
        match self {
            Tf::Bool(_) => {}
            Tf::State(a, _) => {
                st.insert(*a);
            }
            Tf::Step(a, _) => {
                sp.insert(*a);
            }
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.atoms(st, sp)),
            Tf::Always(x) | Tf::Eventually(x) => x.atoms(st, sp),
        }
    }

    /// The state atoms TLC's tableau reads: those outside the `<>[]x` and `[]<>x` disjuncts'
    /// conjuncts, with x free of temporal operators, which TLC checks without a tableau on the
    /// states it explores (`Liveness.classifyExpr`). TLC tests a tableau node against each
    /// successor as Next generates it, which under VIEW need not be the state its view stands
    /// for
    pub fn tableau_atoms(&self, out: &mut BTreeSet<usize>) {
        match self {
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.tableau_atoms(out)),
            Tf::Eventually(x) if matches!(&**x, Tf::Always(y) if y.non_temporal()) => {}
            Tf::Always(x) if matches!(&**x, Tf::Eventually(y) if y.non_temporal()) => {}
            x => x.atoms(out, &mut BTreeSet::new()),
        }
    }

    /// Whether TLC checks this formula without a tableau: each term of its disjunctive normal
    /// form is a conjunction of `[]<>A` and `<>[]A` for non-temporal A, which TLC turns into
    /// conditions on the cycles of the state graph itself
    pub fn tableau_free(&self) -> bool {
        let flat = |x: &Tf| !matches!(x, Tf::Always(_) | Tf::Eventually(_)) && x.non_temporal();
        match self {
            Tf::Bool(_) => true,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().all(Tf::tableau_free),
            Tf::Always(x) => matches!(&**x, Tf::Eventually(y) if flat(y)),
            Tf::Eventually(x) => matches!(&**x, Tf::Always(y) if flat(y)),
            Tf::State(..) | Tf::Step(..) => false,
        }
    }

    pub fn non_temporal(&self) -> bool {
        match self {
            Tf::Bool(_) | Tf::State(..) | Tf::Step(..) => true,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().all(Tf::non_temporal),
            Tf::Always(_) | Tf::Eventually(_) => false,
        }
    }

    pub fn has_step(&self) -> bool {
        match self {
            Tf::Step(..) => true,
            Tf::Bool(_) | Tf::State(..) => false,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(Tf::has_step),
            Tf::Always(x) | Tf::Eventually(x) => x.has_step(),
        }
    }

    /// Whether `self` (a negated formula in NNF) contains an action (`Tf::Step`) inside a
    /// tableau conjunct, i.e. outside a top-level DNF conjunct `<>[]A` or `[]<>A` with
    /// non-temporal `A`. TLC rejects such formulas during setup
    /// (`EC.TLC_LIVE_WRONG_FORMULA_FORMAT`, exit 255).
    pub fn has_illegal_step(&self) -> bool {
        match self {
            Tf::Bool(_) | Tf::State(..) => false,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(Tf::has_illegal_step),
            Tf::Eventually(x) if matches!(&**x, Tf::Always(y) if y.non_temporal()) => false,
            Tf::Always(x) if matches!(&**x, Tf::Eventually(y) if y.non_temporal()) => false,
            other => other.has_step(),
        }
    }

    pub fn disjuncts(self) -> Vec<Tf> {
        match self {
            Tf::Or(xs) => xs,
            Tf::Bool(false) => Vec::new(),
            x => vec![x],
        }
    }

    pub fn eventualities(&self, out: &mut BTreeSet<Tf>) {
        match self {
            Tf::Eventually(x) => {
                out.insert(self.clone());
                x.eventualities(out);
            }
            Tf::Always(x) => x.eventualities(out),
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.eventualities(out)),
            _ => {}
        }
    }
}

/// A literal as the host reads it: `atom << 2 | step << 1 | positive`
pub fn lit(step: bool, atom: usize, pos: bool) -> u32 {
    ((atom as u32) << 2) | (u32::from(step) << 1) | u32::from(pos)
}

/// One tableau node: whether a behavior may start in it, the literals that must hold at its
/// position (state literals on the state, step literals on the step out of it), and the nodes
/// that may follow it
pub struct TNode {
    pub init: bool,
    pub lits: Vec<u32>,
    pub succ: Vec<usize>,
}

/// A generalized Büchi automaton for one check: an accepting run visits every set in `accept`
/// infinitely often
pub struct Tableau {
    pub nodes: Vec<TNode>,
    pub accept: Vec<Vec<usize>>,
    /// Index of the empty accepting sink node (`old = {}, next = {}`), matching TLC's
    /// `TBGraphNode.isAccepting()` for safety-temporal properties when the spec has no fairness
    pub safety_sink: Option<usize>,
}

/// The most tableau nodes one check may have
const MAX_NODES: usize = 4096;

/// The tableau of `f`, by the expansion of Gerth, Peled, Vardi and Wolper with `<>x` read as
/// `TRUE U x` and `[]x` as `FALSE R x`
pub fn tableau(f: &Tf) -> R<Tableau> {
    tableau_with(f, &mut || Ok(()))
}

/// [`tableau`], calling `tick` at each step of the expansion and of the search for an equal
/// node, which a caller with a deadline stops the build through by returning its error
pub fn tableau_with(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Tableau> {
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
    fn negation_is_dual() {
        let f = Tf::always(Tf::or(vec![
            Tf::State(0, false),
            Tf::eventually(Tf::State(1, true)),
        ]));
        assert_eq!(
            f.neg(),
            Tf::eventually(Tf::and(vec![
                Tf::State(0, true),
                Tf::always(Tf::State(1, false)),
            ]))
        );
        assert_eq!(f.neg().neg(), f);
    }

    #[test]
    fn modal_bool_does_not_fold_atoms_away() {
        // ((c /\ <>FALSE) ~> FALSE): negated is <>(c /\ <>FALSE /\ []TRUE), keeping c
        let c = Tf::State(0, true);
        let lhs = Tf::and(vec![c.clone(), Tf::eventually(Tf::Bool(false))]);
        let prop = Tf::always(Tf::or(vec![lhs.neg(), Tf::eventually(Tf::Bool(false))]));
        let neg = prop.neg();
        let mut st = BTreeSet::new();
        let mut sp = BTreeSet::new();
        neg.atoms(&mut st, &mut sp);
        assert!(
            st.contains(&0),
            "atom 0 must survive <>FALSE folding: {neg:?}"
        );

        // (IF c THEN <>TRUE ELSE TRUE) ~> FALSE: negated keeps atom 0
        let ite = Tf::or(vec![
            Tf::and(vec![c.clone(), Tf::eventually(Tf::Bool(true))]),
            Tf::and(vec![c.neg(), Tf::Bool(true)]),
        ]);
        let prop2 = Tf::always(Tf::or(vec![ite.neg(), Tf::eventually(Tf::Bool(false))]));
        let mut st2 = BTreeSet::new();
        prop2.neg().atoms(&mut st2, &mut sp);
        assert!(st2.contains(&0), "atom 0 must survive <>TRUE folding");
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
