//! One liveness check over the recorded graph: the product of the graph with the check's
//! tableau, its strongly connected components, and a lasso through a fair accepting one, as
//! the compiled pipeline searches them (`host/src/liveness/product.rs`), in memory
//!
//! The product's nodes are the (state, tableau node) pairs an initial pair reaches, numbered
//! by state, then tableau node; a node's successors are found from the graph's edges in the
//! order the graph lists them, then the tableau its successors. Components come from Pearce's
//! variant of Tarjan's algorithm, each judged as it is found, and every search for the lasso
//! takes successors in that order, so the lasso is the compiled pipeline's, step for step

use std::collections::VecDeque;

use warpspec_tableau::{TNode, Tableau};

use crate::error::{Fault, R};
use crate::eval::Machine;

use super::formula::Fair;
use super::graph::Recorder;

/// The most product nodes a check takes, as the compiled pipeline takes
const MAX_NODES: u64 = 1 << 31;

/// Gives the check up at the machine's deadline, looking at the clock every few thousand
/// steps
struct Clock<'m, 'p> {
    m: &'m Machine<'p>,
    ticks: u32,
}

impl Clock<'_, '_> {
    fn tick(&mut self) -> R<()> {
        self.ticks = self.ticks.wrapping_add(1);
        if self.ticks.is_multiple_of(4096) && self.m.past_deadline() {
            return Err(Fault::unsupported(
                "the liveness check passed the time limit",
            ));
        }
        Ok(())
    }
}

/// The product of the graph with one tableau
struct Product<'a, 'p> {
    g: &'a Recorder<'p>,
    nodes: &'a [TNode],
    /// Each tableau node's state literals and step literals, `atom << 2 | step << 1 |
    /// positive`
    state_lits: Vec<Vec<u32>>,
    step_lits: Vec<Vec<u32>>,
    /// Words of tableau-node bits per state
    kw: usize,
    /// The tableau nodes each state pairs with in the product
    mask: Vec<u64>,
    /// The first node of each state's pairs, and the count after the last state
    base: Vec<u32>,
    /// Each node's state and tableau node
    st: Vec<u32>,
    q: Vec<u16>,
}

/// Where a search is in a node's successors: at graph edge `e`, whose step literals hold,
/// before the tableau's `j`th successor
#[derive(Clone, Copy)]
struct Cur {
    e: usize,
    j: usize,
}

impl Product<'_, '_> {
    fn len(&self) -> usize {
        self.st.len()
    }

    fn state_ok(&self, q: usize, s: u32) -> bool {
        self.state_lits[q]
            .iter()
            .all(|&l| self.g.state_bit(s, (l >> 2) as usize) == (l & 1 != 0))
    }

    fn step_ok(&self, q: usize, e: usize) -> bool {
        self.step_lits[q]
            .iter()
            .all(|&l| self.g.step_bit(e, (l >> 2) as usize) == (l & 1 != 0))
    }

    /// The node of the pair (t, q2), which the product holds
    fn id(&self, t: u32, q2: usize) -> u32 {
        self.held(t, q2).expect("a pair the product holds")
    }

    /// The node of the pair (t, q2), or None when the product does not hold it
    fn held(&self, t: u32, q2: usize) -> Option<u32> {
        let w = &self.mask[t as usize * self.kw..(t as usize + 1) * self.kw];
        let (word, b) = (q2 / 64, q2 % 64);
        if w[word] >> b & 1 == 0 {
            return None;
        }
        let below = (w[word] & ((1u64 << b) - 1)).count_ones()
            + w[..word].iter().map(|x| x.count_ones()).sum::<u32>();
        Some(self.base[t as usize] + below)
    }

    /// The first edge of state `s` whose step literals node `q` has hold
    fn first(&self, s: u32, q: usize) -> Cur {
        let r = self.g.edges(s);
        let mut e = r.start;
        while e < r.end && !self.step_ok(q, e) {
            e += 1;
        }
        Cur { e, j: 0 }
    }

    /// The next product edge out of the node (s, q) from `c`: its target, the graph edge it
    /// follows and the target's state
    fn next(&self, s: u32, q: usize, c: &mut Cur) -> Option<(u32, usize, u32)> {
        let end = self.g.edges(s).end;
        let succ = &self.nodes[q].succ;
        while c.e < end {
            let e = c.e;
            let t = self.g.dst[e];
            while c.j < succ.len() {
                let q2 = succ[c.j];
                c.j += 1;
                if let Some(w) = self.held(t, q2) {
                    return Some((w, e, t));
                }
            }
            c.e += 1;
            c.j = 0;
            while c.e < end && !self.step_ok(q, c.e) {
                c.e += 1;
            }
        }
        None
    }

    /// Calls `f` with each product edge out of `v`: (target, graph edge, target state)
    fn each(&self, v: u32, mut f: impl FnMut(u32, usize, u32)) {
        let (s, q) = (self.st[v as usize], self.q[v as usize] as usize);
        let mut c = self.first(s, q);
        while let Some((w, e, t)) = self.next(s, q, &mut c) {
            f(w, e, t);
        }
    }

    /// The initial pairs' nodes, in the order of the initial states, then of the tableau
    fn inits(&self) -> Vec<u32> {
        let mut out = Vec::new();
        for &s in &self.g.init {
            for (q, node) in self.nodes.iter().enumerate() {
                if node.init && self.state_ok(q, s) {
                    out.push(self.id(s, q));
                }
            }
        }
        out
    }
}

/// The product of `g` with the tableau `nodes`: the pairs an initial pair reaches
fn build<'a, 'p>(g: &'a Recorder<'p>, nodes: &'a [TNode], clock: &mut Clock) -> R<Product<'a, 'p>> {
    let n = g.states.len();
    let k = nodes.len();
    if k > usize::from(u16::MAX) {
        return Err(Fault::unsupported(format!(
            "a liveness tableau of {k} nodes is too large"
        )));
    }
    let kw = k.div_ceil(64).max(1);
    let split = |step: bool| -> Vec<Vec<u32>> {
        nodes
            .iter()
            .map(|node| {
                node.lits
                    .iter()
                    .copied()
                    .filter(|x| (x & 2 != 0) == step)
                    .collect()
            })
            .collect()
    };
    let mut p = Product {
        g,
        nodes,
        state_lits: split(false),
        step_lits: split(true),
        kw,
        mask: vec![0; n * kw],
        base: Vec::new(),
        st: Vec::new(),
        q: Vec::new(),
    };

    // a breadth-first search over the pairs, each marked in its state's mask as reached
    let mut queue = VecDeque::new();
    for &s in &g.init {
        for (q, node) in nodes.iter().enumerate() {
            let at = s as usize * kw * 64 + q;
            if node.init && p.state_ok(q, s) && p.mask[at / 64] >> (at % 64) & 1 == 0 {
                p.mask[at / 64] |= 1 << (at % 64);
                queue.push_back((s, q));
            }
        }
    }
    while let Some((s, q)) = queue.pop_front() {
        clock.tick()?;
        for e in g.edges(s) {
            if !p.step_ok(q, e) {
                continue;
            }
            let t = g.dst[e];
            for &q2 in &nodes[q].succ {
                let at = t as usize * kw * 64 + q2;
                if p.state_ok(q2, t) && p.mask[at / 64] >> (at % 64) & 1 == 0 {
                    p.mask[at / 64] |= 1 << (at % 64);
                    queue.push_back((t, q2));
                }
            }
        }
    }

    let mut base = vec![0u32; n + 1];
    let mut m = 0u64;
    for (s, b) in base.iter_mut().enumerate().take(n) {
        *b = m as u32;
        m += p.mask[s * kw..(s + 1) * kw]
            .iter()
            .map(|w| u64::from(w.count_ones()))
            .sum::<u64>();
        if m >= MAX_NODES {
            return Err(Fault::unsupported(format!(
                "the liveness product of {n} states and {k} tableau nodes has over {MAX_NODES} nodes"
            )));
        }
    }
    base[n] = m as u32;
    let (mut st, mut qa) = (
        Vec::with_capacity(m as usize),
        Vec::with_capacity(m as usize),
    );
    for s in 0..n {
        for (wi, &w) in p.mask[s * kw..(s + 1) * kw].iter().enumerate() {
            let mut w = w;
            while w != 0 {
                st.push(s as u32);
                qa.push((wi * 64 + w.trailing_zeros() as usize) as u16);
                w &= w - 1;
            }
        }
    }
    (p.base, p.st, p.q) = (base, st, qa);
    Ok(p)
}

/// The components' search: Pearce's index per node, its root bit, each node's label and the
/// nodes of fair accepting components. A pass searches the nodes whose label is its own; a
/// component with a cycle takes a label of its own, and one that strong fairness prunes goes
/// on `work` without the pruned nodes, for a pass of its own
struct Scc {
    label: Vec<u32>,
    rindex: Vec<u32>,
    root: Vec<bool>,
    found: Vec<bool>,
    next_label: u32,
    found_any: bool,
}

/// What a component must meet: the tableau's acceptance sets, by tableau node, and the
/// SPECIFICATION's fairness
struct Rules<'a> {
    accept: Vec<Vec<bool>>,
    fair: &'a [Fair],
}

/// A frame of the components' search: the node, where it is in its successors, and whether
/// it steps to itself
struct Frame {
    v: u32,
    cur: Cur,
    looped: bool,
}

impl Scc {
    fn fresh_label(&mut self) -> R<u32> {
        let l = self.next_label;
        if l == u32::MAX {
            return Err(Fault::unsupported(
                "the liveness check ran out of component labels",
            ));
        }
        self.next_label += 1;
        Ok(l)
    }

    /// One pass over the nodes labeled `lbl`, starting from each of `roots` not yet reached
    fn pass(
        &mut self,
        p: &Product,
        roots: &[u32],
        lbl: u32,
        rules: &Rules,
        work: &mut Vec<u32>,
        clock: &mut Clock,
    ) -> R<()> {
        let mut frames: Vec<Frame> = Vec::new();
        let mut stack: Vec<u32> = Vec::new();
        let mut members: Vec<u32> = Vec::new();
        // indices count up from 1 and component numbers down from u32::MAX, so a finished
        // node's number is above any index in use
        let mut index = 1u32;
        let mut comp = u32::MAX;
        for &r in roots {
            if self.rindex[r as usize] != 0 {
                continue;
            }
            self.begin(p, r, &mut index, &mut frames);
            while let Some(top) = frames.last_mut() {
                clock.tick()?;
                let v = top.v;
                let mut looped = top.looped;
                let mut cur = top.cur;
                let (s, q) = (p.st[v as usize], p.q[v as usize] as usize);
                let mut next = None;
                while let Some((w, _, _)) = p.next(s, q, &mut cur) {
                    if self.label[w as usize] == lbl {
                        looped |= w == v;
                        next = Some(w);
                        break;
                    }
                }
                (top.cur, top.looped) = (cur, looped);
                match next {
                    Some(w) if self.rindex[w as usize] == 0 => {
                        self.begin(p, w, &mut index, &mut frames)
                    }
                    Some(w) => self.finish_edge(v, w),
                    None => {
                        let looped = frames.pop().is_some_and(|f| f.looped);
                        if self.root[v as usize] {
                            // v is its component's root: the component is v and the nodes
                            // above it on the stack
                            index -= 1;
                            members.clear();
                            members.push(v);
                            while let Some(&w) = stack.last() {
                                if self.rindex[v as usize] > self.rindex[w as usize] {
                                    break;
                                }
                                stack.pop();
                                self.rindex[w as usize] = comp;
                                index -= 1;
                                members.push(w);
                            }
                            self.rindex[v as usize] = comp;
                            comp -= 1;
                            self.component(p, &members, looped, rules, work)?;
                        } else {
                            stack.push(v);
                        }
                        if let Some(parent) = frames.last() {
                            self.finish_edge(parent.v, v);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn begin(&mut self, p: &Product, v: u32, index: &mut u32, frames: &mut Vec<Frame>) {
        self.rindex[v as usize] = *index;
        *index += 1;
        self.root[v as usize] = true;
        let cur = p.first(p.st[v as usize], p.q[v as usize] as usize);
        frames.push(Frame {
            v,
            cur,
            looped: false,
        });
    }

    fn finish_edge(&mut self, v: u32, w: u32) {
        if self.rindex[w as usize] < self.rindex[v as usize] {
            self.rindex[v as usize] = self.rindex[w as usize];
            self.root[v as usize] = false;
        }
    }

    /// Judges the component `members` the pass just found; `looped` is whether its root
    /// steps to itself
    fn component(
        &mut self,
        p: &Product,
        members: &[u32],
        looped: bool,
        rules: &Rules,
        work: &mut Vec<u32>,
    ) -> R<()> {
        // a lone node has a cycle only through a step to itself
        if members.len() == 1 && !looped {
            return Ok(());
        }
        let cl = self.fresh_label()?;
        for &u in members {
            self.label[u as usize] = cl;
        }
        let nf = rules.fair.len();
        let mut acc = vec![false; rules.accept.len()];
        let (mut en_any, mut en_all) = (vec![false; nf], vec![true; nf]);
        for &u in members {
            let (s, q) = (p.st[u as usize], p.q[u as usize] as usize);
            for (a, set) in acc.iter_mut().zip(&rules.accept) {
                *a |= set[q];
            }
            for (f, fair) in rules.fair.iter().enumerate() {
                let b = p.g.state_bit(s, fair.enabled);
                en_any[f] |= b;
                en_all[f] &= b;
            }
        }
        if !acc.iter().all(|&a| a) {
            return Ok(());
        }

        // whether the component takes an action matters only for a weak constraint enabled
        // everywhere in it or a strong one enabled somewhere
        let mut taken: Vec<bool> = rules
            .fair
            .iter()
            .enumerate()
            .map(
                |(f, fair)| {
                    if fair.strong { !en_any[f] } else { !en_all[f] }
                },
            )
            .collect();
        let mut open = taken.iter().filter(|&&t| !t).count();
        for &u in members {
            if open == 0 {
                break;
            }
            p.each(u, |w, e, _| {
                if open > 0 && self.label[w as usize] == cl {
                    for (f, fair) in rules.fair.iter().enumerate() {
                        if !taken[f] && p.g.step_bit(e, fair.step) {
                            taken[f] = true;
                            open -= 1;
                        }
                    }
                }
            });
        }

        let mut prune = Vec::new();
        for (f, fair) in rules.fair.iter().enumerate() {
            if taken[f] {
                continue;
            }
            if fair.strong {
                if en_any[f] {
                    prune.push(fair.enabled);
                }
            } else if en_all[f] {
                // weak fairness fails on every cycle inside this component
                return Ok(());
            }
        }

        if prune.is_empty() {
            self.found_any = true;
            for &u in members {
                self.found[u as usize] = true;
            }
            return Ok(());
        }

        // strong fairness holds on a cycle that avoids the states where its action is
        // enabled, so what remains without them is searched again
        let mut rest = 0u32;
        for &u in members {
            if !prune.iter().any(|&en| p.g.state_bit(p.st[u as usize], en)) {
                work.push(u);
                rest += 1;
            }
        }
        if rest > 0 {
            work.push(rest);
        }
        Ok(())
    }
}

/// Searches one check's product for a fair accepting cycle; returns the lasso's stem and
/// cycle as graph states when there is one
pub(super) fn check(
    m: &Machine<'_>,
    g: &Recorder<'_>,
    t: &Tableau,
    fair: &[Fair],
) -> R<Option<(Vec<u32>, Vec<u32>)>> {
    let mut clock = Clock { m, ticks: 0 };
    let p = build(g, &t.nodes, &mut clock)?;
    let n = p.len();
    if n == 0 {
        return Ok(None);
    }
    let rules = Rules {
        accept: t
            .accept
            .iter()
            .map(|set| {
                let mut v = vec![false; t.nodes.len()];
                for &q in set {
                    v[q] = true;
                }
                v
            })
            .collect(),
        fair,
    };
    let mut scc = Scc {
        label: vec![0; n],
        rindex: vec![0; n],
        root: vec![false; n],
        found: vec![false; n],
        next_label: 1,
        found_any: false,
    };
    // the first pass searches every node, all labeled 0; each later one, a component strong
    // fairness pruned: its nodes, then their count, on `work`
    let mut work = Vec::new();
    let all: Vec<u32> = (0..n as u32).collect();
    scc.pass(&p, &all, 0, &rules, &mut work, &mut clock)?;
    while let Some(len) = work.pop() {
        let lbl = scc.fresh_label()?;
        let mut set = Vec::with_capacity(len as usize);
        for _ in 0..len {
            let v = work
                .pop()
                .expect("a pruned component's nodes are under its count");
            scc.label[v as usize] = lbl;
            scc.rindex[v as usize] = 0;
            set.push(v);
        }
        scc.pass(&p, &set, lbl, &rules, &mut work, &mut clock)?;
    }
    if !scc.found_any {
        return Ok(None);
    }

    // the stem: fewest behavior steps from an initial pair into any of the components
    let Scc {
        label,
        mut rindex,
        found,
        ..
    } = scc;
    let (parent, start) = zero_one(&p, &p.inits(), &found, &mut clock)?;
    let start = start.expect("an initial pair reaches every node of the product");
    let mut stem = path_back(&parent, start);
    // the cycle starts at `start`
    stem.pop();
    let stem = stem.iter().map(|&v| p.st[v as usize]).collect();

    // the component's nodes in order, each with its place among them in `rindex`
    let cl = label[start as usize];
    let mut comp = Vec::new();
    for v in 0..n {
        if label[v] == cl {
            rindex[v] = comp.len() as u32;
            comp.push(v as u32);
        }
    }
    let k = Comp {
        label: &label,
        cl,
        nodes: &comp,
        local: &rindex,
    };
    let cycle = lasso(&p, &k, &rules, start, &mut clock)?;
    Ok(Some((stem, cycle)))
}

/// A component: its label, its nodes in order and each node's place among them
struct Comp<'a> {
    label: &'a [u32],
    cl: u32,
    nodes: &'a [u32],
    local: &'a [u32],
}

impl Comp<'_> {
    fn inside(&self, v: u32) -> bool {
        self.label[v as usize] == self.cl
    }

    fn at(&self, v: u32) -> usize {
        self.local[v as usize] as usize
    }
}

/// Behavior steps a product edge from `s` to `t` takes: none for a stuttering step, which a
/// lasso drops, else one
fn cost(s: u32, t: u32) -> u32 {
    u32::from(s != t)
}

/// Breadth-first search from `sources` through product edges, counting behavior steps
/// (`cost`), until a node of a fair accepting component (`found`) is settled: each node's
/// predecessor plus 1 (0 for none) and that node. Nodes are settled in order of distance
fn zero_one(
    p: &Product,
    sources: &[u32],
    found: &[bool],
    clock: &mut Clock,
) -> R<(Vec<u32>, Option<u32>)> {
    let n = p.len();
    // distances plus 1, 0 for not yet reached
    let (mut dist, mut parent, mut settled) = (vec![0u32; n], vec![0u32; n], vec![false; n]);
    let mut queue = VecDeque::new();
    for &s in sources {
        dist[s as usize] = 1;
        queue.push_back(s);
    }
    while let Some(v) = queue.pop_front() {
        clock.tick()?;
        if settled[v as usize] {
            continue;
        }
        settled[v as usize] = true;
        if found[v as usize] {
            return Ok((parent, Some(v)));
        }
        let sv = p.st[v as usize];
        let dv = dist[v as usize];
        p.each(v, |w, _, t| {
            let c = cost(sv, t);
            let d = dv + c;
            if dist[w as usize] == 0 || d < dist[w as usize] {
                dist[w as usize] = d;
                parent[w as usize] = v + 1;
                if c == 0 {
                    queue.push_front(w);
                } else {
                    queue.push_back(w);
                }
            }
        });
    }
    Ok((parent, None))
}

/// The nodes on the recorded path to `v`, from where the search began through `v`, with
/// `parent` holding each node's predecessor plus 1 (0 for none) at `at(node)`
fn path_back_with(parent: &[u32], mut v: u32, at: impl Fn(u32) -> usize) -> Vec<u32> {
    let mut path = vec![v];
    while parent[at(v)] != 0 {
        v = parent[at(v)] - 1;
        path.push(v);
    }
    path.reverse();
    path
}

fn path_back(parent: &[u32], v: u32) -> Vec<u32> {
    path_back_with(parent, v, |v| v as usize)
}

/// What a cycle through a component must pass: a node, an edge, or either
enum Need<'a> {
    Node(&'a dyn Fn(u32) -> bool),
    NodeOrEdge(&'a dyn Fn(u32) -> bool, &'a dyn Fn(usize) -> bool),
    Edge(&'a dyn Fn(usize) -> bool),
}

/// The graph states of a lasso through component `k` entered at `start`: the cycle from there
/// through a node of every acceptance set and a witness of every fairness constraint, its last
/// state stepping back to its first. Each hop is a shortest one, and the last need is the one
/// that makes the way out to it and back to `start` shortest
fn lasso(p: &Product, k: &Comp, rules: &Rules, start: u32, clock: &mut Clock) -> R<Vec<u32>> {
    type NodePred<'a> = Box<dyn Fn(u32) -> bool + 'a>;
    type EdgePred<'a> = Box<dyn Fn(usize) -> bool + 'a>;
    let accs: Vec<NodePred> = rules
        .accept
        .iter()
        .map(|acc| Box::new(move |v: u32| acc[p.q[v as usize] as usize]) as NodePred)
        .collect();
    let mut node_preds: Vec<NodePred> = Vec::new();
    let mut edge_preds: Vec<EdgePred> = Vec::new();
    let mut kinds: Vec<(Option<usize>, Option<usize>)> = Vec::new();
    for fair in rules.fair {
        let (strong, en, step) = (fair.strong, fair.enabled, fair.step);
        let taken = move |e: usize| p.g.step_bit(e, step);
        let mut has_taken = false;
        for &v in k.nodes {
            p.each(v, |w, e, _| has_taken |= k.inside(w) && taken(e));
            if has_taken {
                break;
            }
        }
        edge_preds.push(Box::new(taken));
        let edge = has_taken.then_some(edge_preds.len() - 1);
        // weak fairness also holds on a cycle through a state that disables the action,
        // which may be shorter than one taking it
        let node = (!strong).then(|| {
            node_preds.push(Box::new(move |v: u32| !p.g.state_bit(p.st[v as usize], en)));
            node_preds.len() - 1
        });
        if edge.is_some() || node.is_some() {
            kinds.push((node, edge));
        }
    }

    let mut needs: Vec<Need> = accs.iter().map(|f| Need::Node(&**f)).collect();
    for (n, e) in &kinds {
        needs.push(match (n, e) {
            (Some(n), None) => Need::Node(&*node_preds[*n]),
            (None, Some(e)) => Need::Edge(&*edge_preds[*e]),
            (Some(n), Some(e)) => Need::NodeOrEdge(&*node_preds[*n], &*edge_preds[*e]),
            (None, None) => unreachable!(),
        });
    }

    // walk to each need in turn, then back to the start, inside the component; the last
    // need is chosen with the way back in view, so the cycle closes as short as it can
    let back = steps_to(p, k, start, clock)?;
    let mut walk = vec![start];
    for (i, need) in needs.iter().enumerate() {
        let closing = (i + 1 == needs.len()).then_some(&back[..]);
        let from = *walk.last().expect("the walk starts at start");
        walk.extend(seek(p, k, from, need, closing, clock)?);
    }
    if walk.len() == 1 {
        // any internal edge, then back
        walk.extend(seek(
            p,
            k,
            start,
            &Need::Edge(&|_| true),
            Some(&back[..]),
            clock,
        )?);
    }
    let from = *walk.last().expect("a nonempty walk");
    walk.extend(seek(p, k, from, &Need::Node(&|v| v == start), None, clock)?);
    // the walk ends where it began, which the cycle's last step returns to
    walk.pop();
    Ok(walk.iter().map(|&v| p.st[v as usize]).collect())
}

/// Behavior steps plus 1 from each node of component `k`, by its place, to `to`, through the
/// component's edges
fn steps_to(p: &Product, k: &Comp, to: u32, clock: &mut Clock) -> R<Vec<u32>> {
    let len = k.nodes.len();
    // the component's edges reversed, by target. `off[w]` counts up to the end of w's
    // sources, then back down to their start as they are filled, so `off[w + 1]` is their end
    let mut off = vec![0usize; len + 1];
    for &v in k.nodes {
        p.each(v, |w, _, _| {
            if k.inside(w) {
                off[k.at(w)] += 1;
            }
        });
    }
    for i in 1..=len {
        off[i] += off[i - 1];
    }
    let mut src = vec![0u32; off[len]];
    for &v in k.nodes {
        p.each(v, |w, _, _| {
            if k.inside(w) {
                let at = k.at(w);
                off[at] -= 1;
                src[off[at]] = v;
            }
        });
    }

    let mut dist = vec![0u32; len];
    let mut settled = vec![false; len];
    dist[k.at(to)] = 1;
    let mut queue = VecDeque::new();
    queue.push_back(to);
    while let Some(w) = queue.pop_front() {
        clock.tick()?;
        let wl = k.at(w);
        if settled[wl] {
            continue;
        }
        settled[wl] = true;
        for &v in &src[off[wl]..off[wl + 1]] {
            let vl = k.at(v);
            let c = cost(p.st[w as usize], p.st[v as usize]);
            let d = dist[wl] + c;
            if dist[vl] == 0 || d < dist[vl] {
                dist[vl] = d;
                if c == 0 {
                    queue.push_front(v);
                } else {
                    queue.push_back(v);
                }
            }
        }
    }
    Ok(dist)
}

/// From `from` inside component `k`, the fewest behavior steps to a node meeting `need` or
/// across an edge meeting it; with `back`, the steps plus 1 from each node to where the cycle
/// closes (`steps_to`), the end that makes the way there and back shortest. Returns the nodes
/// stepped to, in order
fn seek(
    p: &Product,
    k: &Comp,
    from: u32,
    need: &Need,
    back: Option<&[u32]>,
    clock: &mut Clock,
) -> R<Vec<u32>> {
    let rest = |v: u32| back.map_or(0, |b| b[k.at(v)].wrapping_sub(1));
    let len = k.nodes.len();
    // distances and predecessors plus 1 by place, 0 for none
    let (mut dist, mut parent, mut settled) = (vec![0u32; len], vec![0u32; len], vec![false; len]);
    dist[k.at(from)] = 1;
    let mut queue = VecDeque::new();
    queue.push_back(from);
    // the best end so far: its steps there and back, the node, and the edge's target past it
    let mut best: Option<(u32, u32, Option<u32>)> = None;
    while let Some(v) = queue.pop_front() {
        clock.tick()?;
        let vl = k.at(v);
        if settled[vl] {
            continue;
        }
        settled[vl] = true;

        let dv = dist[vl] - 1;
        // nodes settle in order of distance, so nothing further can beat the best
        if best.is_some_and(|(b, _, _)| dv >= b) {
            break;
        }

        let node_ok = match need {
            Need::Node(f) | Need::NodeOrEdge(f, _) => f(v),
            Need::Edge(_) => false,
        };
        let score = dv.saturating_add(rest(v));
        if node_ok && best.is_none_or(|(b, _, _)| score < b) {
            best = Some((score, v, None));
        }

        let sv = p.st[v as usize];
        p.each(v, |w, e, t| {
            if !k.inside(w) {
                return;
            }
            let c = cost(sv, t);
            let edge_ok = match need {
                Need::Edge(f) | Need::NodeOrEdge(_, f) => f(e),
                Need::Node(_) => false,
            };
            let score = (dv + c).saturating_add(rest(w));
            if edge_ok && best.is_none_or(|(b, _, _)| score < b) {
                best = Some((score, v, Some(w)));
            }
            let wl = k.at(w);
            if dist[wl] == 0 || dv + c + 1 < dist[wl] {
                dist[wl] = dv + c + 1;
                parent[wl] = v + 1;
                if c == 0 {
                    queue.push_front(w);
                } else {
                    queue.push_back(w);
                }
            }
        });
    }
    let (_, v, past) =
        best.expect("a strongly connected component reaches every need it was found to meet");
    let mut path = path_back_with(&parent, v, |v| k.at(v));
    // the path starts at `from`, where the walk already is
    path.remove(0);
    path.extend(past);
    Ok(path)
}
