//! One liveness check over the recorded graph: the product of the graph with the check's
//! tableau, its strongly connected components, and a lasso through a fair accepting one, as
//! the compiled pipeline searches them (`host/src/liveness/product.rs`), in memory
//!
//! The product's nodes are the (state, tableau node) pairs an initial pair reaches, numbered
//! by state, then tableau node; a node's successors are found from the graph's edges in the
//! order the graph lists them, then the tableau its successors. Components come from Pearce's
//! variant of Tarjan's algorithm, each judged as it is found, and every search for the lasso
//! takes successors in that order, so the lasso is the compiled pipeline's, step for step
//!
//! Under a VIEW a node stands for its view, and the product follows TLC's graph of views as
//! the compiled pipeline does: it refuses what TLC would expand otherwise or decide by its
//! fingerprint order, stops at the first fair accepting component Tarjan's search completes,
//! and gives what the replay of TLC's counterexample is checked against: every shortest stem
//! into that component and every other fair accepting component

use warpspec_tableau::{TNode, Tableau};

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::memory::{BudgetedDeque, BudgetedVec, Gate};

use super::formula::Fair;
use super::graph::Recorder;

use warpspec_tableau::product::{
    Best, Cursor as Cur, Cycle, Judgment, Literal, MAX_NODES, Need, Order, Pairs, Parallel, Rules,
    Site, StemLimit, competing, cost, improves, tight,
};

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
    /// positive`. Under a VIEW whose graph keeps the tableau atoms of the states its steps
    /// reach, the literals over them are in `reached_lits`, tested on the state a step reached,
    /// and the rest on the graph's state, which stands for its view, as TLC tests its tableau
    /// on each successor and its other conditions on the states it explores
    state_lits: Vec<Vec<Literal>>,
    reached_lits: Vec<Vec<Literal>>,
    step_lits: Vec<Vec<Literal>>,
    /// Whether the check reads a tableau atom: TLC checks one that reads none without a
    /// tableau, and keeps its edges as the parallel edge policy says
    tableau: bool,
    /// Words of tableau-node bits per state
    kw: usize,
    /// The tableau nodes each state pairs with in the product
    mask: BudgetedVec<u64>,
    /// The first node of each state's pairs, and the count after the last state
    base: BudgetedVec<u32>,
    /// Each node's state and tableau node
    st: BudgetedVec<u32>,
    q: BudgetedVec<u16>,
}

impl Product<'_, '_> {
    fn len(&self) -> usize {
        self.st.len()
    }

    /// Whether node `q`'s literals hold in state `s` itself, as on an initial state, which
    /// is the first of its view and so the one TLC tests
    fn state_ok(&self, q: usize, s: u32) -> bool {
        all_hold(&[
            &self.on_state(&self.state_lits[q], s),
            &self.on_state(&self.reached_lits[q], s),
        ])
    }

    /// Whether node `q`'s literals hold where edge `e` to state `t` arrives
    fn arrives(&self, q: usize, e: usize, t: u32) -> bool {
        all_hold(&[
            &self.on_state(&self.state_lits[q], t),
            &self.on_reached(q, e),
        ])
    }

    /// Literals `lits` read on state `s`
    fn on_state<'l>(
        &'l self,
        lits: &'l [Literal],
        s: u32,
    ) -> Lits<'l, impl Fn(usize) -> Option<bool> + 'l, impl Fn(usize) -> bool + 'l> {
        Lits {
            lits,
            tested: move |a| self.g.tested_bit(s, a),
            read: move |a| self.g.state_bit(s, a),
        }
    }

    /// Node `q`'s literals over the tableau atoms read on the state edge `e` reached
    fn on_reached(
        &self,
        q: usize,
        e: usize,
    ) -> Lits<'_, impl Fn(usize) -> Option<bool> + '_, impl Fn(usize) -> bool + '_> {
        Lits {
            lits: &self.reached_lits[q],
            tested: move |a| self.g.tested_reached_bit(e, a),
            read: move |a| self.g.reached_bit(e, a),
        }
    }

    /// Whether node `q`'s literals over the tableau atoms hold on the state edge `e` reached,
    /// with [`all_hold`]'s rule for an atom the step never tested
    fn reached_ok(&self, q: usize, e: usize) -> bool {
        all_hold(&[&self.on_reached(q, e)])
    }

    /// Whether edge `e` from `s` reaches the pair (t, q2) and is the edge the product keeps
    /// to it
    fn edge_ok(&self, s: u32, e: usize, t: u32, q2: usize) -> bool {
        let g = self.g;
        !g.view
            || Parallel::view(self.tableau, s, t).keeps(
                &g.dst,
                g.edges(s).start,
                e,
                self.arrives(q2, e, t),
                |f| self.reached_ok(q2, f),
            )
    }

    fn step_ok(&self, q: usize, e: usize) -> bool {
        self.step_lits[q]
            .iter()
            .all(|&l| l.holds(|a| self.g.step_bit(e, a as usize)))
    }

    /// The node of the pair (t, q2), which the product holds
    fn id(&self, t: u32, q2: usize) -> u32 {
        self.held(t, q2).expect("a pair the product holds")
    }

    /// The node of the pair (t, q2), or None when the product does not hold it
    fn held(&self, t: u32, q2: usize) -> Option<u32> {
        Pairs::row(&self.mask, self.kw, t as usize).held(self.base[t as usize], q2)
    }

    /// The first edge of state `s` whose step literals node `q` has hold
    fn first(&self, s: u32, q: usize) -> Cur {
        Cur::first(self.g.edges(s), |&e| self.step_ok(q, e))
    }

    /// The next product edge out of the node (s, q) from `c`: its target, the graph edge it
    /// follows and the target's state
    fn next(&self, s: u32, q: usize, c: &mut Cur) -> Option<(u32, usize, u32)> {
        let end = self.g.edges(s).end;
        while let Some((e, q2)) = c.next(end, &self.nodes[q].succ, |e| self.step_ok(q, e)) {
            let t = self.g.dst[e];
            if let Some(w) = self.held(t, q2)
                && self.edge_ok(s, e, t, q2)
            {
                return Some((w, e, t));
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

    /// Fallible variant of [`Product::each`] for budgeted graph traversals.
    fn try_each(&self, v: u32, mut f: impl FnMut(u32, usize, u32) -> R<()>) -> R<()> {
        let (s, q) = (self.st[v as usize], self.q[v as usize] as usize);
        let mut c = self.first(s, q);
        while let Some((w, e, t)) = self.next(s, q, &mut c) {
            f(w, e, t)?;
        }
        Ok(())
    }

    /// The initial pairs' nodes, in the order of the initial states, then of the tableau
    fn inits(&self, gate: &Gate) -> R<BudgetedVec<u32>> {
        let mut out: BudgetedVec<u32> = BudgetedVec::new();
        for &s in &self.g.init {
            for (q, node) in self.nodes.iter().enumerate() {
                if node.init && self.state_ok(q, s) {
                    out.push(self.id(s, q), Some(gate), || {
                        format!("the liveness initial pairs of {} states", self.g.init.len())
                    })?;
                }
            }
        }
        Ok(out)
    }
}

/// Literals with how their atoms read: `tested` gives each atom TLC evaluated and `read` every
/// atom, noting one never tested so the check refuses
struct Lits<'l, T, F> {
    lits: &'l [Literal],
    tested: T,
    read: F,
}

/// One slice of a node's literals, as [`all_hold`] reads it
trait LitSlice {
    /// Whether TLC tested any literal of the slice false
    fn tested_false(&self) -> bool;
    /// Whether every literal holds, reading an untested atom as [`Lits::read`] does
    fn reads_true(&self) -> bool;
}

impl<T: Fn(usize) -> Option<bool>, F: Fn(usize) -> bool> LitSlice for Lits<'_, T, F> {
    fn tested_false(&self) -> bool {
        self.lits
            .iter()
            .any(|l| (self.tested)(l.atom() as usize).is_some_and(|b| b != l.positive()))
    }

    fn reads_true(&self) -> bool {
        self.lits
            .iter()
            .all(|&l| l.holds(|a| (self.read)(a as usize)))
    }
}

/// Whether every literal of `slices` holds: one tested false in any slice decides before one
/// never tested in any other is read, whose read refuses the check where it could decide
fn all_hold(slices: &[&dyn LitSlice]) -> bool {
    !slices.iter().any(|s| s.tested_false()) && slices.iter().all(|s| s.reads_true())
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
    let kw = Pairs::width(k);
    let contains = |a: u32| g.plan.tableau_atoms.contains(&(a as usize));
    let split = |site| -> Vec<Vec<Literal>> {
        nodes
            .iter()
            .map(|node| {
                node.lits
                    .iter()
                    .copied()
                    .map(Literal::decode)
                    .filter(|l| l.site(g.dw > 0, contains) == site)
                    .collect()
            })
            .collect()
    };
    let gate = &clock.m.memory;
    let mut mask = BudgetedVec::new();
    mask.resize(n * kw, 0u64, Some(gate), || {
        format!("the liveness product of {n} states and {k} tableau nodes")
    })?;
    let mut p = Product {
        g,
        nodes,
        state_lits: split(Site::State),
        reached_lits: split(Site::Reached),
        step_lits: split(Site::Step),
        tableau: nodes.iter().any(|node| {
            node.lits
                .iter()
                .any(|&l| Literal::decode(l).tableau(contains))
        }),
        kw,
        mask,
        base: BudgetedVec::new(),
        st: BudgetedVec::new(),
        q: BudgetedVec::new(),
    };

    // a breadth-first search over the pairs, each marked in its state's mask as reached
    let mut queue: BudgetedDeque<(u32, usize)> = BudgetedDeque::new();
    for &s in &g.init {
        for (q, node) in nodes.iter().enumerate() {
            if node.init && p.state_ok(q, s) && Pairs::insert(&mut p.mask, kw, s, q) {
                queue.push_back((s, q), Some(&clock.m.memory), || {
                    format!("the liveness product BFS queue of {n} states")
                })?;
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
                if !Pairs::row(&p.mask, kw, t as usize).contains(q2)
                    && (if g.view {
                        p.edge_ok(s, e, t, q2)
                    } else {
                        p.state_ok(q2, t)
                    })
                {
                    Pairs::insert(&mut p.mask, kw, t, q2);
                    queue.push_back((t, q2), Some(&clock.m.memory), || {
                        format!("the liveness product BFS queue of {n} states")
                    })?;
                }
            }
        }
    }
    drop(queue);

    let gate = &clock.m.memory;
    let mut base = BudgetedVec::new();
    base.resize(n + 1, 0u32, Some(gate), || {
        format!("the liveness product of {n} states and {k} tableau nodes")
    })?;
    let mut m = 0u64;
    for (s, b) in base.iter_mut().enumerate().take(n) {
        *b = m as u32;
        m += Pairs::row(&p.mask, kw, s).count();
        if m >= MAX_NODES {
            return Err(Fault::unsupported(format!(
                "the liveness product of {n} states and {k} tableau nodes has over {MAX_NODES} nodes"
            )));
        }
    }
    base[n] = m as u32;
    let mut st = BudgetedVec::with_capacity(m as usize, Some(gate), || {
        format!("the liveness product of {m} nodes")
    })?;
    let mut qa = BudgetedVec::with_capacity(m as usize, Some(gate), || {
        format!("the liveness product of {m} nodes")
    })?;
    for s in 0..n {
        for q in Pairs::row(&p.mask, kw, s).nodes() {
            st.push_within_capacity(s as u32);
            qa.push_within_capacity(q as u16);
        }
    }
    (p.base, p.st, p.q) = (base, st, qa);
    Ok(p)
}

/// Refuses a product TLC would expand otherwise under a VIEW. TLC records a pair (view,
/// tableau node) as a step reaches it, and expands it when it explores the view, from the
/// state the view stands for; a pair first reached once its view is explored it expands at
/// once, from the state the step reached, its successors and atoms that state's. The product
/// takes every pair's from the view's state, so a pair a one-worker search reaches only after
/// its view, through a step to another state of the view, is refused. A pair counts as
/// reached in time where a pair reached in time steps to it from a view explored before its
/// own, as a one-worker search explores views in id order; one only a late pair steps to
/// counts as late, which may refuse a product TLC expands as this one does, never pass one it
/// does not
fn late_pairs_reach_their_views(p: &Product, clock: &mut Clock) -> R<bool> {
    let g = p.g;
    let kw = p.kw;
    let gate = &clock.m.memory;
    let mut timely: BudgetedVec<u64> = BudgetedVec::new();
    timely.resize(g.states.len() * kw, 0u64, Some(gate), || {
        format!(
            "the liveness VIEW timeliness mask of {} states",
            g.states.len()
        )
    })?;
    let mut queue: BudgetedDeque<u32> = BudgetedDeque::new();
    for v in p.inits(gate)? {
        let (s, q) = (p.st[v as usize], p.q[v as usize]);
        Pairs::insert(&mut timely, kw, s, usize::from(q));
        queue.push_back(v, Some(gate), || {
            format!(
                "the liveness VIEW timeliness queue of {} states",
                g.states.len()
            )
        })?;
    }
    let mut next: BudgetedVec<(u32, usize)> = BudgetedVec::new();
    while let Some(v) = queue.pop_front() {
        clock.tick()?;
        let s = p.st[v as usize];
        next.clear();
        p.try_each(v, |w, _, t| {
            let q = usize::from(p.q[w as usize]);
            if Pairs::row(&timely, kw, t as usize).timely_successor(s, t, q) {
                next.push((w, q), Some(gate), || {
                    format!(
                        "the liveness VIEW timeliness queue of {} states",
                        g.states.len()
                    )
                })?;
            }
            Ok(())
        })?;
        for &(w, q) in &next {
            if Pairs::insert(&mut timely, kw, p.st[w as usize], q) {
                queue.push_back(w, Some(gate), || {
                    format!(
                        "the liveness VIEW timeliness queue of {} states",
                        g.states.len()
                    )
                })?;
            }
        }
    }
    for v in 0..p.len() {
        clock.tick()?;
        let (s, q) = (p.st[v], p.q[v] as usize);
        // every arriving edge, not only the one the product keeps, so an earlier edge to the
        // view's own state cannot hide a parallel step to another state of it TLC may keep
        for e in g.edges(s) {
            if !p.step_ok(q, e) {
                continue;
            }
            let t = g.dst[e];
            for &q2 in &p.nodes[q].succ {
                if p.held(t, q2).is_some()
                    && p.arrives(q2, e, t)
                    && !Pairs::row(&timely, kw, t as usize).expandable(q2, || g.reaches_own(e))
                {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// Whether, under a VIEW, no state has two steps to the same (view, tableau node) that
/// disagree on the step atoms the check reads (the tableau's step literals or the
/// SPECIFICATION's fairness). TLC keeps only one of those edges, chosen by its fingerprint
/// order rather than Next's, for every target when the check uses a tableau, and for a view
/// explored already (`t < s`) without one, so TLC's own verdict can flip with `-fp`
fn view_edges_agree(p: &Product, fair: &[Fair]) -> bool {
    let g = p.g;
    for v in 0..p.len() {
        let (s, q) = (p.st[v], p.q[v] as usize);
        for (policy, t, edges) in competing(&g.dst, g.edges(s), s, p.tableau) {
            for &q2 in &p.nodes[q].succ {
                if !policy.agrees(
                    edges.clone(),
                    |&e| p.arrives(q2, e, t),
                    |e| p.step_ok(q, e),
                    |e, f| {
                        fair.iter()
                            .all(|rule| g.step_bit(e, rule.step) == g.step_bit(f, rule.step))
                    },
                ) {
                    return false;
                }
            }
        }
    }
    true
}

/// The components' search: Pearce's index per node, its root bit, each node's label and the
/// nodes of fair accepting components. A pass searches the nodes whose label is its own; a
/// component with a cycle takes a label of its own, and one that strong fairness prunes goes
/// on `work` without the pruned nodes, for a pass of its own. Under `Order::First` (VIEW) the
/// search stops at the first fair accepting component in Tarjan's completion order, as TLC's
/// does, searching a pruned component at once
struct Scc {
    label: BudgetedVec<u32>,
    rindex: BudgetedVec<u32>,
    root: BudgetedVec<bool>,
    found: BudgetedVec<bool>,
    next_label: u32,
    found_any: bool,
    order: Order,
    /// When collecting, the distinct graph states of each fair accepting component found
    comps: Option<BudgetedVec<Vec<u32>>>,
}

/// A frame of the components' search: the node, where it is in its successors, and whether
/// it steps to itself
struct Frame {
    v: u32,
    cur: Cur,
    looped: bool,
}

impl Scc {
    fn new(n: usize, order: Order, gate: &Gate) -> R<Self> {
        let mut label = BudgetedVec::new();
        let mut rindex = BudgetedVec::new();
        let mut root = BudgetedVec::new();
        let mut found = BudgetedVec::new();
        let why = || format!("the liveness SCC tables of {n} product nodes");
        label.resize(n, 0, Some(gate), why)?;
        rindex.resize(n, 0, Some(gate), why)?;
        root.resize(n, false, Some(gate), why)?;
        found.resize(n, false, Some(gate), why)?;
        Ok(Scc {
            label,
            rindex,
            root,
            found,
            next_label: 1,
            found_any: false,
            order,
            comps: (order == Order::All).then(BudgetedVec::new),
        })
    }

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

    fn done(&self) -> bool {
        self.order.done(self.found_any)
    }

    /// One pass over the nodes labeled `lbl`, starting from each of `roots` not yet reached
    fn pass(
        &mut self,
        p: &Product,
        roots: &[u32],
        lbl: u32,
        rules: &Rules,
        work: &mut BudgetedVec<u32>,
        clock: &mut Clock,
    ) -> R<()> {
        let gate = &clock.m.memory;
        let n = p.len();
        let mut frames: BudgetedVec<Frame> = BudgetedVec::new();
        let mut stack: BudgetedVec<u32> = BudgetedVec::new();
        let mut members: BudgetedVec<u32> = BudgetedVec::new();
        // indices count up from 1 and component numbers down from u32::MAX, so a finished
        // node's number is above any index in use
        let mut index = 1u32;
        let mut comp = u32::MAX;
        for &r in roots {
            if self.done() {
                return Ok(());
            }
            if self.rindex[r as usize] != 0 {
                continue;
            }
            self.begin(p, r, &mut index, &mut frames, gate)?;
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
                        self.begin(p, w, &mut index, &mut frames, gate)?;
                    }
                    Some(w) => self.finish_edge(v, w),
                    None => {
                        let looped = frames.pop().is_some_and(|f| f.looped);
                        if self.root[v as usize] {
                            // v is its component's root: the component is v and the nodes
                            // above it on the stack
                            index -= 1;
                            members.clear();
                            members.push(v, Some(gate), || {
                                format!("the liveness SCC members of {n} product nodes")
                            })?;
                            while let Some(&w) = stack.last() {
                                if self.rindex[v as usize] > self.rindex[w as usize] {
                                    break;
                                }
                                stack.pop();
                                self.rindex[w as usize] = comp;
                                index -= 1;
                                members.push(w, Some(gate), || {
                                    format!("the liveness SCC members of {n} product nodes")
                                })?;
                            }
                            self.rindex[v as usize] = comp;
                            comp -= 1;
                            self.component(p, &members, looped, rules, work, clock)?;
                            if self.done() {
                                return Ok(());
                            }
                        } else {
                            stack.push(v, Some(gate), || {
                                format!("the liveness SCC stack of {n} product nodes")
                            })?;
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

    fn begin(
        &mut self,
        p: &Product,
        v: u32,
        index: &mut u32,
        frames: &mut BudgetedVec<Frame>,
        gate: &Gate,
    ) -> R<()> {
        self.rindex[v as usize] = *index;
        *index += 1;
        self.root[v as usize] = true;
        let cur = p.first(p.st[v as usize], p.q[v as usize] as usize);
        let n = p.len();
        frames.push(
            Frame {
                v,
                cur,
                looped: false,
            },
            Some(gate),
            || format!("the liveness SCC DFS stack of {n} product nodes"),
        )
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
        work: &mut BudgetedVec<u32>,
        clock: &mut Clock,
    ) -> R<()> {
        let Some(mut states) = rules.component(members.len(), looped) else {
            return Ok(());
        };
        let cl = self.fresh_label()?;
        for &u in members {
            self.label[u as usize] = cl;
        }
        for &u in members {
            states.visit(p.q[u as usize] as usize, |a| {
                p.g.state_bit(p.st[u as usize], a)
            });
        }
        let Some(mut actions) = states.actions() else {
            return Ok(());
        };
        for &u in members {
            if !actions.pending() {
                break;
            }
            p.each(u, |w, e, _| {
                if actions.pending() && self.label[w as usize] == cl {
                    actions.credit(|a| p.g.step_bit(e, a));
                }
            });
        }
        let prune = match actions.judge() {
            Judgment::Reject => return Ok(()),
            Judgment::Prune(prune) => prune,
            Judgment::Accept => {
                self.found_any = true;
                for &u in members {
                    self.found[u as usize] = true;
                }
                if let Some(comps) = self.comps.as_mut() {
                    let gate = &clock.m.memory;
                    let n = p.len();
                    let mut st: BudgetedVec<u32> =
                        BudgetedVec::with_capacity(members.len(), Some(gate), || {
                            format!("the liveness accepting components of {n} product nodes")
                        })?;
                    for &u in members {
                        st.push_within_capacity(p.st[u as usize]);
                    }
                    st.sort_unstable();
                    st.dedup_by_key(|s| *s);
                    comps.push(st.into_inner(), Some(gate), || {
                        format!("the liveness accepting components of {n} product nodes")
                    })?;
                }
                return Ok(());
            }
        };

        // strong fairness holds on a cycle that avoids the states where its action is
        // enabled, so what remains without them is searched again; under `Order::First` (VIEW)
        // at once, before the components upstream of it, as TLC does
        let gate = &clock.m.memory;
        let n = p.len();
        let mut rest: BudgetedVec<u32> = BudgetedVec::new();
        for &u in members {
            if prune.retains(|en| p.g.state_bit(p.st[u as usize], en)) {
                rest.push(u, Some(gate), || {
                    format!("the liveness SCC pruned nodes of {n} product nodes")
                })?;
            }
        }
        if self.order == Order::First {
            let lbl = self.fresh_label()?;
            for &u in &rest {
                self.label[u as usize] = lbl;
                self.rindex[u as usize] = 0;
            }
            if !rest.is_empty() {
                self.pass(p, &rest, lbl, rules, work, clock)?;
            }
            return Ok(());
        }
        if !rest.is_empty() {
            work.extend_from_slice(&rest, Some(gate), || {
                format!("the liveness SCC work queue of {n} product nodes")
            })?;
            work.push(rest.len() as u32, Some(gate), || {
                format!("the liveness SCC work queue of {n} product nodes")
            })?;
        }
        Ok(())
    }
}

/// Searches the product's components from its initial pairs `inits`, marking the nodes of
/// fair accepting ones in `found`: under `Order::First` (VIEW) it stops at the first in
/// Tarjan's completion order, as TLC does, and under `Order::All` it records every one's graph
/// states in `comps`
fn search(p: &Product, rules: &Rules, inits: &[u32], order: Order, clock: &mut Clock) -> R<Scc> {
    let n = p.len();
    let gate = &clock.m.memory;
    let mut scc = Scc::new(n, order, gate)?;
    // the first pass searches every node, all labeled 0, from the initial pairs on, so the
    // order components complete in is TLC's under a VIEW; each later one, a component strong
    // fairness pruned: its nodes, then their count, on `work`
    let mut work: BudgetedVec<u32> = BudgetedVec::new();
    let roots_cap = if p.g.view { inits.len() + n } else { n };
    let mut roots: BudgetedVec<u32> = BudgetedVec::with_capacity(roots_cap, Some(gate), || {
        format!("the liveness SCC roots of {n} product nodes")
    })?;
    if p.g.view {
        for &v in inits {
            roots.push_within_capacity(v);
        }
    }
    for v in 0..n as u32 {
        roots.push_within_capacity(v);
    }
    scc.pass(p, &roots, 0, rules, &mut work, clock)?;
    drop(roots);
    while let Some(len) = work.pop() {
        let lbl = scc.fresh_label()?;
        let mut set: BudgetedVec<u32> =
            BudgetedVec::with_capacity(len as usize, Some(gate), || {
                format!("the liveness SCC pruned set of {len} nodes")
            })?;
        for _ in 0..len {
            let v = work
                .pop()
                .expect("a pruned component's nodes are under its count");
            scc.label[v as usize] = lbl;
            scc.rindex[v as usize] = 0;
            set.push_within_capacity(v);
        }
        scc.pass(p, &set, lbl, rules, &mut work, clock)?;
    }
    Ok(scc)
}

/// What a check found
pub(super) struct Outcome {
    /// The graph states of a counterexample's stem and cycle
    pub stem: Vec<u32>,
    pub cycle: Vec<u32>,
    /// Under a VIEW, the distinct graph states of the selected accepting component
    pub comp_states: Vec<u32>,
    /// Under a VIEW, the distinct graph states of every fair accepting component, the
    /// selected one among them: which one TLC selects depends on its fingerprint order, so
    /// each must replay as TLC replays it
    pub accepting: Vec<Vec<u32>>,
    /// Under a VIEW, every shortest stem into the selected component
    pub stems: Stems,
}

/// The product edges on a shortest stem, in behavior steps as `zero_one` counts them, from an
/// initial pair to a node of the selected fair accepting component. Which one TLC's trace
/// recovery takes depends on its fingerprint order, as its breadth-first search for a path to
/// the cycle takes successors in that order, so each must replay as TLC replays it
#[derive(Default)]
pub(super) struct Stems {
    /// The initial pairs that start one: (node, state)
    pub roots: Vec<(u32, u32)>,
    /// Their edges, (from node, from state, to node, to state), by from node
    pub edges: Vec<(u32, u32, u32, u32)>,
    /// The component's nodes, ascending
    pub targets: Vec<u32>,
}

/// The refusal of a liveness check under a VIEW that TLC decides otherwise, in the compiled
/// pipeline's words
pub(super) fn view_refusal(why: impl std::fmt::Display) -> Fault {
    Fault::unsupported(format!("liveness under the cfg's VIEW{why}"))
}

/// Searches one check's product for a fair accepting cycle; returns the lasso's stem and
/// cycle as graph states when there is one, and under a VIEW what its replay is checked
/// against. A search that read a state atom the run never evaluated refuses
pub(super) fn check(
    m: &Machine<'_>,
    g: &Recorder<'_>,
    property: &str,
    t: &Tableau,
    fair: &[Fair],
) -> R<Option<Outcome>> {
    g.take_untested()?;
    let out = search_product(m, g, property, t, fair);
    g.take_untested()?;
    out
}

fn search_product(
    m: &Machine<'_>,
    g: &Recorder<'_>,
    property: &str,
    t: &Tableau,
    fair: &[Fair],
) -> R<Option<Outcome>> {
    let mut clock = Clock { m, ticks: 0 };
    let p = build(g, &t.nodes, &mut clock)?;
    if g.view {
        if p.tableau && !late_pairs_reach_their_views(&p, &mut clock)? {
            return Err(view_refusal(format!(
                " is not supported here: a step reaches a view the search has explored at a state other than the one the view stands for: TLC expands {property}'s tableau there from that state, which the graph of views does not hold"
            )));
        }
        if !view_edges_agree(&p, fair) {
            return Err(view_refusal(format!(
                " is not supported here: two steps from one state reach the same view with different action atoms, where TLC's verdict depends on which edge it keeps while checking {property}"
            )));
        }
    }
    let n = p.len();
    if n == 0 {
        return Ok(None);
    }
    let rules = Rules::new(
        t.nodes.len(),
        t.accept.iter().map(|set| set.iter().copied()),
        fair.iter().copied(),
    );
    let inits = p.inits(&clock.m.memory)?;
    let scc = search(&p, &rules, &inits, Order::First, &mut clock)?;
    if !scc.found_any {
        return Ok(None);
    }

    // the shortest stem into the first accepting component the search completed, TLC's
    // when it is the only fair one
    let Scc {
        label,
        mut rindex,
        found,
        ..
    } = scc;
    let (parent, start) = zero_one(&p, &inits, &found, &mut clock)?;
    let start = start.expect("an initial pair reaches every node of the product");
    let mut stem = path_back(&parent, start, &clock.m.memory)?;
    // the cycle starts at `start`
    stem.pop();
    let mut stem_states: BudgetedVec<u32> =
        BudgetedVec::with_capacity(stem.len(), Some(&clock.m.memory), || {
            "a liveness counterexample stem".to_string()
        })?;
    for &v in &stem {
        stem_states.push_within_capacity(p.st[v as usize]);
    }
    let stem = stem_states.into_inner();

    // the component's nodes in order, each with its place among them in `rindex`
    let cl = label[start as usize];
    let mut comp: BudgetedVec<u32> = BudgetedVec::new();
    for v in 0..n {
        if label[v] == cl {
            rindex[v] = comp.len() as u32;
            comp.push(v as u32, Some(&clock.m.memory), || {
                format!("the liveness accepting component of {n} product nodes")
            })?;
        }
    }
    let k = Comp {
        label: &label,
        cl,
        nodes: &comp,
        local: &rindex,
    };
    let cycle = lasso(&p, &k, &rules, start, &mut clock)?;
    let mut out = Outcome {
        stem,
        cycle,
        comp_states: Vec::new(),
        accepting: Vec::new(),
        stems: Stems::default(),
    };
    if g.view {
        out.stems = stems_into(&p, &inits, &found, &mut clock)?;
        let mut comp_states: BudgetedVec<u32> =
            BudgetedVec::with_capacity(comp.len(), Some(&clock.m.memory), || {
                format!("the liveness component states of {} nodes", comp.len())
            })?;
        for &v in &comp {
            comp_states.push_within_capacity(p.st[v as usize]);
        }
        comp_states.sort_unstable();
        comp_states.dedup_by_key(|s| *s);
        out.comp_states = comp_states.into_inner();
        // the search stopped at the first component; another finds them all, each of which
        // TLC may select, so each must replay
        let all = search(&p, &rules, &inits, Order::All, &mut clock)?;
        out.accepting = all.comps.map(BudgetedVec::into_inner).unwrap_or_default();
    }
    Ok(Some(out))
}

/// Every shortest stem from the initial pairs `inits` into the nodes `found`, by behavior
/// steps as `zero_one` counts them. A breadth-first search gives each node its distance; an
/// edge is on a shortest stem when it adds exactly its cost and leads, by such edges, to a
/// node of `found` no farther than the farthest
fn stems_into(p: &Product, inits: &[u32], found: &[bool], clock: &mut Clock) -> R<Stems> {
    let n = p.len();
    let gate = &clock.m.memory;
    let why = || format!("the liveness shortest stems of {n} product nodes");
    let mut targets: BudgetedVec<u32> = BudgetedVec::new();
    for v in 0..n as u32 {
        if found[v as usize] {
            targets.push(v, Some(gate), why)?;
        }
    }
    // distances plus 1, 0 for not yet reached, and the nodes settled, by distance
    let mut dist: BudgetedVec<u32> = BudgetedVec::new();
    let mut settled: BudgetedVec<bool> = BudgetedVec::new();
    dist.resize(n, 0u32, Some(gate), why)?;
    settled.resize(n, false, Some(gate), why)?;
    let mut seq: BudgetedVec<u32> = BudgetedVec::new();
    let mut queue: BudgetedDeque<u32> = BudgetedDeque::new();
    for &s in inits {
        dist[s as usize] = 1;
        queue.push_back(s, Some(gate), why)?;
    }
    let mut limit = StemLimit::new(targets.len());
    while let Some(v) = queue.pop_front() {
        clock.tick()?;
        if settled[v as usize] {
            continue;
        }
        let dv = dist[v as usize];
        // past the farthest target no node is on a shortest stem to one
        if limit.past(dv) {
            break;
        }
        settled[v as usize] = true;
        seq.push(v, Some(gate), why)?;
        if found[v as usize] {
            limit.settle(dv);
        }
        let sv = p.st[v as usize];
        p.try_each(v, |w, _, t| {
            let c = cost(sv, t);
            let d = dv + c;
            if improves(dist[w as usize], d) {
                dist[w as usize] = d;
                if c == 0 {
                    queue.push_front(w, Some(gate), why)?;
                } else {
                    queue.push_back(w, Some(gate), why)?;
                }
            }
            Ok(())
        })?;
    }
    drop(queue);
    let tight = |v: u32, w: u32, t: u32| {
        settled[w as usize] && tight(dist[v as usize], dist[w as usize], p.st[v as usize], t)
    };
    // the nodes on a shortest stem, marked from the farthest back: a group of one distance
    // is passed over again until no stuttering edge inside it marks another
    let mut on: BudgetedVec<bool> = BudgetedVec::new();
    on.resize(n, false, Some(gate), why)?;
    let mut hi = seq.len();
    while hi > 0 {
        let d = dist[seq[hi - 1] as usize];
        let mut lo = hi;
        while lo > 0 && dist[seq[lo - 1] as usize] == d {
            lo -= 1;
        }
        loop {
            let mut changed = false;
            for &v in seq[lo..hi].iter().rev() {
                clock.tick()?;
                if on[v as usize] {
                    continue;
                }
                let mut hit = found[v as usize];
                if !hit {
                    p.each(v, |w, _, t| hit |= tight(v, w, t) && on[w as usize]);
                }
                if hit {
                    on[v as usize] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        hi = lo;
    }
    let mut roots: BudgetedVec<(u32, u32)> = BudgetedVec::new();
    for &v in inits {
        if on[v as usize] {
            roots.push((v, p.st[v as usize]), Some(gate), why)?;
        }
    }
    let mut edges: BudgetedVec<(u32, u32, u32, u32)> = BudgetedVec::new();
    for &v in &seq {
        if !on[v as usize] {
            continue;
        }
        let sv = p.st[v as usize];
        p.try_each(v, |w, _, t| {
            // a node's edge to itself replays nothing
            if w != v && tight(v, w, t) && on[w as usize] {
                edges.push((v, sv, w, t), Some(gate), why)?;
            }
            Ok(())
        })?;
    }
    edges.sort_unstable();
    edges.dedup_by_key(|e| *e);
    Ok(Stems {
        roots: roots.into_inner(),
        edges: edges.into_inner(),
        targets: targets.into_inner(),
    })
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

/// Breadth-first search from `sources` through product edges, counting behavior steps
/// (`cost`), until a node of a fair accepting component (`found`) is settled: each node's
/// predecessor plus 1 (0 for none) and that node. Nodes are settled in order of distance
fn zero_one(
    p: &Product,
    sources: &[u32],
    found: &[bool],
    clock: &mut Clock,
) -> R<(BudgetedVec<u32>, Option<u32>)> {
    let n = p.len();
    let gate = &clock.m.memory;
    let why = || format!("the liveness stem search of {n} product nodes");
    // distances plus 1, 0 for not yet reached
    let mut dist: BudgetedVec<u32> = BudgetedVec::new();
    let mut parent: BudgetedVec<u32> = BudgetedVec::new();
    let mut settled: BudgetedVec<bool> = BudgetedVec::new();
    dist.resize(n, 0u32, Some(gate), why)?;
    parent.resize(n, 0u32, Some(gate), why)?;
    settled.resize(n, false, Some(gate), why)?;
    let mut queue: BudgetedDeque<u32> = BudgetedDeque::new();
    for &s in sources {
        dist[s as usize] = 1;
        queue.push_back(s, Some(gate), why)?;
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
        p.try_each(v, |w, _, t| {
            let c = cost(sv, t);
            let d = dv + c;
            if improves(dist[w as usize], d) {
                dist[w as usize] = d;
                parent[w as usize] = v + 1;
                if c == 0 {
                    queue.push_front(w, Some(gate), why)?;
                } else {
                    queue.push_back(w, Some(gate), why)?;
                }
            }
            Ok(())
        })?;
    }
    Ok((parent, None))
}

/// The nodes on the recorded path to `v`, from where the search began through `v`, with
/// `parent` holding each node's predecessor plus 1 (0 for none)
fn path_back(parent: &[u32], mut v: u32, gate: &Gate) -> R<BudgetedVec<u32>> {
    let why = || "a liveness counterexample path".to_string();
    let mut path: BudgetedVec<u32> = BudgetedVec::new();
    path.push(v, Some(gate), why)?;
    while parent[v as usize] != 0 {
        v = parent[v as usize] - 1;
        path.push(v, Some(gate), why)?;
    }
    path.reverse();
    Ok(path)
}

/// The graph states of a lasso through component `k` entered at `start`: the cycle from there
/// through a node of every acceptance set and a witness of every fairness constraint, its last
/// state stepping back to its first. Each hop is a shortest one, and the last need is the one
/// that makes the way out to it and back to `start` shortest
fn lasso(p: &Product, k: &Comp, rules: &Rules, start: u32, clock: &mut Clock) -> R<Vec<u32>> {
    let mut cycle = rules.cycle(|step| {
        k.nodes.iter().any(|&v| {
            let mut taken = false;
            p.each(v, |w, e, _| taken |= k.inside(w) && p.g.step_bit(e, step));
            taken
        })
    });
    let visit = |cycle: &mut Cycle, edge: Option<usize>, v: u32| {
        cycle.visit(
            v,
            p.q[v as usize] as usize,
            |a| p.g.state_bit(p.st[v as usize], a),
            edge.map(|e| move |a| p.g.step_bit(e, a)),
        );
    };
    let back = steps_to(p, k, start, clock)?;
    let gate = &clock.m.memory;
    let why = || "a liveness counterexample lasso".to_string();
    let mut walk: BudgetedVec<u32> = BudgetedVec::new();
    walk.push(start, Some(gate), why)?;
    visit(&mut cycle, None, start);
    while let Some((need, closing)) = cycle.target(&back).map_err(Fault::unsupported)? {
        let from = *walk.last().expect("the walk starts at start");
        let seg = seek(p, k, from, &need, closing, clock)?;
        for &(v, e) in &seg {
            visit(&mut cycle, Some(e), v);
            walk.push(v, Some(gate), why)?;
        }
    }
    for (need, closing) in Cycle::close(start, walk.len() > 1, &back) {
        let from = *walk.last().expect("a nonempty walk");
        let seg = seek(p, k, from, &need, closing, clock)?;
        for &(v, _) in &seg {
            walk.push(v, Some(gate), why)?;
        }
    }
    // the walk ends where it began, which the cycle's last step returns to
    walk.pop();
    let mut states: BudgetedVec<u32> = BudgetedVec::with_capacity(walk.len(), Some(gate), why)?;
    for &v in &walk {
        states.push_within_capacity(p.st[v as usize]);
    }
    Ok(states.into_inner())
}

/// Behavior steps plus 1 from each node of component `k`, by its place, to `to`, through the
/// component's edges
fn steps_to(p: &Product, k: &Comp, to: u32, clock: &mut Clock) -> R<BudgetedVec<u32>> {
    let len = k.nodes.len();
    let gate = &clock.m.memory;
    let why = || format!("the liveness lasso reverse graph of {len} component nodes");
    // the component's edges reversed, by target. `off[w]` counts up to the end of w's
    // sources, then back down to their start as they are filled, so `off[w + 1]` is their end
    let mut off: BudgetedVec<usize> = BudgetedVec::new();
    off.resize(len + 1, 0usize, Some(gate), why)?;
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
    let mut src: BudgetedVec<u32> = BudgetedVec::new();
    src.resize(off[len], 0u32, Some(gate), why)?;
    for &v in k.nodes {
        p.each(v, |w, _, _| {
            if k.inside(w) {
                let at = k.at(w);
                off[at] -= 1;
                src[off[at]] = v;
            }
        });
    }

    let mut dist: BudgetedVec<u32> = BudgetedVec::new();
    let mut settled: BudgetedVec<bool> = BudgetedVec::new();
    dist.resize(len, 0u32, Some(gate), why)?;
    settled.resize(len, false, Some(gate), why)?;
    dist[k.at(to)] = 1;
    let mut queue: BudgetedDeque<u32> = BudgetedDeque::new();
    queue.push_back(to, Some(gate), why)?;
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
            if improves(dist[vl], d) {
                dist[vl] = d;
                if c == 0 {
                    queue.push_front(v, Some(gate), why)?;
                } else {
                    queue.push_back(v, Some(gate), why)?;
                }
            }
        }
    }
    Ok(dist)
}

/// From `from` inside component `k`, the fewest behavior steps to a node meeting `need` or
/// across an edge meeting it; with `back`, the steps plus 1 from each node to where the cycle
/// closes (`steps_to`), the end that makes the way there and back shortest. Returns each
/// `(node, edge)` stepped to, in order, with the exact graph edge index chosen for each hop
fn seek(
    p: &Product,
    k: &Comp,
    from: u32,
    need: &Need,
    back: Option<&[u32]>,
    clock: &mut Clock,
) -> R<Vec<(u32, usize)>> {
    let rest = |v: u32| back.map_or(0, |b| b[k.at(v)].wrapping_sub(1));
    let len = k.nodes.len();
    let gate = &clock.m.memory;
    let why = || format!("the liveness lasso seek of {len} component nodes");
    // distances and predecessors plus 1 by place, 0 for none, and the graph edge into each node
    let mut dist: BudgetedVec<u32> = BudgetedVec::new();
    let mut parent: BudgetedVec<u32> = BudgetedVec::new();
    let mut parent_edge: BudgetedVec<usize> = BudgetedVec::new();
    let mut settled: BudgetedVec<bool> = BudgetedVec::new();
    dist.resize(len, 0u32, Some(gate), why)?;
    parent.resize(len, 0u32, Some(gate), why)?;
    parent_edge.resize(len, 0usize, Some(gate), why)?;
    settled.resize(len, false, Some(gate), why)?;
    dist[k.at(from)] = 1;
    let mut queue: BudgetedDeque<u32> = BudgetedDeque::new();
    queue.push_back(from, Some(gate), why)?;
    let mut best = Best::default();
    while let Some(v) = queue.pop_front() {
        clock.tick()?;
        let vl = k.at(v);
        if settled[vl] {
            continue;
        }
        settled[vl] = true;

        let dv = dist[vl] - 1;
        // nodes settle in order of distance, so nothing further can beat the best
        if best.done(dv) {
            break;
        }

        if need.node(v, p.q[v as usize] as usize, |a| {
            p.g.state_bit(p.st[v as usize], a)
        }) {
            best.offer(dv, rest(v), v, None);
        }
        let sv = p.st[v as usize];
        p.try_each(v, |w, e, t| {
            if !k.inside(w) {
                return Ok(());
            }
            let c = cost(sv, t);
            if need.edge(|a| p.g.step_bit(e, a)) {
                best.offer(dv + c, rest(w), v, Some((w, e)));
            }
            let wl = k.at(w);
            if improves(dist[wl], dv + c + 1) {
                dist[wl] = dv + c + 1;
                parent[wl] = v + 1;
                parent_edge[wl] = e;
                if c == 0 {
                    queue.push_front(w, Some(gate), why)?;
                } else {
                    queue.push_back(w, Some(gate), why)?;
                }
            }
            Ok(())
        })?;
    }
    let (mut cur, past) = best
        .finish()
        .expect("a strongly connected component reaches every need it was found to meet");
    let mut hops: BudgetedVec<(u32, usize)> = BudgetedVec::new();
    while parent[k.at(cur)] != 0 {
        let cl = k.at(cur);
        hops.push((cur, parent_edge[cl]), Some(gate), why)?;
        cur = parent[cl] - 1;
    }
    hops.reverse();
    if let Some(last) = past {
        hops.push(last, Some(gate), why)?;
    }
    Ok(hops.into_inner())
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::list::List;
    use crate::load::{LoadMode, Options, load};
    use crate::memory::MemoryLimit;
    use crate::value::Cutoff;

    /// A loaded one-variable spec for a machine the graph tests read through
    fn minimal_program(tag: &str) -> crate::load::Program {
        let dir =
            std::env::temp_dir().join(format!("warpspec-interp-prod-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create tempdir");
        let spec = dir.join("M.tla");
        let cfg = dir.join("M.cfg");
        std::fs::write(
            &spec,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        )
        .expect("write spec");
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n").expect("write cfg");
        let prog =
            load(&spec, &cfg, &Options::default(), LoadMode::Bfs).expect("load minimal spec");
        let _ = std::fs::remove_dir_all(&dir);
        prog
    }

    fn machine(prog: &crate::load::Program) -> Machine<'_> {
        let cutoff = Cutoff {
            deadline: Cell::new(None),
            cancel: None,
        };
        Machine::with_limits(
            prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            cutoff,
            MemoryLimit::default(),
            8 * 1024 * 1024,
        )
    }

    fn empty_plan<'p>() -> super::super::formula::Plan<'p> {
        super::super::formula::Plan {
            state: Vec::new(),
            step: Vec::new(),
            used_step: Vec::new(),
            fair: Vec::new(),
            checks: Vec::new(),
            tableau_props: Vec::new(),
            tableau_atoms: Vec::new(),
            source_atoms: Vec::new(),
            replay: None,
            schedule: Default::default(),
        }
    }

    /// Under a VIEW, a tableau atom the step never evaluated on the state it reached, because
    /// TLC's particle stopped at an earlier false literal, refuses the check rather than read
    /// as false, where `~a` would hold; one tested false still decides before it
    #[test]
    fn an_untested_atom_on_a_reached_state_refuses() {
        let prog = minimal_program("reached");
        let m = machine(&prog);
        // one node that needs `~a` (atom 0) and a second atom 1, looping on itself
        let tableau = |lits: Vec<u32>| Tableau {
            nodes: vec![TNode {
                init: true,
                lits,
                succ: vec![0],
            }],
            accept: Vec::new(),
            safety_sink: None,
        };
        let not_a = 0;
        let b = (1 << 2) | 1;
        // 0 -> 1 -> 1, where the step into 1 tested `a` (dbits_set) as `set` says
        let graph = |set: u64, reached: u64| {
            let mut plan = empty_plan();
            plan.tableau_atoms = vec![0, 1];
            let mut g = Recorder::new(plan, true, Vec::new());
            g.dw = 1;
            g.states = BudgetedVec::from_vec(vec![List::from(Vec::new()), List::from(Vec::new())]);
            g.init = BudgetedVec::from_vec(vec![0]);
            g.sbits = BudgetedVec::from_vec(vec![0b10, 0b10]);
            g.sbits_set = BudgetedVec::from_vec(vec![0b11, 0b11]);
            g.off = BudgetedVec::from_vec(vec![0, 1, 2]);
            g.dst = BudgetedVec::from_vec(vec![1, 1]);
            g.ebits = BudgetedVec::from_vec(vec![0, 0]);
            g.labels = BudgetedVec::from_vec(vec![None, None]);
            g.own = BudgetedVec::from_vec(vec![true, true]);
            g.dbits = BudgetedVec::from_vec(vec![reached, 0b10]);
            g.dbits_set = BudgetedVec::from_vec(vec![set, 0b11]);
            g
        };
        let lasso = |g: &Recorder<'_>, lits: Vec<u32>| {
            check(&m, g, "P", &tableau(lits), &[]).map(|o| o.map(|o| (o.stem, o.cycle)))
        };
        // every atom tested, `a` false: the lasso 0 -> 1 -> 1
        let tested = graph(0b11, 0b10);
        assert_eq!(tested.tested_reached_bit(0, 0), Some(false));
        assert_eq!(
            lasso(&tested, vec![not_a]).expect("check succeeds"),
            Some((vec![0], vec![1]))
        );
        // `a` never evaluated on the step into 1: refused, never read as false
        let untested = graph(0b10, 0b10);
        assert_eq!(untested.tested_reached_bit(0, 0), None);
        let refused = lasso(&untested, vec![not_a]);
        assert!(matches!(refused, Err(Fault::Unsupported(_))), "{refused:?}");
        assert!(untested.take_untested().is_ok());
        // `b` tested false there decides the node before the untested `a`: no lasso, no refusal
        let decided = graph(0b10, 0b00);
        assert_eq!(decided.tested_reached_bit(0, 1), Some(false));
        assert_eq!(
            lasso(&decided, vec![not_a, b]).expect("check succeeds"),
            None
        );
    }

    /// Under a VIEW, a node's literals split between the state an edge reaches and the
    /// tableau atoms the step tested there. One tested false in either slice decides the node
    /// before an untested atom in the other is read, so neither order refuses
    #[test]
    fn a_tested_false_literal_in_either_slice_decides_before_an_untested_one() {
        let prog = minimal_program("slices");
        let m = machine(&prog);
        // one node that needs `a` (atom 0, a tableau atom read on the reached state) and `~c`
        // (atom 1, read on the graph's state), looping on itself
        let a = 1;
        let not_c = 1 << 2;
        let tableau = Tableau {
            nodes: vec![TNode {
                init: true,
                lits: vec![a, not_c],
                succ: vec![0],
            }],
            accept: Vec::new(),
            safety_sink: None,
        };
        // 0 -> 1 -> 1: state 0 has `a` and not `c`, both tested; `state1` and `state1_set`
        // give `c` on state 1, and `reached`/`reached_set` give `a` on the step into it
        let graph = |state1: u64, state1_set: u64, reached: u64, reached_set: u64| {
            let mut plan = empty_plan();
            plan.tableau_atoms = vec![0];
            let mut g = Recorder::new(plan, true, Vec::new());
            g.dw = 1;
            g.states = BudgetedVec::from_vec(vec![List::from(Vec::new()), List::from(Vec::new())]);
            g.init = BudgetedVec::from_vec(vec![0]);
            g.sbits = BudgetedVec::from_vec(vec![0b01, 0b01 | state1]);
            g.sbits_set = BudgetedVec::from_vec(vec![0b11, 0b01 | state1_set]);
            g.off = BudgetedVec::from_vec(vec![0, 1, 2]);
            g.dst = BudgetedVec::from_vec(vec![1, 1]);
            g.ebits = BudgetedVec::from_vec(vec![0, 0]);
            g.labels = BudgetedVec::from_vec(vec![None, None]);
            g.own = BudgetedVec::from_vec(vec![true, true]);
            g.dbits = BudgetedVec::from_vec(vec![reached, 0b01]);
            g.dbits_set = BudgetedVec::from_vec(vec![reached_set, 0b01]);
            g
        };
        let lasso = |g: &Recorder<'_>| {
            check(&m, g, "P", &tableau, &[]).map(|o| o.map(|o| (o.stem, o.cycle)))
        };
        // every atom tested and both literals hold: the lasso 0 -> 1 -> 1
        let holds = graph(0b00, 0b10, 0b01, 0b01);
        assert_eq!(
            lasso(&holds).expect("check succeeds"),
            Some((vec![0], vec![1]))
        );
        // `c` never tested on state 1, `a` tested false on the step into it: decided, no lasso
        let reached_false = graph(0b00, 0b00, 0b00, 0b01);
        assert_eq!(reached_false.tested_bit(1, 1), None);
        assert_eq!(reached_false.tested_reached_bit(0, 0), Some(false));
        assert_eq!(lasso(&reached_false).expect("check succeeds"), None);
        // `c` tested true on state 1, so `~c` is false, with `a` never tested on the step
        let state_false = graph(0b10, 0b10, 0b00, 0b00);
        assert_eq!(state_false.tested_bit(1, 1), Some(true));
        assert_eq!(state_false.tested_reached_bit(0, 0), None);
        assert_eq!(lasso(&state_false).expect("check succeeds"), None);
        // with neither tested false, the untested `c` still refuses
        let untested = graph(0b00, 0b00, 0b01, 0b01);
        let refused = lasso(&untested);
        assert!(matches!(refused, Err(Fault::Unsupported(_))), "{refused:?}");
    }

    #[test]
    fn lasso_credits_only_the_chosen_parallel_edge() {
        let prog = minimal_program("parallel");
        let m = machine(&prog);
        let tableau = Tableau {
            nodes: vec![TNode {
                init: true,
                lits: Vec::new(),
                succ: vec![0],
            }],
            accept: Vec::new(),
            safety_sink: None,
        };
        let fair = [
            Fair {
                strong: false,
                enabled: 1,
                step: 1,
            },
            Fair {
                strong: false,
                enabled: 0,
                step: 0,
            },
        ];

        // under VIEW without a tableau, two parallel edges 0 -> 1 carry different fairness bits
        // (edge 0 meets atom 0; edge 1 meets atom 1); seeking atom 1 first must take edge 1
        // without crediting edge 0's atom 0, so the cycle takes two trips 0 -> 1
        let mut g = Recorder::new(empty_plan(), true, Vec::new());
        g.states = BudgetedVec::from_vec(vec![List::from(Vec::new()), List::from(Vec::new())]);
        g.init = BudgetedVec::from_vec(vec![0]);
        g.sbits = BudgetedVec::from_vec(vec![0b11, 0b11]);
        g.sbits_set = BudgetedVec::from_vec(vec![0b11, 0b11]);
        g.off = BudgetedVec::from_vec(vec![0, 2, 3]);
        g.dst = BudgetedVec::from_vec(vec![1, 1, 0]);
        g.ebits = BudgetedVec::from_vec(vec![0b01, 0b10, 0b00]);
        g.labels = BudgetedVec::from_vec(vec![None, None, None]);
        g.own = BudgetedVec::from_vec(vec![true, true, true]);
        let out = check(&m, &g, "P", &tableau, &fair)
            .expect("check succeeds")
            .expect("lasso found");
        assert_eq!(out.stem, Vec::<u32>::new());
        assert_eq!(out.cycle, vec![0, 1, 0, 1]);

        // parallel self-loops 0 -> 0 with distinct fairness bits likewise require one hop per edge
        let mut g_self = Recorder::new(empty_plan(), true, Vec::new());
        g_self.states = BudgetedVec::from_vec(vec![List::from(Vec::new())]);
        g_self.init = BudgetedVec::from_vec(vec![0]);
        g_self.sbits = BudgetedVec::from_vec(vec![0b11]);
        g_self.sbits_set = BudgetedVec::from_vec(vec![0b11]);
        g_self.off = BudgetedVec::from_vec(vec![0, 2]);
        g_self.dst = BudgetedVec::from_vec(vec![0, 0]);
        g_self.ebits = BudgetedVec::from_vec(vec![0b01, 0b10]);
        g_self.labels = BudgetedVec::from_vec(vec![None, None]);
        g_self.own = BudgetedVec::from_vec(vec![true, true]);
        let out_self = check(&m, &g_self, "P", &tableau, &fair)
            .expect("check succeeds")
            .expect("lasso found");
        assert_eq!(out_self.stem, Vec::<u32>::new());
        assert_eq!(out_self.cycle, vec![0, 0]);

        // the same graph with fairness's ENABLED atom 1 never evaluated on state 1, which the
        // weak fairness of atom 1's step reads there: refused, never read as false
        let mut g_untested = Recorder::new(empty_plan(), true, Vec::new());
        g_untested.states =
            BudgetedVec::from_vec(vec![List::from(Vec::new()), List::from(Vec::new())]);
        g_untested.init = BudgetedVec::from_vec(vec![0]);
        g_untested.sbits = BudgetedVec::from_vec(vec![0b11, 0b01]);
        g_untested.sbits_set = BudgetedVec::from_vec(vec![0b11, 0b01]);
        g_untested.off = BudgetedVec::from_vec(vec![0, 2, 3]);
        g_untested.dst = BudgetedVec::from_vec(vec![1, 1, 0]);
        g_untested.ebits = BudgetedVec::from_vec(vec![0b01, 0b10, 0b00]);
        g_untested.labels = BudgetedVec::from_vec(vec![None, None, None]);
        g_untested.own = BudgetedVec::from_vec(vec![true, true, true]);
        assert_eq!(g_untested.tested_bit(1, 0), Some(true));
        assert_eq!(g_untested.tested_bit(1, 1), None);
        let refused = check(&m, &g_untested, "P", &tableau, &fair).map(|o| o.is_some());
        assert!(matches!(refused, Err(Fault::Unsupported(_))), "{refused:?}");
        // the refusal is taken with the read, so a later read starts clean
        assert!(g_untested.take_untested().is_ok());
    }
}
