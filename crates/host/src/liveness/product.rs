//! One liveness check over the recorded graph: the product of the graph with the check's
//! tableau, its strongly connected components, and a lasso through a fair accepting one
//!
//! The product is not stored. Its nodes are the (state, tableau node) pairs an initial pair
//! reaches, numbered in that order, which a bitmask per state and a running count give; a
//! node's successors are found again from the graph's edges whenever a search needs them, in
//! the order the graph lists its edges, then the tableau its successors. Every search below
//! takes successors in that order, so the lasso is the one a stored product would give.
//! Components come from Pearce's space-efficient variant of Tarjan's algorithm, one index
//! word and one bit per node, and each is judged as it is found

use color_eyre::eyre::{Result, bail, eyre};
use warpspec_tableau::product::{
    Best, Cursor as Cur, Cycle, Judgment, Literal, MAX_NODES, Need, Order, Pairs, Parallel,
    Relation, Rules, Search, Site, StemLimit, competes, competing, cost, improves, tight,
};
use warpspec_tableau::tlc_schedule::Fair;

use super::store::{Arr, Column, Mem, SpillDeque, SpillQueue, SpillStack, bit, clear_bit, set_bit};
use crate::generated::LiveCheck;

/// The recorded graph as the checks read it: state `s`'s successors are
/// `dst[off[s]..off[s + 1]]`, with `ebw` bytes of step atom bits per edge in `eb` and `sbw`
/// bytes of state atom bits per state in `sb`. Under a VIEW a state stands for every state of
/// its view, and `dbw` bytes per edge in `db` hold the atoms of the state the edge's step
/// reached, when a tableau reads one of the `tableau` atoms. Under a VIEW with temporal checks
/// `ch` holds, per edge, the hash of the words of the state its step reached (`chw` words, the
/// run's key width), which tells it from the state of `w` words in `states` its view stands for
pub(super) struct Graph<'a> {
    pub off: &'a [u64],
    pub dst: &'a [u32],
    pub eb: &'a [u8],
    pub ebw: usize,
    pub sb: &'a [u8],
    pub sbw: usize,
    pub db: &'a [u8],
    pub dbw: usize,
    pub ch: &'a [u64],
    /// Words of each edge's hash in `ch`: 1, or 2 under 128-bit keys
    pub chw: usize,
    pub states: &'a [u64],
    pub w: usize,
    pub init: &'a [u32],
    pub view: bool,
    pub tableau: &'a [u32],
}

impl Graph<'_> {
    pub fn states(&self) -> usize {
        self.off.len() - 1
    }

    #[inline]
    pub fn state_bit(&self, s: u32, atom: u32) -> bool {
        self.sb[s as usize * self.sbw + atom as usize / 8] >> (atom % 8) & 1 != 0
    }

    #[inline]
    pub fn step_bit(&self, e: usize, atom: u32) -> bool {
        self.eb[e * self.ebw + atom as usize / 8] >> (atom % 8) & 1 != 0
    }

    #[inline]
    fn reached_bit(&self, e: usize, atom: u32) -> bool {
        self.db[e * self.dbw + atom as usize / 8] >> (atom % 8) & 1 != 0
    }

    /// Whether edge `e`'s step reached the state its target `t` stands for, rather than
    /// another of its view
    pub(super) fn reaches_own(&self, e: usize, t: u32) -> bool {
        let t = t as usize;
        if self.ch.is_empty() {
            return true;
        }
        let own = &self.states[t * self.w..(t + 1) * self.w];
        let reached = &self.ch[e * self.chw..(e + 1) * self.chw];
        reached[0] == super::state_fp(own) && reached[1..].iter().all(|&h| h == super::state_fp_hi(own))
    }

    #[inline]
    pub(super) fn edges(&self, s: u32) -> std::ops::Range<usize> {
        self.off[s as usize] as usize..self.off[s as usize + 1] as usize
    }
}

/// A generated tableau node: initial flag, encoded literals and successors
type TNode = (bool, &'static [u32], &'static [u32]);

/// A tableau node's literals of one kind: the atoms' bits it reads and the values they need,
/// over a state's or step's packed atom bytes when they fit a word, else the literals
enum Lits {
    Word { mask: u64, want: u64 },
    Wide(Vec<Literal>),
}

impl Lits {
    fn new(lits: impl Iterator<Item = Literal>, bytes: usize) -> Self {
        let lits: Vec<Literal> = lits.collect();
        if bytes > 8 {
            return Lits::Wide(lits);
        }
        let (mut mask, mut want) = (0u64, 0u64);
        for l in lits {
            mask |= 1 << l.atom();
            want |= u64::from(l.positive()) << l.atom();
        }
        Lits::Word { mask, want }
    }

    /// Whether the atom bytes at `at` in `bits` meet the literals; `bit` reads one atom
    #[inline]
    fn hold(&self, bits: &[u8], at: usize, bytes: usize, bit: impl Fn(u32) -> bool) -> bool {
        match self {
            Lits::Word { mask, want } => {
                if *mask == 0 {
                    return true;
                }
                let mut b = [0u8; 8];
                b[..bytes].copy_from_slice(&bits[at..at + bytes]);
                u64::from_le_bytes(b) & mask == *want
            }
            Lits::Wide(lits) => lits.iter().all(|&l| l.holds(&bit)),
        }
    }
}

/// The product of the graph with one tableau, its nodes numbered by (state, tableau node)
struct Product<'a> {
    g: &'a Graph<'a>,
    nodes: &'static [TNode],
    /// Each tableau node's state literals and step literals. Under a VIEW whose graph keeps
    /// the states its steps reach, the literals over the `tableau` atoms are in `reached_lits`,
    /// tested on the state a step reached, and the rest on the graph's state, which stands for
    /// its view, as TLC tests its tableau on each successor and its other conditions on the
    /// states it explores
    state_lits: Vec<Lits>,
    reached_lits: Vec<Lits>,
    step_lits: Vec<Lits>,
    /// Whether the graph is a VIEW graph (cached from `g.view` for the hot edge loop)
    view: bool,
    /// Whether the check reads a `tableau` atom: TLC checks one that reads none without a
    /// tableau, and keeps its edges as the parallel edge policy says
    tableau: bool,
    /// Words of tableau-node bits per state
    kw: usize,
    /// The tableau nodes each state pairs with in the product
    mask: Arr<u64>,
    /// The first node of each state's pairs, and the count after the last state
    base: Arr<u32>,
    /// Each node's state and tableau node
    st: Arr<u32>,
    q: Arr<u16>,
    /// The bytes the graph, the per-state arrays and the per-node arrays take in memory
    /// besides what a lasso's searches add
    held: u64,
}

impl Product<'_> {
    fn len(&self) -> usize {
        self.st.len()
    }

    /// Whether node `q`'s literals hold in state `s` itself, as on an initial state, which
    /// is the first of its view and so the one TLC tests
    #[inline]
    fn state_ok(&self, q: usize, s: u32) -> bool {
        let g = self.g;
        let on_s = |l: &Lits| l.hold(g.sb, s as usize * g.sbw, g.sbw, |a| g.state_bit(s, a));
        on_s(&self.state_lits[q]) && on_s(&self.reached_lits[q])
    }

    /// Whether node `q`'s literals hold where edge `e` to state `t` arrives
    #[inline]
    fn arrives(&self, q: usize, e: usize, t: u32) -> bool {
        let g = self.g;
        self.state_lits[q].hold(g.sb, t as usize * g.sbw, g.sbw, |a| g.state_bit(t, a)) && self.reached_lits[q].hold(g.db, e * g.dbw, g.dbw, |a| g.reached_bit(e, a))
    }

    /// Under a VIEW, whether edge `e` from `s` to `t` reaches `(t, q2)` and is the edge the
    /// product keeps to it. Out of line so non-VIEW traversal keeps a tight loop
    #[cold]
    #[inline(never)]
    fn view_edge_ok(&self, s: u32, e: usize, t: u32, q2: usize) -> bool {
        let g = self.g;
        Parallel::view(self.tableau, s, t).keeps(g.dst, g.edges(s).start, e, self.arrives(q2, e, t),
            |f| self.reached_lits[q2].hold(g.db, f * g.dbw, g.dbw, |a| g.reached_bit(f, a)))
    }

    #[inline]
    fn step_ok(&self, q: usize, e: usize) -> bool {
        let g = self.g;
        self.step_lits[q].hold(g.eb, e * g.ebw, g.ebw, |a| g.step_bit(e, a))
    }

    /// The node of the pair (t, q2), which the product holds
    #[inline]
    fn id(&self, t: u32, q2: u32) -> u32 {
        self.held(t, q2).expect("a pair the product holds")
    }

    /// The node of the pair (t, q2), or None when the product does not hold it
    #[inline]
    fn held(&self, t: u32, q2: u32) -> Option<u32> {
        Pairs::row(&self.mask, self.kw, t as usize).held(self.base[t as usize], q2 as usize)
    }

    /// The first edge of state `s` whose step literals node `q` has hold
    #[inline]
    fn first(&self, s: u32, q: usize) -> Cur {
        Cur::first(self.g.edges(s), |&e| self.step_ok(q, e))
    }

    /// The next product edge out of the node (s, q) from `c`: its target, the graph edge it
    /// follows and the target's state. (s, q) is a node, so a step from it whose step literals
    /// hold reaches each (t, q2) whose state literals hold where it arrives, if it is the edge
    /// the product keeps to that pair, and the product holds every pair so reached
    #[inline]
    fn next_mode<const VIEW: bool>(&self, s: u32, q: usize, c: &mut Cur) -> Option<(u32, usize, u32)> {
        let end = self.g.edges(s).end;
        while let Some((e, q2)) = c.next(end, self.nodes[q].2, |e| self.step_ok(q, e)) {
            let t = self.g.dst[e];
            if let Some(w) = self.held(t, q2) && (!VIEW || self.view_edge_ok(s, e, t, q2 as usize)) {
                debug_assert!(VIEW || self.state_ok(q2 as usize, t));
                return Some((w, e, t));
            }
        }
        None
    }

    #[inline]
    fn next(&self, s: u32, q: usize, c: &mut Cur) -> Option<(u32, usize, u32)> {
        if self.view { self.next_mode::<true>(s, q, c) } else { self.next_mode::<false>(s, q, c) }
    }

    /// Calls `f` with each product edge out of `v`: (target, graph edge, target state)
    #[inline]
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
        for &s in self.g.init {
            for (q, node) in self.nodes.iter().enumerate() {
                if node.0 && self.state_ok(q, s) {
                    out.push(self.id(s, q as u32));
                }
            }
        }
        out
    }
}

/// The product of `g` with the tableau `nodes`: the pairs an initial pair reaches
fn build<'a>(g: &'a Graph<'a>, nodes: &'static [TNode], graph_ram: u64, mem: &Mem) -> Result<Product<'a>> {
    let n = g.states();
    let k = nodes.len();
    if k > usize::from(u16::MAX) {
        bail!("checker error: a liveness tableau of {k} nodes is too large");
    }
    let kw = Pairs::width(k);
    // the masks and first nodes, beside the graph, spill when they would pass the budget
    let per_state = (n as u64 + 1) * (8 * kw as u64 + 4);
    if graph_ram + per_state > mem.budget {
        mem.start_spilling();
    }
    let contains = |a| g.tableau.contains(&a);
    let split = |site, bytes| -> Vec<Lits> {
        nodes.iter().map(|node| Lits::new(node.1.iter().copied().map(Literal::decode)
            .filter(|l| l.site(g.dbw > 0, contains) == site), bytes)).collect()
    };
    let state_lits = split(Site::State, g.sbw);
    let reached_lits = split(Site::Reached, g.sbw);
    let tableau = nodes.iter().any(|node| node.1.iter().any(|&l| Literal::decode(l).tableau(contains)));
    let mut p = Product { g, nodes, state_lits, reached_lits, step_lits: split(Site::Step, g.ebw), view: g.view, tableau, kw, mask: mem.zeroed(n * kw)?, base: Arr::Ram(Vec::new()), st: Arr::Ram(Vec::new()), q: Arr::Ram(Vec::new()), held: 0 };

    // a breadth-first search over the pairs, each marked in its state's mask as reached
    let mut queue = SpillQueue::<u64>::new(mem);
    let pair = |s: u32, q: usize| (u64::from(s) << 16) | q as u64;
    for &s in g.init {
        for (q, node) in nodes.iter().enumerate() {
            if node.0 && p.state_ok(q, s) && Pairs::insert(&mut p.mask, kw, s, q) {
                queue.push(pair(s, q), mem)?;
            }
        }
    }
    while let Some(x) = queue.pop()? {
        let (s, q) = ((x >> 16) as u32, (x & 0xffff) as usize);
        for e in g.edges(s) {
            if !p.step_ok(q, e) {
                continue;
            }

            let t = g.dst[e];
            for &q2 in nodes[q].2 {
                if !Pairs::row(&p.mask, kw, t as usize).contains(q2 as usize)
                    && (if g.view { p.view_edge_ok(s, e, t, q2 as usize) } else { p.state_ok(q2 as usize, t) }) {
                    Pairs::insert(&mut p.mask, kw, t, q2 as usize);
                    queue.push(pair(t, q2 as usize), mem)?;
                }
            }
        }
    }
    drop(queue);

    let mut base = mem.zeroed::<u32>(n + 1)?;
    let mut m = 0u64;
    for s in 0..n {
        base[s] = m as u32;
        m += Pairs::row(&p.mask, kw, s).count();
        if m >= MAX_NODES {
            bail!("checker error: the liveness product of {n} states and {k} tableau nodes has over {MAX_NODES} nodes");
        }
    }
    base[n] = m as u32;
    // the nodes' states, tableau nodes, labels, indices and bits, and a stem's distances and
    // predecessors
    if graph_ram + per_state + m * 26 > mem.budget {
        mem.start_spilling();
    }
    let (mut st, mut qa) = (mem.zeroed::<u32>(m as usize)?, mem.zeroed::<u16>(m as usize)?);
    let mut v = 0;
    for s in 0..n {
        for q in Pairs::row(&p.mask, kw, s).nodes() {
            st[v] = s as u32;
            qa[v] = q as u16;
            v += 1;
        }
    }
    (p.base, p.st, p.q) = (base, st, qa);
    p.held = graph_ram + per_state + m * 26;
    Ok(p)
}

/// Refuses a product TLC would expand differently under a VIEW. TLC records a pair (view,
/// tableau node) as a step reaches it, and expands it when it explores the view, from the
/// state the view stands for; a pair first reached once its view is explored it expands at
/// once, from the state the step reached, its successors and atoms that state's. The product
/// takes every pair's from the view's state, so a pair a search one worker makes reaches only
/// after its view, through a step to another state of the view, is refused. A pair counts as
/// reached in time where a pair reached in time steps to it from a view explored before its
/// own, as a one-worker search explores views in id order; one only a late pair steps to
/// counts as late, which may refuse a product TLC expands as this one does, never pass one it
/// does not
fn late_pairs_reach_their_views(p: &Product, mem: &Mem) -> Result<()> {
    let g = p.g;
    let kw = p.kw;
    let mut timely: Arr<u64> = mem.zeroed(g.states() * kw)?;
    let mut queue = SpillQueue::<u64>::new(mem);
    for v in p.inits() {
        let (s, q) = (p.st[v as usize], p.q[v as usize]);
        Pairs::insert(&mut timely, kw, s, usize::from(q));
        queue.push(u64::from(v), mem)?;
    }
    while let Some(v) = queue.pop()? {
        let v = v as u32;
        let s = p.st[v as usize];
        let mut next = Vec::new();
        p.each(v, |w, _, t| {
            let q = usize::from(p.q[w as usize]);
            if Pairs::row(&timely, kw, t as usize).timely_successor(s, t, q) {
                next.push((w, q));
            }
        });
        for (w, q) in next {
            if Pairs::insert(&mut timely, kw, p.st[w as usize], q) {
                queue.push(u64::from(w), mem)?;
            }
        }
    }
    drop(queue);
    for v in 0..p.len() as u32 {
        let (s, q) = (p.st[v as usize], p.q[v as usize] as usize);
        let mut late = false;
        // check every arriving edge, not only the retained edge, so an earlier own-state edge cannot
        // hide a parallel step to another state of the view that TLC may keep instead
        for e in g.edges(s) {
            if !p.step_ok(q, e) {
                continue;
            }
            let t = g.dst[e];
            for &q2 in p.nodes[q].2 {
                if p.held(t, q2).is_some() && p.arrives(q2 as usize, e, t) {
                    late |= !Pairs::row(&timely, kw, t as usize).expandable(q2 as usize, || g.reaches_own(e, t));
                }
            }
        }
        if late {
            return Err(crate::HostStop::unsupported("liveness under the cfg's VIEW is not supported here: a step reaches a view the search has explored at a state other than the one the view stands for").into());
        }
    }
    Ok(())
}

/// Refuses a VIEW product where one state has two steps to the same (view, tableau node) that
/// disagree on the step atoms the check reads (the tableau's step literals or the
/// SPECIFICATION's fairness). TLC keeps only one of those edges — chosen by its
/// fingerprint-dependent order, not by Next's slot order — for every target when the check uses
/// a tableau, and for an already-explored target (`t < s`) without one, so TLC's own verdict
/// can flip with `-fp`
fn check_view_edges(p: &Product, fair: &[(bool, u32, u32)]) -> Result<()> {
    let g = p.g;
    if !g.view {
        return Ok(());
    }
    for v in 0..p.len() {
        let (s, q) = (p.st[v], p.q[v] as usize);
        for (policy, t, edges) in competing(g.dst, g.edges(s), s, p.tableau) {
            for &q2 in p.nodes[q].2 {
                if !policy.agrees(edges.clone(), |&e| p.arrives(q2 as usize, e, t), |e| p.step_ok(q, e),
                    |e, f| fair.iter().all(|&(_, _, step)| g.step_bit(e, step) == g.step_bit(f, step))) {
                    return Err(crate::HostStop::unsupported("liveness under the cfg's VIEW is not supported here: two steps from one state reach the same view with different action atoms, where TLC's verdict depends on which edge it keeps").into());
                }
            }
        }
    }
    Ok(())
}

/// Calls its argument on each node a pass starts from
type Roots<'a> = dyn FnMut(&mut dyn FnMut(u32) -> Result<()>) -> Result<()> + 'a;

pub(super) struct Outcome {
    pub nodes: usize,
    /// The graph states of a counterexample's stem and cycle
    pub lasso: Option<(Vec<u32>, Vec<u32>)>,
    /// Under a VIEW, the distinct graph states of the selected accepting component
    pub comp_states: Vec<u32>,
    /// Under a VIEW with a violation, the distinct graph states of every fair accepting
    /// component, the selected one included: which one TLC selects depends on its
    /// fingerprint order, so each must replay as TLC replays it
    pub accepting: Vec<Vec<u32>>,
    /// Under a VIEW with a violation, whether another fair accepting component can complete
    /// before the selected one under some Tarjan traversal order (so TLC's counterexample
    /// depends on its fingerprint order)
    pub ambiguous_component: bool,
    /// Under a VIEW with a violation, every shortest stem into the selected component, which
    /// TLC's trace recovery may replay
    pub stems: Stems,
}

/// The product edges on a shortest stem, in behavior steps as `zero_one` counts them, from
/// an initial pair to a node of the selected fair accepting component. Which one TLC's trace
/// recovery takes depends on its fingerprint order, as its breadth-first search for a path
/// to the cycle takes successors in that order, so each must replay as TLC replays it
#[derive(Default)]
pub(super) struct Stems {
    /// The initial pairs that start one: (node, state)
    pub roots: Vec<(u32, u32)>,
    /// Their edges, (from node, from state, to node, to state), by from node
    pub edges: Vec<(u32, u32, u32, u32)>,
    /// The component's nodes, ascending
    pub targets: Vec<u32>,
}

/// The components' search: Pearce's index per node, its root bit, each node's label and the
/// nodes of fair accepting components. A pass searches the nodes whose label is its own; a
/// component with a cycle takes a label of its own, and one that strong fairness prunes goes
/// on `work` without the pruned nodes, for a pass of its own. Under `Order::First` (VIEW), the
/// search stops at the first fair accepting component in Tarjan order, matching TLC
struct Scc {
    label: Arr<u32>,
    rindex: Arr<u32>,
    root: Arr<u64>,
    found: Arr<u64>,
    next_label: u32,
    found_any: bool,
    order: Order,
    /// When collecting, the distinct graph states of each fair accepting component found
    comps: Option<Vec<Vec<u32>>>,
    /// When `target` is given on the outer pass, the product nodes that can reach `target`
    reaches_target: Option<Arr<u64>>,
}

/// The nodes a pass searches, those labeled `lbl`, and on the outer pass the nodes whose
/// reachers it records (`Scc::reaches_target`)
#[derive(Clone, Copy)]
struct Pass<'a> {
    lbl: u32,
    target: Option<&'a [u64]>,
}

impl Scc {
    fn fresh_label(&mut self) -> Result<u32> {
        let l = self.next_label;
        if l == u32::MAX {
            bail!("checker error: the liveness check ran out of component labels");
        }
        self.next_label += 1;
        Ok(l)
    }

    /// One pass over the nodes labeled `lbl`, starting from each of `roots` not yet reached
    fn pass(&mut self, p: &Product, roots: &mut Roots<'_>, on: Pass<'_>, rules: &Rules, work: &mut SpillStack<u32>, mem: &Mem) -> Result<()> {
        if p.view { self.pass_mode::<true>(p, roots, on, rules, work, mem) } else { self.pass_mode::<false>(p, roots, on, rules, work, mem) }
    }

    fn pass_mode<const VIEW: bool>(&mut self, p: &Product, roots: &mut Roots<'_>, on: Pass<'_>, rules: &Rules, work: &mut SpillStack<u32>, mem: &Mem) -> Result<()> {
        let Pass { lbl, target } = on;
        // a frame is [node | next tableau successor << 32 | a step to itself seen << 63,
        // graph edge]
        let mut frames = SpillStack::<[u64; 2]>::new(mem);
        let mut stack = SpillStack::<u32>::new(mem);
        let mut members = Column::<u32>::new();
        // indices count up from 1 and component numbers down from u32::MAX, so a finished
        // node's number is above any index in use
        let mut index = 1u32;
        let mut comp = u32::MAX;
        roots(&mut |r| {
            if self.order.done(self.found_any) || self.rindex[r as usize] != 0 {
                return Ok(());
            }

            self.begin(p, r, &mut index, &mut frames, mem)?;
            while let Some(top) = frames.last_mut()? {
                let v = top[0] as u32;
                let mut looped = top[0] >> 63 != 0;
                let mut cur = Cur::resume(top[1] as usize, (top[0] >> 32) as usize & 0x7fff_ffff);
                let (s, q) = (p.st[v as usize], p.q[v as usize] as usize);
                let mut next = None;
                while let Some((w, _, _)) = p.next_mode::<VIEW>(s, q, &mut cur) {
                    if self.label[w as usize] == lbl {
                        looped |= w == v;
                        next = Some(w);
                        break;
                    }
                }
                let (edge, successor) = cur.position();
                *top = [u64::from(v) | (successor as u64) << 32 | u64::from(looped) << 63, edge as u64];
                match next {
                    Some(w) if self.rindex[w as usize] == 0 => self.begin(p, w, &mut index, &mut frames, mem)?,
                    Some(w) => self.finish_edge(v, w),
                    None => {
                        let looped = frames.pop()?.is_some_and(|f| f[0] >> 63 != 0);
                        if bit(&self.root, v as usize) {
                            // v is its component's root: the component is v and the nodes
                            // above it on the stack
                            index -= 1;
                            members.clear();
                            members.push(v);
                            while let Some(w) = stack.last()? {
                                if self.rindex[v as usize] > self.rindex[w as usize] {
                                    break;
                                }
                                stack.pop()?;
                                self.rindex[w as usize] = comp;
                                index -= 1;
                                members.push(w);
                                members.flush_if_full(mem)?;
                            }
                            self.rindex[v as usize] = comp;
                            comp -= 1;
                            if lbl == 0
                                && let (Some(target), Some(reaches)) = (target, self.reaches_target.as_mut())
                            {
                                let mut hits = false;
                                each_member(&members, &mut |u| {
                                    if !hits {
                                        hits = bit(target, u as usize);
                                        if !hits {
                                            p.each(u, |w, _, _| hits |= bit(reaches, w as usize));
                                        }
                                    }
                                    Ok(())
                                })?;
                                if hits {
                                    each_member(&members, &mut |u| {
                                        set_bit(reaches, u as usize);
                                        Ok(())
                                    })?;
                                }
                            }
                            self.component(p, &members, looped, rules, work, mem)?;
                            if self.order.done(self.found_any) {
                                return Ok(());
                            }
                        } else {
                            stack.push(v, mem)?;
                        }
                        if let Some(parent) = frames.last()? {
                            self.finish_edge(parent[0] as u32, v);
                        }
                    }
                }
            }

            Ok(())
        })
    }

    fn begin(&mut self, p: &Product, v: u32, index: &mut u32, frames: &mut SpillStack<[u64; 2]>, mem: &Mem) -> Result<()> {
        self.rindex[v as usize] = *index;
        *index += 1;
        set_bit(&mut self.root, v as usize);
        let c = p.first(p.st[v as usize], p.q[v as usize] as usize);
        frames.push([u64::from(v), c.position().0 as u64], mem)
    }

    #[inline]
    fn finish_edge(&mut self, v: u32, w: u32) {
        if self.rindex[w as usize] < self.rindex[v as usize] {
            self.rindex[v as usize] = self.rindex[w as usize];
            clear_bit(&mut self.root, v as usize);
        }
    }

    /// Judges the component `members` the pass just found; `looped` is whether its root
    /// steps to itself
    fn component(&mut self, p: &Product, members: &Column<u32>, looped: bool, rules: &Rules, work: &mut SpillStack<u32>, mem: &Mem) -> Result<()> {
        let Some(mut states) = rules.component(members.len(), looped) else { return Ok(()) };

        let cl = self.fresh_label()?;
        each_member(members, &mut |u| {
            self.label[u as usize] = cl;
            Ok(())
        })?;
        each_member(members, &mut |u| {
            states.visit(p.q[u as usize] as usize, |a| p.g.state_bit(p.st[u as usize], a as u32));
            Ok(())
        })?;
        let Some(mut actions) = states.actions() else { return Ok(()) };
        if actions.pending() {
            each_member(members, &mut |u| {
                if !actions.pending() { return Ok(()) }
                p.each(u, |w, e, _| {
                    if actions.pending() && self.label[w as usize] == cl {
                        actions.credit(|a| p.g.step_bit(e, a as u32));
                    }
                });
                Ok(())
            })?;
        }
        let prune = match actions.judge() {
            Judgment::Reject => return Ok(()),
            Judgment::Prune(prune) => prune,
            Judgment::Accept => {
                self.found_any = true;
                let mut states = self.comps.is_some().then(Vec::new);
                each_member(members, &mut |u| {
                    set_bit(&mut self.found, u as usize);
                    if let Some(st) = states.as_mut() {
                        st.push(p.st[u as usize]);
                    }
                    Ok(())
                })?;
                if let (Some(comps), Some(mut st)) = (self.comps.as_mut(), states) {
                    st.sort_unstable();
                    st.dedup();
                    comps.push(st);
                }
                return Ok(());
            }
        };

        // strong fairness holds on a cycle that avoids the states where its action is
        // enabled, so what remains without them is searched again; under `Order::First` (VIEW),
        // search the pruned component immediately before popping upstream components, as TLC does
        if self.order == Order::First {
            let lbl = self.fresh_label()?;
            let mut set = Column::<u32>::new();
            each_member(members, &mut |u| {
                if prune.retains(|en| p.g.state_bit(p.st[u as usize], en as u32)) {
                    self.label[u as usize] = lbl;
                    self.rindex[u as usize] = 0;
                    set.push(u);
                    set.flush_if_full(mem)?;
                }
                Ok(())
            })?;
            if set.len() > 0 {
                self.pass(p, &mut |f| each_member(&set, f), Pass { lbl, target: None }, rules, work, mem)?;
            }
            return Ok(());
        }
        let mut rest = 0u32;
        each_member(members, &mut |u| {
            if prune.retains(|en| p.g.state_bit(p.st[u as usize], en as u32)) {
                work.push(u, mem)?;
                rest += 1;
            }
            Ok(())
        })?;
        if rest > 0 {
            work.push(rest, mem)?;
        }

        Ok(())
    }
}

/// Calls `f` with each element of `c`, a chunk at a time
fn each_member(c: &Column<u32>, f: &mut dyn FnMut(u32) -> Result<()>) -> Result<()> {
    const CHUNK: usize = 1 << 16;
    let mut a = 0;
    while a < c.len() {
        let b = (a + CHUNK).min(c.len());
        for &u in c.range(a, b)?.iter() {
            f(u)?;
        }
        a = b;
    }

    Ok(())
}


/// The most memory one check can take besides the graph's, its product as large as every
/// pair: per state a mask and first node, per node its state, tableau node, label, index and
/// bits, a stem's distances and predecessors, and the search's stacks at their deepest, and
/// per product edge, at most a graph edge for each tableau successor, its source in a
/// lasso's reversed edges
fn worst_bytes(g: &Graph, c: &LiveCheck) -> u64 {
    let (n, k) = (g.states() as u64, c.1.len() as u64);
    let succ: u64 = c.1.iter().map(|t| t.2.len() as u64).sum();
    (n + 1) * (8 * Pairs::width(c.1.len()) as u64 + 4) + n * k * 64 + 4 * g.dst.len() as u64 * succ
}

/// How many checks, up to `threads`, can run at once with each one's worst case in `room`
fn workers(g: &Graph, checks: &[LiveCheck], room: u64, threads: usize) -> usize {
    let worst = checks.iter().map(|c| worst_bytes(g, c)).max().unwrap_or(1).max(1);
    usize::try_from(room / worst).unwrap_or(usize::MAX).clamp(1, threads.min(checks.len()).max(1))
}

/// Runs `checks` over `g` in order, on as many workers, up to `threads`, as leave every
/// check's worst case within the budget beside the graph's `graph_ram`: one when the pass
/// has spilled. Returns each check's outcome up to the first that fails or errs, which
/// later ones then stop for, so the outcomes are the ones a run of one check after another
/// gives, and the number of workers
pub(super) fn check_all(g: &Graph, checks: &[LiveCheck], fair: &[(bool, u32, u32)], graph_ram: u64, threads: usize, mem: &Mem) -> (Vec<Result<Outcome>>, usize) {
    let room = mem.budget.saturating_sub(graph_ram);
    let workers = if mem.spilling() { 1 } else { workers(g, checks, room, threads) };
    let decided = |r: &Result<Outcome>| r.as_ref().map_or(true, |o| o.lasso.is_some());
    if workers == 1 {
        let mut out = Vec::new();
        for c in checks {
            let r = check(g, c, fair, graph_ram, mem);
            let stop = decided(&r);
            out.push(r);
            if stop {
                break;
            }
        }
        return (out, 1);
    }

    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let plan = mem.plan(graph_ram + room / workers as u64);
    let (next, first_decided) = (AtomicUsize::new(0), AtomicUsize::new(usize::MAX));
    let slots: Mutex<Vec<Option<Result<Outcome>>>> = Mutex::new((0..checks.len()).map(|_| None).collect());
    let tallies: Vec<_> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let wmem = Mem::from_plan(&plan);
                    loop {
                        // checks go out in order, so every one before the first decided runs
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= checks.len() || k > first_decided.load(Ordering::Relaxed) {
                            break;
                        }
                        let r = check(g, &checks[k], fair, graph_ram, &wmem);
                        if decided(&r) {
                            first_decided.fetch_min(k, Ordering::Relaxed);
                        }
                        slots.lock().unwrap_or_else(|e| e.into_inner())[k] = Some(r);
                    }
                    wmem.tally()
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a check worker panicked")).collect()
    });
    for t in tallies {
        mem.absorb(t);
    }
    let mut out = Vec::new();
    for r in slots.into_inner().unwrap_or_else(|e| e.into_inner()) {
        let Some(r) = r else { break };
        let stop = decided(&r);
        out.push(r);
        if stop {
            break;
        }
    }
    (out, workers)
}

/// Searches one check's product for a fair accepting cycle; returns the lasso's stem and cycle
/// as graph states when there is one;
/// `graph_ram` is the bytes of the graph in memory, not in files
pub(super) fn check(g: &Graph, c: &LiveCheck, fair: &[(bool, u32, u32)], graph_ram: u64, mem: &Mem) -> Result<Outcome> {
    check_product(g, c, fair, graph_ram, mem, false)
}

/// A simulated behavior selects the first component Tarjan completes, as LiveCheck does
pub(super) fn check_product(g: &Graph, c: &LiveCheck, fair: &[(bool, u32, u32)], graph_ram: u64, mem: &Mem, behavior: bool) -> Result<Outcome> {
    let (property, nodes, accept) = *c;
    let p = build(g, nodes, graph_ram, mem)?;
    if g.view {
        if p.tableau {
            late_pairs_reach_their_views(&p, mem).map_err(|e| {
                color_eyre::Report::new(crate::HostStop::need_skip_liveness(format!(
                    "{e}: TLC expands {property}'s tableau there from that state, which the graph of views does not hold (--skip-liveness checks safety only)"
                )))
            })?;
        }
        check_view_edges(&p, fair).map_err(|e| {
            color_eyre::Report::new(crate::HostStop::need_skip_liveness(format!(
                "{e} while checking {property} (--skip-liveness checks safety only)"
            )))
        })?;
    }
    let m = p.len();
    if m == 0 {
        return Ok(Outcome { nodes: 0, lasso: None, comp_states: Vec::new(), accepting: Vec::new(), ambiguous_component: false, stems: Stems::default() });
    }

    let rules = Rules::new(nodes.len(), accept.iter().map(|set| set.iter().map(|&q| q as usize)),
        fair.iter().map(|&(strong, enabled, step)| Fair { strong, enabled: enabled as usize, step: step as usize }));
    let inits = p.inits();
    let scc = search(&p, &rules, &inits, Search::check(g.view, behavior), mem)?;
    if !scc.found_any {
        return Ok(Outcome { nodes: m, lasso: None, comp_states: Vec::new(), accepting: Vec::new(), ambiguous_component: false, stems: Stems::default() });
    }

    let Scc { label, mut rindex, root, found, .. } = scc;
    drop(root);

    // the stem: fewest behavior steps from an initial pair into any of the components
    // (under VIEW, `found` holds only the first fair accepting component Tarjan completed)
    let (parent, start) = zero_one(&p, &inits, &found[..], mem)?;
    let start = start.expect("an initial pair reaches every node of the product");
    let stem = stem_to(&p, &parent, start);
    drop(parent);
    let cl = label[start as usize];
    let comp = component(&label, &mut rindex, cl, mem)?;
    let k = Comp { label: &label[..], cl, nodes: &comp[..], local: &rindex[..] };
    let cycle = lasso(&p, &k, &rules, start, mem)?;
    let mut comp_states = Vec::new();
    let mut accepting = Vec::new();
    let mut ambiguous_component = false;
    let mut stems = Stems::default();
    if g.view {
        stems = stems_into(&p, &inits, &found[..], mem)?;
        comp_states = comp.iter().map(|&v| p.st[v as usize]).collect();
        comp_states.sort_unstable();
        comp_states.dedup();
        drop(comp);
        drop(label);
        drop(rindex);
        // the search stopped at the first component; another search finds them all and records
        // which nodes can reach the selected one
        let all = search(&p, &rules, &inits, Search::Compare(&found[..]), mem)?;
        accepting = all.comps.unwrap_or_default();
        if accepting.len() > 1 {
            let reaches = all.reaches_target.as_deref().expect("target was given");
            ambiguous_component = !unique_first_component(&p, &found[..], &all.found[..], reaches, mem)?;
        }
    }

    Ok(Outcome { nodes: m, lasso: Some((stem, cycle)), comp_states, accepting, ambiguous_component, stems })
}

/// Every shortest stem from the initial pairs `inits` into the nodes `found`, by behavior
/// steps as `zero_one` counts them. A breadth-first search gives each node its distance; an
/// edge is on a shortest stem when it adds exactly its cost and leads, by such edges, to a
/// node of `found` no farther than the farthest
fn stems_into(p: &Product, inits: &[u32], found: &[u64], mem: &Mem) -> Result<Stems> {
    let m = p.len();
    let words = m.div_ceil(64);
    let targets: Vec<u32> = (0..m as u32).filter(|&v| bit(found, v as usize)).collect();
    // distances plus 1, 0 for not yet reached, and the nodes settled, by distance
    let (mut dist, mut settled) = (mem.zeroed::<u32>(m)?, mem.zeroed::<u64>(words)?);
    let mut seq = Column::<u32>::new();
    let mut queue = SpillDeque::<u32>::new(mem);
    for &s in inits {
        dist[s as usize] = 1;
        queue.push_back(s, mem)?;
    }
    let mut limit = StemLimit::new(targets.len());
    while let Some(v) = queue.pop_front()? {
        if bit(&settled, v as usize) {
            continue;
        }
        let dv = dist[v as usize];
        // past the farthest target no node is on a shortest stem to one
        if limit.past(dv) {
            break;
        }
        set_bit(&mut settled, v as usize);
        seq.push(v);
        seq.flush_if_full(mem)?;
        if bit(found, v as usize) {
            limit.settle(dv);
        }
        let sv = p.st[v as usize];
        let mut push = Ok(());
        p.each(v, |w, _, t| {
            let c = cost(sv, t);
            let d = dv + c;
            if push.is_ok() && improves(dist[w as usize], d) {
                dist[w as usize] = d;
                push = if c == 0 { queue.push_front(w, mem) } else { queue.push_back(w, mem) };
            }
        });
        push?;
    }
    drop(queue);
    let seq = seq.finish(mem)?;
    let tight = |v: u32, w: u32, t: u32| bit(&settled, w as usize) && tight(dist[v as usize], dist[w as usize], p.st[v as usize], t);
    // the nodes on a shortest stem, marked from the farthest back: a group of one distance
    // is passed over again until no stuttering edge inside it marks another
    let mut on = mem.zeroed::<u64>(words)?;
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
                if bit(&on, v as usize) {
                    continue;
                }
                let mut hit = bit(found, v as usize);
                if !hit {
                    p.each(v, |w, _, t| hit |= tight(v, w, t) && bit(&on, w as usize));
                }
                if hit {
                    set_bit(&mut on, v as usize);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        hi = lo;
    }
    let roots = inits.iter().filter(|&&v| bit(&on, v as usize)).map(|&v| (v, p.st[v as usize])).collect();
    let mut edges = Vec::new();
    for &v in seq.iter() {
        if !bit(&on, v as usize) {
            continue;
        }
        let sv = p.st[v as usize];
        p.each(v, |w, _, t| {
            // a node's edge to itself replays nothing
            if w != v && tight(v, w, t) && bit(&on, w as usize) {
                edges.push((v, sv, w, t));
            }
        });
    }
    edges.sort_unstable();
    edges.dedup();
    Ok(Stems { roots, edges, targets })
}

/// Under VIEW, whether `first_found` is the unique minimal fair accepting component: every
/// node of another fair accepting component reaches `first_found` in the product graph, and no
/// node of `first_found` reaches another fair accepting component. When true, every Tarjan
/// traversal order (under any TLC `-fp` seed) completes `first_found` first
fn unique_first_component(p: &Product, first_found: &[u64], all_found: &[u64], reaches_first: &[u64], mem: &Mem) -> Result<bool> {
    let m = p.len();
    for v in 0..m {
        if competes(bit(all_found, v), bit(first_found, v), Relation::ReachesFirst(bit(reaches_first, v))) {
            return Ok(false);
        }
    }
    let mut seen = mem.zeroed::<u64>(m.div_ceil(64))?;
    let mut queue = SpillQueue::<u32>::new(mem);
    for v in 0..m {
        if bit(first_found, v) {
            set_bit(&mut seen, v);
            queue.push(v as u32, mem)?;
        }
    }
    while let Some(v) = queue.pop()? {
        let mut next = Vec::new();
        p.each(v, |w, _, _| {
            if !bit(&seen, w as usize) {
                next.push(w);
            }
        });
        for w in next {
            if bit(&seen, w as usize) {
                continue;
            }
            if competes(bit(all_found, w as usize), bit(first_found, w as usize), Relation::FromFirst) {
                return Ok(false);
            }
            set_bit(&mut seen, w as usize);
            queue.push(w, mem)?;
        }
    }
    Ok(true)
}

/// Searches the product's components from its initial pairs `inits`, marking the nodes of
/// fair accepting ones in `found`: under `Order::First` (VIEW) it stops at the first in Tarjan
/// order, as TLC does, and under `Search::Compare` it records every one's graph states in `comps`
fn search(p: &Product, rules: &Rules, inits: &[u32], search: Search<&[u64]>, mem: &Mem) -> Result<Scc> {
    let (order, target) = search.split();
    let m = p.len();
    let words = m.div_ceil(64);
    let mut scc = Scc {
        label: mem.zeroed(m)?,
        rindex: mem.zeroed(m)?,
        root: mem.zeroed(words)?,
        found: mem.zeroed(words)?,
        next_label: 1,
        found_any: false,
        order,
        comps: target.is_some().then(Vec::new),
        reaches_target: target.is_some().then(|| mem.zeroed(words)).transpose()?,
    };
    // the first pass searches every node, all labeled 0, starting from initial pairs so
    // Tarjan completion order matches TLC under VIEW; each later pass searches a component
    // strong fairness pruned: its nodes, then their count, on `work`
    let mut work = SpillStack::<u32>::new(mem);
    scc.pass(
        p,
        &mut |f| {
            for &v in inits {
                f(v)?;
            }
            for v in 0..m as u32 {
                f(v)?;
            }
            Ok(())
        },
        Pass { lbl: 0, target },
        rules,
        &mut work,
        mem,
    )?;
    while let Some(len) = work.pop()? {
        let lbl = scc.fresh_label()?;
        let mut set = Column::<u32>::new();
        for _ in 0..len {
            let v = work.pop()?.expect("a pruned component's nodes are under its count");
            scc.label[v as usize] = lbl;
            scc.rindex[v as usize] = 0;
            set.push(v);
            set.flush_if_full(mem)?;
        }
        scc.pass(p, &mut |f| each_member(&set, f), Pass { lbl, target: None }, rules, &mut work, mem)?;
    }
    Ok(scc)
}

/// The graph states of the stem to `start`, from the initial pair the search recorded in
/// `parent` started at, `start` itself left to the cycle
fn stem_to(p: &Product, parent: &[u32], start: u32) -> Vec<u32> {
    let mut stem = path_back(parent, start);
    stem.pop();
    stem.iter().map(|&v| p.st[v as usize]).collect()
}

/// Component `cl`'s nodes in order, each with its place among them set in `rindex`
fn component(label: &[u32], rindex: &mut [u32], cl: u32, mem: &Mem) -> Result<Arr<u32>> {
    let size = label.iter().filter(|&&l| l == cl).count();
    let mut comp = mem.zeroed::<u32>(size)?;
    let mut i = 0;
    for (v, &l) in label.iter().enumerate() {
        if l == cl {
            comp[i] = v as u32;
            rindex[v] = i as u32;
            i += 1;
        }
    }
    Ok(comp)
}

/// A component: its label, its nodes in order and each node's place among them
struct Comp<'a> {
    label: &'a [u32],
    cl: u32,
    nodes: &'a [u32],
    local: &'a [u32],
}

impl Comp<'_> {
    #[inline]
    fn inside(&self, v: u32) -> bool {
        self.label[v as usize] == self.cl
    }

    #[inline]
    fn at(&self, v: u32) -> usize {
        self.local[v as usize] as usize
    }
}


/// Breadth-first search from `sources` through the product, counting behavior steps (`cost`),
/// until a settled node of a fair accepting component (`found`): each node's predecessor
/// plus 1 (0 for none) and that node. Nodes are settled in order of distance
fn zero_one(p: &Product, sources: &[u32], found: &[u64], mem: &Mem) -> Result<(Arr<u32>, Option<u32>)> {
    let m = p.len();
    // distances plus 1, 0 for not yet reached
    let (mut dist, mut parent, mut settled) = (mem.zeroed::<u32>(m)?, mem.zeroed::<u32>(m)?, mem.zeroed::<u64>(m.div_ceil(64))?);
    let mut queue = SpillDeque::<u32>::new(mem);
    for &s in sources {
        dist[s as usize] = 1;
        queue.push_back(s, mem)?;
    }

    while let Some(v) = queue.pop_front()? {
        if bit(&settled, v as usize) {
            continue;
        }
        set_bit(&mut settled, v as usize);
        if bit(found, v as usize) {
            return Ok((parent, Some(v)));
        }

        let sv = p.st[v as usize];
        let dv = dist[v as usize];
        let mut push = Ok(());
        p.each(v, |w, _, t| {
            let c = cost(sv, t);
            let d = dv + c;
            if push.is_ok() && improves(dist[w as usize], d) {
                dist[w as usize] = d;
                parent[w as usize] = v + 1;
                push = if c == 0 { queue.push_front(w, mem) } else { queue.push_back(w, mem) };
            }
        });
        push?;
    }

    Ok((parent, None))
}

/// The nodes on the recorded path to `v`, from where the search began through `v`, with
/// `parent` holding each node's predecessor plus 1 (0 for none) at `at(node)`
fn path_back(parent: &[u32], mut v: u32) -> Vec<u32> {
    let mut path = vec![v];
    while parent[v as usize] != 0 {
        v = parent[v as usize] - 1;
        path.push(v);
    }
    path.reverse();
    path
}

/// The graph states of a lasso through component `k` entered at `start`: the cycle from there
/// through a node of every acceptance set and a witness of every fairness constraint, its last
/// state stepping back to its first. Each hop is a shortest one, and the last need is the one
/// that makes the way out to it and back to `start` shortest, so a cycle with at most one need
/// is a shortest such cycle through `start`
fn lasso(p: &Product, k: &Comp, rules: &Rules, start: u32, mem: &Mem) -> Result<Vec<u32>> {
    let mut cycle = rules.cycle(|step| {
        k.nodes.iter().any(|&v| {
            let mut taken = false;
            p.each(v, |w, e, _| taken |= k.inside(w) && p.g.step_bit(e, step as u32));
            taken
        })
    });
    let visit = |cycle: &mut Cycle, edge: Option<usize>, v: u32| {
        cycle.visit(v, p.q[v as usize] as usize, |a| p.g.state_bit(p.st[v as usize], a as u32),
            edge.map(|e| move |a: usize| p.g.step_bit(e, a as u32)));
    };
    let back = steps_to(p, k, start, mem)?;
    let mut walk = vec![start];
    visit(&mut cycle, None, start);
    while let Some((need, closing)) = cycle.target(&back).map_err(|why| eyre!("checker error: {why}"))? {
        let from = *walk.last().expect("the walk starts at start");
        let seg = seek(p, k, from, &need, closing, mem)?;
        for &(v, e) in &seg {
            visit(&mut cycle, Some(e), v);
        }
        walk.extend(seg.into_iter().map(|(v, _)| v));
    }

    for (need, closing) in Cycle::close(start, walk.len() > 1, &back) {
        let from = *walk.last().expect("a nonempty walk");
        let seg = seek(p, k, from, &need, closing, mem)?;
        walk.extend(seg.into_iter().map(|(v, _)| v));
    }
    // the walk ends where it began, which the cycle's last step returns to
    walk.pop();
    Ok(walk.iter().map(|&v| p.st[v as usize]).collect())
}

/// Behavior steps plus 1 from each node of component `k`, by its place, to `to`, through the
/// component's edges, 0 where none leads there
fn steps_to(p: &Product, k: &Comp, to: u32, mem: &Mem) -> Result<Arr<u32>> {
    let len = k.nodes.len();
    // the component's edges reversed, by target; a step's cost depends only on its ends.
    // `off[w]` counts up to the end of w's sources, then back down to their start as they are
    // filled, so `off[w + 1]` is their end
    let mut off = mem.zeroed::<u64>(len + 1)?;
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
    // the sources spill when they would pass the budget, where the resident set cannot be
    // read to tell
    if p.held + (len as u64 + 1) * 8 + off[len] * 4 > mem.budget {
        mem.start_spilling();
    }
    let mut src = mem.zeroed::<u32>(off[len] as usize)?;
    for &v in k.nodes {
        p.each(v, |w, _, _| {
            if k.inside(w) {
                let at = k.at(w);
                off[at] -= 1;
                src[off[at] as usize] = v;
            }
        });
    }

    let mut dist = mem.zeroed::<u32>(len)?;
    let mut settled = mem.zeroed::<u64>(len.div_ceil(64))?;
    dist[k.at(to)] = 1;
    let mut queue = SpillDeque::<u32>::new(mem);
    queue.push_back(to, mem)?;
    while let Some(w) = queue.pop_front()? {
        let wl = k.at(w);
        if bit(&settled, wl) {
            continue;
        }
        set_bit(&mut settled, wl);
        for i in off[wl] as usize..off[wl + 1] as usize {
            let v = src[i];
            let vl = k.at(v);
            let c = cost(p.st[w as usize], p.st[v as usize]);
            let d = dist[wl] + c;
            if improves(dist[vl], d) {
                dist[vl] = d;
                if c == 0 {
                    queue.push_front(v, mem)?;
                } else {
                    queue.push_back(v, mem)?;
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
    mem: &Mem,
) -> Result<Vec<(u32, usize)>> {
    let rest = |v: u32| back.map_or(0, |b| b[k.at(v)].wrapping_sub(1));
    let len = k.nodes.len();
    // distances and predecessors plus 1 by place, 0 for none, and the graph edge into each node
    let (mut dist, mut parent, mut parent_edge, mut settled) = (
        mem.zeroed::<u32>(len)?,
        mem.zeroed::<u32>(len)?,
        mem.zeroed::<u64>(len)?,
        mem.zeroed::<u64>(len.div_ceil(64))?,
    );
    dist[k.at(from)] = 1;
    let mut queue = SpillDeque::<u32>::new(mem);
    queue.push_back(from, mem)?;
    let mut best = Best::default();
    while let Some(v) = queue.pop_front()? {
        let vl = k.at(v);
        if bit(&settled, vl) {
            continue;
        }
        set_bit(&mut settled, vl);

        let dv = dist[vl] - 1;
        // nodes settle in order of distance, so nothing further can beat the best
        if best.done(dv) {
            break;
        }

        if need.node(v, p.q[v as usize] as usize, |a| p.g.state_bit(p.st[v as usize], a as u32)) {
            best.offer(dv, rest(v), v, None);
        }
        let sv = p.st[v as usize];
        let mut push = Ok(());
        p.each(v, |w, e, t| {
            if !k.inside(w) || push.is_err() {
                return;
            }

            let c = cost(sv, t);
            if need.edge(|a| p.g.step_bit(e, a as u32)) {
                best.offer(dv + c, rest(w), v, Some((w, e)));
            }
            let wl = k.at(w);
            if improves(dist[wl], dv + c + 1) {
                dist[wl] = dv + c + 1;
                parent[wl] = v + 1;
                parent_edge[wl] = e as u64;
                push = if c == 0 {
                    queue.push_front(w, mem)
                } else {
                    queue.push_back(w, mem)
                };
            }
        });
        push?;
    }

    let (mut cur, past) = best.finish().ok_or_else(|| eyre!("checker error: a fair accepting component misses a need it was found to meet"))?;
    let mut hops = Vec::new();
    while parent[k.at(cur)] != 0 {
        let cl = k.at(cur);
        hops.push((cur, parent_edge[cl] as usize));
        cur = parent[cl] - 1;
    }
    hops.reverse();
    if let Some(last) = past {
        hops.push(last);
    }
    Ok(hops)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn workers_leave_room_for_a_lassos_reversed_edges() {
        // 200 states, each with an edge to every state: 40,000 edges, so a lasso's reversed
        // product edges take 160,000 bytes, ten times the per-node arrays
        let n = 200u32;
        let off: Vec<u64> = (0..=u64::from(n)).map(|s| s * u64::from(n)).collect();
        let dst: Vec<u32> = (0..n).flat_map(|_| 0..n).collect();
        let g = Graph { off: &off, dst: &dst, eb: &[], ebw: 0, sb: &[], sbw: 0, db: &[], dbw: 0, ch: &[], chw: 1, states: &[], w: 0, init: &[0], view: false, tableau: &[] };
        const NODES: &[TNode] = &[(true, &[], &[0])];
        let checks: Vec<LiveCheck> = vec![("P", NODES, &[]); 4];
        let worst = worst_bytes(&g, &checks[0]);
        assert_eq!(worst, 201 * 12 + 200 * 64 + 4 * 40_000);
        // room for four checks' nodes but not one more's edges runs them one at a time
        assert_eq!(workers(&g, &checks, 4 * 20_000, 4), 1);
        assert_eq!(workers(&g, &checks, 2 * worst, 4), 2);
        assert_eq!(workers(&g, &checks, 10 * worst, 4), 4);
    }

    #[test]
    fn view_ambiguous_component_detects_incomparable_sinks() {
        let spill = super::super::LiveSpill { dir: std::env::temp_dir().join("warpspec-prod-unit"), ram: u64::MAX };
        let mem = Mem::new(&spill);
        const NODES: &[TNode] = &[(true, &[], &[0])];
        let c: LiveCheck = ("P", NODES, &[]);

        // 0 -> {1, 2}, 1 -> 1, 2 -> 2: two incomparable sink accepting components
        let off = [0u64, 2, 3, 4];
        let dst = [1u32, 2, 1, 2];
        let eb = [0u8; 4];
        let sb = [0u8; 3];
        let g_view = Graph { off: &off, dst: &dst, eb: &eb, ebw: 1, sb: &sb, sbw: 1, db: &[], dbw: 0, ch: &[], chw: 1, states: &[], w: 0, init: &[0], view: true, tableau: &[] };
        let out = check(&g_view, &c, &[], 0, &mem).unwrap();
        assert!(out.lasso.is_some());
        assert!(out.ambiguous_component);

        // without VIEW, ambiguous_component is never flagged
        let g_plain = Graph { view: false, ..g_view };
        let out = check(&g_plain, &c, &[], 0, &mem).unwrap();
        assert!(out.lasso.is_some());
        assert!(!out.ambiguous_component);

        // 0 -> {0, 1}, 1 -> 1: upstream component {0} reaches sink {1}, so {1} is uniquely first
        let off_chain = [0u64, 2, 3];
        let dst_chain = [0u32, 1, 1];
        let eb_chain = [0u8; 3];
        let sb_chain = [0u8; 2];
        let g_chain = Graph { off: &off_chain, dst: &dst_chain, eb: &eb_chain, ebw: 1, sb: &sb_chain, sbw: 1, db: &[], dbw: 0, ch: &[], chw: 1, states: &[], w: 0, init: &[0], view: true, tableau: &[] };
        let out = check(&g_chain, &c, &[], 0, &mem).unwrap();
        assert_eq!(out.lasso, Some((vec![0], vec![1])));
        assert!(!out.ambiguous_component);
    }

    #[test]
    fn view_stems_hold_every_shortest_stem_into_the_component() {
        let spill = super::super::LiveSpill { dir: std::env::temp_dir().join("warpspec-prod-unit"), ram: u64::MAX };
        let mem = Mem::new(&spill);
        const NODES: &[TNode] = &[(true, &[], &[0])];
        let c: LiveCheck = ("P", NODES, &[]);

        // ViewStemReplay's views, with a longer way in: 0 -> {1, 2, 5}, 1 -> 3, 2 -> 3,
        // 3 -> 4, 4 -> 4, 5 -> 6, 6 -> 3. The component is {4}, two steps past 3, which 1 and
        // 2 both reach in two steps and 6 only in three
        let off = [0u64, 3, 4, 5, 6, 7, 8, 9];
        let dst = [1u32, 2, 5, 3, 3, 4, 4, 6, 3];
        let eb = [0u8; 9];
        let sb = [0u8; 7];
        let g = Graph { off: &off, dst: &dst, eb: &eb, ebw: 1, sb: &sb, sbw: 1, db: &[], dbw: 0, ch: &[], chw: 1, states: &[], w: 0, init: &[0], view: true, tableau: &[] };
        let out = check(&g, &c, &[], 0, &mem).unwrap();
        assert_eq!(out.lasso, Some((vec![0, 1, 3], vec![4])));
        assert_eq!(out.stems.roots, [(0, 0)]);
        assert_eq!(out.stems.edges, [(0, 0, 1, 1), (0, 0, 2, 2), (1, 1, 3, 3), (2, 2, 3, 3), (3, 3, 4, 4)]);
        assert_eq!(out.stems.targets, [4]);

        // without VIEW no stem is kept
        let plain = Graph { view: false, ..g };
        let out = check(&plain, &c, &[], 0, &mem).unwrap();
        assert!(out.stems.edges.is_empty() && out.stems.roots.is_empty());
    }

    #[test]
    fn lasso_credits_only_the_chosen_parallel_edge() {
        let spill = super::super::LiveSpill { dir: std::env::temp_dir().join("warpspec-prod-unit"), ram: u64::MAX };
        let mem = Mem::new(&spill);
        const NODES: &[TNode] = &[(true, &[], &[0])];
        let c: LiveCheck = ("P", NODES, &[]);

        // under VIEW without a tableau, two parallel edges 0 -> 1 carry different fairness bits
        // (edge 0 meets atom 0; edge 1 meets atom 1); seeking atom 1 first must take edge 1
        // without crediting edge 0's atom 0, so the cycle takes two trips 0 -> 1
        let off = [0u64, 2, 3];
        let dst = [1u32, 1, 0];
        let eb = [0b01u8, 0b10, 0b00];
        let sb = [0b11u8, 0b11];
        let g = Graph { off: &off, dst: &dst, eb: &eb, ebw: 1, sb: &sb, sbw: 1, db: &[], dbw: 0, ch: &[], chw: 1, states: &[], w: 0, init: &[0], view: true, tableau: &[] };
        let fair = [(false, 1, 1), (false, 0, 0)];
        let out = check(&g, &c, &fair, 0, &mem).unwrap();
        assert_eq!(out.lasso, Some((vec![], vec![0, 1, 0, 1])));

        // parallel self-loops 0 -> 0 with distinct fairness bits likewise require one hop per edge
        let off_self = [0u64, 2];
        let dst_self = [0u32, 0];
        let eb_self = [0b01u8, 0b10];
        let sb_self = [0b11u8];
        let g_self = Graph { off: &off_self, dst: &dst_self, eb: &eb_self, ebw: 1, sb: &sb_self, sbw: 1, db: &[], dbw: 0, ch: &[], chw: 1, states: &[], w: 0, init: &[0], view: true, tableau: &[] };
        let out_self = check(&g_self, &c, &fair, 0, &mem).unwrap();
        assert_eq!(out_self.lasso, Some((vec![], vec![0, 0])));
    }
}
