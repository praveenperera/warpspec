//! A second decision of a liveness check, which shares neither the product's numbering nor its
//! search for components with the shipped one: the product's pairs and edges are read from the
//! graph by their definition, and a check fails where a greatest fixpoint leaves a pair (Emerson
//! and Lei). It repeatedly drops the pairs from which a behavior within the rest cannot meet one
//! of the acceptance sets or fairness constraints again, so it has no bound on the product

use std::collections::{HashMap, HashSet, VecDeque};

use warpspec_abi::walk::Rng;

use super::{Graph, LiveCheck, Mem, Pair, TNode, check};
use crate::generated::{GenSink, Models, Registry, Spec, WithModel};

/// An edge to a pair by a graph edge
struct Edge {
    to: usize,
    graph: usize,
}

/// The pairs the check's initial pairs reach and every edge between them
struct Explicit<'a> {
    g: &'a Graph<'a>,
    accept: &'static [&'static [u32]],
    fair: &'a [(bool, u32, u32)],
    pairs: Vec<Pair>,
    initial: usize,
    out: Vec<Vec<Edge>>,
}

/// Whether the literals over atoms of one kind hold, each `atom << 2 | step << 1 | value`
fn hold(literals: &[u32], step: bool, bit: impl Fn(u32) -> bool) -> bool {
    literals.iter().all(|&l| (l & 2 != 0) != step || bit(l >> 2) == (l & 1 != 0))
}

impl<'a> Explicit<'a> {
    fn new(g: &'a Graph<'a>, &(_, nodes, accept): &LiveCheck, fair: &'a [(bool, u32, u32)]) -> Self {
        assert!(!g.view, "a graph of views takes its pairs from concrete states it does not hold");
        let stands = |state: u32, q: u32| hold(nodes[q as usize].1, false, |a| g.state_bit(state, a));
        let mut pairs = Vec::new();
        let mut known = HashMap::new();
        let mut number = |pairs: &mut Vec<Pair>, pair: Pair| {
            *known.entry((pair.state, pair.tableau)).or_insert_with(|| {
                pairs.push(pair);
                pairs.len() - 1
            })
        };
        for &state in g.init {
            for tableau in (0..nodes.len() as u32).filter(|&q| nodes[q as usize].0 && stands(state, q)) {
                number(&mut pairs, Pair { state, tableau });
            }
        }
        let initial = pairs.len();
        let mut out: Vec<Vec<Edge>> = Vec::new();
        while out.len() < pairs.len() {
            let from = pairs[out.len()];
            let (_, literals, successors) = nodes[from.tableau as usize];
            let mut edges = Vec::new();
            for graph in g.edges(from.state).filter(|&e| hold(literals, true, |a| g.step_bit(e, a))) {
                let state = g.dst[graph];
                for &tableau in successors.iter().filter(|&&q| stands(state, q)) {
                    edges.push(Edge { to: number(&mut pairs, Pair { state, tableau }), graph });
                }
            }
            out.push(edges);
        }
        Self { g, accept, fair, pairs, initial, out }
    }

    /// Whether a behavior that visits `nodes` forever and takes the graph edges `steps` forever
    /// is accepted and fair
    fn accepts(&self, nodes: &[usize], steps: &[usize]) -> bool {
        self.accept.iter().all(|set| nodes.iter().any(|&v| set.contains(&self.pairs[v].tableau)))
            && self.fair.iter().all(|&(strong, enabled, action)| {
                let on = |&v: &usize| self.g.state_bit(self.pairs[v].state, enabled);
                steps.iter().any(|&e| self.g.step_bit(e, action))
                    || if strong { !nodes.iter().any(on) } else { !nodes.iter().all(on) }
            })
    }

    /// The pairs of `kept` that can go on, within `kept`, to a pair `meets` holds of after one
    /// step or more, or to take an edge `takes` holds of
    fn goes_on(&self, before: &[Vec<(usize, usize)>], kept: &[bool], meets: impl Fn(usize) -> bool, takes: impl Fn(usize) -> bool) -> Vec<bool> {
        let mut can = vec![false; kept.len()];
        let mut todo = Vec::new();
        for to in (0..kept.len()).filter(|&v| kept[v]) {
            for &(from, graph) in &before[to] {
                if kept[from] && !can[from] && (meets(to) || takes(graph)) {
                    can[from] = true;
                    todo.push(from);
                }
            }
        }
        while let Some(to) = todo.pop() {
            for &(from, _) in &before[to] {
                if kept[from] && !can[from] {
                    can[from] = true;
                    todo.push(from);
                }
            }
        }
        can
    }

    /// Whether a behavior from an initial pair fails the check
    fn fails(&self) -> bool {
        let mut before = vec![Vec::new(); self.pairs.len()];
        for (from, edges) in self.out.iter().enumerate() {
            for e in edges {
                before[e.to].push((from, e.graph));
            }
        }
        let mut kept = vec![true; self.pairs.len()];
        loop {
            let was = kept.clone();
            let mut keep = |can: Vec<bool>, free: &dyn Fn(usize) -> bool| {
                for v in 0..kept.len() {
                    kept[v] &= can[v] || free(v);
                }
                kept.clone()
            };
            let mut rest = keep(self.goes_on(&before, &was, |_| true, |_| false), &|_| false);
            for set in self.accept {
                rest = keep(self.goes_on(&before, &rest, |v| set.contains(&self.pairs[v].tableau), |_| false), &|_| false);
            }
            for &(strong, enabled, action) in self.fair {
                let on = |v: usize| self.g.state_bit(self.pairs[v].state, enabled);
                let taken = |e: usize| self.g.step_bit(e, action);
                rest = if strong {
                    keep(self.goes_on(&before, &rest, |_| false, taken), &|v| !on(v))
                } else {
                    keep(self.goes_on(&before, &rest, |v| !on(v), taken), &|_| false)
                };
            }
            if kept == was {
                return kept.contains(&true);
            }
        }
    }

    /// Whether the check fails, by trying every set of pairs as those a behavior visits forever
    fn fails_by_enumeration(&self) -> bool {
        let n = self.pairs.len();
        assert!(n <= 12, "{n} pairs have too many subsets");
        (1u32..1 << n).any(|set| {
            let within = |v: usize| set >> v & 1 != 0;
            let nodes: Vec<usize> = (0..n).filter(|&v| within(v)).collect();
            let steps: Vec<usize> =
                nodes.iter().flat_map(|&v| &self.out[v]).filter(|e| within(e.to)).map(|e| e.graph).collect();
            let reaches_all = |from: usize| {
                let (mut seen, mut todo) = (0u32, vec![from]);
                while let Some(v) = todo.pop() {
                    for e in self.out[v].iter().filter(|e| within(e.to)) {
                        if seen >> e.to & 1 == 0 {
                            seen |= 1 << e.to;
                            todo.push(e.to);
                        }
                    }
                }
                seen == set
            };
            self.accepts(&nodes, &steps) && nodes.iter().all(|&v| reaches_all(v))
        })
    }

    /// Whether `stem` and `cycle` are a behavior from an initial pair that fails the check
    fn proves(&self, stem: &[Pair], cycle: &[Pair]) -> bool {
        let at = |p: &Pair| self.pairs.iter().position(|q| q == p);
        let Some(walk) = stem.iter().chain(cycle).map(at).collect::<Option<Vec<usize>>>() else { return false };
        let (stem, cycle) = walk.split_at(stem.len());
        let hop = |from: usize, to: usize| {
            self.out[from].iter().filter(move |e| e.to == to).map(|e| e.graph).collect::<Vec<_>>()
        };
        let turn: Vec<Vec<usize>> = (0..cycle.len()).map(|i| hop(cycle[i], cycle[(i + 1) % cycle.len()])).collect();
        walk[0] < self.initial
            && stem.windows(2).all(|w| !hop(w[0], w[1]).is_empty())
            && stem.last().is_none_or(|&last| !hop(last, cycle[0]).is_empty())
            && turn.iter().all(|steps| !steps.is_empty())
            && self.accepts(cycle, &turn.concat())
    }
}

fn mem(ram: u64) -> Mem {
    Mem::new(&super::super::super::LiveSpill { dir: std::env::temp_dir().join("warpspec-prod-unit"), ram })
}

/// Holds the shipped check to the fixpoint on `g`, and its lasso to the definition
fn compare(at: &str, g: &Graph, c: &LiveCheck, fair: &[(bool, u32, u32)], mem: &Mem) -> (usize, bool) {
    let explicit = Explicit::new(g, c, fair);
    let found = check(g, c, fair, 0, mem).unwrap();
    assert_eq!(found.nodes, explicit.pairs.len(), "{at}: pairs");
    assert_eq!(found.lasso.is_some(), explicit.fails(), "{at}: verdict");
    if let Some((stem, cycle)) = &found.lasso {
        assert!(explicit.proves(stem, cycle), "{at}: {stem:?} {cycle:?}");
    }
    (found.nodes, found.lasso.is_some())
}

/// The bounds of a drawn case
struct Size {
    states: u64,
    edges: u64,
    tableau: u64,
    atoms: u64,
    sets: u64,
}

/// A labeled graph, a tableau over it and fairness
struct Case {
    off: Vec<u64>,
    dst: Vec<u32>,
    eb: Vec<u8>,
    sb: Vec<u8>,
    check: LiveCheck,
    fair: Vec<(bool, u32, u32)>,
}

impl Case {
    fn draw(rng: &mut Rng, size: &Size) -> Self {
        fn leak<T>(v: Vec<T>) -> &'static [T] {
            Box::leak(v.into_boxed_slice())
        }
        let some = |rng: &mut Rng, n: u64| leak((0..n as u32).filter(|_| rng.below(2) == 0).collect::<Vec<_>>());
        let bits = |rng: &mut Rng| rng.below(1 << size.atoms) as u8;
        let n = 1 + rng.below(size.states);
        let (mut off, mut dst, mut eb) = (vec![0], Vec::new(), Vec::new());
        for s in 0..n {
            let mut row = vec![s as u32];
            row.extend((0..rng.below(size.edges + 1)).map(|_| rng.below(n) as u32));
            row.sort_unstable();
            eb.extend(row.iter().map(|_| bits(rng)));
            dst.extend(row);
            off.push(dst.len() as u64);
        }
        let k = 1 + rng.below(size.tableau);
        let nodes: Vec<TNode> = (0..k)
            .map(|q| {
                let literals = (0..rng.below(3)).map(|_| rng.below(size.atoms << 2) as u32).collect();
                (q == 0 || rng.below(2) == 0, leak(literals), some(rng, k))
            })
            .collect();
        let accept = (0..rng.below(size.sets + 1)).map(|_| some(rng, k)).collect();
        let atom = |rng: &mut Rng| rng.below(size.atoms) as u32;
        Self {
            off,
            dst,
            eb,
            sb: (0..n).map(|_| bits(rng)).collect(),
            check: ("P", leak(nodes), leak(accept)),
            fair: (0..rng.below(size.sets + 1)).map(|_| (rng.below(2) == 0, atom(rng), atom(rng))).collect(),
        }
    }

    fn graph(&self) -> Graph<'_> {
        Graph { off: &self.off, dst: &self.dst, eb: &self.eb, ebw: 1, sb: &self.sb, sbw: 1, db: &[], dbw: 0, ch: &[], chw: 1, states: &[], w: 0, init: &[0], view: false, tableau: &[] }
    }
}

/// The fixpoint decides as trying every set of pairs does, and so does the shipped check
#[test]
fn small_products_match_every_set_of_pairs() {
    let (ram, files) = (mem(u64::MAX), mem(0));
    let mut rng = Rng::for_trace(417, 0);
    let size = Size { states: 5, edges: 3, tableau: 3, atoms: 2, sets: 2 };
    let (mut passed, mut failed, mut pruned) = (0, 0, 0);
    for at in 0..6000 {
        let case = Case::draw(&mut rng, &size);
        let g = case.graph();
        let explicit = Explicit::new(&g, &case.check, &case.fair);
        if explicit.pairs.len() > 9 {
            continue;
        }
        let fails = explicit.fails_by_enumeration();
        assert_eq!(explicit.fails(), fails, "case {at}: the fixpoint");
        let (_, found) = compare(&format!("case {at}"), &g, &case.check, &case.fair, &ram);
        if at % 40 == 0 {
            compare(&format!("case {at} in files"), &g, &case.check, &case.fair, &files);
        }
        *if found { &mut failed } else { &mut passed } += 1;
        let weakened: Vec<_> = case.fair.iter().filter(|f| !f.0).copied().collect();
        pruned += usize::from(!fails && Explicit::new(&g, &case.check, &weakened).fails());
    }
    assert!(passed > 500 && failed > 500 && pruned > 20, "{passed} passed, {failed} failed, {pruned} by strong fairness");
}

/// Products of hundreds of pairs, whose components hold others that strong fairness splits
#[test]
fn larger_products_match_the_fixpoint() {
    let (ram, files) = (mem(u64::MAX), mem(0));
    let mut rng = Rng::for_trace(418, 0);
    let size = Size { states: 120, edges: 3, tableau: 7, atoms: 4, sets: 4 };
    let (mut passed, mut failed, mut largest) = (0, 0, 0);
    for at in 0..3000 {
        let case = Case::draw(&mut rng, &size);
        let g = case.graph();
        let on = if at % 40 == 0 { &files } else { &ram };
        let (pairs, found) = compare(&format!("case {at}"), &g, &case.check, &case.fair, on);
        *if found { &mut failed } else { &mut passed } += 1;
        largest = largest.max(pairs);
    }
    assert!(passed > 300 && failed > 300 && largest > 300, "{passed} passed, {failed} failed, {largest} pairs");
}

/// The successors a model keeps, and whether one left its encoding
struct Kept<St> {
    states: Vec<St>,
    failed: bool,
}

impl<St: Copy> GenSink<St> for Kept<St> {
    fn generated(&mut self) {}

    fn emit(&mut self, s: &St) {
        self.states.push(*s);
    }

    fn overflow(&mut self) {
        self.failed = true;
    }

    fn pruned(&mut self, _: u32) {}
}

/// What each check of a checked-in model gave: the pairs of its product and whether it failed
enum Checked {
    Compared(Vec<(usize, bool)>),
    /// No temporal check, one on other states than these, or an error before the checks
    Skipped,
    /// More states than a test should build again
    Large,
}

/// Builds a model's graph state by state and compares each of its checks
struct Product {
    limit: usize,
}

impl WithModel for Product {
    type Out = Checked;

    fn run<P: Spec>(self) -> Checked {
        let meta = P::meta();
        let live = &meta.live;
        if live.checks.is_empty() || meta.view || meta.symmetry {
            return Checked::Skipped;
        }
        let bytes = |atoms: usize| atoms.div_ceil(8).max(1);
        let pack = |bits: &[u64], n: usize, out: &mut Vec<u8>| {
            out.extend(bits.iter().flat_map(|w| w.to_le_bytes()).take(n));
        };
        let (sbw, ebw) = (bytes(live.state_atoms), bytes(live.step_atoms));
        let mut states: Vec<P::St> = Vec::new();
        let mut known: HashMap<Vec<u64>, u32> = HashMap::new();
        let mut raised = false;
        let mut sb = Vec::new();
        let mut number = |states: &mut Vec<P::St>, raised: &mut bool, s: &P::St, initial: bool| {
            *known.entry(s.as_ref().to_vec()).or_insert_with(|| {
                let mut bits = vec![0; live.state_atoms.div_ceil(64).max(1)];
                *raised |= P::live_state(s, initial, &mut bits) != 0;
                pack(&bits, sbw, &mut sb);
                states.push(*s);
                states.len() as u32 - 1
            })
        };
        let init: Vec<u32> = P::init().iter().map(|s| number(&mut states, &mut raised, s, true)).collect();
        let distinct: HashSet<u32> = init.iter().copied().collect();
        let init: Vec<u32> = (0..states.len() as u32).filter(|s| distinct.contains(s)).collect();
        let (mut off, mut dst, mut eb) = (vec![0u64], Vec::new(), Vec::new());
        let mut todo: VecDeque<P::St> = states.iter().copied().collect();
        while let Some(s) = todo.pop_front() {
            let mut next = Kept { states: Vec::new(), failed: false };
            P::successors(&s, false, &mut next);
            raised |= next.failed;
            let generated = next.states.iter().map(|t| (t, true));
            let mut row = Vec::new();
            for (t, real) in generated.chain([(&s, false)]) {
                let before = states.len();
                let to = number(&mut states, &mut raised, t, false);
                todo.extend(&states[before..]);
                let mut bits = vec![0; live.step_atoms.div_ceil(64).max(1)];
                raised |= P::live_step(&s, t, real, &mut bits) != 0;
                row.push((to, bits));
            }
            if raised {
                return Checked::Skipped;
            }
            if states.len() > self.limit {
                return Checked::Large;
            }
            row.sort_by_key(|edge| edge.0);
            for (to, bits) in row {
                dst.push(to);
                pack(&bits, ebw, &mut eb);
            }
            off.push(dst.len() as u64);
        }
        let g = Graph { off: &off, dst: &dst, eb: &eb, ebw, sb: &sb, sbw, db: &[], dbw: 0, ch: &[], chw: 1, states: &[], w: 0, init: &init, view: false, tableau: &[] };
        let mem = mem(u64::MAX);
        let each = live.checks.iter().map(|c| compare(&format!("{} {}", meta.name, c.0), &g, c, live.fair, &mem));
        Checked::Compared(each.collect())
    }
}

/// The tableaux, fairness and graphs of the checked-in specs, whose products the generator
/// shapes as the drawn ones are not
#[test]
fn checked_in_models_match_the_fixpoint() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let (mut compared, mut large, mut failed, mut passed, mut largest) = (Vec::new(), Vec::new(), 0, 0, 0);
    for &name in Models::NAMES {
        match Models::with(name, Product { limit: 50_000 }).unwrap() {
            Checked::Compared(checks) => {
                compared.push(name);
                for (pairs, fails) in checks {
                    *if fails { &mut failed } else { &mut passed } += 1;
                    largest = largest.max(pairs);
                }
            }
            Checked::Large => large.push(name),
            Checked::Skipped => {}
        }
    }
    assert!(
        compared.len() >= 15 && passed >= 5 && failed >= 5 && largest > 1_000,
        "{compared:?} compared, {large:?} too large, {passed} passed, {failed} failed, {largest} pairs"
    );
}
