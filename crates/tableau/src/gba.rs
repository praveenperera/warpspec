//! Generalized Büchi automata for liveness checks, built from a [`Tf`] as in Gerth, Peled,
//! Vardi and Wolper (1995); TLC's own tableau graph, which decides its safety-temporal stop,
//! is [`crate::tlc_graph`]
//!
//! The automaton decides which behaviors violate a check: the product of its nodes with the
//! state graph is searched for an accepting fair cycle. Its node order follows from the
//! formula's own order (`Ord` on [`Tf`]), so equal formulas give equal tableaux and every
//! engine that builds one from the same [`Tf`] meets the same lassos

use std::collections::BTreeSet;

use crate::tf::Tf;
use crate::tlc_schedule::to_dnf;

/// Why a tableau could not be built
pub type R<T> = Result<T, String>;

/// A literal as the host reads it: `atom << 2 | step << 1 | positive`
pub fn lit(step: bool, atom: usize, pos: bool) -> u32 {
    panic!("planted");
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
/// ([`Tf::tableau_free`]) gets the one `promise_automaton` builds, which accepts
/// the same behaviors in nodes linear in its `[]<>` and `<>[]` parts where the expansion takes
/// one node per subset of its pending `<>`s
pub fn tableau_with(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Tableau> {
    // a constant keeps the expansion, whose empty accepting sink the safety tracker reads
    if f.tableau_free() && !f.non_temporal() {
        promise_automaton(f, tick)
    } else {
        expansion(f, tick)
    }
}

/// The expansion of Gerth, Peled, Vardi and Wolper, comparing each finished node with every
/// earlier one. A `\/` or `<>` splits a node only where the node does not already require one
/// of its operands, as TLC's beta expansion does (`TBPar.particleClosureBeta`): the split's
/// other half would only add obligations to a node that satisfies the formula, and nested
/// `~>` and `[]<>` make the number of such halves exponential in the nesting
fn expansion(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Tableau> {
    #[derive(Clone)]
    struct P {
        incoming: BTreeSet<usize>,
        new: BTreeSet<Tf>,
        old: BTreeSet<Tf>,
        next: BTreeSet<Tf>,
    }
    impl P {
        /// Whether every behavior of the node satisfies `f` at the node's position
        fn requires(&self, f: &Tf) -> bool {
            self.old.contains(f) || self.new.contains(f)
        }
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
            Tf::Or(xs) if xs.iter().any(|x| q.requires(x)) => {
                q.old.insert(eta);
                stack.push(q);
            }
            Tf::Eventually(x) if q.requires(x) => {
                q.old.insert(eta);
                stack.push(q);
            }
            Tf::Or(xs) => {
                for x in xs {
                    let mut q1 = q.clone();
                    q1.new.insert(x.clone());
                    q1.old.insert(eta.clone());
                    stack.push(q1);
                }
            }
            Tf::Eventually(x) => {
                // x now, or <>x from the next position on
                let mut q1 = q.clone();
                q1.new.insert((**x).clone());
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

/// A tableau literal whose value depends on an atom the caller never evaluated on the state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Untested {
    /// The state the atom was read on
    pub state: u32,
    /// The atom
    pub atom: u32,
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
    fn fairness_tracks_enablement_only_on_the_repeated_suffix() {
        let weak = tableau(&Tf::fairness(false, 0, 0)).unwrap();
        let strong = tableau(&Tf::fairness(true, 0, 0)).unwrap();
        let mut distinguished = false;
        for len in 1..=4 {
            for mut code in 0..3usize.pow(len) {
                let cycle: Vec<_> = (0..len)
                    .map(|_| {
                        let letter = [(false, false), (true, false), (true, true)][code % 3];
                        code /= 3;
                        letter
                    })
                    .collect();
                let taken = cycle.iter().any(|&(_, a)| a);
                let wf = taken || cycle.iter().any(|&(enabled, _)| !enabled);
                let sf = taken || cycle.iter().all(|&(enabled, _)| !enabled);
                let stem = [(true, true), (false, false)];
                assert_eq!(accepts(&weak, &stem, &cycle), wf, "{cycle:?}");
                assert_eq!(accepts(&strong, &stem, &cycle), sf, "{cycle:?}");
                if wf != sf {
                    assert_ne!(accepts(&strong, &stem, &cycle), wf);
                    distinguished = true;
                }
            }
        }
        assert!(distinguished);
    }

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

    /// `P ~> Q`
    fn leads(p: Tf, q: Tf) -> Tf {
        Tf::always(Tf::or(vec![p.neg(), Tf::eventually(q)]))
    }

    /// `~a ~> ([](<>((([](<>([](<>([]([]b) ~> c) ~> FALSE))) ~> d) => FALSE) ~> e)) ~> FALSE)`
    fn nested_leads_to([a, b, c, d, e]: [Tf; 5]) -> Tf {
        let ends = |x: Tf| leads(x, Tf::Bool(false));
        let inner = Tf::always(ends(Tf::eventually(leads(Tf::always(b), c))));
        let implied = leads(Tf::always(Tf::eventually(inner)), d).neg();
        let outer = Tf::always(Tf::eventually(leads(implied, e)));
        leads(a.neg(), ends(outer))
    }

    /// Whether `f` holds at position `i` of the lasso `pos`, whose last position steps to
    /// `loop_to`, by the meaning of each operator
    fn holds_at(f: &Tf, pos: &[Pos], loop_to: usize, i: usize) -> bool {
        let mut later = i.min(loop_to)..pos.len();
        match f {
            Tf::Bool(b) => *b,
            Tf::State(_, p) => pos[i].0 == *p,
            Tf::Step(_, p) => pos[i].1 == *p,
            Tf::And(xs) => xs.iter().all(|x| holds_at(x, pos, loop_to, i)),
            Tf::Or(xs) => xs.iter().any(|x| holds_at(x, pos, loop_to, i)),
            Tf::Always(x) => later.all(|j| holds_at(x, pos, loop_to, j)),
            Tf::Eventually(x) => later.any(|j| holds_at(x, pos, loop_to, j)),
        }
    }

    #[test]
    fn an_expansion_accepts_the_lassos_its_nested_formula_holds_on() {
        let (p, a) = (Tf::State(0, true), Tf::Step(0, true));
        let formulas = [
            nested_leads_to([p.clone(), p.clone(), a.clone(), p.neg(), a.clone()]),
            nested_leads_to([a.clone(), a.neg(), p.clone(), a.clone(), p.clone()]),
            leads(leads(leads(p.clone(), a.clone()), p.neg()), a.neg()),
            Tf::always(Tf::and(vec![
                Tf::or(vec![p.clone(), Tf::eventually(a.clone())]),
                Tf::eventually(Tf::or(vec![a.clone(), Tf::always(p.clone())])),
            ])),
            // `p \/ a` and `<>p` beside `p`, which each node holding p satisfies already
            Tf::always(Tf::and(vec![
                p.clone(),
                Tf::or(vec![p.clone(), Tf::always(a.clone())]),
                Tf::eventually(p.clone()),
            ])),
        ];
        let all: [Pos; 4] = [(false, false), (false, true), (true, false), (true, true)];
        let mut lassos: Vec<(Vec<Pos>, Vec<Pos>)> = Vec::new();
        let stems = std::iter::once(Vec::new()).chain(all.map(|x| vec![x]));
        for stem in stems {
            for x in all {
                lassos.push((stem.clone(), vec![x]));
                lassos.extend(all.map(|y| (stem.clone(), vec![x, y])));
            }
        }
        for f in formulas.iter().flat_map(|f| [f.clone(), f.neg()]) {
            let t = expansion(&f, &mut || Ok(())).unwrap();
            let mut holding = 0;
            for (stem, cycle) in &lassos {
                let pos: Vec<Pos> = stem.iter().chain(cycle).copied().collect();
                let holds = holds_at(&f, &pos, stem.len(), 0);
                holding += usize::from(holds);
                assert_eq!(
                    accepts(&t, stem, cycle),
                    holds,
                    "{f:?} on {stem:?} then {cycle:?}"
                );
            }
            assert!(
                (1..lassos.len()).contains(&holding),
                "{f:?} decides nothing"
            );
        }
    }

    #[test]
    fn a_deeply_nested_leads_to_expands_within_a_small_budget() {
        // splitting nodes that satisfy a `\/` or `<>` already took over 10^8 steps here
        let f = nested_leads_to(std::array::from_fn(|i| Tf::State(i, true))).neg();
        let mut ticks = 0usize;
        let t = tableau_with(&f, &mut || {
            ticks += 1;
            if ticks > 1_000_000 {
                Err("past the budget".to_string())
            } else {
                Ok(())
            }
        })
        .unwrap();
        assert_eq!((t.nodes.len(), t.accept.len()), (117, 10));
        assert_eq!(t.safety_sink, None);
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
    fn a_safety_tableau_has_an_empty_accepting_sink() {
        // [](x = 0) -> ~Prop = <>(x # 0): a safety property, whose tableau has the sink
        let p_eq0 = Tf::State(0, true);
        let tab = tableau(&Tf::always(p_eq0.clone()).neg()).unwrap();
        assert!(tab.safety_sink.is_some());

        // [](x = 0 => <>FALSE) -> ~Prop = <>(x = 0 /\ []TRUE): no sink (TLC exits 13)
        let neg_box_true = Tf::eventually(Tf::and(vec![p_eq0, Tf::always(Tf::Bool(true))]));
        assert_eq!(tableau(&neg_box_true).unwrap().safety_sink, None);

        // AtMost(1): ~([](x => [](~x => []~x))) = <>(x /\ <>(~x /\ <>x)) has one
        let x = Tf::State(0, true);
        let at_most_1_neg = Tf::eventually(Tf::and(vec![
            x.clone(),
            Tf::eventually(Tf::and(vec![x.neg(), Tf::eventually(x)])),
        ]));
        assert!(tableau(&at_most_1_neg).unwrap().safety_sink.is_some());
    }
}
