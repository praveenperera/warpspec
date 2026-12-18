//! TLC's order of evaluating liveness atoms: its particle tableau (`TBPar`, `TBGraph`,
//! `TBGraphNode`) and its `OrderOfSolution[]` (`Liveness.processLiveness`), which decide
//! which atom TLC evaluates on which state, so which error it raises and where
//!
//! The [`crate::gba`] automaton decides which behaviors violate a check; this schedule only
//! decides evaluation. TLC tests every tableau node against every successor before it looks
//! the pair up in the product graph (`TableauLiveChecker.addNextState`) and every initial node
//! against every initial state (`addInitState`). A node tests its state predicates in particle
//! order and stops at the first false one (`TBGraphNode.isConsistent`). Those predicates are
//! every particle element of level at most 1 (`TBGraphNode.<init>`):
//!
//! - an atom or its negation;
//! - a Boolean constant: TLC keeps `TRUE` and `FALSE` in a particle as predicates, since local
//!   consistency only rejects a predicate beside its own negation
//!   (`TBPar.isLocallyConsistent`), so `~P /\ []FALSE`, the negation of `P \/ <>TRUE`,
//!   evaluates `~P` on every state before its `FALSE` fails the node;
//! - a conjunction or disjunction of level at most 1, which TLC evaluates as one predicate
//!   with its own short-circuit (`LNConj.eval`, `LNDisj.eval`). Each becomes a
//!   [`Compound`], a derived state atom numbered after the model's own

use crate::gba::{MAX_NODES, R};
use crate::tf::{Tf, push_uniq};

/// One fairness constraint of the SPECIFICATION: strong or weak, its `ENABLED <<A>>_v` state
/// atom and its `<<A>>_v` step atom
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fair {
    pub strong: bool,
    pub enabled: usize,
    pub step: usize,
}

/// One entry of TLC's `OrderOfSolution.checkAction`, evaluated per `(s0, s1)` step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActionCheck {
    /// A state predicate evaluated on `s0` (from `<>[]P`, `SF`'s `~ENABLED`, etc.)
    State(usize),
    /// An action predicate evaluated on `(s0, s1)` (from `[]<>A`, `<>[]A`, `SF`'s `<<A>>_v`)
    Step(usize),
    /// Weak fairness `WF_v(A)` = `~ENABLED <<A>>_v \/ <<A>>_v`: evaluates `enabled` on `s0`
    /// first and short-circuits (skipping `step`) when `enabled` is FALSE
    Wf { enabled: usize, step: usize },
}

/// One TLC `OrderOfSolution`, matching `Liveness.processLiveness` and `LiveCheck`: its
/// `checkAction` atoms (`atom << 1 | step`, 0 for a state atom and 1 for a step atom), its
/// structured `action_checks` (preserving `WF`'s short-circuit), its `checkState` state atoms,
/// and its particle tableau nodes (the first `init_nodes` initial), each its ordered state
/// predicates as literals `atom << 1 | positive`, cut at its first constant FALSE. A literal's
/// atom may be a [`Compound`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Solution {
    pub action: Vec<u32>,
    pub action_checks: Vec<ActionCheck>,
    pub state: Vec<u32>,
    pub init_nodes: usize,
    pub nodes: Vec<Vec<u32>>,
    /// Total particles in TLC's `TBGraph` (0 when this solution has no tableau)
    pub tableau_size: usize,
    /// Non-empty particle predicate lists without deduplication, the first `raw_init_nodes`
    /// initial, for faithful effect multiplicity in `TableauLiveChecker`
    pub raw_init_nodes: usize,
    pub raw_nodes: Vec<Vec<u32>>,
}

/// A conjunction (`and`) or disjunction of two state literals TLC evaluates as one tableau
/// node predicate: the left first, the right only where the left does not decide it. Its
/// literals' atoms are the model's state atoms or earlier compounds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Compound {
    pub and: bool,
    pub parts: [u32; 2],
}

/// The schedule of every check: its solutions, and the compounds their nodes read, compound
/// `i` being state atom `first_compound + i`
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Schedule {
    pub solutions: Vec<Solution>,
    pub first_compound: usize,
    pub compounds: Vec<Compound>,
}

impl Schedule {
    /// Keep a weak fairness pair together when a property puts it in an action check
    pub fn guard_step(&mut self, enabled: usize, step: usize) {
        for solution in &mut self.solutions {
            solution.action_checks.retain_mut(|check| match *check {
                ActionCheck::State(k) if k == enabled => {
                    *check = ActionCheck::Wf { enabled, step };
                    true
                }
                ActionCheck::Step(k) if k == step => false,
                _ => true,
            });
        }
    }
}

/// DNF expansion of `f` (`LNConj.toDNF` / `LNDisj.toDNF`), keeping operand order, the first
/// conjunct's disjuncts varying slowest, with a cap so pathological formulas fail cleanly
/// instead of exhausting memory. `tick` is called at each node and each disjunct it builds,
/// which a caller with a deadline stops the expansion through by returning its error
pub fn to_dnf(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Vec<Vec<Tf>>> {
    let too_many = || format!("liveness DNF has more than {MAX_NODES} disjuncts");
    tick()?;
    match f {
        Tf::Bool(false) => Ok(Vec::new()),
        Tf::Bool(true) => Ok(vec![Vec::new()]),
        Tf::Or(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.extend(to_dnf(x, tick)?);
                if out.len() > MAX_NODES {
                    return Err(too_many());
                }
            }
            Ok(out)
        }
        Tf::And(xs) => {
            let mut acc: Vec<Vec<Tf>> = vec![Vec::new()];
            for x in xs {
                let rhs = to_dnf(x, tick)?;
                if rhs.is_empty() {
                    return Ok(Vec::new());
                }
                let mut next =
                    Vec::with_capacity(acc.len().saturating_mul(rhs.len()).min(MAX_NODES + 1));
                for a in &acc {
                    for b in &rhs {
                        tick()?;
                        let mut c = a.clone();
                        for t in b {
                            push_uniq(&mut c, t.clone());
                        }
                        next.push(c);
                        if next.len() > MAX_NODES {
                            return Err(too_many());
                        }
                    }
                }
                acc = next;
            }
            Ok(acc)
        }
        x => Ok(vec![vec![x.clone()]]),
    }
}

/// A binary particle-tableau formula, matching TLC's `TBPar` / `TBGraph` (`LiveExprNode` in
/// positive form with `LNNext`)
#[derive(Clone, Debug, PartialEq, Eq)]
enum PForm {
    Bool(bool),
    State(usize, bool),
    Step(usize, bool),
    And(Box<PForm>, Box<PForm>),
    Or(Box<PForm>, Box<PForm>),
    Always(Box<PForm>),
    Eventually(Box<PForm>),
    Next(Box<PForm>),
}

impl PForm {
    /// Converts `f` into TLC's binary form (`LNConj.makeBinary` / `LNDisj.makeBinary`),
    /// splitting multi-way junctions at `len / 2` to match TLC's expansion order
    fn make_binary(f: &Tf) -> Self {
        fn split(xs: &[Tf], conj: bool) -> PForm {
            debug_assert!(!xs.is_empty());
            if xs.len() == 1 {
                return PForm::make_binary(&xs[0]);
            }
            let mid = xs.len() / 2;
            let l = Box::new(split(&xs[..mid], conj));
            let r = Box::new(split(&xs[mid..], conj));
            if conj {
                PForm::And(l, r)
            } else {
                PForm::Or(l, r)
            }
        }
        match f {
            Tf::Bool(b) => PForm::Bool(*b),
            Tf::State(a, p) => PForm::State(*a, *p),
            Tf::Step(a, p) => PForm::Step(*a, *p),
            Tf::And(xs) => split(xs, true),
            Tf::Or(xs) => split(xs, false),
            Tf::Always(x) => PForm::Always(Box::new(Self::make_binary(x))),
            Tf::Eventually(x) => PForm::Eventually(Box::new(Self::make_binary(x))),
        }
    }

    /// TLC's level of the node (`LiveExprNode.getLevel`): 0 for a Boolean, 1 for a state
    /// predicate, 2 for an action, 3 for a temporal formula
    fn level(&self) -> u8 {
        match self {
            PForm::Bool(_) => 0,
            PForm::State(..) => 1,
            PForm::Step(..) => 2,
            PForm::And(l, r) | PForm::Or(l, r) => l.level().max(r.level()),
            PForm::Always(_) | PForm::Eventually(_) | PForm::Next(_) => 3,
        }
    }
}

/// One element of a tableau node's state predicates, in particle order
#[derive(Clone, Debug, PartialEq, Eq)]
enum NodePred {
    Bool(bool),
    Lit(usize, bool),
    /// A junction of level at most 1, evaluated whole
    Compound(PForm),
}

/// TLC's particle tableau (`TBGraph.java`, `TBPar.java`, `TBGraphNode.java`) for `tf`: the
/// number of initial particles and each particle's state predicates in particle order. `tick`
/// is called at each step of each particle's closure and of each search for an equal particle
fn tb_graph(tf: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<(usize, Vec<Vec<NodePred>>)> {
    /// Whether `pars` holds a particle equal to `par`, calling `tick` at each comparison
    fn known(pars: &[Vec<PForm>], par: &[PForm], tick: &mut dyn FnMut() -> R<()>) -> R<bool> {
        for p in pars {
            tick()?;
            if par_eq(p, par) {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn par_eq(a: &[PForm], b: &[PForm]) -> bool {
        a.iter().all(|x| b.contains(x)) && b.iter().all(|x| a.contains(x))
    }
    // a particle is inconsistent only where a predicate meets its own negation; a constant
    // FALSE is a predicate like any other here (`TBPar.isLocallyConsistent`)
    fn locally_consistent(par: &[PForm]) -> bool {
        par.iter().enumerate().all(|(i, x)| match x {
            PForm::State(a, p) => !par[i + 1..].contains(&PForm::State(*a, !*p)),
            _ => true,
        })
    }
    fn positive_closure(init: &[PForm]) -> Vec<PForm> {
        let mut stack: Vec<PForm> = init.to_vec();
        let mut res: Vec<PForm> = Vec::new();
        while let Some(ln) = stack.pop() {
            match &ln {
                PForm::State(a, false) => stack.push(PForm::State(*a, true)),
                PForm::Step(a, false) => stack.push(PForm::Step(*a, true)),
                PForm::Next(body) => {
                    let b = (**body).clone();
                    res.push(ln);
                    stack.push(b);
                }
                PForm::Eventually(body) | PForm::Always(body) => {
                    let b = (**body).clone();
                    let nxt = PForm::Next(Box::new(ln.clone()));
                    res.push(ln);
                    res.push(nxt);
                    stack.push(b);
                }
                PForm::And(l, r) | PForm::Or(l, r) => {
                    let (l, r) = ((**l).clone(), (**r).clone());
                    res.push(ln);
                    stack.push(l);
                    stack.push(r);
                }
                PForm::State(_, true) | PForm::Step(_, true) | PForm::Bool(_) => res.push(ln),
            }
        }
        res
    }
    type Triple = (PForm, PForm, PForm);
    fn closure(
        terms: Vec<PForm>,
        alphas: &[Triple],
        betas: &[Triple],
        out: &mut Vec<Vec<PForm>>,
        tick: &mut dyn FnMut() -> R<()>,
    ) -> R<()> {
        tick()?;
        if !locally_consistent(&terms) {
            return Ok(());
        }
        let mut t = terms;
        let orig_len = t.len();
        // alpha expansion (TBPar.java:134)
        let mut i = 0;
        while i < t.len() {
            let pair = match &t[i] {
                PForm::Always(body) => {
                    Some(((**body).clone(), PForm::Next(Box::new(t[i].clone()))))
                }
                PForm::And(l, r) => Some(((**l).clone(), (**r).clone())),
                _ => None,
            };
            if let Some((k1, k2)) = pair {
                push_uniq(&mut t, k1);
                push_uniq(&mut t, k2);
            }
            i += 1;
        }
        // alpha^-1 closure (TBPar.java:159)
        loop {
            let mut changed = false;
            for (a, b, c) in alphas {
                if t.contains(b) && t.contains(c) && !t.contains(a) {
                    t.push(a.clone());
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if t.len() > orig_len && !locally_consistent(&t) {
            return Ok(());
        }
        // beta expansion (TBPar.java:180)
        for i in 0..t.len() {
            let pair = match &t[i] {
                PForm::Eventually(body) => {
                    Some(((**body).clone(), PForm::Next(Box::new(t[i].clone()))))
                }
                PForm::Or(l, r) => Some(((**l).clone(), (**r).clone())),
                _ => None,
            };
            if let Some((k1, k2)) = pair
                && !t.contains(&k1)
                && !t.contains(&k2)
            {
                let mut t1 = t.clone();
                t1.push(k1);
                closure(t1, alphas, betas, out, tick)?;
                let mut t2 = t;
                t2.push(k2);
                closure(t2, alphas, betas, out, tick)?;
                return Ok(());
            }
        }
        // beta^-1 closure (TBPar.java:199)
        for (a, b, c) in betas {
            if (t.contains(b) || t.contains(c)) && !t.contains(a) {
                t.push(a.clone());
                return closure(t, alphas, betas, out, tick);
            }
        }
        if !known(out, &t, tick)? {
            if out.len() >= MAX_NODES {
                return Err(format!(
                    "the tableau of a liveness check has more than {MAX_NODES} nodes"
                ));
            }
            out.push(t);
        }
        Ok(())
    }
    fn particle_closure(init: Vec<PForm>, tick: &mut dyn FnMut() -> R<()>) -> R<Vec<Vec<PForm>>> {
        let pos = positive_closure(&init);
        let mut alphas = Vec::new();
        let mut betas = Vec::new();
        for ln in &pos {
            match ln {
                PForm::Always(body) => {
                    alphas.push((
                        ln.clone(),
                        (**body).clone(),
                        PForm::Next(Box::new(ln.clone())),
                    ));
                }
                PForm::And(l, r) => alphas.push((ln.clone(), (**l).clone(), (**r).clone())),
                PForm::Eventually(body) => {
                    betas.push((
                        ln.clone(),
                        (**body).clone(),
                        PForm::Next(Box::new(ln.clone())),
                    ));
                }
                PForm::Or(l, r) => betas.push((ln.clone(), (**l).clone(), (**r).clone())),
                _ => {}
            }
        }
        let mut out = Vec::new();
        closure(init, &alphas, &betas, &mut out, tick)?;
        Ok(out)
    }

    let root = PForm::make_binary(tf);
    let mut pars = particle_closure(vec![root], tick)?;
    let init_cnt = pars.len();
    let mut i = 0;
    while i < pars.len() {
        let imps: Vec<PForm> = pars[i]
            .iter()
            .filter_map(|ln| match ln {
                PForm::Next(body) => Some((**body).clone()),
                _ => None,
            })
            .collect();
        for s in particle_closure(imps, tick)? {
            if !known(&pars, &s, tick)? {
                if pars.len() >= MAX_NODES {
                    return Err(format!(
                        "the tableau of a liveness check has more than {MAX_NODES} nodes"
                    ));
                }
                pars.push(s);
            }
        }
        i += 1;
    }
    let nodes = pars
        .into_iter()
        .map(|par| {
            par.into_iter()
                .filter(|ln| ln.level() <= 1)
                .map(|ln| match ln {
                    PForm::Bool(b) => NodePred::Bool(b),
                    PForm::State(a, p) => NodePred::Lit(a, p),
                    junction => NodePred::Compound(junction),
                })
                .collect()
        })
        .collect();
    Ok((init_cnt, nodes))
}

/// The compounds a schedule's nodes read, each numbered once
struct Compounds {
    first: usize,
    list: Vec<Compound>,
}

impl Compounds {
    /// The literal of the state predicate `f`, level at most 1 and free of Booleans, which
    /// `Tf`'s simplification folds out of every junction
    fn lit(&mut self, f: &PForm) -> u32 {
        let (and, l, r) = match f {
            PForm::State(a, p) => return ((*a as u32) << 1) | u32::from(*p),
            PForm::And(l, r) => (true, l, r),
            PForm::Or(l, r) => (false, l, r),
            other => unreachable!("not a state predicate of a junction: {other:?}"),
        };
        let c = Compound {
            and,
            parts: [self.lit(l), self.lit(r)],
        };
        let k = match self.list.iter().position(|x| *x == c) {
            Some(k) => k,
            None => {
                self.list.push(c);
                self.list.len() - 1
            }
        };
        (((self.first + k) as u32) << 1) | 1
    }
}

/// Builds TLC's `OrderOfSolution[]` schedule (`Liveness.processLiveness`) for the checks
/// `checks_tf` over `state_atoms` state atoms, grouping DNF disjuncts by their tableau
/// formula; the SPECIFICATION's `fair` constraints precede each solution's own atoms. `tick` is
/// called through each DNF expansion and each particle tableau, which a caller with a deadline
/// stops the build through by returning its error
pub fn build_solutions(
    fair: &[Fair],
    checks_tf: &[Tf],
    state_atoms: usize,
    tick: &mut dyn FnMut() -> R<()>,
) -> R<Schedule> {
    #[derive(Default)]
    struct Pem {
        ae_action: Vec<u32>,
        ae_state: Vec<u32>,
        ea_action: Vec<u32>,
        tfs: Vec<Tf>,
    }
    let mut tfbin: Vec<Option<Tf>> = Vec::new();
    let mut pembin: Vec<Vec<Pem>> = Vec::new();
    for f in checks_tf {
        for conj in to_dnf(f, tick)? {
            let mut pem = Pem::default();
            for c in conj {
                match &c {
                    Tf::Eventually(inner) if c.is_promise_free_pem() => {
                        let Tf::Always(body) = &**inner else {
                            unreachable!("<>[] checked above")
                        };
                        body.ordered_atoms(&mut pem.ea_action);
                    }
                    Tf::Always(inner) if c.is_promise_free_pem() => {
                        let Tf::Eventually(body) = &**inner else {
                            unreachable!("[]<> checked above")
                        };
                        if body.has_step() {
                            body.ordered_atoms(&mut pem.ae_action);
                        } else {
                            body.ordered_state_atoms(&mut pem.ae_state);
                        }
                    }
                    _ => pem.tfs.push(c),
                }
            }
            let tf = match pem.tfs.len() {
                0 => None,
                1 => pem.tfs.pop(),
                _ => Some(Tf::And(std::mem::take(&mut pem.tfs))),
            };
            let mut found = None;
            for (j, t) in tfbin.iter().enumerate() {
                tick()?;
                if *t == tf {
                    found = Some(j);
                    break;
                }
            }
            let idx = match found {
                Some(j) => j,
                None => {
                    tfbin.push(tf);
                    pembin.push(Vec::new());
                    tfbin.len() - 1
                }
            };
            pembin[idx].push(pem);
        }
    }
    let mut compounds = Compounds {
        first: state_atoms,
        list: Vec::new(),
    };
    let mut solutions = Vec::with_capacity(tfbin.len());
    for (tf, pems) in tfbin.into_iter().zip(pembin) {
        let mut action = Vec::new();
        let mut action_checks = Vec::new();
        let mut state = Vec::new();
        // SPECIFICATION's WF/SF fairness precedes the property conjuncts in TLC's livespec /\ ~prop
        // each merge scans the atoms so far, so it ticks as the tableau's searches do
        for f in fair {
            tick()?;
            push_uniq(&mut action, (f.enabled as u32) << 1);
            push_uniq(&mut action, ((f.step as u32) << 1) | 1);
            if !f.strong {
                push_uniq(
                    &mut action_checks,
                    ActionCheck::Wf {
                        enabled: f.enabled,
                        step: f.step,
                    },
                );
            }
        }
        let to_check = |a: u32| {
            if a & 1 != 0 {
                ActionCheck::Step((a >> 1) as usize)
            } else {
                ActionCheck::State((a >> 1) as usize)
            }
        };
        // In TLC's DNF (`LNConj.toDNF`) + `addToBin(AEAction); addToBin(EAAction)`:
        // PEM 0 takes every SF's first disjunct (`<>[]~ENABLED`, in EAAction), so order is:
        // WFs -> pems[0].ae_action -> SFs' ENABLED -> pems[0].ea_action -> pems[1..] -> SFs' steps (rightmost first)
        if let Some(first) = pems.first() {
            for &a in &first.ae_action {
                tick()?;
                push_uniq(&mut action_checks, to_check(a));
            }
        }
        for f in fair.iter().filter(|f| f.strong) {
            tick()?;
            push_uniq(&mut action_checks, ActionCheck::State(f.enabled));
        }
        if let Some(first) = pems.first() {
            for &a in &first.ea_action {
                tick()?;
                push_uniq(&mut action_checks, to_check(a));
            }
        }
        for pem in pems.iter().skip(1) {
            for &a in pem.ae_action.iter().chain(&pem.ea_action) {
                tick()?;
                push_uniq(&mut action_checks, to_check(a));
            }
        }
        for f in fair.iter().rev().filter(|f| f.strong) {
            tick()?;
            push_uniq(&mut action_checks, ActionCheck::Step(f.step));
        }
        for pem in pems {
            for a in pem.ae_action.into_iter().chain(pem.ea_action) {
                tick()?;
                push_uniq(&mut action, a);
            }
            for s in pem.ae_state {
                tick()?;
                push_uniq(&mut state, s);
            }
        }
        let tn = match tf {
            Some(tf) => node_lits(&tf, &mut compounds, tick)?,
            None => TableauNodes::default(),
        };
        solutions.push(Solution {
            action,
            action_checks,
            state,
            init_nodes: tn.init_nodes,
            nodes: tn.nodes,
            tableau_size: tn.tableau_size,
            raw_init_nodes: tn.raw_init_nodes,
            raw_nodes: tn.raw_nodes,
        });
    }
    Ok(Schedule {
        solutions,
        first_compound: compounds.first,
        compounds: compounds.list,
    })
}

/// Particle tableau nodes extracted for one [`Solution`]
#[derive(Default)]
struct TableauNodes {
    tableau_size: usize,
    init_nodes: usize,
    nodes: Vec<Vec<u32>>,
    raw_init_nodes: usize,
    raw_nodes: Vec<Vec<u32>>,
}

/// The particle tableau of `tf` as literal lists: each node's state predicates in particle
/// order, a constant TRUE dropped and the list cut at the first constant FALSE, past which
/// TLC reads nothing; a node that reads nothing is left out, and `nodes` deduplicates
/// identical lists while `raw_nodes` keeps every non-empty particle. The initial nodes come first
fn node_lits(
    tf: &Tf,
    compounds: &mut Compounds,
    tick: &mut dyn FnMut() -> R<()>,
) -> R<TableauNodes> {
    let (init_cnt, pars) = tb_graph(tf, tick)?;
    let tableau_size = pars.len();
    let mut nodes: Vec<Vec<u32>> = Vec::new();
    let mut init_nodes = 0usize;
    let mut raw_nodes: Vec<Vec<u32>> = Vec::new();
    let mut raw_init_nodes = 0usize;
    for (idx, preds) in pars.into_iter().enumerate() {
        let mut lits = Vec::new();
        for p in preds {
            match p {
                NodePred::Bool(true) => {}
                NodePred::Bool(false) => break,
                NodePred::Lit(a, pos) => lits.push(((a as u32) << 1) | u32::from(pos)),
                NodePred::Compound(f) => lits.push(compounds.lit(&f)),
            }
        }
        if lits.is_empty() {
            continue;
        }
        raw_nodes.push(lits.clone());
        if idx < init_cnt {
            raw_init_nodes += 1;
        }
        let mut seen = false;
        for n in &nodes {
            tick()?;
            if *n == lits {
                seen = true;
                break;
            }
        }
        if seen {
            continue;
        }
        nodes.push(lits);
        if idx < init_cnt {
            init_nodes += 1;
        }
    }
    Ok(TableauNodes {
        tableau_size,
        init_nodes,
        nodes,
        raw_init_nodes,
        raw_nodes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn solutions(checks: &[Tf]) -> Vec<Solution> {
        let s = build_solutions(&[], checks, 4, &mut || Ok(())).unwrap();
        assert!(s.compounds.is_empty(), "{:?}", s.compounds);
        s.solutions
    }

    #[test]
    fn solutions_preserve_tableau_predicate_order_and_solution_grouping() {
        let p = Tf::State(0, true);
        let q = Tf::State(1, true);
        let a = Tf::Step(0, true);
        #[derive(Debug, PartialEq, Eq)]
        struct Summary {
            action: Vec<u32>,
            action_checks: Vec<ActionCheck>,
            state: Vec<u32>,
            init_nodes: usize,
            nodes: Vec<Vec<u32>>,
        }
        let summary = |checks: &[Tf]| -> Vec<Summary> {
            solutions(checks)
                .into_iter()
                .map(|s| Summary {
                    action: s.action,
                    action_checks: s.action_checks,
                    state: s.state,
                    init_nodes: s.init_nodes,
                    nodes: s.nodes,
                })
                .collect()
        };
        let one = |init_nodes, nodes: Vec<Vec<u32>>| Summary {
            action: vec![],
            action_checks: vec![],
            state: vec![],
            init_nodes,
            nodes,
        };

        // <>P \/ <>Q -> []~P /\ []~Q: single initial node [~P, ~Q]
        let short1 = Tf::or(vec![Tf::eventually(p.clone()), Tf::eventually(q.clone())]).neg();
        assert_eq!(summary(&[short1]), vec![one(1, vec![vec![0, 2]])]);

        // <>Q \/ <>P -> []~Q /\ []~P: keeps Q before P even though atom 0 < atom 1
        let short2 = Tf::or(vec![Tf::eventually(q.clone()), Tf::eventually(p.clone())]).neg();
        assert_eq!(summary(&[short2]), vec![one(1, vec![vec![2, 0]])]);

        // P ~> Q -> <>(P /\ []~Q): initial node [P, ~Q], non-initial node [~Q]
        let leads = Tf::eventually(Tf::and(vec![p.clone(), Tf::always(q.neg())]));
        assert_eq!(summary(&[leads]), vec![one(1, vec![vec![1, 2], vec![2]])]);

        // <>P \/ (P ~> Q) -> []~P /\ <>(P /\ []~Q): P /\ ~P clashes, so Q appears in no node
        let short5 = Tf::and(vec![
            Tf::always(p.neg()),
            Tf::eventually(Tf::and(vec![p.clone(), Tf::always(q.neg())])),
        ]);
        assert_eq!(summary(&[short5]), vec![one(1, vec![vec![0]])]);

        // []<>P and []<><<A>>_x -> both in solution 0 checkAction, P before A
        let state_goal = Tf::always(Tf::eventually(p.clone())).neg();
        let step_goal = Tf::always(Tf::eventually(a.clone())).neg();
        assert_eq!(
            summary(&[state_goal, step_goal.clone()]),
            vec![Summary {
                action: vec![0, 1],
                action_checks: vec![ActionCheck::State(0), ActionCheck::Step(0)],
                state: vec![],
                init_nodes: 0,
                nodes: vec![],
            }]
        );

        // <>P (solution 0 tableau) before []<><<A>>_x (solution 1 checkAction)
        let target_goal = Tf::eventually(p).neg();
        assert_eq!(
            summary(&[target_goal, step_goal]),
            vec![
                one(1, vec![vec![0]]),
                Summary {
                    action: vec![1],
                    action_checks: vec![ActionCheck::Step(0)],
                    state: vec![],
                    init_nodes: 0,
                    nodes: vec![],
                },
            ]
        );
    }

    #[test]
    fn a_constant_false_beside_a_predicate_keeps_the_node_and_cuts_it_after_the_predicate() {
        let p = Tf::State(0, true);
        // P \/ <>TRUE negates to ~P /\ []FALSE: TLC keeps the initial node {~P, []FALSE,
        // FALSE, ...}, so ~P is read on every state before FALSE fails the node
        let neg = Tf::or(vec![p.clone(), Tf::eventually(Tf::Bool(true))]).neg();
        let s = solutions(&[neg]);
        assert_eq!(s.len(), 1);
        assert_eq!(s[0].init_nodes, 1, "{s:?}");
        assert_eq!(s[0].nodes[0], vec![0], "{s:?}");

        // <>TRUE \/ P negates to []FALSE /\ ~P: FALSE comes first in the particle's order of
        // TLC, ~P after it in the binary split, and the node still reads ~P only where the
        // particle lists it before FALSE
        let neg_b = Tf::or(vec![Tf::eventually(Tf::Bool(true)), p.clone()]).neg();
        let s_b = solutions(&[neg_b]);
        assert_eq!(s_b.len(), 1);
        assert!(
            s_b[0].nodes.iter().flatten().any(|&l| l == 0),
            "TLC reads ~P before the FALSE in some node: {s_b:?}"
        );

        // [](P \/ <>TRUE) negates to <>(~P /\ []FALSE): the node holding ~P is reachable only
        // after <>, so TLC reads ~P on every successor all the same
        let neg_h = Tf::always(Tf::or(vec![p.clone(), Tf::eventually(Tf::Bool(true))])).neg();
        let s_h = solutions(&[neg_h]);
        assert!(s_h[0].nodes.iter().flatten().any(|&l| l == 0), "{s_h:?}");

        // []P \/ <>TRUE negates to <>~P /\ []FALSE, whose FALSE fails every node before ~P is
        // read in the order TLC builds the particle, so it raises nothing (orC)
        let neg_c = Tf::or(vec![Tf::always(p.clone()), Tf::eventually(Tf::Bool(true))]).neg();
        let s_c = solutions(&[neg_c]);
        assert!(
            s_c.iter()
                .all(|s| s.nodes.iter().flatten().all(|&l| l >> 1 != 0)),
            "{s_c:?}"
        );
    }

    #[test]
    fn a_failing_tick_stops_the_schedule_build_at_once() {
        // (<>P0 \/ []P1) /\ (<>P2 \/ []P3) /\ ...: a DNF of 2^5 disjuncts, each with its tableau
        let f = Tf::and(
            (0..5)
                .map(|i| {
                    Tf::or(vec![
                        Tf::eventually(Tf::State(2 * i, true)),
                        Tf::always(Tf::State(2 * i + 1, true)),
                    ])
                })
                .collect(),
        );
        let mut calls = 0usize;
        let full = build_solutions(&[], std::slice::from_ref(&f), 10, &mut || {
            calls += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(full.solutions.len(), 32, "{full:?}");
        assert!(calls > 1000, "the whole build ticks {calls} times");

        // each budget stops the build on the tick that exceeds it, in the DNF, in a particle's
        // closure or in a search for an equal particle, with the tick's own error
        for budget in [0, 1, 40, calls / 2, calls - 1] {
            let mut ticks = 0usize;
            let r = build_solutions(&[], std::slice::from_ref(&f), 10, &mut || {
                ticks += 1;
                if ticks > budget {
                    Err("the deadline passed".to_string())
                } else {
                    Ok(())
                }
            });
            assert_eq!(r, Err("the deadline passed".to_string()), "budget {budget}");
            assert_eq!(
                ticks,
                budget + 1,
                "budget {budget}: ticks after the first failure"
            );
        }
    }

    #[test]
    fn grouping_disjuncts_by_tableau_formula_ticks_at_each_comparison() {
        // []P0 \/ ... \/ []P199: 200 disjuncts with distinct formulas, each compared with the
        // groups before it, 199 * 200 / 2 comparisons in all
        let n = 200;
        let f = Tf::or((0..n).map(|i| Tf::always(Tf::State(i, true))).collect());
        let mut calls = 0usize;
        let s = build_solutions(&[], &[f], n, &mut || {
            calls += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(s.solutions.len(), n);
        assert!(calls >= n * (n - 1) / 2, "{calls} ticks");
    }

    #[test]
    fn merging_fairness_into_a_solution_ticks_and_stops_at_the_deadline() {
        // <>[]P under 500 weak fairness constraints, which the solution's atoms begin with
        let fair: Vec<Fair> = (0..500)
            .map(|i| Fair {
                strong: false,
                enabled: i + 1,
                step: i,
            })
            .collect();
        let f = Tf::eventually(Tf::always(Tf::State(0, true)));
        let mut calls = 0usize;
        let s = build_solutions(&fair, std::slice::from_ref(&f), 501, &mut || {
            calls += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(
            s.solutions[0].action.len(),
            1000 + 1,
            "{:?}",
            s.solutions[0]
        );
        assert_eq!(s.solutions[0].action[..2], [2, 1]);
        assert!(calls >= 500, "{calls} ticks");
        // a deadline passing during the merge stops it on the next tick
        let mut ticks = 0usize;
        let before = calls - 500;
        let r = build_solutions(&fair, &[f], 501, &mut || {
            ticks += 1;
            if ticks > before {
                Err("the deadline passed".to_string())
            } else {
                Ok(())
            }
        });
        assert_eq!(r, Err("the deadline passed".to_string()));
        assert_eq!(ticks, before + 1);
    }

    #[test]
    fn a_state_level_junction_in_a_particle_is_one_compound_predicate() {
        let (c, p, q) = (Tf::State(0, true), Tf::State(1, true), Tf::State(2, true));
        // (c \/ ~q) under <> beside [](~p): TLC's particles hold the disjunction whole, which
        // reads c before ~q and stops at a true c
        let f = Tf::eventually(Tf::and(vec![
            Tf::or(vec![c.clone(), q.neg()]),
            Tf::always(p.neg()),
        ]));
        let s = build_solutions(&[], &[f], 3, &mut || Ok(())).unwrap();
        assert_eq!(
            s.compounds,
            vec![Compound {
                and: false,
                parts: [1, 4],
            }]
        );
        assert_eq!(s.first_compound, 3);
        let compound_lit = (3 << 1) | 1;
        assert!(
            s.solutions[0]
                .nodes
                .iter()
                .any(|n| n.contains(&compound_lit)),
            "{s:?}"
        );
    }

    #[test]
    fn strong_fairness_places_enabled_before_property_and_step_after() {
        let sf = Fair {
            strong: true,
            enabled: 1,
            step: 0,
        };
        // ~([]<>P) = <>[]~P: PEM 0 has EAAction [~ENABLED, ~P], PEM 1 adds AEAction [step]
        let neg_prop = Tf::eventually(Tf::always(Tf::State(0, false)));
        let s = build_solutions(&[sf], &[neg_prop], 2, &mut || Ok(())).unwrap();
        assert_eq!(
            s.solutions[0].action_checks,
            vec![
                ActionCheck::State(1),
                ActionCheck::State(0),
                ActionCheck::Step(0),
            ]
        );
    }
}
