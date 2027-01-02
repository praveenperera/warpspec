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

use std::cell::RefCell;
use std::collections::HashSet;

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

impl ActionCheck {
    /// Evaluate in TLC order and return the edge bit, if any, to record
    ///
    /// A disabled weak action contributes a false edge bit without reading its subscript
    pub fn evaluate<E>(
        self,
        state: impl FnOnce(usize) -> Result<bool, E>,
        action: impl FnOnce(usize) -> Result<bool, E>,
    ) -> Result<Option<(usize, bool)>, E> {
        Ok(match self {
            Self::State(k) => {
                state(k)?;
                None
            }
            Self::Step(k) => Some((k, action(k)?)),
            Self::Wf { enabled, step } => Some((step, state(enabled)? && action(step)?)),
        })
    }
}

/// One TLC `OrderOfSolution`, matching `Liveness.processLiveness` and `LiveCheck`: its
/// `checkAction` atoms (`atom << 1 | step`, 0 for a state atom and 1 for a step atom), its
/// structured `action_checks` (preserving `WF`'s short-circuit), its `checkState` state atoms,
/// and its particle tableau: every particle of TLC's `TBGraph` in its order, the first
/// `init_particles` initial, with the particles each may step to. `nodes` lists the distinct
/// predicate lists of the particles that read one, the first `init_nodes` initial, each its
/// ordered state predicates as literals `atom << 1 | positive`, cut at its first constant
/// FALSE. A literal's atom may be a [`Compound`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Solution {
    pub action: Vec<u32>,
    pub action_checks: Vec<ActionCheck>,
    pub state: Vec<u32>,
    pub init_nodes: usize,
    pub nodes: Vec<Vec<u32>>,
    /// Every particle of TLC's `TBGraph`, in its order, empty when the solution has no tableau
    pub particles: Vec<Particle>,
    /// How many of [`Self::particles`] are initial (`TBGraph.getInitCnt`)
    pub init_particles: usize,
    /// The checks, ascending, with a disjunct here that has no `[]<>` or `<>[]` part
    /// (`OrderOfSolution.hasEmptyPEM`), so reaching an accepting particle violates the first
    pub safety_checks: Vec<usize>,
    /// The disjuncts this solution decides, each with the check it is of
    pub disjuncts: Vec<(usize, Tf)>,
}

/// An atom TLC's simulator evaluates on a finished behavior, on states given by their
/// positions in it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BehaviorRead {
    State {
        at: usize,
        atom: usize,
    },
    /// A stuttering step has one position at both ends
    Step {
        from: usize,
        to: usize,
        atom: usize,
    },
}

/// One particle of TLC's tableau graph (`TBGraphNode`): its state predicates in particle
/// order, the particles it may step to in `TBGraph`'s order, and whether it accepts every
/// behavior from here on
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Particle {
    /// The literals `TBGraphNode.isConsistent` tests in order, cut at a constant FALSE
    pub lits: Vec<u32>,
    /// Whether a constant FALSE follows `lits`, so no state is consistent with the particle
    pub blocked: bool,
    /// The particles `nextAt` gives, as indices into [`Solution::particles`]
    pub next: Vec<u32>,
    /// `TBGraphNode.isAccepting`: the particle holds no formula and steps only to itself
    pub accepting: bool,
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
    /// `TBGraphNode.isConsistent`: tests particle `p`'s predicates in order, including the
    /// short circuits inside compound predicates, and fails a blocked particle once they hold
    pub fn consistent<E>(
        &self,
        p: &Particle,
        state: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<bool, E> {
        Ok(self.test_node(&p.lits, state)? && !p.blocked)
    }

    /// Test a particle in TLC order, including short circuits inside compound predicates
    pub fn test_node<E>(
        &self,
        literals: &[u32],
        mut state: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<bool, E> {
        for &lit in literals {
            if !self.literal(lit, &mut state)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Evaluates `solution`'s atoms on a finished behavior in the order of TLC's simulator
    /// (`LiveCheck1.constructBEGraph`), stopping at the first that raises. `path` numbers the
    /// behavior's states, equal states alike.
    ///
    /// Without a tableau each distinct state and step is read once, a new state's stuttering
    /// step before the step into it. With one, every position reads its state and both steps,
    /// and a particle is tested only where the behavior reaches it
    pub fn read_behavior<E>(
        &self,
        solution: &Solution,
        path: &[u32],
        read: impl FnMut(BehaviorRead) -> Result<bool, E>,
    ) -> Result<(), E> {
        let Some(&first) = path.first() else {
            return Ok(());
        };
        let read = RefCell::new(read);
        let ask = |r: BehaviorRead| (read.borrow_mut())(r);
        let states = |at: usize| {
            let mut atoms = solution.state.iter();
            atoms.try_for_each(|&k| {
                let atom = k as usize;
                ask(BehaviorRead::State { at, atom }).map(drop)
            })
        };
        let actions = |from: usize, to: usize| {
            let mut checks = solution.action_checks.iter();
            checks.try_for_each(|check| {
                let source = |atom| ask(BehaviorRead::State { at: from, atom });
                let step = |atom| ask(BehaviorRead::Step { from, to, atom });
                check.evaluate(source, step).map(drop)
            })
        };
        states(0)?;
        actions(0, 0)?;
        if solution.particles.is_empty() {
            let mut met = HashSet::from([first]);
            let mut steps = HashSet::from([(first, first)]);
            for (source, pair) in path.windows(2).enumerate() {
                let (from, to) = (pair[0], pair[1]);
                let target = source + 1;
                if met.insert(to) {
                    states(target)?;
                    actions(target, target)?;
                    steps.insert((to, to));
                }
                if steps.insert((from, to)) {
                    actions(source, target)?;
                }
            }
            return Ok(());
        }
        let mut nodes = HashSet::new();
        // adds to `found` each of `particles` the state at `at` is consistent with, once a state
        let mut enter = |at: usize, particles: &[u32], found: &mut Vec<u32>| {
            for &p in particles {
                let node = (path[at], p);
                let particle = &solution.particles[p as usize];
                if !nodes.contains(&node)
                    && self.consistent(particle, |atom| ask(BehaviorRead::State { at, atom }))?
                {
                    nodes.insert(node);
                    found.push(p);
                }
            }
            Ok(())
        };
        let initial: Vec<u32> = (0..).take(solution.init_particles).collect();
        let mut sources = Vec::new();
        enter(0, &initial, &mut sources)?;
        for at in 1..path.len() {
            states(at)?;
            actions(at - 1, at)?;
            let mut found = Vec::new();
            for &p in &sources {
                enter(at, &solution.particles[p as usize].next, &mut found)?;
            }
            actions(at, at)?;
            let mut next = 0;
            while let Some(&p) = found.get(next) {
                enter(at, &solution.particles[p as usize].next, &mut found)?;
                next += 1;
            }
            sources = found;
        }
        Ok(())
    }

    fn literal<E>(
        &self,
        lit: u32,
        state: &mut impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<bool, E> {
        let atom = (lit >> 1) as usize;
        let value = if atom < self.first_compound {
            state(atom)?
        } else {
            let c = self.compounds[atom - self.first_compound];
            let left = self.literal(c.parts[0], state)?;
            if left == c.and {
                self.literal(c.parts[1], state)?
            } else {
                left
            }
        };
        Ok(value == (lit & 1 != 0))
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

#[derive(Clone, Copy)]
enum Rule {
    Alpha,
    Beta,
}

impl PForm {
    // Alpha requires both terms, beta either. The inverse rules use the same pairs.
    fn expansion(&self, rule: Rule) -> Option<(Self, Self)> {
        match (rule, self) {
            (Rule::Alpha, Self::Always(x)) | (Rule::Beta, Self::Eventually(x)) => {
                Some(((**x).clone(), Self::Next(Box::new(self.clone()))))
            }
            (Rule::Alpha, Self::And(x, y)) | (Rule::Beta, Self::Or(x, y)) => {
                Some(((**x).clone(), (**y).clone()))
            }
            _ => None,
        }
    }

    /// Converts `f` into TLC's binary form (`LNConj.makeBinary` / `LNDisj.makeBinary`),
    /// splitting multi-way junctions at `len / 2` to match TLC's expansion order
    fn make_binary(f: &Tf) -> Self {
        fn split(xs: &[Tf], join: fn(Box<PForm>, Box<PForm>) -> PForm) -> PForm {
            debug_assert!(!xs.is_empty());
            if xs.len() == 1 {
                return PForm::make_binary(&xs[0]);
            }
            let mid = xs.len() / 2;
            let l = Box::new(split(&xs[..mid], join));
            let r = Box::new(split(&xs[mid..], join));
            join(l, r)
        }
        match f {
            Tf::Bool(b) => PForm::Bool(*b),
            Tf::State(a, p) => PForm::State(*a, *p),
            Tf::Step(a, p) => PForm::Step(*a, *p),
            Tf::And(xs) => split(xs, PForm::And),
            Tf::Or(xs) => split(xs, PForm::Or),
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

/// One particle of [`tb_graph`]: its state predicates in particle order, whether it holds no
/// formula at all (`TBPar.isEmpty`), and the particles it steps to
struct RawParticle {
    preds: Vec<NodePred>,
    empty: bool,
    next: Vec<u32>,
}

/// TLC's particle tableau (`TBGraph.java`, `TBPar.java`, `TBGraphNode.java`) for `tf`: the
/// number of initial particles and each particle in `TBGraph`'s order. `tick` is called at
/// each step of each particle's closure and of each search for an equal particle
fn tb_graph(tf: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<(usize, Vec<RawParticle>)> {
    /// Whether `pars` holds a particle equal to `par`, calling `tick` at each comparison
    fn known(pars: &[Vec<PForm>], par: &[PForm], tick: &mut dyn FnMut() -> R<()>) -> R<bool> {
        Ok(find(pars, par, tick)?.is_some())
    }
    /// The first particle of `pars` equal to `par` (`TBGraph.findOrCreateNode`), calling
    /// `tick` at each comparison
    fn find(
        pars: &[Vec<PForm>],
        par: &[PForm],
        tick: &mut dyn FnMut() -> R<()>,
    ) -> R<Option<usize>> {
        for (i, p) in pars.iter().enumerate() {
            tick()?;
            if par_eq(p, par) {
                return Ok(Some(i));
            }
        }
        Ok(None)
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
            if let Some((k1, k2)) = t[i].expansion(Rule::Alpha) {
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
            if let Some((k1, k2)) = t[i].expansion(Rule::Beta)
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
        for ln in pos {
            if let Some((x, y)) = ln.expansion(Rule::Alpha) {
                alphas.push((ln, x, y));
            } else if let Some((x, y)) = ln.expansion(Rule::Beta) {
                betas.push((ln, x, y));
            }
        }
        let mut out = Vec::new();
        closure(init, &alphas, &betas, &mut out, tick)?;
        Ok(out)
    }

    let root = PForm::make_binary(tf);
    let mut pars = particle_closure(vec![root], tick)?;
    let init_cnt = pars.len();
    let mut nexts: Vec<Vec<u32>> = Vec::new();
    let mut i = 0;
    while i < pars.len() {
        let imps: Vec<PForm> = pars[i]
            .iter()
            .filter_map(|ln| match ln {
                PForm::Next(body) => Some((**body).clone()),
                _ => None,
            })
            .collect();
        let mut next = Vec::new();
        for s in particle_closure(imps, tick)? {
            let at = match find(&pars, &s, tick)? {
                Some(at) => at,
                None => {
                    if pars.len() >= MAX_NODES {
                        return Err(format!(
                            "the tableau of a liveness check has more than {MAX_NODES} nodes"
                        ));
                    }
                    pars.push(s);
                    pars.len() - 1
                }
            };
            next.push(at as u32);
        }
        nexts.push(next);
        i += 1;
    }
    let particles = pars
        .into_iter()
        .zip(nexts)
        .map(|(par, next)| RawParticle {
            empty: par.is_empty(),
            preds: par
                .into_iter()
                .filter(|ln| ln.level() <= 1)
                .map(|ln| match ln {
                    PForm::Bool(b) => NodePred::Bool(b),
                    PForm::State(a, p) => NodePred::Lit(a, p),
                    junction => NodePred::Compound(junction),
                })
                .collect(),
            next,
        })
        .collect();
    Ok((init_cnt, particles))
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
/// stops the build through by returning its error. `step_guards` pairs each weak fairness
/// action with the ENABLED predicate that precedes it in the same action check
pub fn build_solutions(
    fair: &[Fair],
    checks_tf: &[Tf],
    step_guards: &[Option<usize>],
    state_atoms: usize,
    tick: &mut dyn FnMut() -> R<()>,
) -> R<Schedule> {
    struct Pem {
        ae_action: Vec<u32>,
        ae_state: Vec<u32>,
        ea_action: Vec<u32>,
        /// Whether the disjunct has a `[]<>` or `<>[]` part, which reads no atom when its body
        /// is a constant, so the lists above cannot tell
        cyclic: bool,
        tfs: Vec<Tf>,
        check: usize,
        /// The whole disjunct
        formula: Tf,
    }
    let mut tfbin: Vec<Option<Tf>> = Vec::new();
    let mut pembin: Vec<Vec<Pem>> = Vec::new();
    for (check, f) in checks_tf.iter().enumerate() {
        for conj in to_dnf(f, tick)? {
            let mut pem = Pem {
                check,
                formula: Tf::and(conj.clone()),
                ae_action: Vec::new(),
                ae_state: Vec::new(),
                ea_action: Vec::new(),
                cyclic: false,
                tfs: Vec::new(),
            };
            for c in conj {
                match &c {
                    Tf::Eventually(inner) if c.is_promise_free_pem() => {
                        let Tf::Always(body) = &**inner else {
                            unreachable!("<>[] checked above")
                        };
                        pem.cyclic = true;
                        body.ordered_atoms(&mut pem.ea_action);
                    }
                    Tf::Always(inner) if c.is_promise_free_pem() => {
                        let Tf::Eventually(body) = &**inner else {
                            unreachable!("[]<> checked above")
                        };
                        pem.cyclic = true;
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
                // with no fairness and no part at all the disjunct is TRUE itself, which TLC
                // classifies as a tableau formula like any other (`classifyExpr`), so its
                // tableau reaches the empty accepting particle on the first expansion
                0 if fair.is_empty() && !pem.cyclic => Some(Tf::Bool(true)),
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
        // a weak pair remains adjacent under negation. Keep it together when merging
        // disjuncts so no later pass needs to rewrite the order of a finished solution
        let add_checks = |action_checks: &mut Vec<ActionCheck>,
                          atoms: &[u32],
                          tick: &mut dyn FnMut() -> R<()>|
         -> R<()> {
            let mut atoms = atoms.iter().copied().peekable();
            while let Some(a) = atoms.next() {
                tick()?;
                let k = (a >> 1) as usize;
                let check = if a & 1 != 0 {
                    if step_guards.get(k).copied().flatten().is_some() {
                        return Err("weak fairness action without its ENABLED guard".into());
                    }
                    ActionCheck::Step(k)
                } else if let Some(&next) = atoms.peek()
                    && next & 1 != 0
                    && let step = (next >> 1) as usize
                    && step_guards.get(step) == Some(&Some(k))
                {
                    atoms.next();
                    ActionCheck::Wf { enabled: k, step }
                } else {
                    ActionCheck::State(k)
                };
                push_uniq(action_checks, check);
            }
            Ok(())
        };
        // In TLC's DNF (`LNConj.toDNF`) + `addToBin(AEAction); addToBin(EAAction)`:
        // PEM 0 takes every SF's first disjunct (`<>[]~ENABLED`, in EAAction), so order is:
        // WFs -> pems[0].ae_action -> SFs' ENABLED -> pems[0].ea_action -> pems[1..] -> SFs' steps (rightmost first)
        if let Some(first) = pems.first() {
            add_checks(&mut action_checks, &first.ae_action, tick)?;
        }
        for f in fair.iter().filter(|f| f.strong) {
            tick()?;
            push_uniq(&mut action_checks, ActionCheck::State(f.enabled));
        }
        if let Some(first) = pems.first() {
            add_checks(&mut action_checks, &first.ea_action, tick)?;
        }
        for pem in pems.iter().skip(1) {
            add_checks(&mut action_checks, &pem.ae_action, tick)?;
            add_checks(&mut action_checks, &pem.ea_action, tick)?;
        }
        for f in fair.iter().rev().filter(|f| f.strong) {
            tick()?;
            push_uniq(&mut action_checks, ActionCheck::Step(f.step));
        }
        // fairness puts a `[]<>` part in every disjunct of `livespec /\ ~prop`
        let mut safety_checks = Vec::new();
        for p in pems.iter().filter(|p| fair.is_empty() && !p.cyclic) {
            push_uniq(&mut safety_checks, p.check);
        }
        let mut disjuncts = Vec::with_capacity(pems.len());
        for pem in pems {
            disjuncts.push((pem.check, pem.formula));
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
            particles: tn.particles,
            init_particles: tn.init_particles,
            safety_checks,
            disjuncts,
        });
    }
    Ok(Schedule {
        solutions,
        first_compound: compounds.first,
        compounds: compounds.list,
    })
}

/// Particle tableau extracted for one [`Solution`]
#[derive(Default)]
struct TableauNodes {
    init_nodes: usize,
    nodes: Vec<Vec<u32>>,
    init_particles: usize,
    particles: Vec<Particle>,
}

/// The particle tableau of `tf`: every particle with its literals, each list cut at the
/// first constant FALSE, past which TLC reads nothing, a constant TRUE dropped. `nodes`
/// holds the distinct non-empty lists, the initial ones first
fn node_lits(
    tf: &Tf,
    compounds: &mut Compounds,
    tick: &mut dyn FnMut() -> R<()>,
) -> R<TableauNodes> {
    let (init_cnt, pars) = tb_graph(tf, tick)?;
    let mut nodes: Vec<Vec<u32>> = Vec::new();
    let mut init_nodes = 0usize;
    let mut particles = Vec::with_capacity(pars.len());
    for (idx, par) in pars.into_iter().enumerate() {
        let mut lits = Vec::new();
        let mut blocked = false;
        for p in par.preds {
            match p {
                NodePred::Bool(true) => {}
                NodePred::Bool(false) => {
                    blocked = true;
                    break;
                }
                NodePred::Lit(a, pos) => lits.push(((a as u32) << 1) | u32::from(pos)),
                NodePred::Compound(f) => lits.push(compounds.lit(&f)),
            }
        }
        let accepting = par.empty && par.next == [idx as u32];
        if !lits.is_empty() {
            let mut seen = false;
            for n in &nodes {
                tick()?;
                if *n == lits {
                    seen = true;
                    break;
                }
            }
            if !seen {
                nodes.push(lits.clone());
                if idx < init_cnt {
                    init_nodes += 1;
                }
            }
        }
        particles.push(Particle {
            lits,
            blocked,
            next: par.next,
            accepting,
        });
    }
    Ok(TableauNodes {
        init_nodes,
        nodes,
        init_particles: init_cnt,
        particles,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn solutions(checks: &[Tf]) -> Vec<Solution> {
        let s = build_solutions(&[], checks, &[], 4, &mut || Ok(())).unwrap();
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

    /// TLC classifies a disjunct TRUE as a tableau formula, so the first expansion reaches its
    /// empty accepting particle, while a constant under `<>[]` or `[]<>` needs a cycle
    #[test]
    fn a_disjunct_that_is_true_gets_a_tableau_and_a_constant_cycle_does_not() {
        let [s] = &solutions(&[Tf::Bool(true)])[..] else {
            panic!("one solution")
        };
        assert_eq!(s.safety_checks, [0]);
        // no particle reads an atom, and the initial one steps to the accepting sink
        assert_eq!(s.init_particles, 1);
        let sink = s
            .particles
            .iter()
            .position(|p| p.accepting)
            .expect("a sink");
        assert_eq!(s.particles[0].next, [sink as u32]);
        assert!(s.particles.iter().all(|p| p.lits.is_empty() && !p.blocked));

        for f in [
            Tf::eventually(Tf::always(Tf::Bool(true))),
            Tf::always(Tf::eventually(Tf::Bool(true))),
        ] {
            let [s] = &solutions(std::slice::from_ref(&f))[..] else {
                panic!("one solution for {f:?}")
            };
            assert_eq!(s.safety_checks, [0; 0], "{f:?}");
            assert_eq!(s.particles, [], "{f:?}");
        }

        let fair = [Fair {
            strong: false,
            enabled: 0,
            step: 0,
        }];
        let s = build_solutions(&fair, &[Tf::Bool(true)], &[Some(0)], 1, &mut || Ok(())).unwrap();
        let [s] = &s.solutions[..] else {
            panic!("one solution under fairness")
        };
        assert_eq!(s.safety_checks, [0; 0]);
        assert_eq!(s.particles, []);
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
        let full = build_solutions(&[], std::slice::from_ref(&f), &[], 10, &mut || {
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
            let r = build_solutions(&[], std::slice::from_ref(&f), &[], 10, &mut || {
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
        let s = build_solutions(&[], &[f], &[], n, &mut || {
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
        let s = build_solutions(&fair, std::slice::from_ref(&f), &[], 501, &mut || {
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
        let r = build_solutions(&fair, &[f], &[], 501, &mut || {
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
        let s = build_solutions(&[], &[f], &[], 3, &mut || Ok(())).unwrap();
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
    fn compound_and_particle_short_circuits_precede_a_failing_atom() {
        let schedule = Schedule {
            first_compound: 2,
            compounds: vec![Compound {
                and: false,
                parts: [1, 3],
            }],
            ..Schedule::default()
        };
        let run = |value| schedule.test_node(&[4, 3], |k| if k == 0 { Ok(value) } else { Err(k) });
        assert_eq!(run(true), Ok(false));
        assert_eq!(run(false), Err(1));
    }

    /// The reads of one check's only solution on `path`, where every state atom is `held`
    fn reads(check: Tf, path: &[u32], held: bool) -> Vec<BehaviorRead> {
        let schedule = build_solutions(&[], &[check], &[], 4, &mut || Ok(())).unwrap();
        let [solution] = &schedule.solutions[..] else {
            panic!("one solution: {schedule:?}")
        };
        let mut reads = Vec::new();
        let done: Result<(), ()> = schedule.read_behavior(solution, path, |r| {
            reads.push(r);
            Ok(matches!(r, BehaviorRead::State { .. }) && held)
        });
        assert_eq!(done, Ok(()));
        reads
    }

    #[test]
    fn a_behavior_without_a_tableau_reads_each_new_state_and_step_once() {
        let step = |from, to| BehaviorRead::Step { from, to, atom: 0 };
        // []<><<A>>_v on the states 0 1 0 1
        let check = Tf::always(Tf::eventually(Tf::Step(0, true))).neg();
        assert_eq!(
            reads(check, &[0, 1, 0, 1], false),
            [step(0, 0), step(1, 1), step(0, 1), step(1, 2)]
        );
    }

    #[test]
    fn a_behavior_tests_a_particle_only_where_it_reaches_it() {
        let state = |at| BehaviorRead::State { at, atom: 0 };
        // the one initial particle of []~P is consistent with no state where P holds
        let check = Tf::eventually(Tf::State(0, true)).neg();
        assert_eq!(reads(check.clone(), &[0, 1, 2], true), [state(0)]);
        // where it is, each later state is tested until the behavior meets it again
        assert_eq!(
            reads(check, &[0, 1, 2, 0], false),
            [state(0), state(1), state(2)]
        );
    }

    #[test]
    fn a_weak_guard_decides_whether_the_step_can_raise() {
        let check = ActionCheck::Wf {
            enabled: 2,
            step: 1,
        };
        assert_eq!(check.evaluate(|_| Ok(false), Err), Ok(Some((1, false))));
        assert_eq!(check.evaluate(|_| Ok(true), Err), Err(1));
        assert_eq!(check.evaluate(Err, Err), Err(2));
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
        let s = build_solutions(&[sf], &[neg_prop], &[], 2, &mut || Ok(())).unwrap();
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
