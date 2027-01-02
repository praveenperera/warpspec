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
//!
//! The same holds for each body of a `[]<>` or `<>[]` part (`OrderOfSolution.checkState` and
//! `checkAction`). `LNDisj.toDNF` joins every `[]<>` disjunct of a disjunction into one
//! `[]<>` of their disjunction, its last disjunct. A body over states alone is a
//! [`Compound`], one that reads a step a joined step atom numbered after the model's own

pub(crate) mod dnf;

use std::collections::BTreeSet;

use crate::gba::{MAX_NODES, R};
use crate::tf::{Tf, push_uniq};
use dnf::{Owned, Pem};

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
    /// A state predicate or [`Compound`] evaluated on `s0` (from `<>[]P`, `SF`'s `~ENABLED`,
    /// etc.)
    State(usize),
    /// An action predicate or joined one ([`Schedule::joined`]) evaluated on `(s0, s1)` (from
    /// `[]<>A`, `<>[]A`, `SF`'s `<<A>>_v`)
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
    /// The predicates `checkState` evaluates on `s0` in order, each a state atom or a
    /// [`Compound`]
    pub state_checks: Vec<usize>,
    pub init_nodes: usize,
    pub nodes: Vec<Vec<u32>>,
    /// Every particle of TLC's `TBGraph`, in its order, empty when the solution has no tableau
    pub particles: Vec<Particle>,
    /// How many of [`Self::particles`] are initial (`TBGraph.getInitCnt`)
    pub init_particles: usize,
    /// The checks, ascending, with a disjunct here that has no `[]<>` or `<>[]` part
    /// (`OrderOfSolution.hasEmptyPEM`), so reaching an accepting particle violates the first
    pub safety_checks: Vec<usize>,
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
    pub first_joined: usize,
    /// Junctions of state and step atoms TLC evaluates as one `checkAction` entry, junction
    /// `i` being step atom `first_joined + i`
    pub joined: Vec<Tf>,
}

/// An atom of the model a check reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Read {
    State(usize),
    Step(usize),
}

impl Schedule {
    /// Whether state atom `k` is a [`Compound`]
    pub fn is_compound(&self, k: usize) -> bool {
        k >= self.first_compound && k - self.first_compound < self.compounds.len()
    }

    /// Whether some solution evaluates a junction of atoms as one check
    pub fn joins(&self) -> bool {
        !self.joined.is_empty()
            || self.solutions.iter().any(|s| {
                s.state_checks.iter().any(|&k| self.is_compound(k))
                    || (s.action_checks.iter())
                        .any(|c| matches!(*c, ActionCheck::State(k) if self.is_compound(k)))
            })
    }

    /// The junction joined step atom `k` stands for
    pub fn joined(&self, k: usize) -> Option<&Tf> {
        self.joined.get(k.checked_sub(self.first_joined)?)
    }

    /// The value of state atom or compound `k`, reading the model's atoms in TLC's order
    pub fn check_state<E>(
        &self,
        k: usize,
        mut state: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<bool, E> {
        self.value(k, &mut state)
    }

    /// [`ActionCheck::evaluate`] for any entry of this schedule, reading the model's atoms in
    /// TLC's order
    pub fn check_action<E>(
        &self,
        check: ActionCheck,
        mut read: impl FnMut(Read) -> Result<bool, E>,
    ) -> Result<Option<(usize, bool)>, E> {
        fn body<E>(f: &Tf, read: &mut impl FnMut(Read) -> Result<bool, E>) -> Result<bool, E> {
            match f {
                Tf::Bool(b) => Ok(*b),
                Tf::State(k, p) => Ok(read(Read::State(*k))? == *p),
                Tf::Step(k, p) => Ok(read(Read::Step(*k))? == *p),
                Tf::And(xs) | Tf::Or(xs) => {
                    let and = matches!(f, Tf::And(_));
                    for x in xs {
                        if body(x, read)? != and {
                            return Ok(!and);
                        }
                    }
                    Ok(and)
                }
                Tf::Always(_) | Tf::Eventually(_) => {
                    unreachable!("a temporal operator in an action check")
                }
            }
        }
        match check {
            ActionCheck::State(k) => {
                self.value(k, &mut |k| read(Read::State(k)))?;
                Ok(None)
            }
            ActionCheck::Step(k) => Ok(Some((
                k,
                match self.joined(k) {
                    Some(f) => body(f, &mut read)?,
                    None => read(Read::Step(k))?,
                },
            ))),
            ActionCheck::Wf { enabled, step } => Ok(Some((
                step,
                read(Read::State(enabled))? && read(Read::Step(step))?,
            ))),
        }
    }

    /// How many step bits a schedule over `steps` step atoms records
    pub fn step_bits(&self, steps: usize) -> usize {
        if self.joined.is_empty() {
            steps
        } else {
            self.first_joined + self.joined.len()
        }
    }

    /// How many state bits a schedule over `states` state atoms names
    pub fn state_bits(&self, states: usize) -> usize {
        if self.compounds.is_empty() {
            states
        } else {
            self.first_compound + self.compounds.len()
        }
    }

    /// Every action check of the solutions, each once, in the order they are first run
    pub fn action_checks(&self) -> Vec<ActionCheck> {
        let mut all = Vec::new();
        for &c in self.solutions.iter().flat_map(|s| &s.action_checks) {
            push_uniq(&mut all, c);
        }
        all
    }

    /// Every state check of the solutions, each once, in the order they are first run
    pub fn state_checks(&self) -> Vec<usize> {
        let mut all = Vec::new();
        for &k in self.solutions.iter().flat_map(|s| &s.state_checks) {
            push_uniq(&mut all, k);
        }
        all
    }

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

    fn literal<E>(
        &self,
        lit: u32,
        state: &mut impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<bool, E> {
        let value = self.value((lit >> 1) as usize, state)?;
        Ok(value == (lit & 1 != 0))
    }

    fn value<E>(
        &self,
        atom: usize,
        state: &mut impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<bool, E> {
        Ok(if atom < self.first_compound {
            state(atom)?
        } else {
            let c = self.compounds[atom - self.first_compound];
            let left = self.literal(c.parts[0], state)?;
            if left == c.and {
                self.literal(c.parts[1], state)?
            } else {
                left
            }
        })
    }
}

/// Plain DNF expansion of `f` for the automata, keeping operand order, the first
/// conjunct's disjuncts varying slowest, with a cap so pathological formulas fail cleanly
/// instead of exhausting memory. `tick` is called at each node and each disjunct it builds,
/// which a caller with a deadline stops the expansion through by returning its error
pub fn to_dnf(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Vec<Vec<Tf>>> {
    let too_many = dnf::too_many;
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

/// Builds TLC's `OrderOfSolution[]` schedule (`Liveness.processLiveness`) for the disjunction
/// of the checks `checks_tf` under the SPECIFICATION's `fair` constraints, over `state_atoms`
/// state atoms, grouping DNF disjuncts by their tableau formula. `tick` is called through each
/// DNF expansion and each particle tableau, which a caller with a deadline stops the build
/// through by returning its error. `step_guards` pairs each weak fairness action with the
/// ENABLED predicate that precedes it in the same action check
pub fn build_solutions(
    fair: &[Fair],
    checks_tf: &[Tf],
    step_guards: &[Option<usize>],
    state_atoms: usize,
    tick: &mut dyn FnMut() -> R<()>,
) -> R<Schedule> {
    let checks = checks_tf
        .iter()
        .enumerate()
        .map(|(i, f)| Owned::of(f.clone().simplified(), i))
        .collect();
    let spec = fair.iter().map(|f| fair_part(*f)).collect();
    let mut guards = step_guards.to_vec();
    for f in fair.iter().filter(|f| !f.strong) {
        if guards.len() <= f.step {
            guards.resize(f.step + 1, None);
        }
        guards[f.step] = Some(f.enabled);
    }
    let groups = dnf::groups(&dnf::livespec(spec, checks), tick)?;
    let mut steps = guards.len();
    for f in checks_tf {
        let (mut st, mut sp) = (BTreeSet::new(), BTreeSet::new());
        f.atoms(&mut st, &mut sp);
        steps = steps.max(sp.last().map_or(0, |k| k + 1));
    }
    steps = fair.iter().fold(steps, |n, f| n.max(f.step + 1));
    Bins::new(guards, state_atoms, steps).schedule(&groups, tick)
}

pub(crate) fn fair_part(f: Fair) -> Owned {
    Owned::of(Tf::fairness(f.strong, f.enabled, f.step), dnf::NO_ORIGIN)
}

/// The derived atoms of a schedule under construction
pub(crate) struct Bins {
    guards: Vec<Option<usize>>,
    compounds: Compounds,
    first_joined: usize,
    joined: Vec<Tf>,
}

/// The bit a body's value is recorded in
enum Body {
    Constant(bool),
    State(usize, bool),
    Step(usize, bool),
    Weak { enabled: usize, step: usize },
}

impl Bins {
    pub(crate) fn new(guards: Vec<Option<usize>>, states: usize, steps: usize) -> Self {
        Bins {
            guards,
            compounds: Compounds {
                first: states,
                list: Vec::new(),
            },
            first_joined: steps,
            joined: Vec::new(),
        }
    }

    fn guard(&self, step: usize) -> Option<usize> {
        self.guards.get(step).copied().flatten()
    }

    /// The weak fairness pair `f` is: `~ENABLED \/ <<A>>_v` or its negation
    fn weak(&self, f: &Tf) -> Option<(usize, usize)> {
        match f {
            Tf::Or(xs) | Tf::And(xs) => match xs.as_slice() {
                [e, s] => self.pair(matches!(f, Tf::And(_)), e, s),
                _ => None,
            },
            _ => None,
        }
    }

    fn pair(&self, and: bool, e: &Tf, s: &Tf) -> Option<(usize, usize)> {
        match (e, s) {
            (Tf::State(e, pe), Tf::Step(s, ps))
                if *pe == and && *ps != and && self.guard(*s) == Some(*e) =>
            {
                Some((*e, *s))
            }
            _ => None,
        }
    }

    /// Requires every weak fairness step of `f` to follow its guard
    fn paired(&self, f: &Tf) -> R<()> {
        let unpaired = || Err("weak fairness action without its ENABLED guard".to_string());
        match f {
            Tf::Step(k, _) if self.guard(*k).is_some() => unpaired(),
            Tf::And(xs) | Tf::Or(xs) => {
                let and = matches!(f, Tf::And(_));
                let mut i = 0;
                while i < xs.len() {
                    if i + 1 < xs.len() && self.pair(and, &xs[i], &xs[i + 1]).is_some() {
                        i += 2;
                    } else {
                        self.paired(&xs[i])?;
                        i += 1;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn body(&mut self, f: &Tf) -> R<Body> {
        self.paired(f)?;
        if let Some((enabled, step)) = self.weak(f) {
            return Ok(Body::Weak { enabled, step });
        }
        let read = match dnf::read_part(f) {
            Tf::Bool(b) => return Ok(Body::Constant(b)),
            read => read,
        };
        Ok(match read {
            Tf::State(k, p) => Body::State(k, p),
            Tf::Step(k, p) => Body::Step(k, p),
            read if read.has_step() => {
                push_uniq(&mut self.joined, read.clone());
                let i = self.joined.iter().position(|j| *j == read).unwrap_or(0);
                Body::Step(self.first_joined + i, true)
            }
            read => {
                let lit = self.compounds.lit(&PForm::make_binary(&read));
                Body::State((lit >> 1) as usize, lit & 1 != 0)
            }
        })
    }

    /// The body `f` as the one literal an automaton reads
    #[cfg(feature = "frontend")]
    pub(crate) fn literal(&mut self, f: &Tf) -> R<Tf> {
        let body = self.body(f)?;
        Ok(match (body, f.clone().simplified()) {
            (_, Tf::Bool(b)) | (Body::Constant(b), _) => Tf::Bool(b),
            (Body::State(k, p), _) => Tf::State(k, p),
            (Body::Step(k, p), _) => Tf::Step(k, p),
            (Body::Weak { .. }, f) => f,
        })
    }

    /// The schedule of `groups`, each disjunct's origins the checks it is of
    pub(crate) fn schedule(
        mut self,
        groups: &[Vec<Pem>],
        tick: &mut dyn FnMut() -> R<()>,
    ) -> R<Schedule> {
        let mut solutions = Vec::with_capacity(groups.len());
        for pems in groups {
            let (mut action, mut action_checks) = (Vec::new(), Vec::new());
            let (mut state, mut state_checks) = (Vec::new(), Vec::new());
            let mut safety_checks = Vec::new();
            let (mut seen_action, mut seen_state) = (BTreeSet::new(), BTreeSet::new());
            for pem in pems {
                tick()?;
                for b in pem.actions() {
                    tick()?;
                    if !seen_action.insert(b) {
                        continue;
                    }
                    dnf::read_part(b).ordered_atoms(&mut action);
                    match self.body(b)? {
                        Body::Constant(_) => {}
                        Body::State(k, _) => push_uniq(&mut action_checks, ActionCheck::State(k)),
                        Body::Step(k, _) => push_uniq(&mut action_checks, ActionCheck::Step(k)),
                        Body::Weak { enabled, step } => {
                            push_uniq(&mut action_checks, ActionCheck::Wf { enabled, step });
                        }
                    }
                }
                for b in &pem.ae_state {
                    tick()?;
                    if !seen_state.insert(b) {
                        continue;
                    }
                    dnf::read_part(b).ordered_state_atoms(&mut state);
                    if let Body::State(k, _) = self.body(b)? {
                        push_uniq(&mut state_checks, k);
                    }
                }
                if pem.is_empty() {
                    safety_checks.extend(&pem.origins);
                }
            }
            safety_checks.sort_unstable();
            safety_checks.dedup();
            let tn = match pems.first().and_then(|p| p.tf.as_ref()) {
                Some(tf) => node_lits(&dnf::readable(tf), &mut self.compounds, tick)?,
                None => TableauNodes::default(),
            };
            solutions.push(Solution {
                action,
                action_checks,
                state,
                state_checks,
                init_nodes: tn.init_nodes,
                nodes: tn.nodes,
                particles: tn.particles,
                init_particles: tn.init_particles,
                safety_checks,
            });
        }
        Ok(Schedule {
            solutions,
            first_compound: self.compounds.first,
            compounds: self.compounds.list,
            first_joined: self.first_joined,
            joined: self.joined,
        })
    }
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

    #[test]
    fn joined_eventualities_are_one_check_read_in_order() {
        let ae = |f| Tf::always(Tf::eventually(f));
        let checks = [
            ae(Tf::State(1, true)),
            Tf::always(Tf::State(2, true)),
            ae(Tf::State(0, true)),
        ];
        let s = build_solutions(&[], &checks, &[], 3, &mut || Ok(())).unwrap();
        assert_eq!(s.solutions.len(), 2);
        assert_eq!(s.solutions[0].safety_checks, [1]);
        assert_eq!(s.solutions[1].state_checks, [3]);
        let run = |v| s.check_state(3, |k| if k == 1 { Ok(v) } else { Err(k) });
        assert_eq!(run(true), Ok(true));
        assert_eq!(run(false), Err(0));

        let checks = [ae(Tf::State(0, true)), ae(Tf::Step(0, false))];
        let s = build_solutions(&[], &checks, &[], 1, &mut || Ok(())).unwrap();
        let check = s.solutions[0].action_checks[0];
        assert_eq!(check, ActionCheck::Step(1));
        let run = |v| s.check_action(check, |r| if r == Read::State(0) { Ok(v) } else { Err(r) });
        assert_eq!(run(true), Ok(Some((1, true))));
        assert_eq!(run(false), Err(Read::Step(0)));
    }
}
