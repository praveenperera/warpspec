//! Lowering the PROPERTIES into the module's liveness functions and tables
//!
//! Each atom is a block that yields a Boolean. `live_state` and `live_step` set the bits of
//! the atoms that hold and return the 1-based number of the first whose evaluation fails, so
//! the order they evaluate atoms in is the one a run with several failing atoms shows. Atoms
//! that cannot fail go first, where their place is not observable. The rest follow TLC's
//! schedule: its tableau nodes test literals until one is false, so an atom past that literal
//! is never evaluated and must not fail there
//!
//! An initial-state PROPERTY is an atom TLC evaluates on initial states alone, and a
//! `[][A]_v` PROPERTY one it evaluates on the steps Next generates and never on the
//! stuttering step the liveness pass adds. The fault functions replay one atom and answer its
//! fault code
//!
//! An atom several places test is a function of its own ([`Atoms::build`]), as an
//! `ENABLED` or a step of Next walks the whole of its action

use crate::pipeline::DeclineRule;
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use warpspec_lir::build::{
    BlockBuilder, BuildError, BuildResult, ModuleBuilder, StagedArg, StagedLocal, StagedVal,
};
use warpspec_lir::ir::Table::{self, Bool, Int, List, Str};
use warpspec_lir::ir::{Pass, Ty};
use warpspec_sema::hir::VarId;
use warpspec_sema::startup::{
    ActionCheck, Compound, TemporalFormula, TemporalSchedule, TemporalSolution,
};
use warpspec_value::canon::CanonValue;

use super::edge::Side;
use super::parts::{Part, Vars};
use super::rep::{Rep, Seen, visit_program};
use super::stop::{LR, bug, carry};
use super::walk::{Ctx, Lowering, PRUNED_PROPERTIES, Role};
use super::{U32, words_ty};
use crate::pipeline::core_ir::{
    Block, CoreBinOp, CoreExpr, CoreProgram, CoreVal, Def, End, LiveProgram, Sort, StateValue,
    Stmt, TempId, each_block_stmt,
};

/// A sequence used only to compare a single replacement with the current or next state
pub(super) struct Edit {
    pub var: VarId,
    pub key: CanonValue,
    pub value: CoreVal,
    pub side: Side,
    pub update: TempId,
    pub read: TempId,
    pub base: TempId,
}

/// Find direct updates and guarded updates of the form IF p THEN [s EXCEPT ...] ELSE s.
/// Only the yielded value changes form; both arms still execute all their statements
pub(super) fn edits(
    p: &CoreProgram,
    defs: &HashMap<TempId, Part>,
    vars: Vars<'_>,
) -> HashMap<TempId, Edit> {
    let Some(live) = &p.live else {
        return HashMap::new();
    };
    let mut uses = HashMap::<_, usize>::new();
    visit_program(p, &mut |seen| {
        if let Seen::Val(CoreVal::Dynamic(id, Sort::Seq(_)), _) = seen {
            *uses.entry(*id).or_default() += 1;
        }
    });
    let mut joins = HashMap::new();
    let mut edits = HashMap::new();
    for block in live.blocks() {
        each_block_stmt(block, &mut |s| {
            if let Stmt::If {
                join,
                sort: sort @ Sort::Seq(_),
                then,
                els,
                ..
            } = s
                && let End::Yield(CoreVal::Dynamic(t, then_sort)) = &then.end
                && sort == then_sort
                && let Some(Stmt::Let { dst, .. }) = then.stmts.last()
                && dst == t
                && let Some(Part::Update { base, .. }) = defs.get(t)
                && let End::Yield(CoreVal::Dynamic(old, else_sort)) = &els.end
                && sort == else_sort
                && old == base
            {
                joins.insert(*join, *t);
            }
            let Stmt::Let {
                def:
                    Def::Expr(CoreExpr::Binary(
                        CoreBinOp::Eq | CoreBinOp::Ne,
                        CoreVal::Dynamic(a, left @ Sort::Seq(_)),
                        CoreVal::Dynamic(b, right @ Sort::Seq(_)),
                    )),
                ..
            } = s
            else {
                return;
            };
            for (id, read) in [(*a, *b), (*b, *a)] {
                let update = joins.get(&id).copied().unwrap_or(id);
                if uses.get(&id) != Some(&1) || uses.get(&update) != Some(&1) {
                    continue;
                }
                let Some(Part::Update {
                    var,
                    base,
                    key: CoreVal::Static(key),
                    value,
                }) = defs.get(&update)
                else {
                    continue;
                };
                let Some(Part::Read { var: other, side }) = defs.get(&read) else {
                    continue;
                };
                if var == other
                    && left == right
                    && Rep::of(left, vars.u).is_ok_and(|r| r == vars.reps[var.index()])
                    && matches!(
                        defs.get(base),
                        Some(Part::Read {
                            side: Side::Current,
                            ..
                        })
                    )
                    && let Some(entry) = vars.entry(*var, key)
                    && matches!(entry.rep, Rep::Int | Rep::Bool | Rep::Atom(_))
                {
                    edits.insert(
                        id,
                        Edit {
                            var: *var,
                            key: key.clone(),
                            value: value.clone(),
                            side: *side,
                            update,
                            read,
                            base: *base,
                        },
                    );
                }
            }
        });
    }
    edits
}

/// One evaluation of `live_state` that can stop it
enum Step<'a> {
    /// An atom TLC reaches whatever the others hold
    Atom(usize),
    /// A tableau node's literals, tested while they hold, up to the last that can stop
    Node(&'a [u32]),
}

/// Set beside the truth value in what a state atom's function answers, and in no fault code,
/// which it answers where the evaluation stops
const DECIDED: u32 = 1 << 31;
const _: () = assert!(warpspec_abi::FAULT_VALID_MASK & DECIDED == 0);

/// The atom a literal `atom << 1 | positive` tests
fn atom_of(lit: u32) -> usize {
    (lit >> 1) as usize
}

fn code(k: usize) -> LR<u32> {
    match u32::try_from(k + 1) {
        Ok(k) => Ok(k),
        Err(_) => bug("a liveness atom past the verified bound"),
    }
}

/// What the liveness functions share
struct Atoms<'m> {
    l: &'m Lowering<'m>,
    live: &'m LiveProgram,
    /// The temporal checks' order, none where the PROPERTIES are all initial or action ones
    schedule: Option<&'m TemporalSchedule>,
    /// Whether evaluating each state atom emitted a stop
    stops: Vec<bool>,
    /// Whether each state atom has a helper function defined in the module
    is_fn: Vec<bool>,
    /// Whether evaluating each step atom emitted a stop
    step_stops: Vec<bool>,
    /// Whether each step atom has a helper function defined in the module
    step_is_fn: Vec<bool>,
    /// The state atoms that can stop inside a joined junction, each with a step bit of its
    /// own past the junctions' bits, which names its error there
    aliases: Vec<usize>,
}

/// The atoms `f` reads, in order
fn leaves(f: &TemporalFormula, out: &mut Vec<ActionCheck>) {
    match f {
        TemporalFormula::State(k, _) => out.push(ActionCheck::State(*k)),
        TemporalFormula::Step(k, _) => out.push(ActionCheck::Step(*k)),
        TemporalFormula::And(xs) | TemporalFormula::Or(xs) => {
            xs.iter().for_each(|x| leaves(x, out));
        }
        TemporalFormula::Bool(_) | TemporalFormula::Always(_) | TemporalFormula::Eventually(_) => {}
    }
}

/// Lowers `body` as a helper function `name` when lowering it emits at least one stop or when
/// `keep_silent` is true. Returns `(defined, emitted_stop)`
fn define_atom(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    name: String,
    body: &Block,
    edge: bool,
    words: u64,
    keep_silent: bool,
) -> LR<(bool, bool)> {
    let stopped = Rc::new(Cell::new(false));
    let discarded = Cell::new(false);
    let res = carry(|held| {
        out.func(name, U32, false, |f| {
            let pass = l.codecs.pass();
            let s = f.param("s", words_ty(words), pass)?;
            let t = match edge {
                true => Some(f.param("t", words_ty(words), pass)?),
                false => None,
            };
            let mut b = f.body();
            let mut cx = Ctx::new(l, Role::LiveAtom(stopped.clone()), s, t);
            held.hold(cx.truth(&mut b, body, &|b, x| {
                let (no, yes) = (StagedVal::u32(DECIDED), StagedVal::u32(DECIDED | 1));
                b.ret(StagedVal::select(x, yes, no)?)
            }))?;
            if !stopped.get() && !keep_silent {
                discarded.set(true);
                return Err(BuildError::UnsupportedExpression(
                    "silent liveness atom inlined at its use".into(),
                ));
            }
            Ok(())
        })
    });
    match res {
        Ok(()) => Ok((true, stopped.get())),
        Err(_) if discarded.get() => Ok((false, false)),
        Err(e) => Err(e),
    }
}

impl<'m> Atoms<'m> {
    /// Defines the helper functions needed by `live` and records which atoms emitted a stop
    fn build(
        out: &mut ModuleBuilder,
        l: &'m Lowering<'m>,
        live: &'m LiveProgram,
        schedule: Option<&'m TemporalSchedule>,
        words: u64,
    ) -> LR<Self> {
        let keep_all = l.codecs.pass() == Pass::Value;
        let mut read = Vec::new();
        for f in schedule.map_or(&[][..], |s| &s.joined) {
            leaves(f, &mut read);
        }
        let mut stops = Vec::with_capacity(live.state.len());
        let mut is_fn = Vec::with_capacity(live.state.len());
        for (k, atom) in live.state.iter().enumerate() {
            match &atom.value {
                StateValue::Eval(e) => {
                    let guards = live.step.iter().any(|a| a.guard == Some(k))
                        || read.contains(&ActionCheck::State(k));
                    let (defined, stopped) = define_atom(
                        out,
                        l,
                        state_atom(k),
                        &e.body,
                        false,
                        words,
                        guards || keep_all,
                    )?;
                    stops.push(stopped);
                    is_fn.push(defined);
                }
                StateValue::Compound(c) => {
                    stops.push(c.parts.iter().any(|p| stops[atom_of(*p)]));
                    is_fn.push(false);
                }
            }
        }
        let mut step_stops = Vec::with_capacity(live.step.len());
        let mut step_is_fn = Vec::with_capacity(live.step.len());
        for (k, atom) in live.step.iter().enumerate() {
            let keep = keep_all || read.contains(&ActionCheck::Step(k));
            let (defined, stopped) =
                define_atom(out, l, step_atom(k), &atom.eval.body, true, words, keep)?;
            step_stops.push(stopped);
            step_is_fn.push(defined);
        }
        let mut aliases = Vec::new();
        for leaf in read {
            if let ActionCheck::State(k) = leaf
                && stops[k]
                && !aliases.contains(&k)
            {
                aliases.push(k);
            }
        }
        Ok(Atoms {
            aliases,
            l,
            live,
            schedule,
            stops,
            is_fn,
            step_stops,
            step_is_fn,
        })
    }

    /// Whether state atom `k` was kept as a helper function (emitted a stop, guards a step
    /// atom, or runs under pass-by-value outlining)
    fn is_function(&self, k: usize) -> bool {
        self.is_fn[k]
    }

    /// Whether step atom `k` was kept as a helper function (emitted a stop or runs under
    /// pass-by-value outlining)
    fn step_is_function(&self, k: usize) -> bool {
        self.step_is_fn[k]
    }

    /// Whether evaluating step atom `k` emitted a stop
    fn step_stops(&self, k: usize) -> bool {
        self.step_stops[k]
    }

    /// Calls the function of state atom `k` on `s`, handing its truth value to `then` and the
    /// fault code to `stop` where the evaluation stops
    fn call(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        k: usize,
        stop: &dyn Fn(StagedVal) -> StagedVal,
        then: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> BuildResult<()>,
    ) -> LR<()> {
        let answer = b.call(&state_atom(k), vec![StagedArg::local_ref(s)])?;
        self.called(b, answer, self.stops[k], stop, then)
    }

    /// Reads what an atom's function answered, a fault code only where it `stops`
    fn called(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        answer: StagedVal,
        stops: bool,
        stop: &dyn Fn(StagedVal) -> StagedVal,
        then: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> BuildResult<()>,
    ) -> LR<()> {
        let answer = b.let_val("atom", answer)?;
        if stops {
            let decided = answer.get().bit_and(StagedVal::u32(DECIDED))?;
            b.guard(decided.ne(StagedVal::u32(0))?, |b| {
                b.ret(stop(answer.get()))
            })?;
        }
        Ok(then(
            b,
            answer
                .get()
                .bit_and(StagedVal::u32(1))?
                .ne(StagedVal::u32(0))?,
        )?)
    }

    fn solutions(&self) -> &'m [TemporalSolution] {
        self.schedule.map_or(&[], |s| &s.solutions)
    }

    /// Adds `node`'s test, unless none of its literals can stop
    fn node(&self, steps: &mut Vec<Step<'m>>, node: &'m [u32]) {
        match node.iter().rposition(|&lit| self.stops[atom_of(lit)]) {
            None => {}
            Some(0) => steps.push(Step::Atom(atom_of(node[0]))),
            Some(last) => steps.push(Step::Node(&node[..=last])),
        }
    }

    /// What `solution` tests when TLC expands a state it kept
    fn expanded(&self, steps: &mut Vec<Step<'m>>, solution: &TemporalSolution) {
        let action = solution.action_checks.iter().filter_map(|c| match *c {
            ActionCheck::State(k) | ActionCheck::Wf { enabled: k, .. } => Some(k),
            ActionCheck::Step(_) => None,
        });
        let atoms = action.chain(solution.state_checks.iter().copied());
        steps.extend(atoms.filter(|&k| self.stops[k]).map(Step::Atom));
    }

    fn joined(&self) -> &'m [TemporalFormula] {
        self.schedule.map_or(&[], |s| &s.joined)
    }

    /// How many step bits `live_step` fills
    fn step_bits(&self) -> usize {
        self.live.step.len() + self.joined().len() + self.aliases.len()
    }

    /// The step bit of the schedule's step atom `k`, whose junctions follow the `[][A]_v`
    /// PROPERTIES
    fn step_bit(&self, k: usize) -> usize {
        match k.checked_sub(self.live.first_action) {
            Some(i) => self.live.step.len() + i,
            None => k,
        }
    }

    /// The step bit naming an error of state atom `k` inside a junction
    fn alias(&self, k: usize) -> Option<usize> {
        let i = self.aliases.iter().position(|&a| a == k)?;
        Some(self.live.step.len() + self.joined().len() + i)
    }

    /// The `checkAction` entries of `solution` as the hosts read them: a state atom that can
    /// stop inside a junction is named by its alias too
    fn action_entries(&self, solution: &TemporalSolution) -> Vec<u32> {
        if self.joined().is_empty() {
            return solution.action.clone();
        }
        let step = |k: usize| ((k as u32) << 1) | 1;
        let mut out: Vec<u32> = Vec::new();
        let mut add = |e: u32| {
            if !out.contains(&e) {
                out.push(e);
            }
        };
        for &c in &solution.action_checks {
            match c {
                ActionCheck::State(k) => {
                    for k in self.closed(&[k]) {
                        add((k as u32) << 1);
                    }
                }
                ActionCheck::Wf { enabled, step: k } => {
                    add((enabled as u32) << 1);
                    add(step(k));
                }
                ActionCheck::Step(k) => match k.checked_sub(self.live.first_action) {
                    None => add(step(k)),
                    Some(i) => {
                        let mut read = Vec::new();
                        leaves(&self.joined()[i], &mut read);
                        for leaf in read {
                            match leaf {
                                ActionCheck::State(a) => {
                                    add((a as u32) << 1);
                                    if let Some(alias) = self.alias(a) {
                                        add(step(alias));
                                    }
                                }
                                ActionCheck::Step(a) | ActionCheck::Wf { step: a, .. } => {
                                    add(step(a));
                                }
                            }
                        }
                    }
                },
            }
        }
        out
    }

    /// Evaluates the junction `f` on `edge`, reading each operand only where those before it
    /// leave it open
    fn junction(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        edge: &Edge,
        f: &TemporalFormula,
    ) -> LR<StagedVal> {
        let signed = |holds: StagedVal, positive: bool| match positive {
            true => Ok(holds),
            false => holds.logical_not(),
        };
        Ok(match f {
            TemporalFormula::Bool(v) => StagedVal::bool(*v),
            TemporalFormula::State(k, positive) => {
                let stopped = code(self.alias(*k).unwrap_or(0))?;
                let holds = b.let_val("holds", StagedVal::bool(false))?;
                self.call(b, &edge.s, *k, &|_| StagedVal::u32(stopped), &|b, x| {
                    b.assign_local(&holds, signed(x, *positive)?)
                })?;
                holds.get()
            }
            TemporalFormula::Step(k, positive) => {
                let role = Role::Atom(code(*k)?);
                let holds = b.let_val("holds", StagedVal::bool(!*positive))?;
                self.step(b, edge, &role, *k, &|b, x| {
                    b.assign_local(&holds, signed(x, *positive)?)
                })?;
                holds.get()
            }
            TemporalFormula::And(xs) | TemporalFormula::Or(xs) => {
                let and = matches!(f, TemporalFormula::And(_));
                let holds = b.let_val("holds", StagedVal::bool(and))?;
                for x in xs {
                    let open = holds.get().eq(StagedVal::bool(and))?;
                    carry(|held| {
                        b.if_then(open, |b| {
                            let next = held.hold(self.junction(b, edge, x))?;
                            b.assign_local(&holds, next)
                        })
                    })?;
                }
                holds.get()
            }
            TemporalFormula::Always(_) | TemporalFormula::Eventually(_) => {
                return bug("a temporal operator in an action check");
            }
        })
    }

    /// Sets the step bits of `edge` in the order TLC evaluates them: the `[][A]_v` PROPERTIES
    /// as Next generates the step, then each solution's checks
    fn steps(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        edge: &Edge,
        real: &StagedLocal,
        bits: &StagedLocal,
    ) -> LR<()> {
        let set = |b: &mut BlockBuilder<'_, '_>, k: usize| -> LR<()> {
            match k.checked_sub(self.live.step.len()) {
                Some(i) => {
                    let holds = self.junction(b, edge, &self.joined()[i])?;
                    Ok(set_bit(b, bits, k, holds)?)
                }
                None => {
                    let role = Role::Atom(code(k)?);
                    self.step(b, edge, &role, k, &|b, x| set_bit(b, bits, k, x))
                }
            }
        };
        for k in self.step_order() {
            match (self.live.first_action..self.live.step.len()).contains(&k) {
                true => carry(|held| b.if_then(real.get(), |b| held.hold(set(b, k))))?,
                false => set(b, k)?,
            }
        }
        Ok(())
    }

    /// The tests on an initial state: the initial tableau nodes, the initial-state PROPERTIES,
    /// then, once it is expanded, each solution's own tests and its other nodes
    fn initial(&self) -> Vec<Step<'m>> {
        let mut steps = Vec::new();
        for s in self.solutions() {
            for node in &s.nodes[..s.init_nodes] {
                self.node(&mut steps, node);
            }
        }
        let properties = self.live.first_init..self.live.state.len();
        steps.extend(properties.filter(|&k| self.stops[k]).map(Step::Atom));
        for s in self.solutions() {
            self.expanded(&mut steps, s);
            for node in &s.nodes[s.init_nodes..] {
                self.node(&mut steps, node);
            }
        }
        steps
    }

    /// The tests on any other state: every tableau node as Next generates it, then each
    /// solution's own as it is expanded
    fn later(&self) -> Vec<Step<'m>> {
        let mut steps = Vec::new();
        for s in self.solutions() {
            for node in &s.nodes {
                self.node(&mut steps, node);
            }
        }
        for s in self.solutions() {
            self.expanded(&mut steps, s);
        }
        steps
    }

    /// The step atoms in the order TLC evaluates them: the `[][A]_v` PROPERTIES as Next
    /// generates the step, then each solution's
    fn step_order(&self) -> Vec<usize> {
        let mut order: Vec<usize> = (self.live.first_action..self.live.step.len()).collect();
        let checks = self.solutions().iter().flat_map(|s| &s.action_checks);
        let scheduled = checks.filter_map(|c| match *c {
            ActionCheck::Step(k) | ActionCheck::Wf { step: k, .. } => Some(self.step_bit(k)),
            ActionCheck::State(_) => None,
        });
        // a step atom read inside junctions alone fails only where they read it
        let rest = (0..self.live.first_action)
            .filter(|&k| !self.step_stops(k) || self.joined().is_empty());
        let fair = self.schedule.map_or(&[][..], |s| &s.fair);
        let rest = rest.chain(fair.iter().map(|f| f.step));
        for k in scheduled.chain(rest) {
            if !order.contains(&k) {
                order.push(k);
            }
        }
        order
    }

    /// Sets state atom `k`'s bit where it holds
    fn set(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        bits: &StagedLocal,
        k: usize,
    ) -> LR<()> {
        match &self.live.state[k].value {
            StateValue::Eval(_) if self.is_function(k) => {
                let stopped = code(k)?;
                self.call(b, s, k, &|_| StagedVal::u32(stopped), &|b, x| {
                    set_bit(b, bits, k, x)
                })
            }
            StateValue::Eval(e) => {
                let mut cx = Ctx::new(self.l, Role::Atom(code(k)?), s.clone(), None);
                carry(|held| {
                    b.block(|b| held.hold(cx.truth(b, &e.body, &|b, x| set_bit(b, bits, k, x))))
                })
            }
            StateValue::Compound(Compound { and, parts }) => {
                let [first, second] = *parts;
                self.part(b, s, bits, first)?;
                let holds = b.let_val("holds", literal(bits, first)?)?;
                let open = holds.get().eq(StagedVal::bool(*and))?;
                carry(|held| {
                    b.if_then(open, |b| {
                        held.hold(self.part(b, s, bits, second))?;
                        b.assign_local(&holds, literal(bits, second)?)
                    })
                })?;
                Ok(set_bit(b, bits, k, holds.get())?)
            }
        }
    }

    /// Evaluates the atom of a literal some test reaches, unless its bit is set already
    fn part(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        bits: &StagedLocal,
        lit: u32,
    ) -> LR<()> {
        let k = atom_of(lit);
        match self.stops[k] {
            true => self.set(b, s, bits, k),
            false => Ok(()),
        }
    }

    /// Runs `steps`, which read only the state, so testing an atom twice changes nothing
    fn run(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        bits: &StagedLocal,
        steps: &[Step<'_>],
    ) -> LR<()> {
        for step in steps {
            match *step {
                Step::Atom(k) => self.set(b, s, bits, k)?,
                Step::Node(node) => {
                    let reached = b.let_val("reached", StagedVal::bool(true))?;
                    for (j, &lit) in node.iter().enumerate() {
                        carry(|held| {
                            b.if_then(reached.get(), |b| {
                                held.hold(self.part(b, s, bits, lit))?;
                                match j + 1 < node.len() {
                                    true => b.assign_local(&reached, literal(bits, lit)?),
                                    false => Ok(()),
                                }
                            })
                        })?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The atoms among `roots` and those their compounds read, parts first
    fn closed(&self, roots: &[usize]) -> Vec<usize> {
        let mut found = vec![false; self.live.state.len()];
        for &k in roots {
            found[k] = true;
        }
        // a compound's parts are numbered below it
        for k in (0..found.len()).rev() {
            if let (true, StateValue::Compound(c)) = (found[k], &self.live.state[k].value) {
                for &p in &c.parts {
                    found[atom_of(p)] = true;
                }
            }
        }
        (0..found.len()).filter(|&k| found[k]).collect()
    }

    /// Every atom TLC evaluates on a state it keeps, `init` telling an initial one
    fn state(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        init: &StagedLocal,
        bits: &StagedLocal,
    ) -> LR<()> {
        let silent = |ks: std::ops::Range<usize>| ks.filter(|&k| !self.stops[k]);
        for k in silent(0..self.live.first_init) {
            self.set(b, s, bits, k)?;
        }
        let properties: Vec<_> = silent(self.live.first_init..self.live.state.len()).collect();
        if !properties.is_empty() {
            carry(|held| {
                b.if_then(init.get(), |b| {
                    properties
                        .iter()
                        .try_for_each(|&k| held.hold(self.set(b, s, bits, k)))
                })
            })?;
        }
        let (initial, later) = (self.initial(), self.later());
        if initial.is_empty() && later.is_empty() {
            return Ok(());
        }
        carry(|held| {
            b.if_else(
                init.get(),
                |b| held.hold(self.run(b, s, bits, &initial)),
                |b| held.hold(self.run(b, s, bits, &later)),
            )
        })
    }

    /// The initial-state PROPERTIES alone, in cfg order
    fn properties(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        bits: &StagedLocal,
    ) -> LR<()> {
        (self.live.first_init..self.live.state.len()).try_for_each(|k| self.set(b, s, bits, k))
    }

    /// The atoms the tableaux read alone, which under a VIEW TLC tests on each successor even
    /// where the VIEW's key is known already
    fn tableau(&self, b: &mut BlockBuilder<'_, '_>, s: &StagedLocal, bits: &StagedLocal) -> LR<()> {
        let Some(schedule) = self.schedule else {
            return Ok(());
        };
        for k in self.closed(&schedule.tableau_atoms) {
            if !self.stops[k] {
                self.set(b, s, bits, k)?;
            }
        }
        let mut steps = Vec::new();
        for s in &schedule.solutions {
            for node in &s.nodes {
                self.node(&mut steps, node);
            }
        }
        self.run(b, s, bits, &steps)
    }

    /// Whether step atom `k`'s guard holds on the step's source, true for one without a guard.
    /// The guard is a state atom the source passed already, so stopping there again names `k`
    fn guarded(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        role: &Role,
        k: usize,
    ) -> LR<Option<StagedLocal>> {
        let Some(guard) = self.live.step[k].guard else {
            return Ok(None);
        };
        let Some(StateValue::Eval(_)) = self.live.state.get(guard).map(|a| &a.value) else {
            return bug("a step atom guarded by no ENABLED");
        };
        let holds = b.let_val("holds", StagedVal::bool(false))?;
        self.call(b, s, guard, &|fault| stopped(role, fault), &|b, x| {
            b.assign_local(&holds, x)
        })?;
        Ok(Some(holds))
    }

    /// Evaluates step atom `k` where its guard holds, handing its value to `then`
    fn step(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        edge: &Edge,
        role: &Role,
        k: usize,
        then: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> BuildResult<()>,
    ) -> LR<()> {
        let run = |b: &mut BlockBuilder<'_, '_>| {
            if self.step_is_function(k) {
                let args = [&edge.s, &edge.t].map(StagedArg::local_ref);
                let answer = b.call(&step_atom(k), args.into())?;
                return self.called(
                    b,
                    answer,
                    self.step_stops(k),
                    &|fault| stopped(role, fault),
                    then,
                );
            }
            let t = Some(edge.t.clone());
            let mut cx = Ctx::new(self.l, role.clone(), edge.s.clone(), t);
            cx.truth(b, &self.live.step[k].eval.body, then)
        };
        let guard = self.guarded(b, &edge.s, role, k)?;
        carry(|held| match guard {
            Some(holds) => b.if_then(holds.get(), |b| held.hold(run(b))),
            None => b.block(|b| held.hold(run(b))),
        })
    }

    /// The atoms' tables, as the liveness pass's hosts read them
    fn tables(&self, view: bool) -> BTreeMap<String, Table> {
        let live = self.live;
        let named = |from: usize, names: Vec<&String>| {
            let pair = |(i, n): (usize, &String)| List(vec![Str(n.clone()), num(from + i)]);
            List(names.into_iter().enumerate().map(pair).collect())
        };
        let names = live
            .state
            .iter()
            .map(|a| &a.name)
            .chain(live.step.iter().map(|a| &a.name));
        let joined = (0..self.joined().len()).map(|i| Str(format!("joined action check {i}")));
        let aliases = self
            .aliases
            .iter()
            .map(|&k| Str(live.state[k].name.clone()));
        let init = live.state[live.first_init..].iter().map(|a| &a.name);
        let action = live.step[live.first_action..].iter().map(|a| &a.name);
        let mut tables = BTreeMap::from([
            (
                "atom_names".to_owned(),
                List(
                    names
                        .cloned()
                        .map(Str)
                        .chain(joined)
                        .chain(aliases)
                        .collect(),
                ),
            ),
            ("init".to_owned(), named(live.first_init, init.collect())),
            (
                "action".to_owned(),
                named(live.first_action, action.collect()),
            ),
        ]);
        let fair = self.schedule.map_or(&[][..], |s| &s.fair);
        let fair = fair
            .iter()
            .map(|f| List(vec![Bool(f.strong), num(f.enabled), num(f.step)]));
        let solutions = self.solutions().iter().map(|s| {
            List(vec![
                literals(&self.action_entries(s)),
                List(s.state.iter().map(|&x| Int(x.into())).collect()),
                num(s.init_nodes),
                List(s.nodes.iter().map(|n| literals(n)).collect()),
            ])
        });
        let checks = self.schedule.map_or(&[][..], |s| &s.checks);
        let moved = |lit: u32| match lit & 2 {
            0 => lit,
            _ => ((self.step_bit((lit >> 2) as usize) as u32) << 2) | (lit & 3),
        };
        let tableaux = checks.iter().map(|c| {
            let nodes = c.nodes.iter().map(|n| {
                let lits: Vec<u32> = n.lits.iter().map(|&l| moved(l)).collect();
                List(vec![Bool(n.init), literals(&lits), indices(&n.succ)])
            });
            List(vec![
                Str(c.property.clone()),
                List(nodes.collect()),
                List(c.accept.iter().map(|a| indices(a)).collect()),
            ])
        });
        let sinks = match checks.iter().any(|c| c.safety_sink.is_some()) {
            true => checks
                .iter()
                .map(|c| c.safety_sink.map_or(Int(u32::MAX.into()), num))
                .collect(),
            false => Vec::new(),
        };
        tables.insert("fair".to_owned(), List(fair.collect()));
        tables.insert("solutions".to_owned(), List(solutions.collect()));
        tables.insert("checks".to_owned(), List(tableaux.collect()));
        tables.insert("safety_sinks".to_owned(), List(sinks));
        if view {
            let atoms = self.schedule.map_or(&[][..], |s| &s.tableau_atoms);
            tables.insert("tableau_atoms".to_owned(), indices(atoms));
        }
        tables
    }
}

/// A step's two states
struct Edge {
    s: StagedLocal,
    t: StagedLocal,
}

/// The name of the function of state atom `k`
fn state_atom(k: usize) -> String {
    format!("state_atom_{k}")
}

/// The name of the function of step atom `k`
fn step_atom(k: usize) -> String {
    format!("step_atom_{k}")
}

/// What a walk in `role` answers where an atom's function stopped at `fault`
fn stopped(role: &Role, fault: StagedVal) -> StagedVal {
    match role {
        Role::Atom(code) => StagedVal::u32(*code),
        _ => fault,
    }
}

fn num(x: usize) -> Table {
    Int(x as u64)
}

fn indices(xs: &[usize]) -> Table {
    List(xs.iter().map(|&x| num(x)).collect())
}

fn literals(xs: &[u32]) -> Table {
    List(xs.iter().map(|&x| Int(x.into())).collect())
}

/// Whether the literal `lit` holds, its atom's bit already decided
fn literal(bits: &StagedLocal, lit: u32) -> BuildResult<StagedVal> {
    let k = u64::from(lit >> 1);
    bits.get()
        .index(StagedVal::u64(k / 64))?
        .shift_right(StagedVal::u64(k % 64))?
        .bit_and(StagedVal::u64(1))?
        .eq(StagedVal::u64(u64::from(lit & 1)))
}

fn set_bit(
    b: &mut BlockBuilder<'_, '_>,
    bits: &StagedLocal,
    k: usize,
    holds: StagedVal,
) -> BuildResult<()> {
    let word = bits.place().index(StagedVal::u64(k as u64 / 64))?;
    b.if_then(holds, |b| {
        b.assign(
            word.clone(),
            word.get().bit_or(StagedVal::u64(1 << (k % 64)))?,
        )
    })
}

/// Defines the liveness functions and tables of `live` in `out`
pub fn build(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    live: &LiveProgram,
    schedule: Option<&TemporalSchedule>,
    words: u64,
) -> LR<()> {
    let atoms = Atoms::build(out, l, live, schedule, words)?;
    let (ns, ne) = (live.state.len(), live.step.len());
    let width = atoms.step_bits();
    if (ns + width) as u64 >= u64::from(warpspec_abi::PRUNED_TRUNCATED) {
        return l.no(
            DeclineRule::LoweringCapacityLimit,
            "more liveness atoms than an error code holds",
        );
    }
    let view = l.view.is_some();
    let bit_words = |n: usize| words_ty((n as u64).div_ceil(64).max(1));
    carry(|held| {
        let tables = atoms.tables(view);
        out.build_live(ns as u64, width as u64, tables, |live| {
            live.func("live_state", U32, |f| {
                let s = f.param("s", words_ty(words), Pass::Ref)?;
                let init = f.param("init", Ty::Bool, Pass::Value)?;
                let bits = f.param("out", bit_words(ns), Pass::RefMut)?;
                let mut b = f.body();
                held.hold(atoms.state(&mut b, &s, &init, &bits))?;
                b.ret(StagedVal::u32(0))
            })?;
            live.func("live_init", U32, |f| {
                let s = f.param("s", words_ty(words), Pass::Ref)?;
                let bits = f.param("out", bit_words(ns), Pass::RefMut)?;
                let mut b = f.body();
                held.hold(atoms.properties(&mut b, &s, &bits))?;
                b.ret(StagedVal::u32(0))
            })?;
            if view {
                live.func("live_tableau", U32, |f| {
                    let s = f.param("s", words_ty(words), Pass::Ref)?;
                    let bits = f.param("out", bit_words(ns), Pass::RefMut)?;
                    let mut b = f.body();
                    held.hold(atoms.tableau(&mut b, &s, &bits))?;
                    b.ret(StagedVal::u32(0))
                })?;
            }
            live.func("live_step", U32, |f| {
                let s = f.param("s", words_ty(words), Pass::Ref)?;
                let t = f.param("t", words_ty(words), Pass::Ref)?;
                let real = f.param("real", Ty::Bool, Pass::Value)?;
                let bits = f.param("out", bit_words(width), Pass::RefMut)?;
                let mut b = f.body();
                let edge = Edge { s, t };
                held.hold(atoms.steps(&mut b, &edge, &real, &bits))?;
                b.ret(StagedVal::u32(0))
            })?;
            live.func("live_step_fault", U32, |f| {
                let s = f.param("s", words_ty(words), Pass::Ref)?;
                let t = f.param("t", words_ty(words), Pass::Ref)?;
                let mut b = f.body();
                let edge = Edge { s, t };
                for k in atoms.live.first_action..ne {
                    if atoms.step_stops(k) {
                        held.hold(atoms.step(&mut b, &edge, &Role::Fault, k, &|_, _| Ok(())))?;
                    }
                }
                b.ret(StagedVal::u32(0))
            })?;
            live.func("live_atom_fault", U32, |f| {
                let s = f.param("s", words_ty(words), Pass::Ref)?;
                let t = f.param("t", words_ty(words), Pass::Ref)?;
                let k = f.param("k", U32, Pass::Value)?;
                let mut b = f.body();
                let edge = Edge { s, t };
                let at = |i: usize| BuildResult::Ok(StagedVal::u32(held.hold(code(i))? - 1));
                for i in 0..ns {
                    // a compound's error is one of its parts'
                    if !atoms.stops[i] || !atoms.is_function(i) {
                        continue;
                    }
                    b.if_then(k.get().eq(at(i)?)?, |b| {
                        held.hold(atoms.call(b, &edge.s, i, &|fault| fault, &|_, _| Ok(())))
                    })?;
                }
                for i in (0..ne).filter(|&i| atoms.step_stops(i)) {
                    b.if_then(k.get().eq(at(ns + i)?)?, |b| {
                        held.hold(atoms.step(b, &edge, &Role::Fault, i, &|_, _| Ok(())))
                    })?;
                }
                for (i, &a) in (width - atoms.aliases.len()..).zip(&atoms.aliases) {
                    b.if_then(k.get().eq(at(ns + i)?)?, |b| {
                        held.hold(atoms.call(b, &edge.s, a, &|fault| fault, &|_, _| Ok(())))
                    })?;
                }
                b.ret(StagedVal::u32(0))
            })
        })
    })
}

/// Defines the function answering the code of the first PROPERTY among `bodies` that fails on
/// a state, or where `edge` on a step: its 1-based place there, flagged as a PROPERTY's
pub fn pruned_properties<'a>(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    bodies: impl Iterator<Item = &'a Block>,
    edge: bool,
    words: u64,
) -> LR<()> {
    carry(|held| {
        out.func(PRUNED_PROPERTIES, U32, false, |f| {
            let pass = l.codecs.pass();
            let s = f.param("s", words_ty(words), pass)?;
            let t = match edge {
                true => Some(f.param("t", words_ty(words), pass)?),
                false => None,
            };
            let mut b = f.body();
            for (i, body) in bodies.enumerate() {
                let raw = held.hold(code(i))?;
                if raw & !warpspec_abi::PRUNED_PROPERTY_INDEX_MASK != 0 {
                    return held.hold(l.no(
                        DeclineRule::LoweringCapacityLimit,
                        "more properties than a pruned property code holds",
                    ));
                }
                let code = warpspec_abi::PRUNED_PROPERTY | raw;
                b.block(|b| held.hold(Ctx::check(l, s.clone(), t.clone(), b, body, code)))?;
            }
            b.ret(StagedVal::u32(0))
        })
    })
}
