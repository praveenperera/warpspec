//! What a name stands for: state variables, LET definitions, arguments and operator calls, each
//! with the values earlier reads on the same path left

use std::rc::Rc;

use crate::pipeline::DeclineRule;
use warpspec_abi::{FaultCause, FaultStage};
use warpspec_sema::evaluation::{FunctionTarget, OperatorSource};
use warpspec_sema::hir::{Expr, ExprKind, LetGroup, LocalSlot, OpId, VarId};

use super::super::deep::Call;
use super::super::entries::{Evaluated, LazyListings};
use super::super::env::{
    Bound, Callable, Env, LazyArgument, LookupCtx, NameId, Named, NamedKey, Scoped, lookup,
};
use super::super::outcome::Fails;
use super::super::sites::Raising;
use super::super::{
    AssignedFrom, Before, Binding, Halt, MAX_UNFOLD, Mode, R, SlotValue, Spec, St, detached,
    static_bool, unsupported,
};
use super::Demand;
use crate::pipeline::core_ir::{Action, CoreExpr, CoreVal, EffectPhase, FaultSiteId, Seek, Stmt};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// A form whose value is that of the arm or body it enters, under the same demand
pub(super) enum Entered<'a> {
    Body(&'a Expr),
    Let(&'a LetGroup, &'a Expr),
    If(&'a Expr, &'a Expr, &'a Expr),
    Case(&'a [(Expr, Expr)], Option<&'a Expr>),
    Local(LocalSlot),
    Prime(&'a Expr),
    Application,
}

impl<'a> Entered<'a> {
    pub(super) fn of(e: &'a Expr, st: &St) -> Option<Self> {
        Some(match &e.kind {
            ExprKind::Label(x) => Self::Body(x),
            ExprKind::Let(g, body) => Self::Let(g, body),
            ExprKind::If(c, a, b) => Self::If(c, a, b),
            ExprKind::Case(arms, other) => Self::Case(arms, other.as_deref()),
            ExprKind::Local(slot) => Self::Local(*slot),
            ExprKind::Prime(x) => Self::Prime(x),
            ExprKind::Call(..)
            | ExprKind::CallLocal(..)
            | ExprKind::App(..)
            | ExprKind::Builtin(..) => Self::Application,
            ExprKind::Fresh(f) if !st.holds_apart(f) => Self::Body(&f.sub),
            ExprKind::Fresh(_)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::Tuple(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::FuncCons(..)
            | ExprKind::Record(_)
            | ExprKind::Except(..)
            | ExprKind::Field(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Product(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Enabled(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Compose(..)
            | ExprKind::Temporal(..) => return None,
        })
    }
}

/// Everything but its body that a value of a definition which reads no variable depends on
type Context = (
    Mode,
    Demand,
    FunctionTarget,
    Raising,
    FaultStage,
    EffectPhase,
);

/// What the body of a definition that reads no variable gave, which no run has to compute
#[derive(Clone)]
pub(in crate::pipeline::specialize) struct Constant {
    context: Context,
    value: Evaluated,
    /// The largest listing its evaluation left to a later enumeration
    entries: LazyListings,
}

/// The state an `ENABLED` met in each [`Mode`] searches for a successor of
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EnabledState {
    /// The one stored state the unprimed variables are read from
    Stored,
    /// The state an action starts from, which may be between two composed actions. Its
    /// successors are searched with no effects, as the walk may evaluate the ENABLED again
    ActionSource,
    /// The stored state an ACTION_CONSTRAINT judges a step from
    StepSource,
    /// The state the walk has assigned so far: Init's, a successor a CONSTRAINT judges, or the
    /// second state of an action's step
    Assigned,
    /// The least image of a stored state under SYMMETRY, which is not the state itself
    LeastImage,
    /// The second state of a step between two stored states
    StepEnd,
    /// The successor an ENABLED's own search assigns. How TLC holds its values is known to that
    /// search alone
    Witness,
}

impl EnabledState {
    fn of(mode: Mode, symmetry: bool) -> Self {
        match mode {
            Mode::View if symmetry => Self::LeastImage,
            Mode::State | Mode::View | Mode::Atom | Mode::Edge => Self::Stored,
            Mode::Next | Mode::Collect | Mode::Witness => Self::ActionSource,
            Mode::Step => Self::StepSource,
            Mode::Init | Mode::Candidate | Mode::Primed => Self::Assigned,
            Mode::Post => Self::StepEnd,
            Mode::WitnessPrime => Self::Witness,
        }
    }
}

/// The operator `a`, an argument of an operator parameter written in `env`, stands for
pub(in crate::pipeline::specialize) fn operator<'a>(
    a: &'a Expr,
    env: &Env<'a>,
) -> Option<Callable<'a>> {
    match OperatorSource::of(a)? {
        OperatorSource::Global(id) => Some(Callable::Global(id)),
        OperatorSource::Lambda(l) => Some(Callable::Lambda(l, env.clone())),
        OperatorSource::Local(slot) => match lookup(env, slot)? {
            (Bound::Op(c), _) => Some(c),
            (Bound::Let(def), at) => Some(Callable::Let(def, at)),
            (Bound::Val(_) | Bound::Lazy(..), _) => None,
        },
    }
}

impl<'a> Spec<'a> {
    /// The value of a form whose arms or body take the demand. An unfolded recursion nests
    /// these, so none of them holds room for what [`Self::form_value`] computes
    pub(super) fn entered_value(
        &mut self,
        entered: Entered<'a>,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        match entered {
            Entered::Body(x) => self.evaluated(x, env, st, d),
            Entered::Let(g, body) => {
                let env = self.let_env(g, env);
                self.evaluated(body, &env, st, d)
            }
            Entered::If(c, a, b) => self.if_value(c, [a, b], env, st, d),
            Entered::Case(arms, other) => self.case(arms, other, env, st, e, d),
            Entered::Local(slot) => self.local(slot, env, st, d),
            Entered::Prime(x) => self.primed_value(x, env, st, d),
            Entered::Application => self.application_value(e, env, st, d),
        }
    }

    fn primed_value(&mut self, x: &'a Expr, env: &Env<'a>, st: &St, d: Demand) -> R<Evaluated> {
        let next = st.successor()?;
        self.evaluated(x, env, &next, d)
    }

    pub(super) fn enabled_value(&mut self, a: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let outside = "an ENABLED outside a predicate over a stored state";
        let before = match EnabledState::of(st.mode, self.input.plan.symmetry.is_some()) {
            EnabledState::Stored => return self.enabled(a, None, env, &st.before),
            EnabledState::ActionSource | EnabledState::StepSource => {
                self.state_source(&st.before)?
            }
            EnabledState::Assigned => self.assigned_source(st),
            EnabledState::LeastImage => {
                return unsupported(
                    DeclineRule::UnsupportedActionEntry,
                    "an ENABLED in a VIEW under SYMMETRY",
                );
            }
            EnabledState::StepEnd => self.step_end(),
            EnabledState::Witness => {
                return unsupported(DeclineRule::UnsupportedActionEntry, outside);
            }
        };
        if self.facts.effects.at(a.id()).any() {
            return unsupported(DeclineRule::UnsupportedActionEntry, outside);
        }
        self.enabled(a, None, env, &before)
    }

    /// The state an action starts from, as the one an ENABLED searches from: the state's own
    /// variables. What the enclosing ENABLED primes apart is not part of it
    fn state_source(&mut self, before: &Before<'_>) -> R<Before<'a>> {
        let Before::Walked { id, state } = before else {
            return Ok(Before::Stored);
        };
        let (own, apart) = state.split_at(self.vars());
        if apart.iter().any(Option::is_some) {
            return unsupported(
                DeclineRule::UnsupportedActionEntry,
                "an ENABLED after an action assigned a variable that an instance's ENABLED \
                 primes apart",
            );
        }
        Ok(Before::Walked {
            id: match apart.is_empty() {
                true => *id,
                false => self.frames.next(),
            },
            state: own.iter().map(detached).collect(),
        })
    }

    /// The variables `st` has assigned, as the state an ENABLED searches from. The value of the
    /// ENABLED may depend on each of them
    fn assigned_source(&mut self, st: &St) -> Before<'a> {
        let vars = self.vars();
        if let Some(reads) = self.primed_reads.last_mut() {
            (0..vars).for_each(|v| reads.record_slot(v));
        }
        Before::Walked {
            id: self.frames.next(),
            state: st.primed[..vars].iter().map(detached).collect(),
        }
    }

    /// The second state of a step between two stored states, as the state an ENABLED searches from
    fn step_end(&mut self) -> Before<'a> {
        let state = (0..self.vars())
            .map(|v| Some(Binding::default().bind(self.read_post(VarId::from_index(v)))))
            .collect();
        Before::Walked {
            id: self.frames.next(),
            state,
        }
    }

    /// A dominating value with the same evaluation context and primed reads
    pub(in crate::pipeline::specialize) fn cached_name(
        &mut self,
        name: NameId,
        st: &St,
        demand: Demand,
    ) -> Option<Evaluated> {
        let ctx = LookupCtx {
            name,
            mode: st.mode,
            demand,
            target: self.target,
            raising: self.raising,
            stage: self.stage,
            phase: self.phase,
            changing: self.changing,
            st,
        };
        let hit = self
            .names
            .iter()
            .rev()
            .flatten()
            .find(|n| n.matches(&ctx))?;
        if let Some(reads) = self.primed_reads.last_mut() {
            reads.extend_from_deps(&hit.key.primed);
        }
        Some(hit.result.clone())
    }

    pub(super) fn local(
        &mut self,
        slot: LocalSlot,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        let Some((b, at)) = lookup(env, slot) else {
            return unsupported(
                DeclineRule::UnprovenOperation,
                "a local name past its frames",
            );
        };
        if let Bound::Val(v) = b {
            return match d {
                Demand::Value
                | Demand::Evaluated
                | Demand::Listed
                | Demand::Opened
                | Demand::Normalized
                | Demand::Fingerprinted
                | Demand::Converted
                | Demand::Sorted
                | Demand::SameKind
                | Demand::Assignment => Ok(v),
                Demand::Truth(_) | Demand::Injectivity(..) => {
                    self.demand(v.value, d, None).map(Evaluated::from)
                }
            };
        }
        if let Bound::Lazy(arg) = &b
            && matches!(
                st.mode,
                Mode::Init | Mode::Next | Mode::Collect | Mode::Witness
            )
        {
            arg.read(self, st)?;
        }
        let cache_frame = match (d, at.as_ref().and_then(|f| f.id())) {
            // the members an assignment walks depend on how the set is written, Evaluated
            // returns a discarded placeholder, and untracked analysis frames have no FrameId
            (Demand::Assignment | Demand::Injectivity(..) | Demand::Evaluated, _) | (_, None) => {
                None
            }
            (
                Demand::Value
                | Demand::Listed
                | Demand::Opened
                | Demand::Normalized
                | Demand::Fingerprinted
                | Demand::Converted
                | Demand::Sorted
                | Demand::SameKind
                | Demand::Truth(_),
                Some(frame),
            ) => Some(frame),
        };
        let eval = |s: &mut Self| match b {
            Bound::Val(_) => unreachable!("handled above"),
            Bound::Lazy(scoped) => s.evaluated(scoped.expr, &scoped.env, st, d),
            Bound::Let(def) if def.params.is_empty() => {
                s.no_let_effects(def)?;
                s.unfold(|s| s.evaluated(&def.body, &at, st, d))
            }
            Bound::Let(_) | Bound::Op(_) => unsupported(
                DeclineRule::UnprovenOperation,
                "an operator used as a value",
            ),
        };
        match cache_frame {
            Some(frame) => self.named(NameId::Local(frame, slot.idx), st, d, eval),
            None => eval(self),
        }
    }

    /// The value of `name`, which `eval` gives: the one it has on the rest of this path
    /// wherever its context and any primed variables it actually read still match
    fn named(
        &mut self,
        name: NameId,
        st: &St,
        d: Demand,
        eval: impl FnOnce(&mut Self) -> R<Evaluated>,
    ) -> R<Evaluated> {
        if let Some(value) = self.cached_name(name, st, d) {
            return Ok(value);
        }
        if self.names.is_empty() {
            return eval(self);
        }
        let (res, reads) = self.track_primed_reads(eval);
        let v = res?;
        let primed = reads.into_deps(st, self.changing);
        let key = NamedKey {
            name,
            mode: st.mode,
            demand: d,
            target: self.target,
            raising: self.raising,
            stage: self.stage,
            phase: self.phase,
            before: st.before.id(),
            primed,
        };
        if let Some(scope) = self.names.last_mut() {
            scope.push(Named {
                key,
                result: v.clone(),
            });
        }
        Ok(v)
    }

    /// Declines a LET definition with effects: whether TLC runs them at each use or once is
    /// a matter of how its lazy values cache, which this pass does not follow
    pub(in crate::pipeline::specialize) fn no_let_effects(
        &self,
        def: &'a warpspec_sema::hir::LetDef,
    ) -> R<()> {
        if self.facts.effects.at(def.body.id()).any() {
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!("the LET definition {} has effects", def.name),
            }));
        }
        Ok(())
    }

    /// The value of the global definition `op`, which takes no argument
    ///
    /// A body that reads no variable has one value. Where it came out known, with nothing
    /// written that a run has to do first, it is the value of every use in the same context,
    /// as it is for TLC, which computes such a definition once. One that reads the state has
    /// one value on the rest of a path, like a local name
    pub(super) fn defined(&mut self, op: OpId, st: &St, d: Demand) -> R<Evaluated> {
        let def = &self.input.program.ops[op];
        let body = |s: &mut Self| s.call(&Callable::Global(op), &[], &None, st, d);
        let one_value = d.has_one_value()
            && !def.startup_reads_state
            && !self.in_method
            && !self.unlisted
            && !self.facts.effects.op(op).any();
        if !one_value {
            return body(self);
        }
        if !def.constant {
            return self.named(NameId::Global(op), st, d, body);
        }
        let target = self.target;
        let context = (st.mode, d, target, self.raising, self.stage, self.phase);
        let known = self.constants.get(&op).into_iter().flatten();
        if let Some(known) = known.into_iter().find(|known| known.context == context) {
            let Constant { value, entries, .. } = known.clone();
            self.charge(1)?;
            self.entries.join(entries);
            return Ok(value);
        }
        let (mark, joined) = (self.b.mark(), self.joined);
        let before = std::mem::take(&mut self.entries);
        let made = body(self);
        let entries = std::mem::replace(&mut self.entries, before);
        self.entries.join(entries);
        let value = made?;
        if matches!(value.value, CoreVal::Static(_))
            && self.b.wrote_nothing(mark)
            && self.joined == joined
        {
            self.constants.entry(op).or_default().push(Constant {
                context,
                value: value.clone(),
                entries,
            });
        }
        Ok(value)
    }

    pub(super) fn call_local(
        &mut self,
        slot: LocalSlot,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        match lookup(env, slot) {
            Some((Bound::Let(def), _)) if def.params.is_empty() && args.is_empty() => {
                self.local(slot, env, st, d)
            }
            Some((Bound::Let(def), at)) => {
                self.no_let_effects(def)?;
                self.call(&Callable::Let(def, at), args, env, st, d)
            }
            Some((Bound::Op(c), _)) => self.call(&c, args, env, st, d),
            Some((Bound::Lazy(..) | Bound::Val(_), _)) if args.is_empty() => {
                self.local(slot, env, st, d)
            }
            Some((Bound::Lazy(..) | Bound::Val(_), _)) => unsupported(
                DeclineRule::UnprovenOperation,
                "a value applied as an operator",
            ),
            None => unsupported(
                DeclineRule::UnprovenOperation,
                "a local name past its frames",
            ),
        }
    }

    /// The one value every state gives `v`, where no step changes it
    pub(in crate::pipeline::specialize) fn fixed(&self, v: VarId) -> Option<CoreVal> {
        self.fixed.get(&v).cloned().map(CoreVal::Static)
    }

    /// `v` in the second state of a step between two stored states
    fn read_post(&mut self, v: VarId) -> CoreVal {
        self.fixed(v).unwrap_or_else(|| {
            let sort = self.var_sort(v);
            self.bind(CoreExpr::ReadPrime(v), sort)
        })
    }

    pub(super) fn read_var(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Next
            | Mode::Collect
            | Mode::Witness
            | Mode::State
            | Mode::View
            | Mode::Step
            | Mode::Atom
            | Mode::Edge
                if let Before::Walked { state, .. } = &st.before =>
            {
                match &state[v.index()] {
                    Some(x) => {
                        let held = self.read_assignment(x);
                        self.held_value(held, Demand::Value)
                    }
                    None => self.unassigned(v, e),
                }
            }
            Mode::Post => Ok(self.read_post(v)),
            Mode::Init | Mode::Candidate | Mode::Primed | Mode::WitnessPrime => {
                self.assigned(v, st, e)
            }
            Mode::View if self.input.plan.symmetry.is_some() => {
                let sort = self.var_sort(v);
                Ok(self.bind(CoreExpr::ReadVar(v), sort))
            }
            Mode::Next
            | Mode::Collect
            | Mode::Witness
            | Mode::State
            | Mode::View
            | Mode::Step
            | Mode::Atom
            | Mode::Edge => Ok(self.fixed(v).unwrap_or_else(|| self.read_state(v, st))),
        }
    }

    pub(super) fn read_primed(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Next | Mode::Collect | Mode::Witness | Mode::Step => self.assigned(v, st, e),
            // TLC evaluates a CONSTRAINT with no next state, where `x'` names nothing
            Mode::Candidate => self.fail(
                FaultCause::UndefinedIdent,
                format!(
                    "In evaluation, the identifier {} is either undefined or not an operator",
                    self.input.program.var_name(v)
                ),
                Some(e.id()),
            ),
            Mode::Edge => Ok(self.read_post(v)),
            Mode::Primed | Mode::WitnessPrime | Mode::Post => unsupported(
                DeclineRule::UnsupportedActionEntry,
                "a doubly primed variable",
            ),
            Mode::Init | Mode::State | Mode::View | Mode::Atom => unsupported(
                DeclineRule::UnsupportedActionEntry,
                "a primed variable outside an action",
            ),
        }
    }

    /// What the path assigned to the variable `e` reads, where TLC has not built it
    pub(in crate::pipeline::specialize) fn reads_unbuilt(
        &mut self,
        e: &Expr,
        st: &St,
    ) -> Option<Rc<AssignedFrom<'a>>> {
        let v = match (&e.kind, st.mode) {
            (ExprKind::Var(v), Mode::Init | Mode::Candidate | Mode::Primed)
            | (ExprKind::Primed(v), Mode::Next | Mode::Step) => v.index(),
            _ => return None,
        };
        let SlotValue::Unbuilt(id) = &st.primed.get(v)?.as_ref()?.held else {
            return None;
        };
        if let Some(reads) = self.primed_reads.last_mut() {
            reads.record_slot(v);
        }
        Some(self.sources[id.0].clone())
    }

    /// The value of what TLC holds, built as `d` asks. Where nothing says when TLC builds it, an
    /// error building it stops the run
    pub(in crate::pipeline::specialize) fn held_value(
        &mut self,
        held: SlotValue,
        d: Demand,
    ) -> R<CoreVal> {
        match held {
            SlotValue::Built(v) => Ok(v),
            SlotValue::Unbuilt(id) => {
                let source = self.sources[id.0].clone();
                Ok(self.unbuilt_value(&source, d)?.value)
            }
        }
    }

    pub(super) fn unbuilt_value(&mut self, source: &AssignedFrom<'a>, d: Demand) -> R<Evaluated> {
        let AssignedFrom {
            value: Scoped { expr, env },
            before,
        } = source;
        let raising = match d.lists() || d.is_evaluated() || matches!(d, Demand::Truth(_)) {
            true => self.raising,
            false => self.raising.entry(),
        };
        self.raising(raising, |s| s.evaluated(expr, env, before, d))
    }

    /// The value a path gave variable `v`, or TLC's error for one it has not assigned yet
    pub(super) fn assigned(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        if let Some(reads) = self.primed_reads.last_mut() {
            reads.record_slot(v.index());
            if matches!(st.primed.get(v.index()), Some(None) | None) {
                reads.record_changing();
            }
        }
        match st.primed.get(v.index()) {
            Some(Some(x)) => {
                let held = self.read_assignment(x);
                self.held_value(held, Demand::Value)
            }
            Some(None) | None if self.changing => {
                let label = warpspec_sema::messages::subscript_unassigned(self.slot_name(v));
                self.fail(FaultCause::EvalError, label, Some(e.id()))
            }
            Some(None) | None => self.unassigned(v, e),
        }
    }

    fn slot_name(&self, v: VarId) -> &str {
        let program = &self.input.program;
        match v.index().checked_sub(self.vars()) {
            None => program.var_name(v),
            Some(apart) => &program.fresh[apart],
        }
    }

    /// TLC's error for a variable the state it is read from leaves unassigned
    pub(in crate::pipeline::specialize) fn unassigned<T>(&mut self, v: VarId, e: &Expr) -> R<T> {
        let label = format!(
            "In evaluation, the identifier {} is either undefined or not an operator",
            self.slot_name(v)
        );
        self.fail(FaultCause::UndefinedIdent, label, Some(e.id()))
    }

    /// Runs `f` one operator call deeper, declining recursion no static argument bounds
    pub(in crate::pipeline::specialize) fn unfold<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        if self.depth >= MAX_UNFOLD {
            match &mut self.stages {
                Some(stages) => stages.nests_too_deep(),
                None => self.has_no_end(),
            }
            return Err(Halt::from(DeclineReason::UnboundedRecursion {
                scc: Vec::new(),
                why: format!("operator calls nest past {MAX_UNFOLD} levels"),
            }));
        }
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }

    /// The environment of `c`'s body applied to `args`, which are written in `env`
    pub(in crate::pipeline::specialize) fn call_frame(
        &mut self,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
    ) -> R<(&'a Expr, Env<'a>)> {
        type Body<'a> = (&'a [u32], &'a [bool], &'a Expr, Env<'a>);
        let (params, once, body, outer): Body<'a> = match c {
            Callable::Global(id) => {
                let op = &self.input.program.ops[*id];
                (&op.params, &op.read_once, &op.body, None)
            }
            Callable::Lambda(l, lenv) => {
                if args.len() != l.params as usize {
                    return unsupported(
                        DeclineRule::UnprovenOperation,
                        "a LAMBDA applied to the wrong number of arguments",
                    );
                }
                let arity = vec![0; l.params as usize];
                let slots = self.arg_slots(&arity, &[], args, env)?;
                return Ok((&l.body, self.push_env(lenv, slots)));
            }
            Callable::Let(def, fenv) => (&def.params, &[], &def.body, fenv.clone()),
        };
        if params.len() != args.len() {
            return unsupported(
                DeclineRule::UnprovenOperation,
                "an operator applied to the wrong number of arguments",
            );
        }
        let slots = self.arg_slots(params, once, args, env)?;
        Ok((body, self.push_env(&outer, slots)))
    }

    /// How each argument of `args` binds a parameter of arity `params`, which the body reads
    /// `once`: an operator for an operator parameter, otherwise the argument itself, specialized where the body uses it
    fn arg_slots(
        &mut self,
        params: &[u32],
        once: &[bool],
        args: &'a [Expr],
        env: &Env<'a>,
    ) -> R<Vec<Bound<'a>>> {
        let mut out = Vec::with_capacity(args.len());
        for (i, (&arity, a)) in params.iter().zip(args).enumerate() {
            if arity > 0 {
                out.push(Bound::Op(self.callable(a, env)?));
                continue;
            }
            if self.facts.effects.at(a.id()).any() {
                return Err(Halt::Decline(crate::pipeline::admission::Decline::path(
                    TrapReason::Unsupported,
                    DeclineReason::UnsupportedEffect {
                        op: None,
                        why: "an argument with effects, which TLC evaluates at each use".into(),
                    },
                )));
            }
            let once = once.get(i) == Some(&true);
            out.push(Bound::Lazy(
                LazyArgument::new(a, env, self.loops).read_once(once),
            ));
        }
        Ok(out)
    }

    /// The operator an argument of an operator parameter stands for
    pub(in crate::pipeline::specialize) fn callable(
        &mut self,
        a: &'a Expr,
        env: &Env<'a>,
    ) -> R<Callable<'a>> {
        match operator(a, env) {
            Some(c) => Ok(c),
            None => unsupported(
                DeclineRule::UnprovenOperation,
                "an operator argument that names no operator",
            ),
        }
    }

    /// The value of `c` applied to `args`
    pub(super) fn call(
        &mut self,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        let (body, env) = self.call_frame(c, args, env)?;
        match self.recursion_plan(c) {
            Some(plan) => {
                let constant = match c {
                    Callable::Global(op) => self.constant_call(*op),
                    Callable::Lambda(..) | Callable::Let(..) => false,
                };
                let call = Call {
                    plan,
                    body,
                    env,
                    constant,
                    operator: true,
                };
                self.recursive_value(&call, st, d)
            }
            None => self.unfold(|s| s.evaluated(body, &env, st, d)),
        }
    }

    /// The body of the operator `c`, the frames outside its own, and whether TLC's conversion
    /// of a literal body leaves a Java method no operator to call
    pub(in crate::pipeline::specialize) fn method_operand(
        &self,
        c: Callable<'a>,
    ) -> (&'a Expr, Env<'a>, bool) {
        match c {
            Callable::Global(id) => {
                let op = &self.input.program.ops[id];
                (&op.body, None, op.literal_body)
            }
            Callable::Lambda(l, outer) => (&l.body, outer, l.literal_body),
            Callable::Let(def, outer) => (&def.body, outer, def.literal_body),
        }
    }

    // steps

    /// `UNCHANGED x`: whether `x` has one value in both states of the step. TLC evaluates all
    /// of `x` in the first state, then all of it in the second, and compares only the finished
    /// values, stopping at the first tuple member that differs (`TupleValue.equals`). A tuple is
    /// held as its parts, which needs no tuple built
    pub(in crate::pipeline::specialize) fn unchanged_value(
        &mut self,
        x: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let next = st.successor()?;
        let mut parts = Vec::new();
        self.tuple_parts(x, env, &mut parts)?;
        let now = self.part_values(&parts, st)?;
        let then = self.part_values(&parts, &next)?;
        let mut same = self.bool(true);
        for ((now, then), (part, _)) in now.into_iter().zip(then).zip(&parts) {
            let id = Some(part.id());
            same = self.short(true, same, |s| s.eq(now, then, id))?;
            if static_bool(&same) == Some(false) {
                break;
            }
        }
        Ok(same)
    }

    /// Whether `ENABLED act`, or `ENABLED <<act>>_sub`, holds in the state the unprimed
    /// variables of `st` read
    pub(in crate::pipeline::specialize) fn enabled(
        &mut self,
        act: &'a Expr,
        sub: Option<&'a Expr>,
        env: &Env<'a>,
        before: &Before<'_>,
    ) -> R<CoreVal> {
        let search = self.witnesses(act, sub, env, before.detached())?;
        match settled(&search, Seek::Any) {
            Some(Settled::Raise(site)) => Err(Halt::Fails(Fails::Raise(site))),
            Some(Settled::Found(_)) | None => Ok(self.witness(Seek::Any, search)),
        }
    }

    /// What `seek` asks of the witnesses of `search`
    pub(in crate::pipeline::specialize) fn witness(
        &mut self,
        seek: Seek,
        search: Action,
    ) -> CoreVal {
        let known = match settled(&search, seek) {
            Some(Settled::Found(found)) => Some(found),
            Some(Settled::Raise(_)) | None => None,
        };
        match (known, seek) {
            (Some(found), Seek::Any) => self.bool(found),
            (Some(found), Seek::Count) => CoreVal::Static(self.tree.int(i32::from(found))),
            (None, _) => {
                let dst = self.b.fresh_temp(seek.sort());
                self.b.push(Stmt::Witness {
                    dst,
                    search: crate::pipeline::core_ir::WitnessPlan {
                        seek,
                        body: Box::new(search),
                    },
                });
                CoreVal::Dynamic(dst, seek.sort())
            }
        }
    }
}

/// What the walk of a search comes to in every state
enum Settled {
    Found(bool),
    Raise(FaultSiteId),
}

/// What the walk of `search` comes to, where that is known with no state. It stops at the first
/// witness for [`Seek::Any`]
fn settled(search: &Action, seek: Seek) -> Option<Settled> {
    match search {
        Action::Found => Some(Settled::Found(true)),
        Action::Disabled => Some(Settled::Found(false)),
        Action::Raise(site) => Some(Settled::Raise(*site)),
        Action::Choose(alts) if seek == Seek::Any => {
            for a in alts {
                match settled(a, seek)? {
                    Settled::Found(false) => {}
                    end @ (Settled::Found(true) | Settled::Raise(_)) => return Some(end),
                }
            }
            Some(Settled::Found(false))
        }
        Action::Do(..)
        | Action::Choose(_)
        | Action::If { .. }
        | Action::ForEach { .. }
        | Action::Generate(_) => None,
    }
}
