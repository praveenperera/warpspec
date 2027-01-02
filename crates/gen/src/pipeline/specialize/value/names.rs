//! What a name stands for: state variables, LET definitions, arguments and operator calls, each
//! with the values earlier reads on the same path left

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{FunctionTarget, OperatorSource};
use warpspec_sema::hir::{Expr, ExprId, ExprKind, LetGroup, LocalSlot, VarId};

use super::super::builtin::effects::outside_the_search;
use super::super::entries::Evaluated;
use super::super::env::{
    Bound, Callable, Env, FrameId, LazyArgument, LookupCtx, Named, NamedKey, lookup,
};
use super::super::order::WalkOrder;
use super::super::{Halt, MAX_UNFOLD, Mode, R, Spec, St, static_bool, unsupported};
use super::Demand;
use crate::pipeline::core_ir::{Action, CoreExpr, CoreVal, Seek, Stmt};
use crate::pipeline::types::DeclineReason;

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
    pub(super) fn of(e: &'a Expr, st: &St<'a>) -> Option<Self> {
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
            ExprKind::Fresh(f)
                if !(matches!(st.mode, Mode::Primed | Mode::WitnessPrime)
                    && (f.slot as usize) < st.primed.len()) =>
            {
                Self::Body(&f.sub)
            }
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

/// The state an `ENABLED` met in each [`Mode`] searches for a successor of
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EnabledState {
    /// The one stored state the unprimed variables are read from
    Stored,
    /// The state an action starts from. Its successors are searched from no assigned variable,
    /// which an intermediate state of the action would assign, and its effects not repeated
    ActionSource,
    /// The least image of a stored state under SYMMETRY, which is not the state itself
    LeastImage,
    /// The state an evaluation of Init or a constraint assigned so far, which the search has not
    /// stored. Reading a variable it has yet to assign is TLC's error
    Assigned,
    /// The second state of a step
    NotStored,
}

impl EnabledState {
    fn of(mode: Mode, symmetry: bool) -> Self {
        match mode {
            Mode::View if symmetry => Self::LeastImage,
            Mode::State | Mode::View | Mode::Atom | Mode::Edge => Self::Stored,
            Mode::Next | Mode::Witness => Self::ActionSource,
            Mode::Init | Mode::Candidate => Self::Assigned,
            Mode::Step | Mode::Primed | Mode::WitnessPrime | Mode::Post => Self::NotStored,
        }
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
        st: &St<'a>,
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

    fn primed_value(&mut self, x: &'a Expr, env: &Env<'a>, st: &St<'a>, d: Demand) -> R<Evaluated> {
        let next = st.successor()?;
        self.evaluated(x, env, &next, d)
    }

    pub(super) fn enabled_value(&mut self, a: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<CoreVal> {
        let why = match EnabledState::of(st.mode, self.input.plan.symmetry.is_some()) {
            EnabledState::Stored => return self.enabled(a, None, env),
            EnabledState::ActionSource => {
                if self.effects_of(a, env).any() {
                    return Err(outside_the_search());
                }
                if self.intermediate.is_none() {
                    return self.enabled(a, None, env);
                }
                "an ENABLED outside a predicate over a stored state"
            }
            EnabledState::Assigned => {
                let outer = self.intermediate.replace(st.clone());
                let names = std::mem::take(&mut self.names);
                let enabled = self.enabled(a, None, env);
                self.names = names;
                self.intermediate = outer;
                return enabled;
            }
            EnabledState::LeastImage => "an ENABLED in a VIEW under SYMMETRY",
            EnabledState::NotStored => "an ENABLED outside a predicate over a stored state",
        };
        unsupported(DeclineRule::UnsupportedActionEntry, why)
    }

    /// A dominating value with the same evaluation context and primed reads
    pub(in crate::pipeline::specialize) fn cached_local(
        &mut self,
        frame: FrameId,
        idx: u32,
        st: &St<'a>,
        demand: Demand,
    ) -> Option<Evaluated> {
        let ctx = LookupCtx {
            frame,
            idx,
            mode: st.mode,
            demand,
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

    /// The value a name stands for, which every use of the name shares and may sort
    pub(super) fn local(
        &mut self,
        slot: LocalSlot,
        env: &Env<'a>,
        st: &St<'a>,
        d: Demand,
    ) -> R<Evaluated> {
        let shared = self.named_value(slot, env, st, d)?;
        Ok(shared.walked_as(WalkOrder::Unknown))
    }

    fn named_value(
        &mut self,
        slot: LocalSlot,
        env: &Env<'a>,
        st: &St<'a>,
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
<<<<<<< HEAD
                Demand::Value | Demand::Assignment => Ok(v),
                Demand::Truth(_) | Demand::Injectivity(_) => {
||||||| 3e86a7b80
                Demand::Value | Demand::Assignment => Ok(v),
                Demand::Truth(_) | Demand::Invariant | Demand::Injectivity(_) => {
=======
                Demand::Value | Demand::Listed | Demand::Assignment => Ok(v),
                Demand::Truth(_) | Demand::Invariant | Demand::Injectivity(_) => {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                    self.demand(v.value, d, None).map(Evaluated::from)
                }
            };
        }
        if let Bound::Lazy(arg) = &b
            && matches!(st.mode, Mode::Init | Mode::Next)
        {
            arg.read(self, st)?;
        }
        let effects = self.effects_bound(&b, &at);
        if effects.any()
            && let Some(frame) = &at
        {
            let scoped = match &b {
                Bound::Lazy(arg) => (arg.expr, &arg.env),
                Bound::Let(def) if def.params.is_empty() => (&def.body, &at),
                Bound::Let(_) | Bound::Op(_) | Bound::Val(_) => {
                    return unsupported(
                        DeclineRule::UnprovenOperation,
                        "an operator used as a value",
                    );
                }
            };
            return self.effectful_name((frame, slot.idx), scoped, effects, st, d);
        }
        let cache_frame = match (d, at.as_ref().and_then(|f| f.id())) {
            _ if self.target == FunctionTarget::KeepLazy => None,
            // the members an assignment walks depend on how the set is written, and
            // untracked analysis frames have no specialization FrameId
            (Demand::Assignment | Demand::Injectivity(_), _) | (_, None) => None,
<<<<<<< HEAD
            (Demand::Value | Demand::Truth(_), Some(frame)) => Some(frame),
||||||| 3e86a7b80
            (Demand::Value | Demand::Truth(_) | Demand::Invariant, Some(frame)) => Some(frame),
=======
            (
                Demand::Value | Demand::Listed | Demand::Truth(_) | Demand::Invariant,
                Some(frame),
            ) => Some(frame),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        };
        if let Some(frame) = cache_frame
            && let Some(value) = self.cached_local(frame, slot.idx, st, d)
        {
            return Ok(value);
        }
        let eval = |s: &mut Self| match b {
            Bound::Val(_) => unreachable!("handled above"),
            Bound::Lazy(scoped) => s.evaluated(scoped.expr, &scoped.env, st, d),
            Bound::Let(def) if def.params.is_empty() => {
                s.unfold(|s| s.evaluated(&def.body, &at, st, d))
            }
            Bound::Let(_) | Bound::Op(_) => unsupported(
                DeclineRule::UnprovenOperation,
                "an operator used as a value",
            ),
        };
        // the name stands for one value on the rest of this path wherever its context and any
        // primed variables it actually read still match
        let Some(frame) = cache_frame.filter(|_| !self.names.is_empty()) else {
            return eval(self);
        };
        let (res, reads) = self.track_primed_reads(eval);
        let v = res?;
        let primed = reads.into_deps(st, self.changing);
        let key = NamedKey {
            frame,
            idx: slot.idx,
            mode: st.mode,
            demand: d,
            raising: self.raising,
            stage: self.stage,
            phase: self.phase,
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

    pub(super) fn call_local(
        &mut self,
        slot: LocalSlot,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
        d: Demand,
    ) -> R<Evaluated> {
        match lookup(env, slot) {
            Some((Bound::Let(def), _)) if def.params.is_empty() && args.is_empty() => {
                self.local(slot, env, st, d)
            }
            Some((Bound::Let(def), at)) => self.call(&Callable::Let(def, at), args, env, st, d),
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
    pub(super) fn fixed(&self, v: VarId) -> Option<CoreVal> {
        self.fixed.get(&v).cloned().map(CoreVal::Static)
    }

    /// `v` in the second state of a step between two stored states
    fn read_post(&mut self, v: VarId) -> CoreVal {
        self.fixed(v).unwrap_or_else(|| {
            let sort = self.var_sort(v);
            self.bind(CoreExpr::ReadPrime(v), sort)
        })
    }

    pub(super) fn read_var(&mut self, v: VarId, st: &St<'a>, e: &Expr) -> R<CoreVal> {
        match st.mode {
<<<<<<< HEAD
            Mode::Next if let Some(mid) = &self.intermediate => mid.primed[v.index()]
                .as_ref()
                .expect("complete intermediate")
                .observe()
                .cloned(),
||||||| 3e86a7b80
            Mode::Next if let Some(mid) = &self.intermediate => Ok(mid.primed[v.index()]
                .as_ref()
                .expect("complete intermediate")
                .observe()
                .clone()),
=======
            Mode::Next | Mode::Witness | Mode::Step | Mode::Edge
                if let Some(mid) = &self.intermediate =>
            {
                let now = mid.primed[v.index()].as_ref().map(|b| b.observe().clone());
                now.map_or_else(|| self.undefined(v, Some(e.id())), Ok)
            }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            Mode::Post => Ok(self.read_post(v)),
            Mode::Init | Mode::Candidate | Mode::Primed | Mode::WitnessPrime => {
                self.assigned(v, st, e)
            }
            Mode::View if self.input.plan.symmetry.is_some() => {
                let sort = self.var_sort(v);
                Ok(self.bind(CoreExpr::ReadVar(v), sort))
            }
            Mode::Next
            | Mode::Witness
            | Mode::State
            | Mode::View
            | Mode::Step
            | Mode::Atom
            | Mode::Edge => Ok(self.fixed(v).unwrap_or_else(|| {
                let sort = self.var_sort(v);
                self.bind(CoreExpr::ReadVar(v), sort)
            })),
        }
    }

    /// TLC's error for a variable the state it reads gives no value
    pub(in crate::pipeline::specialize) fn undefined(
        &mut self,
        v: VarId,
        site: Option<ExprId>,
    ) -> R<CoreVal> {
        self.fail(
            FaultCause::UndefinedIdent,
            format!(
                "In evaluation, the identifier {} is either undefined or not an operator",
                self.input.program.var_name(v)
            ),
            site,
        )
    }

    pub(super) fn read_primed(&mut self, v: VarId, st: &St<'a>, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Next | Mode::Witness | Mode::Step => self.assigned(v, st, e),
            // TLC evaluates a CONSTRAINT with no next state, where `x'` names nothing
            Mode::Candidate => self.undefined(v, Some(e.id())),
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

    /// The value a path gave variable `v`, or TLC's error for one it has not assigned yet
    pub(super) fn assigned(&mut self, v: VarId, st: &St<'a>, e: &Expr) -> R<CoreVal> {
        if let Some(reads) = self.primed_reads.last_mut() {
            reads.record_slot(v.index());
            if matches!(st.primed.get(v.index()), Some(None) | None) {
                reads.record_changing();
            }
        }
        let program = &self.input.program;
        let name = match v.index().checked_sub(self.vars()) {
            None => program.var_name(v),
            Some(apart) => &program.fresh[apart],
        };
        match st.primed.get(v.index()) {
            Some(Some(x)) => x.observe().cloned(),
            Some(None) | None if self.changing => self.fail(
                FaultCause::EvalError,
                warpspec_sema::messages::subscript_unassigned(name),
                Some(e.id()),
            ),
            Some(None) | None => self.fail(
                FaultCause::UndefinedIdent,
                format!(
                    "In evaluation, the identifier {} is either undefined or not an operator",
                    name
                ),
                Some(e.id()),
            ),
        }
    }

    /// Runs `f` one operator call deeper, declining recursion no static argument bounds
    pub(in crate::pipeline::specialize) fn unfold<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        if self.depth >= MAX_UNFOLD {
            return Err(Halt::from(DeclineReason::UnboundedRecursion {
                operator: self.most_nested(),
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
        let (params, body, outer): (&[u32], &'a Expr, Env<'a>) = match c {
            Callable::Global(id) => {
                let op = &self.input.program.ops[*id];
                (&op.params, &op.body, None)
            }
            Callable::Lambda(l, lenv) => {
                if args.len() != l.params as usize {
                    return unsupported(
                        DeclineRule::UnprovenOperation,
                        "a LAMBDA applied to the wrong number of arguments",
                    );
                }
                let arity = vec![0; l.params as usize];
                let slots = self.arg_slots(&arity, args, env)?;
                return Ok((&l.body, self.push_env(lenv, slots)));
            }
            Callable::Let(def, fenv) => (&def.params, &def.body, fenv.clone()),
        };
        if params.len() != args.len() {
            return unsupported(
                DeclineRule::UnprovenOperation,
                "an operator applied to the wrong number of arguments",
            );
        }
        let slots = self.arg_slots(params, args, env)?;
        Ok((body, self.push_env(&outer, slots)))
    }

    /// How each argument of `args` binds a parameter of arity `params`: an operator for an
    /// operator parameter, otherwise the argument itself, specialized where the body uses it
    fn arg_slots(&mut self, params: &[u32], args: &'a [Expr], env: &Env<'a>) -> R<Vec<Bound<'a>>> {
        let mut out = Vec::with_capacity(args.len());
        for (&arity, a) in params.iter().zip(args) {
            if arity > 0 {
                out.push(Bound::Op(self.callable(a, env)?));
                continue;
            }
            out.push(Bound::Lazy(LazyArgument::new(a, env, self.frames.loops)));
        }
        Ok(out)
    }

    /// The operator an argument of an operator parameter stands for
    pub(in crate::pipeline::specialize) fn callable(
        &mut self,
        a: &'a Expr,
        env: &Env<'a>,
    ) -> R<Callable<'a>> {
        let slot = match OperatorSource::of(a) {
            Some(OperatorSource::Global(id)) => return Ok(Callable::Global(id)),
            Some(OperatorSource::Lambda(l)) => return Ok(Callable::Lambda(l, env.clone())),
            Some(OperatorSource::Local(s)) => s,
            None => {
                return unsupported(
                    DeclineRule::UnprovenOperation,
                    "an operator argument that names no operator",
                );
            }
        };
        match lookup(env, slot) {
            Some((Bound::Op(c), _)) => Ok(c),
            Some((Bound::Let(def), at)) => Ok(Callable::Let(def, at)),
            Some((Bound::Val(_) | Bound::Lazy(..), _)) | None => unsupported(
                DeclineRule::UnprovenOperation,
                "an operator argument that is no operator",
            ),
        }
    }

    /// The value of `c` applied to `args`
    pub(super) fn call(
        &mut self,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
        d: Demand,
    ) -> R<Evaluated> {
        self.called(c, args, env, st, |s, body, env| {
            s.evaluated(body, env, st, d)
        })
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
        st: &St<'a>,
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

    /// Whether `ENABLED act`, or `ENABLED <<act>>_sub`, holds in the state unprimed variables
    /// read
    pub(in crate::pipeline::specialize) fn enabled(
        &mut self,
        act: &'a Expr,
        sub: Option<&'a Expr>,
        env: &Env<'a>,
    ) -> R<CoreVal> {
        let search = self.witnesses(act, sub, env)?;
        Ok(self.witness(Seek::Any, search))
    }

    /// What `seek` asks of the witnesses of `search`
    pub(in crate::pipeline::specialize) fn witness(
        &mut self,
        seek: Seek,
        search: Action,
    ) -> CoreVal {
        let known = match search {
            Action::Found => Some(true),
            Action::Disabled => Some(false),
            Action::Raise(_)
            | Action::Do(..)
            | Action::Choose(_)
            | Action::If { .. }
            | Action::ForEach { .. }
            | Action::Generate(_) => None,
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
