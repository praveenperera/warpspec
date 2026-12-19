//! Value expressions, specialized to a [`CoreVal`] without branching an action
//!
//! A condition known only at run time evaluates each arm it guards as a block of its own
//! ([`Spec::cond`]): the arm's checks and effects run only where TLC evaluates that arm, its
//! bindings stay inside it, and the value it yields reaches the rest of the walk only through
//! the one join temporary its [`Stmt::If`] defines. An arm that certainly fails yields nothing,
//! and a walk whose every arm fails hands back the regions that raise ([`Halt::Fails`]).
//! `/\`, `\/`, `=>`, quantifiers and CHOOSE short-circuit the same way, as TLC does.
//!
//! A Boolean demand ([`Demand::Truth`]) is pushed into the arms of IF, CASE and LET and
//! through labels and definitions, so an arm that yields no Boolean raises where TLC does,
//! not at the join, which would fail to give the arms one sort

#![deny(clippy::wildcard_enum_match_arm)]

use crate::pipeline::analysis::{Application, OperatorCall, Selection};
use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Entry, JavaOperator, OperatorSource};
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, Literal, LocalSlot, Name, PathEl, VarId,
};
use warpspec_value::canon::{CanonValue, CheckError, OpError, ops};

use super::env::{Bound, Callable, Env, let_frame, lookup, push};
use super::sets::push_frames;
use super::{
    Failing, Fails, Halt, MAX_UNFOLD, Mode, R, Spec, St, admission, decline, members, sorts,
    static_bool, static_int, static_str, unsupported,
};
use crate::pipeline::core_ir::{
    Block, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, End, Sort, Stmt, each_stmt,
};
use crate::pipeline::types::{DeclineReason, ExprClass};

/// What a walk wants of the value it computes
#[derive(Clone, Copy, Debug)]
pub(super) enum Demand {
    /// The function's domain, without building a lazy constructor's entries
    Domain,
    /// The value as it is
    Value,
    /// A set whose canonical members must preserve the assignment stream
    Assignment,
    /// A Boolean, TLC's error for any other value, named as the use the text says
    Truth(&'static str),
}

/// How an arm of a conditional ended: the statements it wrote and the value it yields, or the
/// regions that raise
enum Arm {
    Yields(Vec<Stmt>, CoreVal),
    Fails(Failing),
}

impl Arm {
    fn sort(&self) -> Sort {
        match self {
            Arm::Yields(_, v) => sorts::of(v),
            Arm::Fails(_) => Sort::Bottom,
        }
    }

    fn block(self) -> Block {
        match self {
            Arm::Yields(stmts, v) => Block {
                stmts,
                end: End::Yield(v),
            },
            Arm::Fails(f) => Block {
                stmts: f.stmts,
                end: f.fails.end(),
            },
        }
    }
}

impl<'a> Spec<'a> {
    /// Specializes the value of `e` in `env`, reading the state as `st` says
    pub(super) fn value(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        self.value_by(e, env, st, Demand::Value)
    }

    /// Specializes `e` as a Boolean, TLC's error where it is not one, naming the use `what`
    pub(super) fn truth(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        what: &'static str,
    ) -> R<CoreVal> {
        self.value_by(e, env, st, Demand::Truth(what))
    }

    pub(super) fn value_by(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        // a conditional or local call can hide a lazy union until after the stream
        // has requested a single value, where its repeats can no longer be represented
        if matches!(d, Demand::Assignment)
            && matches!(
                e.kind,
                ExprKind::Builtin(BuiltinId::Union | BuiltinId::BigUnion, _)
            )
            && !self.reduces(e, env)
        {
            return unsupported("a lazy union inside an assignment value");
        }
        let v = match &e.kind {
            // forms whose arms or body take the demand
            ExprKind::Label(x) => return self.value_by(x, env, st, d),
            ExprKind::Let(g, body) => {
                let env = let_frame(g, env);
                return self.value_by(body, &env, st, d);
            }
            ExprKind::If(c, a, b) => {
                let c = self.truth(c, env, st, "an IF condition")?;
                return self.cond(
                    c,
                    |s| s.value_by(a, env, st, d),
                    |s| s.value_by(b, env, st, d),
                );
            }
            ExprKind::Case(arms, other) => {
                return self.case(arms, other.as_deref(), env, st, e, d);
            }
            ExprKind::Local(slot) => return self.local(*slot, env, st, d),
            ExprKind::Call(..)
            | ExprKind::CallLocal(..)
            | ExprKind::App(..)
            | ExprKind::Builtin(..) => match self.applications.get(e.id(), Entry::Value)? {
                Application::Kept(v) => CoreVal::Static((*v).clone()),
                Application::Selected(selection) => {
                    let (body, inner) = self.selected(e, selection, env, st)?;
                    return self.unfold(|s| s.value_by(body, &inner, st, d));
                }
                Application::EagerFunction(f, args) => self.eager_function(f, args, env, st, id)?,
                Application::SelectSeq(seq, operand, test) => {
                    self.select_sequence(seq, *operand, test, env, st, id)?
                }
                Application::LazyOperator(OperatorCall::Global(op, args)) => {
                    return self.call(Callable::Global(*op), args, env, st, d);
                }
                Application::LazyOperator(OperatorCall::Local(slot, args)) => {
                    return self.call_local(*slot, args, env, st, d);
                }
                Application::EagerOperands(b, args) => self.builtin(*b, args, env, st, e)?,
                Application::LazyDomain(operand) => {
                    self.value_by(operand, env, st, Demand::Domain)?
                }
                Application::Walk | Application::Predicate | Application::Value => {
                    return unsupported("call without a value application proof");
                }
            },
            // values
            ExprKind::Lit(Literal::Bool(b)) => self.bool(*b),
            ExprKind::Lit(Literal::Int(i)) => match i32::try_from(*i) {
                Ok(i) => CoreVal::Static(self.tree.int(i)),
                Err(_) => return unsupported(format!("the integer literal {i} is past 32 bits")),
            },
            ExprKind::Lit(Literal::Str(n)) => CoreVal::Static(self.string(*n)?),
            ExprKind::Const(c) => match self.input.startup.cfg.get(c.index()) {
                Some(Ok(v)) => CoreVal::Static(v.clone()),
                Some(Err(err)) => {
                    return Err(admission(self.input.program.const_name(*c).into(), err));
                }
                None => return unsupported("a constant startup did not compute"),
            },
            ExprKind::EvalError(msg) => {
                return self.fail(FaultCause::EvalError, msg.to_string(), id);
            }
            ExprKind::Unsupported(why) => return unsupported(why.to_string()),
            ExprKind::Var(v) => self.read_var(*v, st, e)?,
            ExprKind::Primed(v) => self.read_primed(*v, st, e)?,
            ExprKind::Prime(x) => match st.mode {
                Mode::Next | Mode::Step => {
                    let next = St {
                        mode: Mode::Primed,
                        primed: st.primed.clone(),
                    };
                    return self.value_by(x, env, &next, d);
                }
                Mode::Primed => return unsupported("a doubly primed expression"),
                Mode::Candidate => return unsupported("a primed expression in a CONSTRAINT"),
                Mode::Init | Mode::State => {
                    return unsupported("a primed expression outside an action");
                }
            },
            ExprKind::And(xs) => self.junction(true, xs, env, st)?,
            ExprKind::Or(xs) => self.junction(false, xs, env, st)?,
            ExprKind::Not(x) => {
                let v = self.truth(x, env, st, "a negation")?;
                self.not(v)
            }
            ExprKind::Implies(a, b) => {
                let a = self.truth(a, env, st, "an implication")?;
                let na = self.not(a);
                self.short(false, na, |s| s.truth(b, env, st, "an implication"))?
            }
            ExprKind::Equiv(a, b) => {
                let a = self.truth(a, env, st, "an equivalence")?;
                let b = self.truth(b, env, st, "an equivalence")?;
                self.eq(a, b, id)?
            }
            ExprKind::Eq(a, b) => {
                let a = self.value(a, env, st)?;
                let b = self.value(b, env, st)?;
                self.eq(a, b, id)?
            }
            ExprKind::Neq(a, b) => {
                let a = self.value(a, env, st)?;
                let b = self.value(b, env, st)?;
                let v = self.eq(a, b, id)?;
                self.not(v)
            }
            ExprKind::In(x, s) => {
                let xv = self.value(x, env, st)?;
                self.member_of(xv, s, env, st)?
            }
            ExprKind::NotIn(x, s) => {
                let xv = self.value(x, env, st)?;
                let v = self.member_of(xv, s, env, st)?;
                self.not(v)
            }
            ExprKind::Quant(forall, binds, body) => self.quant(*forall, binds, body, env, st, e)?,
            ExprKind::Choose(b, body) => self.choose(b, body, env, st, e)?,
            ExprKind::SetEnum(xs) => {
                let mut vs = Vec::with_capacity(xs.len());
                for x in xs {
                    vs.push(self.value(x, env, st)?);
                }
                self.make_set(vs, id)?
            }
            ExprKind::SetFilter(b, p) => self.filter_value(b, p, env, st, e)?,
            ExprKind::SetMap(body, binds) => self.map(body, binds, env, st, e)?,
            ExprKind::FuncCons(binds, _) if matches!(d, Demand::Domain) => {
                let [bind] = binds.as_slice() else {
                    return unsupported("a lazy domain of several bounds");
                };
                return self.value(&bind.set, env, st);
            }
            ExprKind::FuncCons(binds, body) => self.func_cons(binds, body, env, st, e)?,
            ExprKind::Tuple(xs) => {
                let mut vs = Vec::with_capacity(xs.len());
                for x in xs {
                    vs.push(self.value(x, env, st)?);
                }
                self.make_seq(vs, id)?
            }
            ExprKind::Record(fs) => {
                let mut vs = Vec::with_capacity(fs.len());
                for (n, x) in fs {
                    vs.push((*n, self.value(x, env, st)?));
                }
                self.make_record(vs, id)?
            }
            ExprKind::Except(f, ups) => self.except(f, ups, env, st, e)?,
            ExprKind::Field(r, n) => {
                let r = self.value(r, env, st)?;
                let k = CoreVal::Static(self.string(*n)?);
                self.apply(r, k, id)?
            }
            ExprKind::FuncSet(..) | ExprKind::RecordSet(_) | ExprKind::Product(_) => {
                CoreVal::Static(self.static_set(e, env, st)?)
            }
            ExprKind::Fresh(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => {
                return unsupported("an action-level or temporal form as a value");
            }
        };
        self.demand(v, d, id)
    }

    /// `v` as demand `d` asks for it
    fn demand(&mut self, v: CoreVal, d: Demand, id: Option<ExprId>) -> R<CoreVal> {
        match d {
            Demand::Domain => self.domain(v, id),
            Demand::Value | Demand::Assignment => Ok(v),
            Demand::Truth(what) => self.boolean(v, what, id),
        }
    }

    /// The canonical string of a name the program states, ranked as startup interned it
    pub(super) fn string(&self, n: Name) -> R<CanonValue> {
        let text = self.input.program.names.text(n);
        let Some(name) = self.tree.names().get(text) else {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: format!("the string {text:?} has no rank startup gave it"),
            }));
        };
        self.tree
            .str(name)
            .map_err(|d| Halt::Decline(decline(d, None)))
    }

    fn local(&mut self, slot: LocalSlot, env: &Env<'a>, st: &St, d: Demand) -> R<CoreVal> {
        let Some((b, at)) = lookup(env, slot) else {
            return unsupported("a local name past its frames");
        };
        match b {
            Bound::Val(v) => self.demand(v, d, None),
            Bound::Lazy(x, xenv) => self.value_by(x, &xenv, st, d),
            Bound::Let(def) if def.params.is_empty() => {
                self.no_let_effects(def, &at)?;
                self.unfold(|s| s.value_by(&def.body, &at, st, d))
            }
            Bound::Let(_) | Bound::Op(_) => unsupported("an operator used as a value"),
        }
    }

    /// Declines a LET definition with effects: whether TLC runs them at each use or once is
    /// a matter of how its lazy values cache, which this pass does not follow
    pub(super) fn no_let_effects(
        &self,
        def: &'a warpspec_sema::hir::LetDef,
        at: &Env<'a>,
    ) -> R<()> {
        if self.has_effects(&def.body, at) {
            return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!("the LET definition {} has effects", def.name),
            }));
        }
        Ok(())
    }

    fn call_local(
        &mut self,
        slot: LocalSlot,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<CoreVal> {
        match lookup(env, slot) {
            Some((Bound::Let(def), at)) if def.params.is_empty() && args.is_empty() => {
                self.no_let_effects(def, &at)?;
                self.unfold(|s| s.value_by(&def.body, &at, st, d))
            }
            Some((Bound::Let(def), at)) => {
                self.no_let_effects(def, &at)?;
                self.call(Callable::Let(def, at), args, env, st, d)
            }
            Some((Bound::Op(c), _)) => self.call(c, args, env, st, d),
            Some((Bound::Lazy(x, xenv), _)) if args.is_empty() => self.value_by(x, &xenv, st, d),
            Some((Bound::Val(v), _)) if args.is_empty() => self.demand(v, d, None),
            Some((Bound::Lazy(..) | Bound::Val(_), _)) => {
                unsupported("a value applied as an operator")
            }
            None => unsupported("a local name past its frames"),
        }
    }

    fn read_var(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Init | Mode::Candidate | Mode::Primed => self.assigned(v, st, e),
            Mode::Next if self.current.contains_key(&v) => {
                Ok(CoreVal::Static(self.current[&v].clone()))
            }
            Mode::Next | Mode::State | Mode::Step => {
                let sort = self.var_sort(v);
                Ok(self.b.bind(CoreExpr::ReadVar(v), sort))
            }
        }
    }

    fn read_primed(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Next | Mode::Step => self.assigned(v, st, e),
            // TLC evaluates a CONSTRAINT with no next state, where `x'` names nothing
            Mode::Candidate => self.fail(
                FaultCause::UndefinedIdent,
                format!(
                    "In evaluation, the identifier {} is either undefined or not an operator",
                    self.input.program.var_name(v)
                ),
                Some(e.id()),
            ),
            Mode::Primed => unsupported("a doubly primed variable"),
            Mode::Init | Mode::State => unsupported("a primed variable outside an action"),
        }
    }

    /// The value a path gave variable `v`, or TLC's error for one it has not assigned yet
    fn assigned(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.primed.get(v.index()) {
            Some(Some(x)) => Ok(x.clone()),
            Some(None) | None => self.fail(
                FaultCause::UndefinedIdent,
                format!(
                    "In evaluation, the identifier {} is either undefined or not an operator",
                    self.input.program.var_name(v)
                ),
                Some(e.id()),
            ),
        }
    }

    /// Runs `f` one operator call deeper, declining recursion no static argument bounds
    pub(super) fn unfold<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.depth >= MAX_UNFOLD {
            return Err(Halt::Decline(DeclineReason::UnboundedRecursion {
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
    pub(super) fn call_frame(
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
                    return unsupported("a LAMBDA applied to the wrong number of arguments");
                }
                let arity = vec![0; l.params as usize];
                return self
                    .arg_slots(&arity, args, env)
                    .map(|slots| (&l.body, push(lenv, slots)));
            }
            Callable::Let(def, fenv) => (&def.params, &def.body, fenv.clone()),
        };
        if params.len() != args.len() {
            return unsupported("an operator applied to the wrong number of arguments");
        }
        let slots = self.arg_slots(params, args, env)?;
        Ok((body, push(&outer, slots)))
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
            if self.applications.demanded(a.id()) && self.has_effects(a, env) {
                return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                    op: None,
                    why: "an argument with effects, which TLC evaluates at each use".into(),
                }));
            }
            out.push(Bound::Lazy(a, env.clone()));
        }
        Ok(out)
    }

    /// The operator an argument of an operator parameter stands for
    fn callable(&mut self, a: &'a Expr, env: &Env<'a>) -> R<Callable<'a>> {
        let slot = match self.applications.operators.get(&a.id()) {
            Some(OperatorSource::Global(id)) => return Ok(Callable::Global(*id)),
            Some(OperatorSource::Lambda(l)) => return Ok(Callable::Lambda(l, env.clone())),
            Some(OperatorSource::Local(s)) => *s,
            None => return unsupported("operator argument without a resolution proof"),
        };
        match lookup(env, slot) {
            Some((Bound::Op(c), _)) => Ok(c),
            Some((Bound::Let(def), at)) => Ok(Callable::Let(def, at)),
            Some((Bound::Val(_) | Bound::Lazy(..), _)) | None => {
                unsupported("an operator argument that is no operator")
            }
        }
    }

    /// The value of `c` applied to `args`
    fn call(
        &mut self,
        c: Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<CoreVal> {
        let (body, fenv) = self.call_frame(&c, args, env)?;
        self.unfold(|s| s.value_by(body, &fenv, st, d))
    }

    /// Whether specializing `e` in `env` may perform an effect
    pub(super) fn has_effects(&self, e: &Expr, env: &Env<'a>) -> bool {
        // the solve sees through nested binder frames, unlike a structural scan
        if let Some(class) = self.analysis.expr_classes.get(&e.id()) {
            return !matches!(class, ExprClass::ValuePure | ExprClass::ValueFault);
        }
        let mut hit = false;
        self.scan_effects(e, env, Frames::Known, &mut hit, 0);
        hit
    }

    /// Sets `hit` where `e` may perform an effect. A name is resolved in `env` only where no
    /// binder inside the scanned expression opens a frame around it ([`Frames`]); a name that
    /// cannot be resolved, or stands for an operator whose effects are unknown, counts as one
    fn scan_effects(&self, e: &Expr, env: &Env<'a>, frames: Frames, hit: &mut bool, depth: u32) {
        if *hit || depth > MAX_UNFOLD {
            *hit = true;
            return;
        }
        match &e.kind {
            ExprKind::Builtin(b, _) if b.impure() || b.effect_source().is_some() => {
                *hit = true;
            }
            ExprKind::Call(op, _) | ExprKind::OpRef(op) => {
                *hit |= self.op_effects(*op, depth);
            }
            ExprKind::CallLocal(slot, _) => {
                if frames == Frames::Opened {
                    *hit = true;
                } else {
                    match lookup(env, *slot) {
                        Some((Bound::Let(def), at)) => {
                            // a definition taking arguments reads frames its call opens
                            let inner = if def.params.is_empty() {
                                Frames::Known
                            } else {
                                Frames::Opened
                            };
                            self.scan_effects(&def.body, &at, inner, hit, depth + 1);
                        }
                        // a global operator passed through a parameter does what its body does
                        Some((Bound::Op(Callable::Global(op)), _)) => {
                            *hit |= self.op_effects(op, depth);
                        }
                        Some((Bound::Op(Callable::Let(def, at)), _)) => {
                            self.scan_effects(&def.body, &at, Frames::Opened, hit, depth + 1);
                        }
                        Some((Bound::Op(Callable::Lambda(l, lenv)), _)) => {
                            self.scan_effects(&l.body, &lenv, Frames::Opened, hit, depth + 1);
                        }
                        Some((Bound::Lazy(x, xenv), _)) => {
                            self.scan_effects(x, &xenv, Frames::Known, hit, depth + 1);
                        }
                        Some((Bound::Val(_), _)) | None => *hit = true,
                    }
                }
            }
            ExprKind::Local(slot) => {
                if frames == Frames::Opened {
                    *hit = true;
                } else {
                    match lookup(env, *slot) {
                        Some((Bound::Val(_), _)) => {}
                        Some((Bound::Let(def), at)) => {
                            let inner = if def.params.is_empty() {
                                Frames::Known
                            } else {
                                Frames::Opened
                            };
                            self.scan_effects(&def.body, &at, inner, hit, depth + 1);
                        }
                        Some((Bound::Lazy(x, xenv), _)) => {
                            self.scan_effects(x, &xenv, Frames::Known, hit, depth + 1);
                        }
                        Some((Bound::Op(Callable::Global(op)), _)) => {
                            *hit |= self.op_effects(op, depth);
                        }
                        Some((Bound::Op(Callable::Let(def, at)), _)) => {
                            self.scan_effects(&def.body, &at, Frames::Opened, hit, depth + 1);
                        }
                        Some((Bound::Op(Callable::Lambda(l, lenv)), _)) => {
                            self.scan_effects(&l.body, &lenv, Frames::Opened, hit, depth + 1);
                        }
                        None => *hit = true,
                    }
                }
            }
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Label(_)
            | ExprKind::Lambda(_)
            | ExprKind::Builtin(..)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::If(..)
            | ExprKind::Case(..)
            | ExprKind::Let(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::App(..)
            | ExprKind::Field(..)
            | ExprKind::Tuple(_)
            | ExprKind::Product(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => {}
        }
        if !*hit {
            let inner = if opens_frame(&e.kind) {
                Frames::Opened
            } else {
                frames
            };
            e.each_child(&mut |c| self.scan_effects(c, env, inner, hit, depth + 1));
        }
    }

    /// Whether global operator `op` may perform an effect: analysis's summary where it has
    /// one, else a scan of its body, whose parameters' frame the scan does not hold
    fn op_effects(&self, op: warpspec_sema::hir::OpId, depth: u32) -> bool {
        self.analysis
            .op_effects
            .get(op.index())
            .map_or_else(|| self.scan_op(op, depth), |s| s.any())
    }

    fn scan_op(&self, op: warpspec_sema::hir::OpId, depth: u32) -> bool {
        let mut hit = false;
        let body = &self.input.program.ops[op].body;
        self.scan_effects(body, &None, Frames::Opened, &mut hit, depth + 1);
        hit
    }

    // Booleans and conditionals

    /// `v` as a Boolean, TLC's error for a value of another kind
    pub(super) fn boolean(&mut self, v: CoreVal, what: &str, id: Option<ExprId>) -> R<CoreVal> {
        let non_boolean = |s: &mut Self, shown: String| {
            s.fail(
                FaultCause::EvalError,
                format!("A non-boolean expression ({shown}) was used as {what}"),
                id,
            )
        };
        match &v {
            CoreVal::Static(c) => match static_bool(&v) {
                Some(_) => Ok(v),
                None => {
                    let shown = c.to_string();
                    non_boolean(self, shown)
                }
            },
            CoreVal::Dynamic(_, Sort::Bool) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom) => {
                unsupported(format!("{what} whose shape varies across states"))
            }
            CoreVal::Dynamic(
                _,
                Sort::Int
                | Sort::Str
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Function { .. },
            ) => non_boolean(self, "a value that is no Boolean".into()),
        }
    }

    pub(super) fn not(&mut self, v: CoreVal) -> CoreVal {
        match static_bool(&v) {
            Some(b) => self.bool(!b),
            None => self.b.bind(CoreExpr::Unary(CoreUnOp::Not, v), Sort::Bool),
        }
    }

    /// `a /\ b` (`and`) or `a \/ b` over Booleans already evaluated, folded where one is known
    pub(super) fn connect(&mut self, and: bool, a: CoreVal, b: CoreVal) -> CoreVal {
        match (static_bool(&a), static_bool(&b)) {
            (Some(x), _) if x != and => a,
            (Some(_), _) => b,
            (_, Some(y)) if y == and => a,
            (_, Some(_)) => b,
            (None, None) => {
                let op = if and { CoreBinOp::And } else { CoreBinOp::Or };
                self.b.bind(CoreExpr::Binary(op, a, b), Sort::Bool)
            }
        }
    }

    /// Runs `f` in a scope of its own, as one arm of a conditional
    fn arm(&mut self, f: impl FnOnce(&mut Self) -> R<CoreVal>) -> R<Arm> {
        self.b.open();
        let r = f(self);
        let stmts = self.b.close();
        match r {
            Ok(v) => Ok(Arm::Yields(stmts, v)),
            Err(Halt::Fails(fails)) => Ok(Arm::Fails(Failing { stmts, fails })),
            Err(h @ Halt::Decline(_)) => Err(h),
        }
    }

    /// `IF c THEN a ELSE b` over values, each arm evaluated only where TLC evaluates it
    pub(super) fn cond(
        &mut self,
        c: CoreVal,
        a: impl FnOnce(&mut Self) -> R<CoreVal>,
        b: impl FnOnce(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        match static_bool(&c) {
            Some(true) => return a(self),
            Some(false) => return b(self),
            None => {}
        }
        let x = self.arm(a)?;
        let y = self.arm(b)?;
        match (x, y) {
            (Arm::Fails(fx), Arm::Fails(fy)) => Err(Halt::Fails(Fails::If {
                cond: c,
                then: Box::new(fx),
                els: Box::new(fy),
            })),
            (Arm::Yields(sx, vx), Arm::Yields(sy, vy)) if sx.is_empty() && sy.is_empty() => {
                self.select(c, vx, vy)
            }
            (x, y) => {
                let sort = sorts::join(&x.sort(), &y.sort());
                if sorts::has_dynamic(&sort) {
                    return unsupported("a conditional whose arms have values of different shapes");
                }
                let join = self.b.fresh_temp(sort.clone());
                self.b.push(Stmt::If {
                    cond: c,
                    join,
                    sort: sort.clone(),
                    then: x.block(),
                    els: y.block(),
                });
                Ok(CoreVal::Dynamic(join, sort))
            }
        }
    }

    /// `a /\ rest` (`and`) or `a \/ rest`, evaluating `rest` only where `a` does not decide
    /// it, as TLC short-circuits
    pub(super) fn short(
        &mut self,
        and: bool,
        a: CoreVal,
        rest: impl FnOnce(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let decided = self.bool(!and);
        if and {
            self.cond(a, rest, |_| Ok(decided))
        } else {
            self.cond(a, |_| Ok(decided), rest)
        }
    }

    fn junction(&mut self, and: bool, xs: &'a [Expr], env: &Env<'a>, st: &St) -> R<CoreVal> {
        let what = if and { "a conjunct" } else { "a disjunct" };
        let mut acc = self.bool(and);
        for x in xs {
            acc = self.short(and, acc, |s| s.truth(x, env, st, what))?;
            if static_bool(&acc) == Some(!and) {
                break;
            }
        }
        Ok(acc)
    }

    /// A total choice between two values joined to one sort
    pub(super) fn select(&mut self, c: CoreVal, x: CoreVal, y: CoreVal) -> R<CoreVal> {
        match static_bool(&c) {
            Some(true) => return Ok(x),
            Some(false) => return Ok(y),
            None => {}
        }
        if x == y {
            return Ok(x);
        }
        let sort = sorts::join(&sorts::of(&x), &sorts::of(&y));
        if sorts::has_dynamic(&sort) {
            return unsupported("a conditional whose arms have values of different shapes");
        }
        Ok(self.b.bind(
            CoreExpr::Select {
                cond: c,
                then_val: x,
                else_val: y,
            },
            sort,
        ))
    }

    fn case(
        &mut self,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
        d: Demand,
    ) -> R<CoreVal> {
        let Some(((p, x), rest)) = arms.split_first() else {
            return match other {
                Some(o) => self.value_by(o, env, st, d),
                None => self.fail(
                    FaultCause::EvalError,
                    "Attempted to evaluate a CASE with no conditions true".into(),
                    Some(e.id()),
                ),
            };
        };
        let c = self.truth(p, env, st, "a CASE guard")?;
        self.cond(
            c,
            |s| s.value_by(x, env, st, d),
            |s| s.case(rest, other, env, st, e, d),
        )
    }

    // equality and membership

    /// TLC's `a = b`
    pub(super) fn eq(&mut self, a: CoreVal, b: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            return match self.tree.eq(x, y) {
                Ok(r) => Ok(self.bool(r)),
                Err(CheckError::Tlc(f)) => self.fail(FaultCause::EvalError, f.to_string(), id),
                Err(CheckError::Decline(d)) => Err(Halt::Decline(decline(d, id))),
            };
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        if !comparable(&sa, &sb, self.typed_models) {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: format!(
                    "an equality of a {sa:?} with a {sb:?}, which TLC may answer by receiver"
                ),
            }));
        }
        Ok(self
            .b
            .bind(CoreExpr::Binary(CoreBinOp::Eq, a, b), Sort::Bool))
    }

    /// `x \in set` for an evaluated set
    pub(super) fn contains(&mut self, x: CoreVal, set: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(a), CoreVal::Static(b)) = (&x, &set) {
            let r = ops::mem::<_, OpError>(self.tree, a, b);
            let r = self.op(r, FaultCause::EvalError, id)?;
            return Ok(self.bool(r));
        }
        if let CoreVal::Static(b) = &set
            && members(b).is_some_and(|m| m.is_empty())
        {
            return Ok(self.bool(false));
        }
        let ss = sorts::of(&set);
        if !matches!(ss, Sort::Set(_)) {
            return unsupported("membership in a value whose sort is no set");
        }
        if !comparable(&sorts::of(&x), &sorts::elem(&ss), self.typed_models) {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "membership of a value of another sort than the set's members".into(),
            }));
        }
        Ok(self
            .b
            .bind(CoreExpr::Binary(CoreBinOp::In, x, set), Sort::Bool))
    }

    pub(super) fn subseteq(&mut self, a: CoreVal, b: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            let r = ops::is_subseteq::<_, OpError>(self.tree, x, y);
            let r = self.op(r, FaultCause::EvalError, id)?;
            return Ok(self.bool(r));
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        if !matches!(sa, Sort::Set(_))
            || !matches!(sb, Sort::Set(_))
            || !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.typed_models)
        {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "a subset test of sets whose members TLC may compare by receiver".into(),
            }));
        }
        Ok(self
            .b
            .bind(CoreExpr::Binary(CoreBinOp::SubsetEq, a, b), Sort::Bool))
    }

    /// An integer comparison
    pub(super) fn compare(
        &mut self,
        op: CoreBinOp,
        a: CoreVal,
        b: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let a = self.integer(a, id)?;
        let b = self.integer(b, id)?;
        if let (Some(x), Some(y)) = (static_int(&a), static_int(&b)) {
            let r = match op {
                CoreBinOp::Lt => x < y,
                CoreBinOp::Le => x <= y,
                CoreBinOp::Gt => x > y,
                CoreBinOp::Ge => x >= y,
                CoreBinOp::Eq
                | CoreBinOp::Ne
                | CoreBinOp::Add
                | CoreBinOp::Sub
                | CoreBinOp::Mul
                | CoreBinOp::Div
                | CoreBinOp::Mod
                | CoreBinOp::Pow
                | CoreBinOp::Range
                | CoreBinOp::In
                | CoreBinOp::SubsetEq
                | CoreBinOp::SetUnion
                | CoreBinOp::SetIntersect
                | CoreBinOp::SetDiff
                | CoreBinOp::Append
                | CoreBinOp::Concat
                | CoreBinOp::Apply
                | CoreBinOp::And
                | CoreBinOp::Or => return unsupported("an integer comparison of another operator"),
            };
            return Ok(self.bool(r));
        }
        Ok(self.b.bind(CoreExpr::Binary(op, a, b), Sort::Bool))
    }

    /// `v` as an integer, TLC's error for a value of another kind
    pub(super) fn integer(&mut self, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => match static_int(&v) {
                Some(_) => Ok(v),
                None => {
                    let shown = c.to_string();
                    self.fail(
                        FaultCause::EvalError,
                        format!("{shown} is not an integer"),
                        id,
                    )
                }
            },
            CoreVal::Dynamic(_, Sort::Int) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom) => {
                unsupported("an arithmetic operand whose shape varies across states")
            }
            CoreVal::Dynamic(
                _,
                Sort::Bool
                | Sort::Str
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Function { .. },
            ) => self.fail(
                FaultCause::EvalError,
                "A value that is no integer was used as an integer".into(),
                id,
            ),
        }
    }

    // functions

    /// `DOMAIN f`
    pub(super) fn domain(&mut self, f: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let s = match &f {
            CoreVal::Static(c) => {
                let r = ops::domain::<_, OpError>(self.tree, c);
                return self.op(r, FaultCause::EvalError, id).map(CoreVal::Static);
            }
            CoreVal::Dynamic(_, s) => s.clone(),
        };
        let dom = match &s {
            // a tuple's or record's sort fixes its domain
            Sort::Tuple(xs) => {
                let Ok(n) = i32::try_from(xs.len()) else {
                    return unsupported("a tuple past 32-bit indices");
                };
                let keys = (1..=n).map(|i| self.tree.int(i)).collect();
                return self
                    .op(self.tree.set(keys), FaultCause::EvalError, id)
                    .map(CoreVal::Static);
            }
            Sort::Record(fs) => {
                let mut keys = Vec::with_capacity(fs.len());
                for n in fs.keys() {
                    let Some(name) = self.tree.names().get(n) else {
                        return unsupported("a record field with no rank startup gave it");
                    };
                    keys.push(
                        self.tree
                            .str(name)
                            .map_err(|d| Halt::Decline(decline(d, id)))?,
                    );
                }
                return self
                    .op(self.tree.set(keys), FaultCause::EvalError, id)
                    .map(CoreVal::Static);
            }
            Sort::Seq(_) => Sort::Int,
            Sort::Function { dom, .. } => (**dom).clone(),
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Model
            | Sort::Set(_)
            | Sort::Dynamic => return unsupported("DOMAIN of a value whose sort is no function"),
        };
        Ok(self.b.bind(
            CoreExpr::Unary(CoreUnOp::Domain, f),
            Sort::Set(Box::new(dom)),
        ))
    }

    /// `f[k]`, TLC's error outside `DOMAIN f`
    pub(super) fn apply(&mut self, f: CoreVal, k: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(g), CoreVal::Static(x)) = (&f, &k) {
            let r = ops::apply::<_, OpError>(self.tree, g, x);
            return self.op(r, FaultCause::EvalError, id).map(CoreVal::Static);
        }
        let fs = sorts::of(&f);
        if !fs.is_function() {
            return unsupported("an application of a value whose sort is no function");
        }
        let dom = self.domain(f.clone(), id)?;
        let inside = self.contains(k.clone(), dom, id)?;
        self.check(
            inside,
            FaultCause::EvalError,
            "Attempted to apply a function to an argument not in its domain".into(),
            id,
        )?;
        let sort = match (&fs, &k) {
            (Sort::Record(fields), CoreVal::Static(n)) => static_str(n)
                .and_then(|s| fields.get(&s).cloned())
                .unwrap_or_else(|| sorts::apply(&fs)),
            (Sort::Tuple(xs), CoreVal::Static(_)) => static_int(&k)
                .and_then(|i| usize::try_from(i).ok())
                .and_then(|i| i.checked_sub(1))
                .and_then(|i| xs.get(i).cloned())
                .unwrap_or_else(|| sorts::apply(&fs)),
            (_, _) => sorts::apply(&fs),
        };
        Ok(self.b.bind(CoreExpr::Binary(CoreBinOp::Apply, f, k), sort))
    }

    /// The proven target is a built value, not a constructor whose body can assign
    pub(super) fn eager_function(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let fv = self.value(f, env, st)?;
        if !sorts::of(&fv).is_function() {
            return unsupported("a function target without a proven function sort");
        }
        let k = self.key(args, env, st, id)?;
        self.apply(fv, k, id)
    }

    /// The selected entry and its lexical frame, shared by value and action lowering
    pub(super) fn selected(
        &mut self,
        e: &'a Expr,
        plan: &Selection<'a>,
        env: &Env<'a>,
        st: &St,
    ) -> R<(&'a Expr, Env<'a>)> {
        let id = Some(e.id());
        match plan {
            Selection::Constructor {
                scope,
                bind,
                key,
                body,
                ..
            } => {
                let base = match scope {
                    Some(slot) => {
                        let Some((_, frame)) = lookup(env, *slot) else {
                            return unsupported("a constructor outside its LET frame");
                        };
                        frame
                    }
                    None => env.clone(),
                };
                let inner = self.lambda_frames(
                    std::slice::from_ref(*bind),
                    &base,
                    std::slice::from_ref(*key),
                    env,
                    st,
                    id,
                )?;
                Ok((body, inner))
            }
            Selection::SavedDomain {
                domain, key, body, ..
            } => {
                let key = self.value(key, env, st)?;
                let ok = self.contains(key.clone(), CoreVal::Static(domain.clone()), id)?;
                self.check(
                    ok,
                    FaultCause::EvalError,
                    "Attempted to apply a function to an argument not in its domain".into(),
                    id,
                )?;
                Ok((body, push(&None, vec![Bound::Val(key)])))
            }
        }
    }

    /// SelectSeq returns its empty argument before checking the operator
    fn select_sequence(
        &mut self,
        seq: &'a Expr,
        operand: JavaOperator,
        test: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let value = self.value(seq, env, st)?;
        let CoreVal::Static(v) = &value else {
            return unsupported("SelectSeq on a run-time sequence");
        };
        let Some(xs) = super::tuple_parts(v) else {
            return unsupported("SelectSeq without a known sequence");
        };
        if xs.is_empty() {
            return Ok(value);
        }
        if operand == JavaOperator::Literal {
            return unsupported("SelectSeq with a literal instead of an operator");
        }
        let (body, outer) = match self.callable(test, env)? {
            Callable::Global(id) => (&self.input.program.ops[id].body, None),
            Callable::Lambda(l, outer) => (&l.body, outer),
            Callable::Let(def, outer) => (&def.body, outer),
        };
        let mut kept = Vec::new();
        for x in xs {
            let inner = push(&outer, vec![Bound::Val(CoreVal::Static(x.clone()))]);
            let ok = self.unfold(|s| s.truth(body, &inner, st, "a sequence predicate"))?;
            match static_bool(&ok) {
                Some(true) => kept.push(CoreVal::Static(x)),
                Some(false) => {}
                None => return unsupported("SelectSeq with a run-time predicate"),
            }
        }
        self.make_seq(kept, id)
    }

    /// The argument `args` give a function: the one value, or the tuple of several
    fn key(&mut self, args: &'a [Expr], env: &Env<'a>, st: &St, id: Option<ExprId>) -> R<CoreVal> {
        let mut vs = Vec::with_capacity(args.len());
        for a in args {
            vs.push(self.value(a, env, st)?);
        }
        match <[CoreVal; 1]>::try_from(vs) {
            Ok([v]) => Ok(v),
            Err(vs) => self.make_seq(vs, id),
        }
    }

    /// `[f EXCEPT ...]`: each update in order, on the function the ones before it left
    fn except(
        &mut self,
        f: &'a Expr,
        ups: &'a [(Vec<PathEl>, Expr)],
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let mut fv = self.value(f, env, st)?;
        for (path, x) in ups {
            // TLC evaluates every key of the path before it selects along it
            let mut keys = Vec::with_capacity(path.len());
            for el in path {
                keys.push(match el {
                    PathEl::Field(n) => CoreVal::Static(self.string(*n)?),
                    PathEl::Idx(ix) => self.key(ix, env, st, id)?,
                });
            }
            fv = self.except_at(fv, &keys, x, env, st, id)?;
        }
        Ok(fv)
    }

    /// One update of an EXCEPT at the path `keys`: where the path leaves the function's
    /// domain TLC evaluates no new value and keeps the function as it is
    fn except_at(
        &mut self,
        f: CoreVal,
        keys: &[CoreVal],
        x: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some((k, rest)) = keys.split_first() else {
            return unsupported("an EXCEPT with an empty path");
        };
        let has = self.has_key(&f, k, id)?;
        let kept = f.clone();
        self.cond(
            has,
            |s| {
                let at = s.apply(f.clone(), k.clone(), id)?;
                let new = if rest.is_empty() {
                    let xenv = push(env, vec![Bound::Val(at)]);
                    s.value(x, &xenv, st)?
                } else {
                    s.except_at(at, rest, x, env, st, id)?
                };
                s.except_one(f.clone(), k.clone(), new, id)
            },
            |_| Ok(kept),
        )
    }

    /// Whether `k` is in `DOMAIN f`, declined where TLC's answer for a key of another kind
    /// depends on the form it holds the function in
    fn has_key(&mut self, f: &CoreVal, k: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(g), CoreVal::Static(key)) = (f, k) {
            // the canonical EXCEPT owns which key kinds TLC answers by the function's form;
            // probing it with the function's own value changes nothing
            let probe = ops::except::<_, OpError>(self.tree, g, key, g);
            self.op(probe, FaultCause::EvalError, id)?;
            let dom = ops::domain::<_, OpError>(self.tree, g);
            let dom = self.op(dom, FaultCause::EvalError, id)?;
            return match ops::mem::<_, OpError>(self.tree, key, &dom) {
                Ok(b) => Ok(self.bool(b)),
                Err(OpError::Tlc(_) | OpError::Decline(_)) => {
                    Err(Halt::Decline(DeclineReason::IdentitySensitive {
                        op: None,
                        expr: id,
                        why: "an EXCEPT key of another kind than the function's domain".into(),
                    }))
                }
                Err(OpError::Stop(stop)) => Err(Halt::Decline(DeclineReason::ResourceLimit {
                    expr: id,
                    stop,
                })),
            };
        }
        // a tuple or record fails on a key of another kind where a function with the same
        // graph compares it, and the sort does not say which form TLC holds
        let same_kind = match sorts::of(f) {
            Sort::Function { .. } => true,
            Sort::Seq(_) | Sort::Tuple(_) => sorts::of(k) == Sort::Int,
            Sort::Record(_) => sorts::of(k) == Sort::Str,
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Model
            | Sort::Set(_)
            | Sort::Dynamic => false,
        };
        if !same_kind {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "an EXCEPT whose key's kind TLC answers by the function's form".into(),
            }));
        }
        let dom = self.domain(f.clone(), id)?;
        self.contains(k.clone(), dom, id)
    }

    /// `[f EXCEPT ![k] = v]` for a key in the domain, every part evaluated
    fn except_one(&mut self, f: CoreVal, k: CoreVal, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(g), CoreVal::Static(key), CoreVal::Static(nv)) = (&f, &k, &v) {
            let r = ops::except::<_, OpError>(self.tree, g, key, nv);
            return self.op(r, FaultCause::EvalError, id).map(CoreVal::Static);
        }
        let sort = except_sort(&sorts::of(&f), &k, &sorts::of(&v));
        let Some(sort) = sort.filter(|s| !sorts::has_dynamic(s)) else {
            return unsupported("an EXCEPT whose new value changes the function's shape");
        };
        Ok(self.b.bind(
            CoreExpr::Except {
                base: f,
                key: k,
                value: v,
            },
            sort,
        ))
    }

    // construction

    pub(super) fn make_set(&mut self, vs: Vec<CoreVal>, id: Option<ExprId>) -> R<CoreVal> {
        self.set_budget(vs.len())?;
        if let Some(cs) = all_static(&vs) {
            return self
                .op(self.tree.set(cs), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        let sort = self.member_sort(&vs, id)?;
        Ok(self
            .b
            .bind(CoreExpr::MakeSet(vs), Sort::Set(Box::new(sort))))
    }

    /// A runtime enumeration must admit the same comparisons even if only tested for membership
    pub(super) fn member_sort(&self, vs: &[CoreVal], id: Option<ExprId>) -> R<Sort> {
        let sort = sorts::join_all(vs.iter().map(sorts::of));
        if sorts::has_dynamic(&sort) || !comparable(&sort, &sort, self.typed_models) {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "a set of members TLC may compare by receiver".into(),
            }));
        }
        Ok(sort)
    }

    pub(super) fn make_seq(&mut self, vs: Vec<CoreVal>, id: Option<ExprId>) -> R<CoreVal> {
        if let Some(cs) = all_static(&vs) {
            return self
                .op(self.tree.seq(cs), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        let ss: Vec<Sort> = vs.iter().map(sorts::of).collect();
        Ok(self.b.bind(CoreExpr::MakeSeq(vs), Sort::Tuple(ss)))
    }

    fn make_record(&mut self, fs: Vec<(Name, CoreVal)>, id: Option<ExprId>) -> R<CoreVal> {
        let mut named = Vec::with_capacity(fs.len());
        for (n, v) in fs {
            let s = self.string(n)?;
            named.push((s, v));
        }
        if named.iter().all(|(_, v)| matches!(v, CoreVal::Static(_))) {
            let mut graph = Vec::with_capacity(named.len());
            for (n, v) in named {
                if let CoreVal::Static(c) = v {
                    graph.push((n, c));
                }
            }
            return self
                .op(self.tree.function(graph), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        let mut sorted: Vec<(String, CoreVal)> = Vec::with_capacity(named.len());
        for (n, v) in named {
            let Some(text) = static_str(&n) else {
                return unsupported("a record field that is no string");
            };
            sorted.push((text, v));
        }
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        if sorted.windows(2).any(|w| w[0].0 == w[1].0) {
            return unsupported("a record that names a field twice");
        }
        let sort = Sort::Record(
            sorted
                .iter()
                .map(|(n, v)| (n.clone(), sorts::of(v)))
                .collect(),
        );
        Ok(self.b.bind(CoreExpr::MakeRecord(sorted), sort))
    }

    // binders

    fn quant(
        &mut self,
        forall: bool,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let sets = self.bind_sets(binds, env, st, id)?;
        let Some(statics) = all_static(&sets) else {
            return self.quant_loop(forall, binds, sets, body, env, st);
        };
        let mut acc = self.bool(forall);
        for ctx in self.contexts(&statics)? {
            // a tuple bound is taken apart only when its context is reached
            acc = self.short(forall, acc, |s| {
                let frames = s.bind_frames(binds, &ctx, id)?;
                let benv = push_frames(env, frames);
                s.truth(body, &benv, st, "a quantifier's body")
            })?;
            if static_bool(&acc) == Some(!forall) {
                break;
            }
        }
        Ok(acc)
    }

    /// A quantifier over sets known only at run time: a [`Stmt::Fold`] whose body runs per
    /// context until one decides it
    fn quant_loop(
        &mut self,
        forall: bool,
        binds: &'a [Bind],
        sets: Vec<CoreVal>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        if binds.iter().any(|b| b.tuple) {
            return unsupported("a tuple bound over a set known only at run time");
        }
        let (plan, benv) = self.plan(binds, sets, env);
        let acc = self.b.fresh_temp(Sort::Bool);
        self.loops += 1;
        let r = self.block(|s| s.truth(body, &benv, st, "a quantifier's body"));
        self.loops -= 1;
        let body = r.map_err(Halt::Decline)?;
        self.b.push(Stmt::Fold {
            acc,
            forall,
            plan,
            body,
        });
        Ok(CoreVal::Dynamic(acc, Sort::Bool))
    }

    /// `CHOOSE x \in S : P`: the first member in TLC's order whose predicate holds, each
    /// predicate evaluated only while none before it held
    fn choose(
        &mut self,
        b: &'a Bind,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let binds = std::slice::from_ref(b);
        let sets = self.bind_sets(binds, env, st, id)?;
        let Some(statics) = all_static(&sets) else {
            return unsupported("CHOOSE over a set known only at run time");
        };
        let mut found = self.bool(false);
        let mut res: Option<CoreVal> = None;
        for ctx in self.contexts(&statics)? {
            let x = CoreVal::Static(ctx[0].clone());
            let before = found.clone();
            found = self.short(false, before.clone(), |s| {
                let frames = s.bind_frames(binds, &ctx, id)?;
                let benv = push_frames(env, frames);
                s.truth(body, &benv, st, "a CHOOSE predicate")
            })?;
            // the value matters only once found; until then this member is as good as any
            res = Some(match res {
                None => x,
                Some(r) => self.select(before, r, x)?,
            });
            if static_bool(&found) == Some(true) {
                break;
            }
        }
        self.check(
            found,
            FaultCause::EvalError,
            "Attempted to compute the value of an expression of form CHOOSE x \\in S: P, but no \
             element of S satisfied P"
                .into(),
            id,
        )?;
        match res {
            Some(r) => Ok(r),
            None => unsupported("a CHOOSE over no member that a check did not stop"),
        }
    }

    /// `{x \in S : P}` as a value: computed whole over a set TLC reduces; over another set
    /// TLC keeps the filter lazily, so it is computed here only where its predicate can
    /// neither fail nor perform an effect, when when TLC tests it cannot matter
    fn filter_value(
        &mut self,
        b: &'a Bind,
        p: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        if self.reduces(&b.set, env) {
            return self.filter(b, p, env, st, e);
        }
        let n = if b.tuple { b.n as usize } else { 1 };
        let benv = push(env, vec![Bound::Val(self.bool(true)); n]);
        if self.has_effects(p, &benv) {
            return unsupported("a filter with effects over a set TLC keeps lazily");
        }
        self.b.open();
        let r = self.filter(b, p, env, st, e);
        let stmts = self.b.close();
        let mut checks = false;
        each_stmt(&stmts, &mut |s| {
            checks |= matches!(
                s,
                Stmt::Check { .. }
                    | Stmt::Effect { .. }
                    | Stmt::Let {
                        def: Def::ReadRegister { .. },
                        ..
                    }
            );
        });
        match r {
            Ok(v) if !checks => {
                for s in stmts {
                    self.b.push(s);
                }
                Ok(v)
            }
            Ok(_) | Err(Halt::Fails(_)) => {
                unsupported("a filter that can fail over a set TLC keeps lazily")
            }
            Err(h @ Halt::Decline(_)) => Err(h),
        }
    }

    fn map(
        &mut self,
        body: &'a Expr,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let sets = self.bind_sets(binds, env, st, id)?;
        let Some(statics) = all_static(&sets) else {
            return unsupported("a set map over a set known only at run time");
        };
        let ctxs = self.contexts(&statics)?;
        // TLC builds the members before it normalizes them, which -maxSetSize bounds
        self.set_budget(ctxs.len())?;
        let mut vs = Vec::with_capacity(ctxs.len());
        for ctx in ctxs {
            let frames = self.bind_frames(binds, &ctx, id)?;
            let benv = push_frames(env, frames);
            vs.push(self.value(body, &benv, st)?);
        }
        self.make_set(vs, id)
    }

    /// `[x \in S |-> e]` built whole: its domains, then the body at each context in order
    fn func_cons(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        if binds.len() > 1 && binds.iter().any(|b| b.tuple) {
            return unsupported("a function constructor mixing a tuple bound with others");
        }
        let sets = self.bind_sets(binds, env, st, id)?;
        let Some(statics) = all_static(&sets) else {
            return unsupported("a function constructor over a domain known only at run time");
        };
        let mut keyed: Vec<(CanonValue, CoreVal)> = Vec::new();
        for ctx in self.contexts(&statics)? {
            let frames = self.bind_frames(binds, &ctx, id)?;
            let key = match <[CanonValue; 1]>::try_from(ctx) {
                Ok([k]) => k,
                // several bounds key the function by the tuple of their members
                Err(ks) => self.op(self.tree.seq(ks), FaultCause::EvalError, id)?,
            };
            let benv = push_frames(env, frames);
            let v = self.value(body, &benv, st)?;
            keyed.push((key, v));
        }
        if keyed.iter().all(|(_, v)| matches!(v, CoreVal::Static(_))) {
            let mut graph = Vec::with_capacity(keyed.len());
            for (k, v) in keyed {
                if let CoreVal::Static(c) = v {
                    graph.push((k, c));
                }
            }
            return self
                .op(self.tree.function(graph), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        let mut order = Vec::with_capacity(keyed.len());
        for (k, v) in keyed {
            order.push((k, v));
        }
        let mut failed = false;
        order.sort_by(|a, b| match self.tree.cmp(&a.0, &b.0) {
            Ok(o) => o,
            Err(_) => {
                failed = true;
                std::cmp::Ordering::Equal
            }
        });
        if failed {
            return unsupported("a function constructor over keys TLC compares by receiver");
        }
        let ints: Option<Vec<i32>> = order
            .iter()
            .map(|(k, _)| static_int(&CoreVal::Static(k.clone())))
            .collect();
        if let Some(ints) = ints
            && ints
                .iter()
                .enumerate()
                .all(|(i, &k)| i32::try_from(i + 1) == Ok(k))
        {
            return self.make_seq(order.into_iter().map(|(_, v)| v).collect(), id);
        }
        let fields: Option<Vec<(String, CoreVal)>> = order
            .iter()
            .map(|(k, v)| static_str(k).map(|s| (s, v.clone())))
            .collect();
        if let Some(mut fields) = fields {
            fields.sort_by(|a, b| a.0.cmp(&b.0));
            let sort = Sort::Record(
                fields
                    .iter()
                    .map(|(n, v)| (n.clone(), sorts::of(v)))
                    .collect(),
            );
            return Ok(self.b.bind(CoreExpr::MakeRecord(fields), sort));
        }
        unsupported(
            "a function constructor with run-time values over keys that are neither 1..n nor \
             strings",
        )
    }

    /// A set of functions, records or tuples, its parts evaluated once in order and listed
    fn static_set(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CanonValue> {
        let id = Some(e.id());
        let mut keys: Vec<CanonValue> = Vec::new();
        let mut choices: Vec<Vec<CanonValue>> = Vec::new();
        let what = if let ExprKind::FuncSet(d, r) = &e.kind {
            let dom = self.listed(d, env, st, id)?;
            let rng = self.listed(r, env, st, id)?;
            choices = vec![rng; dom.len()];
            keys = dom;
            "a set of functions"
        } else if let ExprKind::RecordSet(fs) = &e.kind {
            for (n, x) in fs {
                keys.push(self.string(*n)?);
                choices.push(self.listed(x, env, st, id)?);
            }
            "a set of records"
        } else if let ExprKind::Product(xs) = &e.kind {
            for (i, x) in xs.iter().enumerate() {
                let Ok(i) = i32::try_from(i + 1) else {
                    return unsupported("a product of more sets than 32-bit indices");
                };
                keys.push(self.tree.int(i));
                choices.push(self.listed(x, env, st, id)?);
            }
            "a product of sets"
        } else {
            return unsupported("a set of functions of another form");
        };
        let total = choices
            .iter()
            .try_fold(1usize, |acc, c| acc.checked_mul(c.len()));
        let Some(total) = total.filter(|n| *n <= super::MAX_UNROLL) else {
            return super::too_large(what, total, id);
        };
        self.set_budget(total)?;
        let mut out = Vec::with_capacity(total);
        if total > 0 {
            let mut at = vec![0usize; choices.len()];
            loop {
                let graph: Vec<(CanonValue, CanonValue)> = keys
                    .iter()
                    .zip(&choices)
                    .zip(&at)
                    .map(|((k, c), &i)| (k.clone(), c[i].clone()))
                    .collect();
                out.push(self.op(self.tree.function(graph), FaultCause::EvalError, id)?);
                let mut k = 0;
                loop {
                    let Some(i) = at.get_mut(k) else {
                        return self.op(self.tree.set(out), FaultCause::EvalError, id);
                    };
                    *i += 1;
                    if *i < choices[k].len() {
                        break;
                    }
                    *i = 0;
                    k += 1;
                }
            }
        }
        self.op(self.tree.set(out), FaultCause::EvalError, id)
    }

    /// The members of the set `x` evaluates to, TLC's error for a value that is no set
    fn listed(
        &mut self,
        x: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Vec<CanonValue>> {
        match self.value(x, env, st)? {
            CoreVal::Static(c) => match members(&c) {
                Some(m) => Ok(m),
                None => {
                    let shown = c.to_string();
                    self.fail(FaultCause::EvalError, format!("{shown} is not a set"), id)
                }
            },
            CoreVal::Dynamic(..) => {
                unsupported("a set of functions over a set known only at run time")
            }
        }
    }
}

/// The sort `[f EXCEPT ![k] = v]` has for `f` of sort `f` and `v` of sort `v`, none where
/// `f` is no function
fn except_sort(f: &Sort, k: &CoreVal, v: &Sort) -> Option<Sort> {
    match f {
        Sort::Seq(e) => Some(Sort::Seq(Box::new(sorts::join(e, v)))),
        Sort::Tuple(xs) => {
            let at = static_int(k)
                .and_then(|i| usize::try_from(i).ok())
                .and_then(|i| i.checked_sub(1));
            Some(Sort::Tuple(
                xs.iter()
                    .enumerate()
                    .map(|(i, x)| match at {
                        Some(j) if j == i => v.clone(),
                        Some(_) => x.clone(),
                        None => sorts::join(x, v),
                    })
                    .collect(),
            ))
        }
        Sort::Record(fs) => {
            let name = match k {
                CoreVal::Static(c) => static_str(c),
                CoreVal::Dynamic(..) => None,
            };
            Some(Sort::Record(
                fs.iter()
                    .map(|(n, x)| {
                        let s = match &name {
                            Some(m) if m == n => v.clone(),
                            Some(_) => x.clone(),
                            None => sorts::join(x, v),
                        };
                        (n.clone(), s)
                    })
                    .collect(),
            ))
        }
        Sort::Function { dom, range } => Some(Sort::Function {
            dom: dom.clone(),
            range: Box::new(sorts::join(range, v)),
        }),
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Model
        | Sort::Set(_)
        | Sort::Dynamic => None,
    }
}

/// Whether TLC compares values of sorts `a` and `b` by value alone, with no error a receiver
/// could raise: only where both have one shape, and model values are compared only with model
/// values and only when none can be typed (`A_1`), as typed ones of two types fail to compare
pub(super) fn comparable(a: &Sort, b: &Sort, typed_models: bool) -> bool {
    let j = sorts::join(a, b);
    !sorts::has_dynamic(&j) && !(typed_models && contains_model(&j))
}

/// Whether a sort holds model values anywhere
fn contains_model(s: &Sort) -> bool {
    match s {
        Sort::Model | Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str => false,
        Sort::Set(e) | Sort::Seq(e) => contains_model(e),
        Sort::Tuple(xs) => xs.iter().any(contains_model),
        Sort::Record(fs) => fs.values().any(contains_model),
        Sort::Function { dom, range } => contains_model(dom) || contains_model(range),
    }
}

/// The values of `vs` when every one is known at compile time
pub(super) fn all_static(vs: &[CoreVal]) -> Option<Vec<CanonValue>> {
    vs.iter()
        .map(|v| match v {
            CoreVal::Static(c) => Some(c.clone()),
            CoreVal::Dynamic(..) => None,
        })
        .collect()
}

/// Whether an effect scan knows the frames around the expression it is at: the scan pushes
/// none for the binders it passes, so past one a local name may name a frame the scan lacks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Frames {
    /// Every frame is in the scan's environment
    Known,
    /// A binder inside the scanned expression, or a call the scan entered, opened a frame
    Opened,
}

/// Whether a node of `kind` opens a frame for some of its children
fn opens_frame(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::Lambda(_)
            | ExprKind::Let(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::Except(..)
    )
}
