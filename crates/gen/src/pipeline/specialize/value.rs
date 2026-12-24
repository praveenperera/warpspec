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

use crate::pipeline::analysis::fixed::{self, Setting};
use crate::pipeline::analysis::{
    Application, ConstructorScope, Cover, OperatorCall, Selection, TABLE_LIMIT, Table,
};
use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Entry, JavaOperator, OperatorSource};
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, Literal, LocalSlot, Name, OpId, PathEl, VarId,
};
use warpspec_value::canon::ops::{self, FunctionParts};
use warpspec_value::canon::{CanonValue, Node, OpError};

use super::env::{Bound, Callable, Env, let_frame, lookup, push};
use super::sets::push_frames;
use super::{
    Failing, Fails, Halt, MAX_UNFOLD, Mode, R, Spec, St, admission, decline, members, sorts,
    static_bool, static_int, static_str, unsupported,
};
use crate::pipeline::core_ir::{
    Action, Block, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, Domain, End, Sort, Stmt, each_stmt,
};
use crate::pipeline::core_ir::{Collect, SetSource};
use crate::pipeline::types::{DeclineReason, ExprClass};

/// TLC's error where no member of a `CHOOSE`'s set satisfies its predicate, the empty set
/// included
const CHOOSE_NONE: &str = "Attempted to compute the value of an expression of form CHOOSE x \\in S: P, \
                           but no element of S satisfied P";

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

/// What each group of calls gives, tested in turn, and what the rest give
type Grouped<T> = (Vec<(CoreVal, T)>, T);

/// One way a call goes, told apart by the values of its arguments
pub(super) struct KnownCall<'a> {
    /// The arguments known only at run time and the values they have here
    when: Vec<(CoreVal, CanonValue)>,
    /// Every argument's value, for a definition that reads no state
    constant: Option<Vec<CanonValue>>,
    pub(super) body: &'a Expr,
    pub(super) env: Env<'a>,
}

/// A predicate may have already emitted a raise at its own site
enum CallbackError {
    Halt(Halt),
    Op(OpError),
}

impl<T: Into<OpError>> From<T> for CallbackError {
    fn from(error: T) -> Self {
        Self::Op(error.into())
    }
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
        self.charge(1)?;
        let id = Some(e.id());
        // a conditional or local call can hide a set that enumerates repeats until after the
        // stream has requested a single value, where its repeats can no longer be represented
        if matches!(d, Demand::Assignment)
            && matches!(
                e.kind,
                ExprKind::Builtin(
                    BuiltinId::Union
                        | BuiltinId::BigUnion
                        | BuiltinId::Intersect
                        | BuiltinId::SetMinus,
                    _
                ) | ExprKind::SetFilter(..)
            )
            && !self.enumerates_distinct(e, env, 32)?
        {
            return unsupported("a lazy set that may repeat members inside an assignment value");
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
            | ExprKind::Builtin(..) => match self.application(e, st)? {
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
                    return self.call(e.id(), Callable::Global(*op), args, env, st, d);
                }
                Application::LazyOperator(OperatorCall::Local(slot, args)) => {
                    return self.call_local(e.id(), *slot, args, env, st, d);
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
                Err(_) => return Err(DeclineReason::IntegerWidth.into()),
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
            ExprKind::Prime(x) => {
                let next = st.successor()?;
                return self.value_by(x, env, &next, d);
            }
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
                // TLC evaluates both sides before it checks either is a Boolean
                let a = self.value(a, env, st)?;
                let b = self.value(b, env, st)?;
                let a = self.boolean(a, "an equivalence", id)?;
                let b = self.boolean(b, "an equivalence", id)?;
                self.eq(a, b, id)?
            }
            ExprKind::Eq(a, b) => {
                let a = self.value(a, env, st)?;
                let b = self.value(b, env, st)?;
                self.equality(e, a, b)?
            }
            ExprKind::Neq(a, b) => {
                let a = self.value(a, env, st)?;
                let b = self.value(b, env, st)?;
                let v = self.equality(e, a, b)?;
                self.not(v)
            }
            ExprKind::In(x, s) => self.member_of(x, s, env, st)?,
            ExprKind::NotIn(x, s) => {
                let v = self.member_of(x, s, env, st)?;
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
            ExprKind::Field(r, n) if let Some(v) = fixed::setting(self.input, r, *n) => {
                CoreVal::Static(match v {
                    Setting::Text(text) => self.text(text)?,
                    Setting::Bool(b) => self.tree.bool(b),
                    Setting::Int(i) => self.tree.int(i),
                })
            }
            ExprKind::Field(r, n) => {
                let r = self.value(r, env, st)?;
                let k = CoreVal::Static(self.string(*n)?);
                self.apply(r, k, id)?
            }
            ExprKind::FuncSet(..) | ExprKind::RecordSet(_) | ExprKind::Product(_) => {
                CoreVal::Static(self.static_set(e, env, st)?)
            }
            ExprKind::Unchanged(x) => self.unchanged_value(x, env, st)?,
            ExprKind::SquareAct(a, v) => self.square(a, v, env, st)?,
            ExprKind::AngleAct(a, v) => {
                let a = self.truth(a, env, st, "an action")?;
                self.short(true, a, |s| {
                    let same = s.unchanged_value(v, env, st)?;
                    Ok(s.not(same))
                })?
            }
            ExprKind::Enabled(a) => match st.mode {
                Mode::State | Mode::Atom | Mode::Edge => self.enabled(a, None, env)?,
                Mode::Init
                | Mode::Next
                | Mode::Candidate
                | Mode::Step
                | Mode::Primed
                | Mode::Post => {
                    return unsupported("an ENABLED outside a predicate over a stored state");
                }
            },
            ExprKind::Fresh(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Compose(..)
            | ExprKind::Temporal(..) => {
                return unsupported("an action-level or temporal form as a value");
            }
        };
        self.demand(v, d, id)
    }

    /// What applying `e` does, as the analysis proved it, or that no state the search meets
    /// evaluates it
    fn application(&self, e: &Expr, st: &St) -> R<&'a Application<'a>> {
        // an ENABLED walks the action its step atom evaluates as a value, so a proof of the
        // walk alone leaves the value evaluated on no step
        let reached = match st.mode {
            Mode::Edge | Mode::Post => self.applications.entered(e.id(), Entry::Value),
            Mode::Init
            | Mode::Next
            | Mode::State
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::Atom => self.applications.demanded(e.id()),
        };
        if !reached {
            return Err(Halt::Unreached(e.id()));
        }
        Ok(self.applications.get(e.id(), Entry::Value)?)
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
        self.text(self.input.program.names.text(n))
    }

    /// The canonical string `text`, ranked as startup interned it
    pub(super) fn text(&self, text: &str) -> R<CanonValue> {
        let name = self.ranked_name(text)?;
        self.tree
            .str(name)
            .map_err(|d| Halt::Decline(decline(d, None)))
    }

    /// The name `text` with the rank startup interned it at, which orders record fields
    pub(super) fn ranked_name(&self, text: &str) -> R<warpspec_value::canon::Name> {
        self.tree.names().get(text).ok_or_else(|| {
            Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: format!("the string {text:?} has no rank startup gave it"),
            })
        })
    }

    fn local(&mut self, slot: LocalSlot, env: &Env<'a>, st: &St, d: Demand) -> R<CoreVal> {
        let Some((b, at)) = lookup(env, slot) else {
            return unsupported("a local name past its frames");
        };
        match b {
            Bound::Val(v) => self.demand(v, d, None),
            Bound::Lazy(x, xenv) => self.value_by(x, &xenv, st, d),
            Bound::Let(def) if def.params.is_empty() => {
                self.no_let_effects(def)?;
                self.unfold(|s| s.value_by(&def.body, &at, st, d))
            }
            Bound::Let(_) | Bound::Op(_) => unsupported("an operator used as a value"),
        }
    }

    /// Declines a LET definition with effects: whether TLC runs them at each use or once is
    /// a matter of how its lazy values cache, which this pass does not follow
    pub(super) fn no_let_effects(&self, def: &'a warpspec_sema::hir::LetDef) -> R<()> {
        if self.has_effects(&def.body)? {
            return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!("the LET definition {} has effects", def.name),
            }));
        }
        Ok(())
    }

    fn call_local(
        &mut self,
        at: ExprId,
        slot: LocalSlot,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<CoreVal> {
        match lookup(env, slot) {
            Some((Bound::Let(def), frame)) if def.params.is_empty() && args.is_empty() => {
                self.no_let_effects(def)?;
                self.unfold(|s| s.value_by(&def.body, &frame, st, d))
            }
            Some((Bound::Let(def), frame)) => {
                self.no_let_effects(def)?;
                self.call(at, Callable::Let(def, frame), args, env, st, d)
            }
            Some((Bound::Op(c), _)) => self.call(at, c, args, env, st, d),
            Some((Bound::Lazy(x, xenv), _)) if args.is_empty() => self.value_by(x, &xenv, st, d),
            Some((Bound::Val(v), _)) if args.is_empty() => self.demand(v, d, None),
            Some((Bound::Lazy(..) | Bound::Val(_), _)) => {
                unsupported("a value applied as an operator")
            }
            None => unsupported("a local name past its frames"),
        }
    }

    /// The one value every generated state gives `v`, if it has one. It covers pruned states
    /// too, so a check of one keeps it static and skips the same unreachable arms as the
    /// analysis
    fn fixed(&self, v: VarId) -> Option<CoreVal> {
        match self.generated.get(v.index()) {
            Some(Some(Cover::Exact(values))) => match values.as_slice() {
                [only] => Some(CoreVal::Static(only.clone())),
                _ => None,
            },
            Some(Some(_) | None) | None => None,
        }
    }

    /// `v` in the second state of a step between two stored states
    fn read_post(&mut self, v: VarId) -> CoreVal {
        self.fixed(v).unwrap_or_else(|| {
            let sort = self.var_sort(v);
            self.b.bind(CoreExpr::ReadPrime(v), sort)
        })
    }

    fn read_var(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Post => Ok(self.read_post(v)),
            Mode::Init | Mode::Candidate | Mode::Primed => self.assigned(v, st, e),
            Mode::Next | Mode::State if self.current.contains_key(&v) => {
                Ok(CoreVal::Static(self.current[&v].clone()))
            }
            Mode::Next | Mode::State | Mode::Step | Mode::Atom | Mode::Edge => {
                if matches!(st.mode, Mode::State | Mode::Atom | Mode::Edge)
                    && let Some(only) = self.fixed(v)
                {
                    return Ok(only);
                }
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
            Mode::Edge => Ok(self.read_post(v)),
            Mode::Primed | Mode::Post => unsupported("a doubly primed variable"),
            Mode::Init | Mode::State | Mode::Atom => {
                unsupported("a primed variable outside an action")
            }
        }
    }

    /// The value a path gave variable `v`, or TLC's error for one it has not assigned yet
    fn assigned(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.primed.get(v.index()) {
            Some(Some(x)) => Ok(x.clone()),
            Some(None) | None if self.changing => self.fail(
                FaultCause::EvalError,
                warpspec_sema::messages::subscript_unassigned(self.input.program.var_name(v)),
                Some(e.id()),
            ),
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

    /// The environment of `c`'s body applied to `args`, which are written in `env`, where the
    /// arguments with a value in `known` have it
    pub(super) fn call_frame(
        &mut self,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        known: &[Option<CanonValue>],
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
        let mut slots = self.arg_slots(params, args, env)?;
        for (slot, known) in slots.iter_mut().zip(known) {
            if let Some(v) = known {
                *slot = Bound::Val(CoreVal::Static(v.clone()));
            }
        }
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
            if self.applications.demanded(a.id()) && self.has_effects(a)? {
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
    pub(super) fn callable(&mut self, a: &'a Expr, env: &Env<'a>) -> R<Callable<'a>> {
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

    /// The value of `c` applied to `args` at the call `at`
    fn call(
        &mut self,
        at: ExprId,
        c: Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<CoreVal> {
        let calls = self.known_calls(at, &c, args, env, st)?;
        match self.looked_up(&calls, st, d)? {
            Some(v) => Ok(v),
            None => self.first_call(&calls, st, d),
        }
    }

    /// The value of a constant definition whose one argument known only at run time picks a
    /// known value: that of the argument values that give it, none where some way of `calls`
    /// raises, acts or gives a value known only at run time
    fn looked_up(&mut self, calls: &[KnownCall<'a>], st: &St, d: Demand) -> R<Option<CoreVal>> {
        self.grouped(calls, |s, call| {
            s.b.open();
            let known = s.known_call(call, st, d);
            let stmts = s.b.close();
            match (stmts.is_empty(), known) {
                (true, Ok(CoreVal::Static(v))) => Some(v),
                (true | false, _) => None,
            }
        })?
        .map(|(groups, last)| {
            groups
                .into_iter()
                .rev()
                .try_fold(CoreVal::Static(last), |out, (on, v)| {
                    self.select(on, CoreVal::Static(v), out)
                })
        })
        .transpose()
    }

    /// The ways `calls` go by what `outcome` makes of each, where all are of a constant
    /// definition with one argument known only at run time and have an outcome: a test of the
    /// argument for each outcome but the last, which needs none
    pub(super) fn grouped<T: PartialEq>(
        &mut self,
        calls: &[KnownCall<'a>],
        mut outcome: impl FnMut(&mut Self, &KnownCall<'a>) -> Option<T>,
    ) -> R<Option<Grouped<T>>> {
        let mut groups: Vec<(T, Vec<CanonValue>)> = Vec::new();
        let mut arg = None;
        for call in calls {
            let ([(x, given)], Some(_)) = (call.when.as_slice(), &call.constant) else {
                return Ok(None);
            };
            arg = Some(x);
            let Some(out) = outcome(self, call) else {
                return Ok(None);
            };
            match groups.iter_mut().find(|(o, _)| *o == out) {
                Some((_, from)) => from.push(given.clone()),
                None => groups.push((out, vec![given.clone()])),
            }
        }
        // the outcome of the most arguments needs no test
        groups.sort_by_key(|(_, from)| from.len());
        let (Some(x), Some((last, _))) = (arg, groups.pop()) else {
            return Ok(None);
        };
        let mut tested = Vec::new();
        for (out, from) in groups {
            tested.push((self.one_of(x, from)?, out));
        }
        Ok(Some((tested, last)))
    }

    /// Whether `x` is one of `values`, told apart by canonical identity
    fn one_of(&mut self, x: &CoreVal, values: Vec<CanonValue>) -> R<CoreVal> {
        if matches!(sorts::of(x), Sort::Int | Sort::Str | Sort::Model) {
            let set = self.op(self.tree.set(values), FaultCause::EvalError, None)?;
            let on = CoreExpr::Binary(CoreBinOp::In, x.clone(), CoreVal::Static(set));
            return Ok(self.b.bind(on, Sort::Bool));
        }
        let mut on = self.bool(false);
        for value in values {
            let same = CoreExpr::Binary(CoreBinOp::Eq, x.clone(), CoreVal::Static(value));
            let same = self.b.bind(same, Sort::Bool);
            on = self.connect(false, on, same);
        }
        Ok(on)
    }

    /// The value of the first way of `calls` whose arguments are taken, the last untested
    fn first_call(&mut self, calls: &[KnownCall<'a>], st: &St, d: Demand) -> R<CoreVal> {
        let Some((call, rest)) = calls.split_first() else {
            return unsupported("a call no arguments reach");
        };
        if rest.is_empty() {
            return self.known_call(call, st, d);
        }
        let on = self.taken(call);
        self.cond(
            on,
            |s| s.known_call(call, st, d),
            |s| s.first_call(rest, st, d),
        )
    }

    /// The value of one way a call goes. A constant definition applied to known values gives
    /// one known value wherever it is called, where it raises and performs nothing
    fn known_call(&mut self, call: &KnownCall<'a>, st: &St, d: Demand) -> R<CoreVal> {
        let run = |s: &mut Self| s.unfold(|s| s.value_by(call.body, &call.env, st, d));
        // Init's walk knows the registers, which a definition that reads no state may read
        let (Some(args), None) = (&call.constant, &self.regs) else {
            return run(self);
        };
        let truth = match d {
            Demand::Value => false,
            Demand::Truth(_) => true,
            Demand::Domain | Demand::Assignment => return run(self),
        };
        let key = (call.body.id(), args.clone());
        if let Some(v) = self.constant_calls.get(&key)
            && (!truth || matches!(v.node(), Node::Bool(_)))
        {
            return Ok(CoreVal::Static(v.clone()));
        }
        self.b.open();
        let v = run(self);
        let stmts = self.b.close();
        if let Ok(CoreVal::Static(v)) = &v
            && stmts.is_empty()
        {
            self.constant_calls.insert(key, v.clone());
        }
        for stmt in stmts {
            self.b.push(stmt);
        }
        v
    }

    /// Whether the arguments of a call have the values `call` binds
    pub(super) fn taken(&mut self, call: &KnownCall<'a>) -> CoreVal {
        let mut on = self.bool(true);
        for (x, value) in &call.when {
            // told apart by canonical identity, as the analysis listed them
            let value = CoreVal::Static(value.clone());
            let same = CoreExpr::Binary(CoreBinOp::Eq, x.clone(), value);
            let same = self.b.bind(same, Sort::Bool);
            on = self.connect(true, on, same);
        }
        on
    }

    /// The bodies the call `at` of `c` on `args` runs, of which the last needs no test. A call
    /// that may recurse has one for each combination of values the analysis listed for its
    /// arguments, any other call one
    pub(super) fn known_calls(
        &mut self,
        at: ExprId,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
    ) -> R<Vec<KnownCall<'a>>> {
        let table: Option<&Table> = self.applications.table(at);
        let Some(table) = table else {
            let (body, env) = self.call_frame(c, args, env, &[])?;
            return Ok(vec![KnownCall {
                when: Vec::new(),
                constant: None,
                body,
                env,
            }]);
        };
        let constant = table.known.iter().all(|known| *known)
            && matches!(c, Callable::Global(id) if self.input.program.ops[*id].constant);
        let mut given = Vec::new();
        for (a, _) in args.iter().zip(&table.known).filter(|(_, known)| **known) {
            given.push(self.value(a, env, st)?);
        }
        let mut out = Vec::new();
        for row in &table.rows {
            let mut when = Vec::new();
            let reached = given.iter().zip(row).all(|(x, value)| match x {
                CoreVal::Static(x) => x == value,
                CoreVal::Dynamic(..) => {
                    when.push((x.clone(), value.clone()));
                    true
                }
            });
            if !reached {
                continue;
            }
            let constant = constant.then(|| row.clone());
            let mut row = row.iter();
            let known: Vec<_> = (table.known.iter())
                .map(|known| known.then(|| row.next().cloned()).flatten())
                .collect();
            if out.len() == TABLE_LIMIT {
                return unsupported("a recursive call on more argument values than its table");
            }
            let (body, env) = self.call_frame(c, args, env, &known)?;
            out.push(KnownCall {
                when,
                constant,
                body,
                env,
            });
        }
        Ok(out)
    }

    /// Whether evaluating the global operator `op` may perform an effect during the search,
    /// as the analysis proved, none where no proof covers it. Startup computed a kept
    /// definition, so the search only reads its value
    pub(super) fn op_has_effects(&self, op: OpId) -> Option<bool> {
        let facts = self.analysis.op_facts.get(op.index())?;
        facts.effects().map(|e| e.any())
    }

    /// Whether specializing `e` may perform an effect, as the analysis proved: the solve
    /// classes every expression the search evaluates, through every binder frame and call.
    /// One no proof covers declines, since nothing shows it performs no effect
    pub(super) fn has_effects(&self, e: &Expr) -> R<bool> {
        match self.analysis.expr_classes.get(&e.id()) {
            Some(ExprClass::ValuePure | ExprClass::ValueFault) => Ok(false),
            Some(ExprClass::IdentitySensitive | ExprClass::Effectful) => Ok(true),
            None => Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: "an expression no analysis proof covers, so nothing shows it performs no \
                      effect"
                    .into(),
            })),
        }
    }

    // steps

    /// `UNCHANGED x`: whether `x` has one value in both states of the step. TLC evaluates all
    /// of `x` in the first state, then all of it in the second, and compares only the finished
    /// values, stopping at the first tuple member that differs (`TupleValue.equals`). A tuple is
    /// held as its parts, which needs no tuple built
    pub(super) fn unchanged_value(&mut self, x: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let next = st.successor()?;
        let mut parts = Vec::new();
        self.tuple_parts(x, env, &mut parts)?;
        let now = self.part_values(&parts, st)?;
        let then = self.part_values(&parts, &next)?;
        let mut same = self.bool(true);
        for ((now, then), (part, _)) in now.into_iter().zip(then).zip(&parts) {
            let id = Some(part.id());
            same = match (&now, &then) {
                // only comparing two known values can raise, which a difference before them hides
                (CoreVal::Static(_), CoreVal::Static(_)) => {
                    self.short(true, same, |s| s.eq(now, then, id))?
                }
                (CoreVal::Dynamic(..), _) | (_, CoreVal::Dynamic(..)) => {
                    let part = self.eq(now, then, id)?;
                    self.connect(true, same, part)
                }
            };
        }
        Ok(same)
    }

    fn part_values(&mut self, parts: &[(&'a Expr, Env<'a>)], st: &St) -> R<Vec<CoreVal>> {
        parts
            .iter()
            .map(|(x, env)| self.value(x, env, st))
            .collect()
    }

    /// The parts TLC compares of the tuple `x` stands for, in evaluation order: the members of
    /// each nested tuple, through the names that stand for one, and any other expression whole.
    /// It evaluates none of them
    fn tuple_parts(
        &mut self,
        x: &'a Expr,
        env: &Env<'a>,
        out: &mut Vec<(&'a Expr, Env<'a>)>,
    ) -> R<()> {
        if let ExprKind::Label(y) = &x.kind {
            return self.tuple_parts(y, env, out);
        }
        if let ExprKind::Tuple(xs) = &x.kind {
            return xs.iter().try_for_each(|y| self.tuple_parts(y, env, out));
        }
        if let ExprKind::Call(op, args) = &x.kind
            && args.is_empty()
            && let def = &self.input.program.ops[*op]
            && !def.rec_fn
            && !matches!(self.input.startup.memos.get(op.index()), Some(Some(_)))
        {
            return self.unfold(|s| s.tuple_parts(&def.body, &None, out));
        }
        if let ExprKind::Local(slot) = &x.kind {
            match lookup(env, *slot) {
                Some((Bound::Lazy(y, yenv), _)) => return self.tuple_parts(y, &yenv, out),
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.no_let_effects(def)?;
                    return self.unfold(|s| s.tuple_parts(&def.body, &at, out));
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {}
            }
        }
        out.push((x, env.clone()));
        Ok(())
    }

    /// `[a]_v` as a value: `v` is compared only where `a` is false
    pub(super) fn square(
        &mut self,
        a: &'a Expr,
        v: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let taken = self.truth(a, env, st, "an action")?;
        self.short(false, taken, |s| s.unchanged_value(v, env, st))
    }

    /// Whether `ENABLED act`, or `ENABLED <<act>>_sub`, holds in the state unprimed variables
    /// read
    pub(super) fn enabled(
        &mut self,
        act: &'a Expr,
        sub: Option<&'a Expr>,
        env: &Env<'a>,
    ) -> R<CoreVal> {
        match self.witnesses(act, sub, env)? {
            Action::Found => Ok(self.bool(true)),
            Action::Disabled => Ok(self.bool(false)),
            search @ (Action::Raise(_)
            | Action::Do(..)
            | Action::Choose(_)
            | Action::If { .. }
            | Action::ForEach { .. }
            | Action::Generate(_)) => {
                let dst = self.b.fresh_temp(Sort::Bool);
                self.b.push(Stmt::Enabled {
                    dst,
                    search: Box::new(search),
                });
                Ok(CoreVal::Dynamic(dst, Sort::Bool))
            }
        }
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
                | Sort::Variants(_)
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
            Err(h) => Ok(Arm::Fails(Failing {
                stmts,
                fails: self.fails(h)?,
            })),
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
                // the one value the arms leave the conditional with, where it is known: it
                // needs no temporary, only the arms' checks and effects
                let known = match (&x, &y) {
                    (Arm::Yields(_, v @ CoreVal::Static(_)), Arm::Fails(_))
                    | (Arm::Fails(_), Arm::Yields(_, v @ CoreVal::Static(_))) => Some(v.clone()),
                    (Arm::Yields(_, v @ CoreVal::Static(_)), Arm::Yields(_, w)) if v == w => {
                        Some(v.clone())
                    }
                    (Arm::Yields(..) | Arm::Fails(_), Arm::Yields(..) | Arm::Fails(_)) => None,
                };
                if let Some(v) = known {
                    let join = self.b.fresh_temp(Sort::Bool);
                    let done = |arm: Arm| match arm {
                        Arm::Yields(stmts, _) => Arm::Yields(stmts, self.bool(true)),
                        failing @ Arm::Fails(_) => failing,
                    };
                    let (then, els) = (done(x).block(), done(y).block());
                    self.b.push(Stmt::If {
                        cond: c,
                        join,
                        sort: Sort::Bool,
                        then,
                        els,
                    });
                    return Ok(v);
                }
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
            let equal = self.op(self.tree.eq(x, y), FaultCause::EvalError, id)?;
            return Ok(self.bool(equal));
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

    /// `a = b` as the spec writes it at `e`. The analysis compared every pair of values the
    /// search meets there, so where none is TLC's error the sorts need not show that: a
    /// variable that is a model value in one state and a string in another equals a string
    /// only where it is one
    fn equality(&mut self, e: &Expr, a: CoreVal, b: CoreVal) -> R<CoreVal> {
        let proved = match self.analysis.expr_classes.get(&e.id()) {
            Some(ExprClass::ValuePure) => true,
            Some(ExprClass::ValueFault | ExprClass::Effectful | ExprClass::IdentitySensitive)
            | None => false,
        };
        if proved
            && matches!(
                (&a, &b),
                (CoreVal::Dynamic(..), _) | (_, CoreVal::Dynamic(..))
            )
        {
            return Ok(self
                .b
                .bind(CoreExpr::Binary(CoreBinOp::Eq, a, b), Sort::Bool));
        }
        self.eq(a, b, Some(e.id()))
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

    /// An integer comparison, with the error of TLC's module for an operand of another kind
    pub(super) fn compare(
        &mut self,
        op: CoreBinOp,
        a: CoreVal,
        b: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let a = self.integer(a, FaultCause::ModuleError, id)?;
        let b = self.integer(b, FaultCause::ModuleError, id)?;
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

    /// `v` as an integer, TLC's error of `cause` for a value of another kind: a method that
    /// tests its operand raises its module's own error, and one that only casts it fails in
    /// Java, which TLC reports as an error of its evaluator
    pub(super) fn integer(
        &mut self,
        v: CoreVal,
        cause: FaultCause,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => {
                self.op(ops::as_int(self.tree, c), cause, id)?;
                Ok(v)
            }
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
                | Sort::Variants(_)
                | Sort::Function { .. },
            ) => self.fail(
                cause,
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
            Sort::Variants(_) => Sort::Str,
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

    /// `DOMAIN f` for a test of the key `k`, which needs no search where both are known
    fn key_domain(&mut self, f: &CoreVal, k: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(_), Sort::Function { dom, .. }) = (k, sorts::of(f))
            && comparable(&sorts::of(k), &dom, self.typed_models)
            && let Some(keys) = self.b.known_keys(f)
        {
            let keys = self.tree.set(keys.to_vec());
            return self
                .op(keys, FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        self.domain(f.clone(), id)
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
        let dom = self.key_domain(&f, &k, id)?;
        self.check_domain(k.clone(), dom, id)?;
        let sort = match (&fs, &k) {
            (Sort::Variants(rows), CoreVal::Static(n)) => {
                let Some(name) = static_str(n) else {
                    return unsupported("a variant indexed by a non-string");
                };
                let sort = sorts::join_all(rows.iter().filter_map(|fs| fs.get(&name).cloned()));
                if matches!(sort, Sort::Bottom | Sort::Dynamic) {
                    return unsupported("a variant field of unknown sort");
                }
                sort
            }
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
        // the solver proves a single scalar bound. A saved domain is already
        // evaluated; a constructor's bound still runs in its definition's frame
        let (domain, key, body, outer) = match plan {
            Selection::Constructor {
                scope,
                bind,
                key,
                body,
                ..
            } => {
                let outer = match scope {
                    ConstructorScope::Module | ConstructorScope::Startup => None,
                    ConstructorScope::Let(slot) => {
                        let Some((_, frame)) = lookup(env, *slot) else {
                            return unsupported("a constructor outside its LET frame");
                        };
                        frame
                    }
                    ConstructorScope::Caller => env.clone(),
                };
                let domain = self.value(&bind.set, &outer, st)?;
                (self.enumerable(domain, id)?, *key, *body, outer)
            }
            Selection::SavedDomain {
                domain, key, body, ..
            } => (CoreVal::Static(domain.clone()), *key, *body, None),
        };
        let key = self.value(key, env, st)?;
        self.check_domain(key.clone(), domain, id)?;
        Ok((body, push(&outer, vec![Bound::Val(key)])))
    }

    fn check_domain(&mut self, key: CoreVal, domain: CoreVal, id: Option<ExprId>) -> R<()> {
        let inside = self.contains(key, domain, id)?;
        self.check(
            inside,
            FaultCause::EvalError,
            "Attempted to apply a function to an argument not in its domain".into(),
            id,
        )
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

        // the operand proof carries TLC's literal conversion. Resolve the lexical
        // binding even if the method never invokes the predicate
        let (body, outer) = match self.callable(test, env)? {
            Callable::Global(id) => (&self.input.program.ops[id].body, None),
            Callable::Lambda(l, outer) => (&l.body, outer),
            Callable::Let(def, outer) => (&def.body, outer),
        };
        let CoreVal::Static(v) = &value else {
            if operand == JavaOperator::Literal || !matches!(sorts::of(&value), Sort::Seq(_)) {
                return unsupported("SelectSeq without a sequence and a callable predicate");
            }
            let Some(&cap) = id.and_then(|i| self.applications.sequence_walks.get(&i)) else {
                return unsupported("SelectSeq without a proved input bound");
            };
            let len = self
                .b
                .bind(CoreExpr::Unary(CoreUnOp::Len, value.clone()), Sort::Int);
            return self.sequence_walk(len, cap, id, |s, i, acc| {
                let x = s.apply(value.clone(), i, id)?;
                let inner = push(&outer, vec![Bound::Val(x.clone())]);
                let keep = s.unfold(|s| s.truth(body, &inner, st, "a sequence predicate"))?;
                s.cond(
                    keep,
                    |s| s.extend(true, acc.clone(), x, id),
                    |_| Ok(acc.clone()),
                )
            });
        };
        let tree = self.tree;
        let mut predicate = |x: &CanonValue| -> R<bool> {
            if operand == JavaOperator::Literal {
                return unsupported("SelectSeq with a literal instead of an operator");
            }
            let inner = push(&outer, vec![Bound::Val(CoreVal::Static(x.clone()))]);
            let ok = self.unfold(|s| s.truth(body, &inner, st, "a sequence predicate"))?;
            match static_bool(&ok) {
                Some(keep) => Ok(keep),
                None => unsupported("SelectSeq with a run-time predicate"),
            }
        };
        let selected = ops::select_seq(tree, v, |x| predicate(x).map_err(CallbackError::Halt));
        match selected {
            Ok(v) => Ok(CoreVal::Static(v)),
            Err(CallbackError::Halt(h)) => Err(h),
            Err(CallbackError::Op(e)) => self.op(Err(e), FaultCause::ModuleError, id),
        }
    }

    /// Visit only live positions in index order, including the checks in each body
    pub(super) fn sequence_walk(
        &mut self,
        len: CoreVal,
        cap: u32,
        id: Option<ExprId>,
        mut step: impl FnMut(&mut Self, CoreVal, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        if cap as usize > super::MAX_UNROLL {
            return unsupported("a sequence walk too large to unroll");
        }
        self.charge(cap as usize)?;
        let max = CoreVal::Static(self.tree.int(cap as i32));
        let fits = self.compare(CoreBinOp::Le, len.clone(), max, id)?;
        self.check(
            fits,
            FaultCause::EncodingLimit,
            "sequence exceeds the analyzed bound".into(),
            id,
        )?;
        let mut acc = self.make_seq(vec![], id)?;
        for j in 1..=cap {
            let i = CoreVal::Static(self.tree.int(j as i32));
            let live = self.compare(CoreBinOp::Le, i.clone(), len.clone(), id)?;
            acc = self.cond(live, |s| step(s, i, acc.clone()), |_| Ok(acc.clone()))?;
        }
        Ok(acc)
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
        let update = |s: &mut Self, at| {
            let new = if rest.is_empty() {
                let xenv = push(env, vec![Bound::Val(at)]);
                s.value(x, &xenv, st)?
            } else {
                s.except_at(at, rest, x, env, st, id)?
            };
            s.except_one(f.clone(), k.clone(), new, id)
        };
        if let (CoreVal::Static(g), CoreVal::Static(key)) = (&f, k) {
            let old = ops::except_value::<_, OpError>(self.tree, g, key);
            return match self.op(old, FaultCause::EvalError, id)? {
                Some(at) => update(self, CoreVal::Static(at)),
                None => Ok(f),
            };
        }
        // a literal cannot read @ or run effects. Sequence updates already test the index,
        // so building and walking the domain twice would only duplicate that check
        if rest.is_empty()
            && matches!(x.kind, ExprKind::Lit(_))
            && matches!(sorts::of(&f), Sort::Seq(_))
            && sorts::of(k) == Sort::Int
        {
            let new = self.value(x, env, st)?;
            return self.except_one(f, k.clone(), new, id);
        }
        let has = self.has_key(&f, k, id)?;
        self.cond(
            has,
            |s| {
                let at = s.apply(f.clone(), k.clone(), id)?;
                update(s, at)
            },
            |_| Ok(f.clone()),
        )
    }

    /// Whether a dynamic EXCEPT reaches its update
    fn has_key(&mut self, f: &CoreVal, k: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        // a tuple or record fails on a key of another kind where a function with the same
        // graph compares it, and the sort does not say which form TLC holds
        let same_kind = match sorts::of(f) {
            Sort::Function { .. } => true,
            Sort::Seq(_) | Sort::Tuple(_) => sorts::of(k) == Sort::Int,
            Sort::Record(_) | Sort::Variants(_) => sorts::of(k) == Sort::Str,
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
        let dom = self.key_domain(f, k, id)?;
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

    /// A set of the values `vs`, which TLC preallocates, so building it charges nothing
    /// against `-maxSetSize`
    pub(super) fn make_set(&mut self, vs: Vec<CoreVal>, id: Option<ExprId>) -> R<CoreVal> {
        if let Some(cs) = all_static(&vs) {
            return self
                .op(self.tree.set(cs), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        let sort = self.member_sort(&vs, id)?;
        self.produce(SetSource::Listed(vs), Sort::Set(Box::new(sort)), id)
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
        self.make_function(named, id)
    }

    /// Keep evaluation in source order and normalize the keys only after the last result
    fn make_function(
        &mut self,
        keyed: Vec<(CanonValue, CoreVal)>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some(graph) = keyed
            .iter()
            .map(|(key, value)| match value {
                CoreVal::Static(v) => Some((key.clone(), v.clone())),
                CoreVal::Dynamic(..) => None,
            })
            .collect::<Option<Vec<_>>>()
        {
            return self
                .op(self.tree.function(graph), FaultCause::EvalError, id)
                .map(CoreVal::Static);
        }
        match self.op(
            FunctionParts::new(self.tree, keyed),
            FaultCause::EvalError,
            id,
        )? {
            FunctionParts::Sequence(xs) => self.make_seq(xs, id),
            FunctionParts::Record(fs) => {
                // the IR uses lexical field order, independent of TLC's name ranks
                let mut fields: Vec<_> = fs
                    .into_iter()
                    .map(|(n, v)| (n.as_str().to_owned(), v))
                    .collect();
                fields.sort_by(|a, b| a.0.cmp(&b.0));
                let sort = Sort::Record(
                    fields
                        .iter()
                        .map(|(n, v)| (n.clone(), sorts::of(v)))
                        .collect(),
                );
                Ok(self.b.bind(CoreExpr::MakeRecord(fields), sort))
            }
            FunctionParts::Graph(graph) => {
                let dom = sorts::join_all(graph.iter().map(|(key, _)| sorts::of_value(key)));
                let mut f = self.make_seq(Vec::new(), id)?;
                for (key, v) in graph {
                    f = self.insert(f, key, v, &dom)?;
                }
                Ok(f)
            }
        }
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
        let domains = self.bind_domains(binds, env, st, id)?;
        let statics = domains.iter().map(|domain| match domain {
            Domain::Set(CoreVal::Static(set)) => Some(set.clone()),
            Domain::Set(CoreVal::Dynamic(..)) | Domain::Interval { .. } => None,
        });
        // every domain is evaluated by now, and an empty one leaves no member to test, whatever
        // the others hold
        if (statics.clone().flatten()).any(|s| matches!(s.node(), Node::Set(xs) if xs.is_empty())) {
            return Ok(self.bool(forall));
        }
        let Some(statics) = statics.collect::<Option<Vec<_>>>() else {
            return self.quant_loop(forall, binds, domains, body, env, st);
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
        domains: Vec<Domain>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        if binds.iter().any(|b| b.tuple) {
            return unsupported("a tuple bound over a set known only at run time");
        }
        let (plan, benv) = self.plan(domains, env);
        let acc = self.b.fresh_temp(Sort::Bool);
        self.loops += 1;
        let r = self.block(|s| s.truth(body, &benv, st, "a quantifier's body"));
        self.loops -= 1;
        let body = r.map_err(Halt::Decline)?;
        self.b.push(Stmt::quantifier(acc, forall, plan, body));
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
            if crate::pipeline::analysis::first_member(b, body) {
                return self.first_of(sets[0].clone(), id);
            }
            if let Some(contexts) = self.listed_contexts(&sets, super::MIXED_CONTEXTS) {
                return self.choose_first(b, &sets, contexts, body, env, st, id);
            }
            // where testing a member can neither fail nor perform an effect, the members after
            // the first that satisfies the predicate may be tested too
            self.b.open();
            let from = Some(b.set.id());
            let kept = self.collect_set(Collect::Filter, (binds, sets), body, env, st, from);
            let stmts = self.b.close();
            return match kept {
                Ok(kept) if !fails_or_acts(&stmts) => {
                    for s in stmts {
                        self.b.push(s);
                    }
                    self.first_of(kept, id)
                }
                Ok(_) | Err(Halt::Fails(_)) => unsupported("a dynamic CHOOSE predicate"),
                Err(h @ (Halt::Unreached(_) | Halt::Decline(_))) => Err(h),
            };
        };
        let contexts = self.contexts(&statics)?;
        self.choose_first(b, &sets, contexts, body, env, st, id)
    }

    /// The first member of `set` in TLC's order, or TLC's error where it is empty
    fn first_of(&mut self, set: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let elem = sorts::elem(&sorts::of(&set));
        let card = self
            .b
            .bind(CoreExpr::Unary(CoreUnOp::Card, set.clone()), Sort::Int);
        let zero = CoreVal::Static(self.tree.int(0));
        let found = self
            .b
            .bind(CoreExpr::Binary(CoreBinOp::Gt, card, zero), Sort::Bool);
        self.check(found, FaultCause::EvalError, CHOOSE_NONE.into(), id)?;
        Ok(self.b.bind(CoreExpr::First(set), elem))
    }

    /// The first of `contexts` the set `sets` binds holds that satisfies `body`, or TLC's
    /// error where none does
    #[allow(clippy::too_many_arguments)]
    fn choose_first(
        &mut self,
        b: &'a Bind,
        sets: &[CoreVal],
        contexts: Vec<Vec<CanonValue>>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let binds = std::slice::from_ref(b);
        let mut found = self.bool(false);
        let mut res: Option<CoreVal> = None;
        for ctx in contexts {
            let x = CoreVal::Static(ctx[0].clone());
            let before = found.clone();
            found = self.short(false, before.clone(), |s| {
                let held = s.holds_context(sets, &ctx);
                s.short(true, held, |s| {
                    let frames = s.bind_frames(binds, &ctx, id)?;
                    let benv = push_frames(env, frames);
                    s.truth(body, &benv, st, "a CHOOSE predicate")
                })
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
        self.check(found, FaultCause::EvalError, CHOOSE_NONE.into(), id)?;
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
        if self.reduces(&b.set) {
            return self.filter(b, p, env, st, e, false);
        }
        self.b.open();
        let r = self.filter(b, p, env, st, e, true);
        let stmts = self.b.close();
        match r {
            Ok(v) if !fails_or_acts(&stmts) => {
                for s in stmts {
                    self.b.push(s);
                }
                Ok(v)
            }
            Ok(_) | Err(Halt::Fails(_)) => {
                unsupported("a filter that can fail over a set TLC keeps lazily")
            }
            Err(h @ (Halt::Unreached(_) | Halt::Decline(_))) => Err(h),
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
        // TLC adds a member per context to a growing vector before it normalizes them,
        // which -maxSetSize bounds even where the normalized set is small
        let Some(statics) = all_static(&sets) else {
            self.built(id)?;
            return self.collect_set(Collect::Map, (binds, sets), body, env, st, id);
        };
        self.bounded(id)?;
        let ctxs = self.contexts(&statics)?;
        let mut vs = Vec::with_capacity(ctxs.len());
        for ctx in ctxs {
            let frames = self.bind_frames(binds, &ctx, id)?;
            let benv = push_frames(env, frames);
            vs.push(self.value(body, &benv, st)?);
        }
        let set = self.make_set(vs, id)?;
        self.built(id)?;
        Ok(set)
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
        if let [bind] = binds
            && !bind.tuple
            && let ExprKind::Builtin(BuiltinId::Range, endpoints) = &bind.set.kind
            && let [lo, hi] = endpoints.as_slice()
            && let Some(&cap) = self.applications.sequence_walks.get(&e.id())
            && matches!(&lo.kind, ExprKind::Lit(Literal::Int(1)))
        {
            let upper = self.value(hi, env, st)?;
            let upper = self.integer(upper, FaultCause::EvalError, id)?;
            if matches!(upper, CoreVal::Static(_)) {
                let Some(n) = static_int(&upper) else {
                    return unsupported("a non-integer sequence length");
                };
                if n.max(0) as usize > super::MAX_UNROLL {
                    return unsupported("a sequence constructor too large to unroll");
                }
                let mut xs = Vec::new();
                for j in 1..=n {
                    let inner = push(env, vec![Bound::Val(CoreVal::Static(self.tree.int(j)))]);
                    xs.push(self.built_entry(body, &inner, st)?);
                }
                return self.make_seq(xs, id);
            } else {
                return self.sequence_walk(upper, cap, id, |s, i, acc| {
                    let inner = push(env, vec![Bound::Val(i)]);
                    let x = s.built_entry(body, &inner, st)?;
                    s.extend(true, acc, x, id)
                });
            }
        }
        let sets = self.bind_sets(binds, env, st, id)?;
        let Some(statics) = all_static(&sets) else {
            let ([_], [domain]) = (binds, sets.as_slice()) else {
                return unsupported(
                    "a function constructor of several bounds over a domain known only at run time",
                );
            };
            return self.varying_cons(binds, domain.clone(), body, env, st, e.id());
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
            let v = self.built_entry(body, &benv, st)?;
            keyed.push((key, v));
        }
        self.make_function(keyed, id)
    }

    /// The entry `body` of a function TLC builds. An entry that may fail in a function TLC may
    /// leave unbuilt never gets here: the analysis declines it
    fn built_entry(&mut self, body: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        self.raising(self.raising.entry(), |s| s.value(body, env, st))
    }

    /// `[x \in S |-> e]` over a set known only at run time, unrolled over every key the
    /// analysis saw the constructor give, in the order TLC sorts and builds them: the body runs
    /// only at the keys the set holds, and a set holding another key stops the run
    fn varying_cons(
        &mut self,
        binds: &'a [Bind],
        domain: CoreVal,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        at: ExprId,
    ) -> R<CoreVal> {
        let id = Some(at);
        let Some(keys) = self.applications.constructor_keys.get(&at) else {
            return unsupported("a function constructor the analysis never evaluated");
        };
        let mut sort = sorts::elem(&sorts::of(&domain));
        for key in keys {
            sort = sorts::join(&sort, &sorts::of_value(key));
        }
        if sorts::has_dynamic(&sort) || !comparable(&sort, &sort, self.typed_models) {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "a function on keys TLC may compare by receiver".into(),
            }));
        }
        self.charge(keys.len())?;
        let keys = self.op(
            self.tree.set(keys.iter().cloned().collect()),
            FaultCause::EvalError,
            id,
        )?;
        let keys = self.set_members(&keys, id)?.to_vec();
        let (zero, one) = (self.tree.int(0), self.tree.int(1));
        let mut held = CoreVal::Static(zero.clone());
        let mut present = Vec::with_capacity(keys.len());
        for key in &keys {
            let has = self.contains(CoreVal::Static(key.clone()), domain.clone(), id)?;
            let n = self.select(
                has.clone(),
                CoreVal::Static(one.clone()),
                CoreVal::Static(zero.clone()),
            )?;
            held = self
                .b
                .bind(CoreExpr::Binary(CoreBinOp::Add, held, n), Sort::Int);
            present.push(has);
        }
        let size = self
            .b
            .bind(CoreExpr::Unary(CoreUnOp::Card, domain), Sort::Int);
        let listed = self.eq(size, held, id)?;
        self.check(
            listed,
            FaultCause::EncodingLimit,
            "a function's domain holds a key the analysis never saw".into(),
            id,
        )?;
        let mut acc = self.make_seq(Vec::new(), id)?;
        for (key, has) in keys.into_iter().zip(present) {
            let keep = acc.clone();
            acc = self.cond(
                has,
                |s| {
                    let frames = s.bind_frames(binds, std::slice::from_ref(&key), id)?;
                    let v = s.built_entry(body, &push_frames(env, frames), st)?;
                    s.insert(acc, key, v, &sort)
                },
                |_| Ok(keep),
            )?;
        }
        Ok(acc)
    }

    /// `f` with `v` at `key`, whose keys all have the sort `dom`
    fn insert(&mut self, f: CoreVal, key: CanonValue, v: CoreVal, dom: &Sort) -> R<CoreVal> {
        let entry = Sort::Function {
            dom: Box::new(dom.clone()),
            range: Box::new(sorts::of(&v)),
        };
        if self.input.request.target().is_gpu() {
            return unsupported("a GPU target: a function built a key at a time");
        }
        let sort = sorts::join(&sorts::of(&f), &entry);
        if sorts::has_dynamic(&sort) {
            return unsupported("a function whose values have different shapes");
        }
        Ok(self.b.bind(
            CoreExpr::Insert {
                base: f,
                key,
                value: v,
            },
            sort,
        ))
    }

    /// A set of functions, records or tuples, its parts evaluated once in order and listed
    fn static_set(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CanonValue> {
        let id = Some(e.id());
        let mut keys: Vec<CanonValue> = Vec::new();
        let mut choices = Vec::new();
        let what = if let ExprKind::FuncSet(d, r) = &e.kind {
            let dom = self.listed(d, env, st, id)?;
            let rng = self.listed(r, env, st, id)?;
            keys = self.set_members(&dom, id)?.to_vec();
            choices = vec![rng; keys.len()];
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
        let factors = choices
            .iter()
            .map(|set| self.set_members(set, id))
            .collect::<R<_>>()?;
        // listing the product grows a vector by every member it enumerates
        self.bounded(id)?;
        let rows = ops::product_rows(factors, super::MAX_UNROLL, what);
        let rows = self.op(rows, FaultCause::EvalError, id)?;
        let mut out = Vec::with_capacity(rows.len());
        for row in rows {
            let graph = keys.iter().cloned().zip(row).collect();
            out.push(self.op(self.tree.function(graph), FaultCause::EvalError, id)?);
        }
        let set = self.op(self.tree.set(out), FaultCause::EvalError, id)?;
        self.built(id)?;
        Ok(set)
    }

    /// Evaluate each factor once and reject a non-set before entering the next
    fn listed(&mut self, x: &'a Expr, env: &Env<'a>, st: &St, id: Option<ExprId>) -> R<CanonValue> {
        match self.value(x, env, st)? {
            CoreVal::Static(c) => {
                self.set_members(&c, id)?;
                Ok(c)
            }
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
                        Some(j) if j == i => replaced(x, v),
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
                            Some(m) if m == n => replaced(x, v),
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
        | Sort::Variants(_)
        | Sort::Dynamic => None,
    }
}

/// The sort of a part of sort `old` once `new` replaces it: one that covers both where there is
/// one, so an empty set or sequence put in leaves the function's register form as it was
fn replaced(old: &Sort, new: &Sort) -> Sort {
    match sorts::join(old, new) {
        joined if sorts::has_dynamic(&joined) => new.clone(),
        joined => joined,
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
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(contains_model)),
        Sort::Record(fs) => fs.values().any(contains_model),
        Sort::Function { dom, range } => contains_model(dom) || contains_model(range),
    }
}

/// Whether running `stmts` may raise an error or perform or read an effect
pub(super) fn fails_or_acts(stmts: &[Stmt]) -> bool {
    let mut found = false;
    each_stmt(stmts, &mut |s| {
        found |= matches!(
            s,
            Stmt::Check { .. }
                | Stmt::Effect { .. }
                | Stmt::Let {
                    def: Def::ReadRegister { .. },
                    ..
                }
        );
    });
    found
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
