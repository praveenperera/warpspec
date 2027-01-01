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

use warpspec_abi::FaultCause;
use warpspec_sema::builtin::Replay;
use warpspec_sema::evaluation::{Constructor, Entry, FunctionTarget, OperatorSource};
use warpspec_sema::hir::{
    Bind, BuiltinId, ConstId, Expr, ExprId, ExprKind, LetGroup, Literal, LocalSlot, Name, OpId,
    PathEl, VarId,
};
use warpspec_value::canon::ops::{self, FunctionParts};
use warpspec_value::canon::{CanonValue, Decline, Node, OpError, Tree};

use super::apply::Constructor as Lambda;
use super::entries::{Evaluated, RawEntries, Repeats};
use super::env::{
    Bound, Callable, Env, FrameId, LazyArgument, LookupCtx, Named, NamedKey, Source, lookup,
};
use super::sets::{TupleWidth, member_frames, ranked_fields};
use super::stored::Compared;
use super::varying::{ModelTypes, varies};
use super::{
    Failing, Fails, Halt, MAX_UNFOLD, Mode, R, Spec, St, admission, decline, members, model_member,
    sorts, static_bool, static_int, static_str, unsupported,
};
use crate::pipeline::analysis::{
    Application, ExceptUpdate, FoldMethod, FuncKind, GraphKeys, LazyForm, OperatorCall, SetClass,
    ShapeId, application,
};
use crate::pipeline::core_ir::{
    Action, ArenaOp, Block, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, EffectPhase,
    End, FoldSource, IterPlan, Seek, SetSource, Sort, Stmt,
};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// Longest sequence a constructor known only at run time is unrolled to; a longer one stops
/// the run
pub(super) const SEQ_ROOM: u32 = 64;

/// Most members a set of functions, records or tuples may list in Init, whose walk runs once
pub(super) const INIT_LISTED: usize = 1 << 20;

/// TLC's error where no member of a `CHOOSE`'s set satisfies its predicate, the empty set
/// included
/// The most keys an update of a function is compared with another at one by one
const COMPARED_KEYS: usize = 16;

/// What a function has at a key
enum Made {
    Value(CoreVal),
    /// The entry of this function there
    Entry(CoreVal),
}

const CHOOSE_NONE: &str = "Attempted to compute the value of an expression of form CHOOSE x \\in S: P, \
                           but no element of S satisfied P";

/// What a walk wants of the value it computes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Demand {
    /// The value as it is
    Value,
    /// A set whose canonical members must preserve the assignment stream
    Assignment,
    /// A Boolean, TLC's error for any other value, named as the use the text says
    Truth(&'static str),
    /// A Boolean invariant, where a non-boolean result declines or traps because the packed
    /// invariant error bit cannot claim `NotBoolean` during replay
    Invariant,
    /// IsInjective distinguishes a record set from its enumerated value.
    Injectivity(ExprId),
}

enum UpdateBase {
    InDomain(CoreVal),
    Graph(CoreVal),
}

impl Demand {
    /// Whether a value already evaluated on a dominating path under `self` (yielding `val`)
    /// satisfies a later use with demand `needed`
    pub(super) fn satisfies(self, val: &CoreVal, needed: Self) -> bool {
        match (self, needed) {
            // assignment streams inspect set syntax rather than reusing a cached value
            (Self::Assignment | Self::Injectivity(_), _)
            | (_, Self::Assignment | Self::Injectivity(_)) => false,
            // a dominating evaluation already produced the value and raised any errors
            (Self::Value | Self::Truth(_) | Self::Invariant, Self::Value) => true,
            // once proven boolean on every reachable path, caller diagnostic text cannot fire
            (Self::Value | Self::Truth(_) | Self::Invariant, Self::Truth(_) | Self::Invariant) => {
                self == needed || sorts::of(val) == Sort::Bool
            }
        }
    }
}

/// A form whose value is that of the arm or body it enters, under the same demand
enum Entered<'a> {
    Body(&'a Expr),
    Let(&'a LetGroup, &'a Expr),
    If(&'a Expr, &'a Expr, &'a Expr),
    Case(&'a [(Expr, Expr)], Option<&'a Expr>),
    Local(LocalSlot),
    Prime(&'a Expr),
    Application,
}

impl<'a> Entered<'a> {
    fn of(e: &'a Expr, st: &St) -> Option<Self> {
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
        // no set a test builds outlives it
        let entries = self.entries;
        let v = self.value_by(e, env, st, Demand::Truth(what));
        self.entries = entries;
        v
    }

    /// Specializes an invariant body as a Boolean, declining or trapping non-boolean values
    /// because the compiled invariant error bit cannot claim `NotBoolean` during replay
    pub(super) fn invariant_truth(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let entries = self.entries;
        let v = self.value_by(e, env, st, Demand::Invariant);
        self.entries = entries;
        v
    }

    pub(super) fn value_by(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<CoreVal> {
        Ok(self.evaluated(e, env, st, d)?.value)
    }

    pub(super) fn evaluated(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        self.charge(1)?;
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
            && !self.enumerates_distinct(st, e, env)
        {
            return unsupported("a lazy set that may repeat members inside an assignment value");
        }
        match Entered::of(e, st) {
            Some(entered) => self.entered_value(entered, e, env, st, d),
            None => self.form_value(e, env, st, d),
        }
    }

    /// The value of a form whose arms or body take the demand. An unfolded recursion nests
    /// these, so none of them holds room for what [`Self::form_value`] computes
    fn entered_value(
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

    fn if_value(
        &mut self,
        c: &'a Expr,
        [a, b]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        let c = self.truth(c, env, st, "an IF condition")?;
        self.conditional_value(
            c,
            |s| s.evaluated(a, env, st, d),
            |s| s.evaluated(b, env, st, d),
        )
    }

    fn primed_value(&mut self, x: &'a Expr, env: &Env<'a>, st: &St, d: Demand) -> R<Evaluated> {
        let next = st.successor()?;
        self.evaluated(x, env, &next, d)
    }

    /// The value of a form that has it whole, before the demand
    fn form_value(&mut self, e: &'a Expr, env: &Env<'a>, st: &St, d: Demand) -> R<Evaluated> {
        let id = Some(e.id());
        let made = match &e.kind {
            ExprKind::Label(_)
            | ExprKind::Let(..)
            | ExprKind::If(..)
            | ExprKind::Case(..)
            | ExprKind::Local(_)
            | ExprKind::Prime(_)
            | ExprKind::Call(..)
            | ExprKind::CallLocal(..)
            | ExprKind::App(..)
            | ExprKind::Builtin(..) => unreachable!("a form Entered names"),
            // an ENABLED's witness holds the variables it primes apart after the state's own
            ExprKind::Fresh(f) => self.assigned(VarId::from_index(f.slot as usize), st, e),
            // sets whose entries their form tells of
            ExprKind::SetEnum(xs) => return self.set_literal(xs, env, st, d, id),
            ExprKind::SetFilter(b, p) => {
                return self
                    .filter_value(b, p, env, st, e)
                    .and_then(|v| self.demanded(Evaluated::new(v, RawEntries::Distinct), d, id));
            }
            ExprKind::SetMap(body, binds) => {
                return self
                    .map(body, binds, env, st, e)
                    .and_then(|v| self.demanded(v.reducible(true), d, id));
            }
            // A literal is a TLC TupleValue, which visits pairs in position order.
            ExprKind::Tuple(xs)
                if let Demand::Injectivity(call) = d
                    && xs.len() <= 16 =>
            {
                return self.tuple_injective(xs, env, st, call);
            }
            ExprKind::RecordSet(fs) if let Demand::Injectivity(call) = d => {
                return self
                    .record_set_injective(fs, env, st, Some(call))
                    .map(Evaluated::from);
            }
            // values
            ExprKind::Lit(literal) => self.literal(literal),
            ExprKind::Const(c) => self.constant(*c),
            ExprKind::EvalError(msg) => self.fail(FaultCause::EvalError, msg.to_string(), id),
            ExprKind::Unsupported(why) => unsupported(why.to_string()),
            ExprKind::Var(v) => self.read_var(*v, st, e),
            ExprKind::Primed(v) => self.read_primed(*v, st, e),
            ExprKind::And(xs) => self.junction(true, xs, env, st),
            ExprKind::Or(xs) => self.junction(false, xs, env, st),
            ExprKind::Not(x) => self.truth(x, env, st, "a negation").map(|v| self.not(v)),
            ExprKind::Implies(a, b) => self.implies(a, b, env, st),
            ExprKind::Equiv(a, b) => self.equivalent(a, b, env, st, id),
            ExprKind::Eq(a, b) => self.equal([a, b], env, st, id),
            ExprKind::Neq(a, b) => self.equal([a, b], env, st, id).map(|v| self.not(v)),
            ExprKind::In(x, s) => self.member_of(x, s, env, st),
            ExprKind::NotIn(x, s) => self.member_of(x, s, env, st).map(|v| self.not(v)),
            ExprKind::Quant(forall, binds, body) => self.quant(*forall, binds, body, env, st, e),
            ExprKind::Choose(b, body) => self.choose(b, body, env, st, e),
            ExprKind::FuncCons(binds, body) => self.func_cons(binds, body, env, st, e),
            ExprKind::Tuple(xs) => self
                .each_value(xs, env, st)
                .and_then(|vs| self.make_seq(vs, id)),
            ExprKind::Record(fs) => self.record(fs, env, st, id),
            ExprKind::Except(f, ups) => self.except(f, ups, env, st, e),
            ExprKind::Field(r, n) => self.field(r, *n, env, st, id),
            ExprKind::FuncSet(d, r) => self.func_set(d, r, id, env, st, false),
            ExprKind::RecordSet(fs) => self.record_set(fs, id, env, st),
            ExprKind::Product(xs) => self.product_set(xs, id, env, st),
            ExprKind::Unchanged(x) => self.unchanged_value(x, env, st),
            ExprKind::SquareAct(a, v) => self.square(a, v, env, st),
            ExprKind::AngleAct(a, v) => self.angle(a, v, env, st),
            ExprKind::Enabled(a) => self.enabled_value(a, env, st),
            ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Compose(..)
            | ExprKind::Temporal(..) => unsupported("an action-level or temporal form as a value"),
        };
        self.demanded(made?.into(), d, id)
    }

    /// `made` with its value as demand `d` asks for it
    fn demanded(&mut self, made: Evaluated, d: Demand, id: Option<ExprId>) -> R<Evaluated> {
        Ok(Evaluated {
            value: self.demand(made.value, d, id)?,
            ..made
        })
    }

    fn application_value(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        let id = Some(e.id());
        match application(self.input, e, Entry::Value)? {
            Application::Kept(v) => self.demanded(CoreVal::Static(v.clone()).into(), d, id),
            Application::Function(f, args) => self.function_entry(f, args, env, st, d, id),
            Application::KeptDomain {
                op,
                owner,
                key,
                body,
            } => self.kept_value((op, owner), (key, body), env, st, d, id),
            Application::Operator(OperatorCall::Global(op, args)) => {
                self.call(&Callable::Global(op), args, env, st, d)
            }
            Application::Operator(OperatorCall::Local(slot, args)) => {
                self.call_local(slot, args, env, st, d)
            }
            Application::Builtin(b, args) => self.builtin_value(b, args, env, st, d, e),
            Application::Walk | Application::Predicate | Application::Value => {
                unsupported("a call with no value entry")
            }
        }
    }

    /// The entry of a recursive function whose domain startup kept
    fn kept_value(
        &mut self,
        owned: (OpId, OpId),
        (key, body): (&'a Expr, &'a Expr),
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let entry = self.kept_entry(owned, key, body, env, st, id)?;
        self.entered(&entry, st, |s, body, env| s.evaluated(body, env, st, d))
    }

    /// `f[args]`: the one entry of a constructor TLC holds unbuilt, or the function applied
    fn function_entry(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        match self.selected_constructor(f, env, st)? {
            Some(c) => {
                let entry = self.entry(c, Entry::Value.function_target(), args, env, st, id)?;
                self.entered(&entry, st, |s, body, env| s.evaluated(body, env, st, d))
            }
            None => {
                let applied = self.applied(f, args, env, st, id)?;
                self.demanded(applied.into(), d, id)
            }
        }
    }

    /// The value of a built-in, with the entries TLC gives a set it combines
    fn builtin_value(
        &mut self,
        b: BuiltinId,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
        e: &'a Expr,
    ) -> R<Evaluated> {
        let id = Some(e.id());
        let made = match (b, args) {
            (BuiltinId::Union | BuiltinId::Intersect | BuiltinId::SetMinus, [x, y]) => {
                self.combine_sets(b, [x, y], env, st, id)
            }
            (BuiltinId::BigUnion, [sets]) => self.union_of(sets, env, st, id),
            _ if let Some(method) = FoldMethod::of(b) => self.fold(method, args, env, st, e.id()),
            (BuiltinId::TlcEval, [operand]) => self.tlc_eval(operand, env, st),
            // TLCGetEval evaluates the key inside EvaluatingValue's exception boundary
            _ if b.facts().replay() == Replay::ReadRegister => self
                .raising(self.raising.caught().source_demoted(), |s| {
                    s.builtin(b, args, env, st, e)
                })
                .map(Evaluated::from),
            _ => self.builtin(b, args, env, st, e).map(Evaluated::from),
        };
        self.demanded(made?, d, id)
    }

    fn each_value(&mut self, xs: &'a [Expr], env: &Env<'a>, st: &St) -> R<Vec<CoreVal>> {
        xs.iter().map(|x| self.value(x, env, st)).collect()
    }

    fn set_literal(
        &mut self,
        xs: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let vs = self.each_value(xs, env, st)?;
        self.members_compared(st, xs, &vs, env, id)?;
        let raw = RawEntries::Listed(vs.as_slice().into());
        let set = self.make_set(vs, id)?;
        self.demanded(Evaluated::new(set, raw).reducible(true), d, id)
    }

    fn tuple_injective(
        &mut self,
        xs: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        call: ExprId,
    ) -> R<Evaluated> {
        let vs = self.each_value(xs, env, st)?;
        self.pairwise_injective(&vs, Some(call))
            .map(Evaluated::from)
    }

    fn literal(&mut self, literal: &Literal) -> R<CoreVal> {
        match literal {
            Literal::Bool(b) => Ok(self.bool(*b)),
            Literal::Int(i) => match i32::try_from(*i) {
                Ok(i) => Ok(CoreVal::Static(self.tree.int(i))),
                Err(_) => Err(DeclineReason::IntegerWidth.into()),
            },
            Literal::Str(n) => Ok(CoreVal::Static(self.string(*n)?)),
        }
    }

    fn constant(&mut self, c: ConstId) -> R<CoreVal> {
        match self.input.startup.cfg.get(c.index()) {
            Some(Ok(v)) => Ok(CoreVal::Static(v.clone())),
            Some(Err(err)) => Err(admission(self.input.program.const_name(c).into(), err)),
            None => unsupported("a constant startup did not compute"),
        }
    }

    fn implies(&mut self, a: &'a Expr, b: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let a = self.truth(a, env, st, "an implication")?;
        let na = self.not(a);
        self.short(false, na, |s| s.truth(b, env, st, "an implication"))
    }

    fn equivalent(
        &mut self,
        a: &'a Expr,
        b: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // TLC evaluates both operands before checking either is a Boolean
        let entries = self.entries;
        let va = self.value(a, env, st)?;
        let vb = self.value(b, env, st)?;
        self.entries = entries;
        let a = self.boolean(va, "an equivalence", Some(a.id()))?;
        let b = self.boolean(vb, "an equivalence", Some(b.id()))?;
        self.eq(a, b, id)
    }

    fn record(
        &mut self,
        fs: &'a [(Name, Expr)],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let vs = fs
            .iter()
            .map(|(n, x)| Ok((*n, self.value(x, env, st)?)))
            .collect::<R<Vec<_>>>()?;
        self.make_record(vs, id)
    }

    fn field(
        &mut self,
        record: &'a Expr,
        name: Name,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let r = self.value(record, env, st)?;
        let k = CoreVal::Static(self.string(name)?);
        self.apply(r, k, id)
    }

    fn angle(&mut self, a: &'a Expr, v: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let a = self.truth(a, env, st, "an action")?;
        self.short(true, a, |s| {
            let same = s.unchanged_value(v, env, st)?;
            Ok(s.not(same))
        })
    }

    fn enabled_value(&mut self, a: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        match st.mode {
            Mode::View if self.input.plan.symmetry.is_some() => {
                unsupported("an ENABLED in a VIEW under SYMMETRY")
            }
            Mode::Next if self.intermediate.is_none() && !self.facts.effects.at(a.id()).any() => {
                self.enabled(a, None, env)
            }
            Mode::State | Mode::View | Mode::Atom | Mode::Edge => self.enabled(a, None, env),
            Mode::Init
            | Mode::Next
            | Mode::Witness
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::WitnessPrime
            | Mode::Post => unsupported("an ENABLED outside a predicate over a stored state"),
        }
    }

    /// `v` as demand `d` asks for it
    fn demand(&mut self, v: CoreVal, d: Demand, id: Option<ExprId>) -> R<CoreVal> {
        match d {
            Demand::Value | Demand::Assignment => Ok(v),
            Demand::Truth(what) => self.boolean(v, what, id),
            Demand::Invariant => self.invariant_boolean(v, id),
            Demand::Injectivity(call) => self.is_injective(v, Some(call)),
        }
    }

    /// The canonical string of a name the program states, ranked as startup interned it
    pub(super) fn string(&self, n: Name) -> R<CanonValue> {
        let name = self.ranked_name(self.input.program.names.text(n))?;
        self.tree
            .str(name)
            .map_err(|d| Halt::from(decline(d, None)))
    }

    /// The name `text` with the rank startup interned it at, which orders record fields
    pub(super) fn ranked_name(&self, text: &str) -> R<warpspec_value::canon::Name> {
        self.tree.names().get(text).ok_or_else(|| {
            Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: format!("the string {text:?} has no rank startup gave it"),
            })
        })
    }

    /// A dominating value with the same evaluation context and primed reads
    pub(super) fn cached_local(
        &mut self,
        frame: FrameId,
        idx: u32,
        st: &St,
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

    fn local(&mut self, slot: LocalSlot, env: &Env<'a>, st: &St, d: Demand) -> R<Evaluated> {
        let Some((b, at)) = lookup(env, slot) else {
            return unsupported("a local name past its frames");
        };
        if let Bound::Val(v) = b {
            return match d {
                Demand::Value | Demand::Assignment => Ok(v),
                Demand::Truth(_) | Demand::Invariant | Demand::Injectivity(_) => {
                    self.demand(v.value, d, None).map(Evaluated::from)
                }
            };
        }
        if let Bound::Lazy(arg) = &b
            && matches!(st.mode, Mode::Init | Mode::Next)
        {
            arg.read(self, st)?;
        }
        let cache_frame = match (d, at.as_ref().and_then(|f| f.id())) {
            _ if self.target == FunctionTarget::KeepLazy => None,
            // the members an assignment walks depend on how the set is written, and
            // untracked analysis frames have no specialization FrameId
            (Demand::Assignment | Demand::Injectivity(_), _) | (_, None) => None,
            (Demand::Value | Demand::Truth(_) | Demand::Invariant, Some(frame)) => Some(frame),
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
                s.no_let_effects(def)?;
                s.unfold(|s| s.evaluated(&def.body, &at, st, d))
            }
            Bound::Let(_) | Bound::Op(_) => unsupported("an operator used as a value"),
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

    /// Declines a LET definition with effects: whether TLC runs them at each use or once is
    /// a matter of how its lazy values cache, which this pass does not follow
    pub(super) fn no_let_effects(&self, def: &'a warpspec_sema::hir::LetDef) -> R<()> {
        if self.facts.effects.at(def.body.id()).any() {
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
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
            Some((Bound::Lazy(..) | Bound::Val(_), _)) => {
                unsupported("a value applied as an operator")
            }
            None => unsupported("a local name past its frames"),
        }
    }

    /// The one value every state gives `v`, where no step changes it
    fn fixed(&self, v: VarId) -> Option<CoreVal> {
        self.fixed.get(&v).cloned().map(CoreVal::Static)
    }

    /// `v` in the second state of a step between two stored states
    fn read_post(&mut self, v: VarId) -> CoreVal {
        self.fixed(v).unwrap_or_else(|| {
            let sort = self.var_sort(v);
            self.bind(CoreExpr::ReadPrime(v), sort)
        })
    }

    fn read_var(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Next if let Some(mid) = &self.intermediate => Ok(mid.primed[v.index()]
                .as_ref()
                .expect("complete intermediate")
                .observe()
                .clone()),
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

    fn read_primed(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
        match st.mode {
            Mode::Next | Mode::Witness | Mode::Step => self.assigned(v, st, e),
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
            Mode::Primed | Mode::WitnessPrime | Mode::Post => {
                unsupported("a doubly primed variable")
            }
            Mode::Init | Mode::State | Mode::View | Mode::Atom => {
                unsupported("a primed variable outside an action")
            }
        }
    }

    /// The value a path gave variable `v`, or TLC's error for one it has not assigned yet
    fn assigned(&mut self, v: VarId, st: &St, e: &Expr) -> R<CoreVal> {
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
            Some(Some(x)) => Ok(x.observe().clone()),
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
    pub(super) fn unfold<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.depth >= MAX_UNFOLD {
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
                let slots = self.arg_slots(&arity, args, env)?;
                return Ok((&l.body, self.push_env(lenv, slots)));
            }
            Callable::Let(def, fenv) => (&def.params, &def.body, fenv.clone()),
        };
        if params.len() != args.len() {
            return unsupported("an operator applied to the wrong number of arguments");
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
            if self.facts.effects.at(a.id()).any() {
                return Err(Halt::Decline(crate::pipeline::admission::Decline::path(
                    TrapReason::Unsupported,
                    DeclineReason::UnsupportedEffect {
                        op: None,
                        why: "an argument with effects, which TLC evaluates at each use".into(),
                    },
                )));
            }
            out.push(Bound::Lazy(LazyArgument::new(a, env, self.loops)));
        }
        Ok(out)
    }

    /// The operator an argument of an operator parameter stands for
    pub(super) fn callable(&mut self, a: &'a Expr, env: &Env<'a>) -> R<Callable<'a>> {
        let slot = match OperatorSource::of(a) {
            Some(OperatorSource::Global(id)) => return Ok(Callable::Global(id)),
            Some(OperatorSource::Lambda(l)) => return Ok(Callable::Lambda(l, env.clone())),
            Some(OperatorSource::Local(s)) => s,
            None => return unsupported("an operator argument that names no operator"),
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
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        self.called(c, args, env, st, |s, body, env| {
            s.evaluated(body, env, st, d)
        })
    }

    /// The body of the operator `c`, the frames outside its own, and whether TLC's conversion
    /// of a literal body leaves a Java method no operator to call
    pub(super) fn method_operand(&self, c: Callable<'a>) -> (&'a Expr, Env<'a>, bool) {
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
    pub(super) fn unchanged_value(&mut self, x: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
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

    fn part_values(&mut self, parts: &[(&'a Expr, Env<'a>)], st: &St) -> R<Vec<CoreVal>> {
        parts
            .iter()
            .map(|(x, env)| self.value(x, env, st))
            .collect()
    }

    /// The parts TLC compares of the tuple `x` stands for, in evaluation order: the members of
    /// each nested tuple, through the names that stand for one, and any other expression whole.
    /// It evaluates none of them
    pub(super) fn tuple_parts(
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
                Some((Bound::Lazy(scoped), _)) => {
                    return self.tuple_parts(scoped.expr, &scoped.env, out);
                }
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
        let search = self.witnesses(act, sub, env)?;
        Ok(self.witness(Seek::Any, search))
    }

    /// What `seek` asks of the witnesses of `search`
    pub(super) fn witness(&mut self, seek: Seek, search: Action) -> CoreVal {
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

    // Booleans and conditionals

    /// `v` as a Boolean invariant: declines known non-booleans and converts dynamic values with
    /// an encoding trap so replay never sees an unclaimed `NotBoolean`
    fn invariant_boolean(&mut self, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match &v {
            CoreVal::Static(_) if static_bool(&v).is_some() => Ok(v),
            CoreVal::Dynamic(_, Sort::Bool) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => {
                Ok(self.convert(v, &Sort::Bool, id))
            }
            CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom) => {
                unsupported("an invariant whose shape varies across states")
            }
            CoreVal::Static(_)
            | CoreVal::Dynamic(
                _,
                Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. },
            ) => unsupported("an invariant that evaluates to a non-boolean value"),
        }
    }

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
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => {
                let label = format!("A non-boolean expression was used as {what}");
                Ok(self.of_kind(v, Sort::Bool, (FaultCause::EvalError, label), id))
            }
            CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom) => {
                unsupported(format!("{what} whose shape varies across states"))
            }
            CoreVal::Dynamic(
                _,
                Sort::Int
                | Sort::Str
                | Sort::Symbol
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
            None => self.bind(CoreExpr::Unary(CoreUnOp::Not, v), Sort::Bool),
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
                self.bind(CoreExpr::Binary(op, a, b), Sort::Bool)
            }
        }
    }

    /// Runs `f` in a scope of its own, as one arm of a conditional
    fn arm(&mut self, f: impl FnOnce(&mut Self) -> R<CoreVal>) -> R<Arm> {
        self.conditional(|s| {
            s.open();
            let r = f(s);
            s.end_arm(r)
        })
    }

    /// Closes the scope of an arm that ended with `r`
    fn end_arm(&mut self, r: R<CoreVal>) -> R<Arm> {
        let r = match r {
            Ok(v) => Ok(v),
            Err(h) => Err(self.closed(h)),
        };
        let stmts = self.close();
        match r {
            Ok(v) => Ok(Arm::Yields(stmts, v)),
            Err(fails) => Ok(Arm::Fails(Failing {
                stmts,
                fails: fails?,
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
        self.join_arms(c, x, y)
    }

    /// The value `IF c` leaves with from arms already walked
    fn join_arms(&mut self, c: CoreVal, x: Arm, y: Arm) -> R<CoreVal> {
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
                if sorts::has_dynamic(&sort) && !self.has_arena() {
                    return unsupported("a conditional whose arms have values of different shapes");
                }
                let shapes: Vec<ShapeId> = [&x, &y]
                    .into_iter()
                    .filter_map(|arm| match arm {
                        Arm::Yields(_, v) => Some(self.shape(v)),
                        Arm::Fails(_) => None,
                    })
                    .collect();
                let shape = self.shapes.join_all(shapes);
                let mut joined = |arm: Arm| match arm {
                    Arm::Yields(stmts, v) => {
                        let (stmts, v) = self.arm_as(stmts, v, &sort);
                        Arm::Yields(stmts, v).block()
                    }
                    failing @ Arm::Fails(_) => failing.block(),
                };
                let (then, els) = (joined(x), joined(y));
                let join = self.temp(sort.clone(), shape);
                self.b.push(Stmt::If {
                    cond: c,
                    join,
                    sort: sort.clone(),
                    then,
                    els,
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
        match (static_bool(&x), static_bool(&y)) {
            (Some(true), _) if sorts::of(&y) == Sort::Bool => return Ok(self.connect(false, c, y)),
            (_, Some(false)) if sorts::of(&x) == Sort::Bool => return Ok(self.connect(true, c, x)),
            (Some(false), _) if sorts::of(&y) == Sort::Bool => {
                let not = self.not(c);
                return Ok(self.connect(true, not, y));
            }
            (_, Some(true)) if sorts::of(&x) == Sort::Bool => {
                let not = self.not(c);
                return Ok(self.connect(false, not, x));
            }
            _ => {}
        }
        let sort = sorts::join(&sorts::of(&x), &sorts::of(&y));
        if sorts::has_dynamic(&sort) && !self.has_arena() {
            return unsupported("a conditional whose arms have values of different shapes");
        }
        // a choice joins both to a wider sort, whose conversions no value fails
        let (x, y) = (self.convert(x, &sort, None), self.convert(y, &sort, None));
        Ok(self.bind(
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
    ) -> R<Evaluated> {
        let Some(((p, x), rest)) = arms.split_first() else {
            return match other {
                Some(o) => self.evaluated(o, env, st, d),
                None => self.fail(
                    FaultCause::EvalError,
                    "Attempted to evaluate a CASE with no conditions true".into(),
                    Some(e.id()),
                ),
            };
        };
        let c = self.truth(p, env, st, "a CASE guard")?;
        self.conditional_value(
            c,
            |s| s.evaluated(x, env, st, d),
            |s| s.case(rest, other, env, st, e, d),
        )
    }

    // equality and membership

    /// A module set can participate in a comparison without being enumerated
    pub(super) fn comparison_value(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Comparison> {
        if module_set(e) {
            self.set_val(e, env, st)?;
            return Ok(Comparison::ModuleSet);
        }
        let value = self.value(e, env, st)?;
        if self.may_be_unlisted(st, e, env, &value) {
            return unsupported("a comparison with an unlisted set");
        }
        Ok(Comparison::Value(value))
    }

    pub(super) fn compare_value(
        &mut self,
        x: CoreVal,
        item: Comparison,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match item {
            Comparison::Value(y) => self.eq(x, y, id),
            Comparison::ModuleSet
                if sorts::of(&x) == Sort::Model
                    && model_member(&x, self.types.typed()) == Some(false) =>
            {
                Ok(self.bool(false))
            }
            Comparison::ModuleSet if matches!(sorts::of(&x), Sort::Dynamic | Sort::Symbol) => {
                unsupported("a module set compared with a value of varying kind")
            }
            Comparison::ModuleSet => self.fail(
                FaultCause::EvalError,
                "Attempted to compare a module set with a non-overridden value".into(),
                id,
            ),
        }
    }

    fn construction(
        &self,
        recursive: bool,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
    ) -> Constructor {
        Constructor::of(
            recursive,
            binds
                .iter()
                .map(|b| self.form(st, &b.set, env).reduces() == Some(true)),
        )
    }

    /// Whether TLC evaluates every entry of `c` under `target` before it reads the key
    pub(super) fn built_before_key(
        &self,
        c: &super::apply::Constructor<'a>,
        target: FunctionTarget,
        st: &St,
    ) -> R<bool> {
        if c.recursive || target == FunctionTarget::KeepLazy {
            return Ok(false);
        }
        let reduces = |b: &Bind| self.form(st, &b.set, &c.env).reduces();
        if c.binds.iter().any(|b| reduces(b) == Some(false)) {
            return Ok(false);
        }
        if c.binds.iter().any(|b| reduces(b).is_none()) {
            return unsupported(
                "an initial predicate applying a function over a set TLC may not list",
            );
        }
        Ok(true)
    }

    /// `f[args]` with every entry of `f` evaluated first
    pub(super) fn applied_built(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let built = self.value(f, env, st)?;
        let key = self.key(args, env, st, id)?.value;
        self.apply(built, key, id)
    }

    /// Whether the values of `a` and `b` are equal
    fn equal(
        &mut self,
        [a, b]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if module_set(b) && !module_set(a) {
            let x = self.value(a, env, st)?;
            let item = self.comparison_value(b, env, st)?;
            return self.compare_value(x, item, id);
        }
        if let Some(bases) = self.power_bases([a, b], env, st) {
            return self.equal_powersets(bases, st, id);
        }
        // TLC evaluates both operands before equality forces a lazy function.
        // forcing happens outside the eager constructor's source wrapper
        let (x, y) = if let Some(c) = self.unbuilt(a, env, st) {
            self.forced_operands(&c, b, env, st, id)?
        } else {
            let x = self.value(a, env, st)?;
            if sorts::of(&x) == Sort::Model
                && model_member(&x, self.types.typed()) == Some(false)
                && let Some(c) = self.unbuilt(b, env, st)
            {
                self.bind_sets(c.binds, &c.env, st, id)?;
                return Ok(self.bool(false));
            }
            (x, self.value(b, env, st)?)
        };
        self.equal_values([a, b], [x, y], env, st, id)
    }

    /// The function constructor `e` stands for, where TLC still holds it unbuilt
    fn unbuilt(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> Option<Lambda<'a>> {
        self.constructor(e, env).filter(|c| {
            !self
                .construction(c.recursive, c.binds, &c.env, st)
                .builds(self.target)
        })
    }

    fn equal_powersets(
        &mut self,
        [x, y]: [(&'a Expr, Env<'a>); 2],
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let x = self.value(x.0, &x.1, st)?;
        let y = self.value(y.0, &y.1, st)?;
        self.compared(&sorts::of(&x), &sorts::of(&y), id, |_| false)?;
        self.eq(x, y, id)
    }

    /// The function `c`, built once the other operand `b` is evaluated, and that operand
    fn forced_operands(
        &mut self,
        c: &Lambda<'a>,
        b: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<(CoreVal, CoreVal)> {
        let sets = self.bind_sets(c.binds, &c.env, st, id)?;
        let y = self.value(b, env, st)?;
        if !sorts::of(&y).is_function() {
            return unsupported("a lazy function compared to a possible non-function");
        }
        let Some(keys) = all_static(&sets) else {
            return unsupported("lazy function equality with varying domains");
        };
        let entry = (TupleWidth::AtLeast, self.raising);
        let x = self.function_entries(c.binds, c.body, &c.env, st, &keys, entry)?;
        Ok((x, y))
    }

    /// Whether `x` and `y`, the values of `a` and `b`, are equal
    fn equal_values(
        &mut self,
        [a, b]: [&'a Expr; 2],
        [x, y]: [CoreVal; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if sorts::of(&y).is_function() && self.func_kind(st, a, env) == FuncKind::Record {
            match self.func_kind(st, b, env).converts_empty_to_record() {
                Some(true) => {}
                converts => match self.empty_function(&y) {
                    Some(false) => {}
                    Some(true) if converts == Some(false) => {
                        return self.fail(
                            FaultCause::EvalError,
                            "Cannot compare a record with an interval function".into(),
                            id,
                        );
                    }
                    _ => {
                        return mixed(
                            id,
                            "record comparison with a possibly empty interval function".into(),
                        );
                    }
                },
            }
        }
        self.compared(&sorts::of(&x), &sorts::of(&y), id, |s| {
            s.may_be_unlisted(st, a, env, &x) || s.may_be_unlisted(st, b, env, &y)
        })?;
        self.eq(x, y, id)
    }

    /// What `SUBSET x` and `SUBSET y` are powersets of. TLC compares two powersets by these
    /// alone, so neither has to be a set
    fn power_bases(
        &mut self,
        sides: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
    ) -> Option<[(&'a Expr, Env<'a>); 2]> {
        let [a, b] = sides.map(|e| self.inspected(e, env, st).power_base());
        Some([a?, b?])
    }

    /// TLC's `a = b`
    pub(super) fn eq(&mut self, a: CoreVal, b: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            let equal = self.op(self.tree.eq(x, y), id)?;
            return Ok(self.bool(equal));
        }
        match self.compares(&a, &b) {
            Compared::Never => return Ok(self.bool(false)),
            // listing the possibilities proves equality can hold, but does not
            // make a tuple's other elements fit the literal's register sort
            Compared::Sometimes => {
                if self.has_arena() && !comparable(&sorts::of(&a), &sorts::of(&b), self.types) {
                    return self.on_arena(ArenaOp::Eq, [a, b], id);
                }
            }
            Compared::Unknown => {
                let (sa, sb) = (sorts::of(&a), sorts::of(&b));
                if let (Some(ca), Some(cb)) = (disjoint_value_class(&sa), disjoint_value_class(&sb))
                    && ca != cb
                {
                    return self.fail(
                        FaultCause::EvalError,
                        format!(
                            "Attempted to check equality of incompatible values ({sa:?} and {sb:?})"
                        ),
                        id,
                    );
                }
                if !comparable(&sa, &sb, self.types) {
                    if self.has_arena() {
                        return self.on_arena(ArenaOp::Eq, [a, b], id);
                    }
                    return mixed(
                        id,
                        format!(
                            "an equality of a {sa:?} with a {sb:?}, which TLC may answer by \
                             receiver"
                        ),
                    );
                }
            }
        }
        if let Some(keys) = self.updated_keys(&a, &b) {
            let mut same = self.bool(true);
            for key in keys {
                let x = self.apply(a.clone(), CoreVal::Static(key.clone()), id)?;
                let y = self.apply(b.clone(), CoreVal::Static(key), id)?;
                let here = self.eq(x, y, id)?;
                same = self.connect(true, same, here);
            }
            return Ok(same);
        }
        Ok(self.bind(CoreExpr::Binary(CoreBinOp::Eq, a, b), Sort::Bool))
    }

    /// The keys to compare the functions `a` and `b` at, where one of them is an update of a
    /// function and both have the same few keys, so the entries it left alone need no copy
    fn updated_keys(&mut self, a: &CoreVal, b: &CoreVal) -> Option<Vec<CanonValue>> {
        let sort = sorts::of(a);
        if sort != sorts::of(b)
            || !matches!(sort, Sort::Function { .. })
            || sorts::has_dynamic(&sort)
            || [a, b].iter().all(|f| self.b.entry(f).is_none())
        {
            return None;
        }
        let keys = self.known_domain(a)?;
        if self.known_domain(b)? != keys {
            return None;
        }
        members(&keys).filter(|keys| keys.len() <= COMPARED_KEYS)
    }

    fn known_domain(&mut self, f: &CoreVal) -> Option<CanonValue> {
        let shape = self.shape(f);
        let keys = self.shapes.builtin(BuiltinId::Domain, &[shape]);
        self.shapes.known(keys).cloned()
    }

    /// The entry of `f` at `key`, a key it has, read past the updates that made it
    fn made_entry(&self, f: &CoreVal, key: &CanonValue) -> Made {
        let sort = sorts::of(f);
        let Sort::Function { range, .. } = &sort else {
            return Made::Entry(f.clone());
        };
        let mut f = f.clone();
        while let Some(entry) = self.b.entry(&f) {
            if entry.key == *key {
                return match sorts::of(&entry.value) == **range {
                    true => Made::Value(entry.value.clone()),
                    false => Made::Entry(f),
                };
            }
            if sorts::of(&entry.base) != sort {
                break;
            }
            f = entry.base.clone();
        }
        Made::Entry(f)
    }

    /// TLC's element-wise equality between a fixed-length tuple `a` and a tuple or sequence `b`,
    /// checking length first and short-circuiting on the first unequal element
    fn tuple_eq(&mut self, a: CoreVal, b: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let len_a = match (&a, sorts::of(&a)) {
            (_, Sort::Tuple(xs)) => xs.len(),
            (CoreVal::Static(c), _) => match c.node() {
                Node::Seq(xs) => xs.len(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Rec(_)
                | Node::Fun(_) => return self.eq(a, b, id),
            },
            _ => return self.eq(a, b, id),
        };
        if let Sort::Tuple(ys) = sorts::of(&b)
            && ys.len() != len_a
        {
            return Ok(self.bool(false));
        }
        let same_len = match sorts::of(&b) {
            Sort::Tuple(_) => self.bool(true),
            Sort::Seq(_) => {
                let lb = self.length(&b, id)?;
                let la = self.int(len_a)?;
                self.eq(lb, la, id)?
            }
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => return self.eq(a, b, id),
        };
        self.short(true, same_len, |s| {
            let mut acc = s.bool(true);
            for i in 1..=len_a {
                acc = s.short(true, acc, |s| {
                    let idx = s.int(i)?;
                    let ea = s.apply(a.clone(), idx.clone(), id)?;
                    let eb = s.apply(b.clone(), idx, id)?;
                    s.eq(ea, eb, id)
                })?;
            }
            Ok(acc)
        })
    }

    /// `x \in set` for an evaluated set
    pub(super) fn contains(&mut self, x: CoreVal, set: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(a), CoreVal::Static(b)) = (&x, &set) {
            let r = ops::mem::<_, OpError>(self.tree, a, b);
            let r = self.op(r, id)?;
            return Ok(self.bool(r));
        }
        if let CoreVal::Static(b) = &set
            && members(b).is_some_and(|m| m.is_empty())
        {
            return Ok(self.bool(false));
        }
        if let Some(held) = self.contains_all(&x, &set) {
            return Ok(self.bool(held));
        }
        let ss = sorts::of(&set);
        if self.has_arena()
            && (ss == Sort::Dynamic
                || matches!(&ss, Sort::Set(e) if !comparable(&sorts::of(&x), e, self.types)))
        {
            return self.on_arena(ArenaOp::In, [x, set], id);
        }
        if !matches!(ss, Sort::Set(_)) {
            return unsupported("membership in a value whose sort is no set");
        }
        if !comparable(&sorts::of(&x), &sorts::elem(&ss), self.types) {
            return mixed(
                id,
                "membership of a value of another sort than the set's members".into(),
            );
        }
        Ok(self.bind(CoreExpr::Binary(CoreBinOp::In, x, set), Sort::Bool))
    }

    pub(super) fn subseteq(&mut self, a: CoreVal, b: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            let r = ops::is_subseteq::<_, OpError>(self.tree, x, y);
            let r = self.op(r, id)?;
            return Ok(self.bool(r));
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        if !matches!(sa, Sort::Set(_) | Sort::Dynamic | Sort::Bottom) {
            return self.fail(
                FaultCause::EvalError,
                "Attempted to evaluate an expression of form S \\subseteq T, but S was not \
                 enumerable."
                    .into(),
                id,
            );
        }
        // TLC finds each member of a set equal to itself; only skip runtime checks when both
        // sides are statically known sets
        if matches!(sa, Sort::Set(_))
            && matches!(sb, Sort::Set(_))
            && (a == b || self.within(&a, &b))
        {
            return Ok(self.bool(true));
        }
        if self.has_arena()
            && (sa == Sort::Dynamic
                || sb == Sort::Dynamic
                || !matches!(sb, Sort::Set(_))
                || !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types))
        {
            return self.on_arena(ArenaOp::SubsetEq, [a, b], id);
        }
        if !matches!(sa, Sort::Set(_))
            || !matches!(sb, Sort::Set(_))
            || !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types)
        {
            return mixed(
                id,
                "a subset test of sets whose members TLC may compare by receiver".into(),
            );
        }
        Ok(self.bind(CoreExpr::Binary(CoreBinOp::SubsetEq, a, b), Sort::Bool))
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
                | CoreBinOp::Bit(_)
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
        Ok(self.bind(CoreExpr::Binary(op, a, b), Sort::Bool))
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
            CoreVal::Static(c) => match c.node() {
                Node::Int(_) => Ok(v),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => self.fail(
                    cause,
                    "A value that is no integer was used as an integer".into(),
                    id,
                ),
            },
            CoreVal::Dynamic(_, Sort::Int) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => {
                let label = "A value that is no integer was used as an integer".to_owned();
                Ok(self.of_kind(v, Sort::Int, (cause, label), id))
            }
            CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom) => {
                unsupported("an arithmetic operand whose shape varies across states")
            }
            CoreVal::Dynamic(
                _,
                Sort::Bool
                | Sort::Str
                | Sort::Symbol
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

    fn empty_function(&mut self, f: &CoreVal) -> Option<bool> {
        let shape = self.shape(f);
        let keys = self.shapes.builtin(BuiltinId::Domain, &[shape]);
        match self.shapes.known(keys)?.node() {
            Node::Set(xs) => Some(xs.is_empty()),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        }
    }

    /// `DOMAIN f`
    pub(super) fn domain(&mut self, f: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let s = match &f {
            CoreVal::Static(c) => {
                let r = ops::domain::<_, OpError>(self.tree, c);
                return self.op(r, id).map(CoreVal::Static);
            }
            CoreVal::Dynamic(_, s) => s.clone(),
        };
        let shape = self.shape(&f);
        let keys = self.shapes.builtin(BuiltinId::Domain, &[shape]);
        if let Some(keys) = self.shapes.known(keys) {
            return Ok(CoreVal::Static(keys.clone()));
        }
        let dom = match &s {
            // a tuple's or record's sort fixes its domain
            Sort::Tuple(xs) => {
                let Ok(n) = i32::try_from(xs.len()) else {
                    return unsupported("a tuple past 32-bit indices");
                };
                let keys = (1..=n).map(|i| self.tree.int(i)).collect();
                return self.op(self.tree.set(keys), id).map(CoreVal::Static);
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
                            .map_err(|d| Halt::from(decline(d, id)))?,
                    );
                }
                return self.op(self.tree.set(keys), id).map(CoreVal::Static);
            }
            Sort::Variants(_) => Sort::Str,
            Sort::Seq(_) => Sort::Int,
            Sort::Function { dom, .. } => (**dom).clone(),
            Sort::Dynamic | Sort::Symbol if self.has_arena() => {
                return self.on_arena(ArenaOp::Domain, [f], id);
            }
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Dynamic => return unsupported("DOMAIN of a value whose sort is no function"),
        };
        Ok(self.bind(
            CoreExpr::Unary(CoreUnOp::Domain, f),
            Sort::Set(Box::new(dom)),
        ))
    }

    /// `f[k]`, TLC's error outside `DOMAIN f`
    pub(super) fn apply(&mut self, f: CoreVal, k: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(g), CoreVal::Static(x)) = (&f, &k) {
            let r = ops::apply::<_, OpError>(self.tree, g, x);
            return self.op(r, id).map(CoreVal::Static);
        }
        let fs = sorts::of(&f);
        if matches!(fs, Sort::Dynamic | Sort::Symbol) {
            return self.whole_apply(f, k, id);
        }
        if !fs.is_function() {
            return unsupported("an application of a value whose sort is no function");
        }
        let k = match varies(&k) {
            false => k,
            true => match self.key_as(&fs, k.clone(), id) {
                Some(k) => k,
                None => return self.whole_apply(f, k, id),
            },
        };
        // a field every form of the record has needs no test
        let shape = self.shape(&f);
        if !matches!(&k, CoreVal::Static(name) if self.shapes.every_row_has(shape, name)) {
            let dom = self.domain(f.clone(), id)?;
            let member = sorts::elem(&sorts::of(&dom));
            if self.has_arena()
                && !matches!((&fs, &k, &dom), (Sort::Function {dom, ..}, CoreVal::Static(_), CoreVal::Static(_)) if **dom == Sort::Symbol)
                && !comparable(&sorts::of(&k), &member, self.types)
            {
                return self.whole_apply(f, k, id);
            }
            self.check_domain(k.clone(), dom, id)?;
        }
        let total = match &k {
            CoreVal::Static(key) => {
                self.shapes.every_row_has(shape, key)
                    || self
                        .known_domain(&f)
                        .and_then(|d| members(&d))
                        .is_some_and(|d| d.contains(key))
            }
            CoreVal::Dynamic(..) => false,
        };
        if let (true, CoreVal::Static(key)) = (total, &k) {
            match self.made_entry(&f, key) {
                Made::Value(v) => return Ok(v),
                Made::Entry(base) if base != f => return self.apply(base, k, id),
                Made::Entry(_) => {}
            }
        }
        let sort = match (&fs, &k) {
            (Sort::Variants(rows), CoreVal::Static(n)) => {
                let Some(name) = static_str(n) else {
                    return unsupported("a variant indexed by a non-string");
                };
                let sort = sorts::join_all(rows.iter().filter_map(|fs| fs.get(&name).cloned()));
                if sort == Sort::Bottom {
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
        if sorts::has_dynamic(&sort) && !self.has_arena() {
            return unsupported("an application whose value has different shapes");
        }
        let entry = CoreExpr::Binary(CoreBinOp::Apply, f, k);
        Ok(match total {
            true => self.bind_total(entry, sort),
            false => self.bind(entry, sort),
        })
    }

    /// The target control extends through constructor bounds but ends before the key
    pub(super) fn with_target<T>(
        &mut self,
        target: FunctionTarget,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        let outer = std::mem::replace(&mut self.target, target);
        let result = f(self);
        self.target = outer;
        result
    }

    /// An unselected constructor still evaluates its bounds in order
    fn discarded(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<()> {
        if let Some(c) = self.constructor(e, env) {
            self.bind_sets(c.binds, &c.env, st, Some(e.id()))?;
        } else {
            self.value(e, env, st)?;
        }
        Ok(())
    }

    /// A literal selection can leave a constructor unbuilt. Only defer its
    /// domain to the consumer when nothing else is evaluated in between
    pub(super) fn selected_constructor(
        &mut self,
        f: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Lambda<'a>>> {
        if let ExprKind::Field(record, name) = &f.kind
            && let Some((row, inner)) = self.unwrap_set_tracked(st, record, env)
            && let ExprKind::Record(fields) = &row.kind
            && let [(field, value)] = fields.as_slice()
            && name == field
        {
            let selected = self.constructor(value, &inner);
            // a shared record can be reused by a later eager read. whether TLC
            // then forces the entries depends on which access populated its cache
            if record.id() != row.id() && selected.as_ref().is_some_and(|c| !c.recursive) {
                return Err(Halt::from(DeclineReason::IdentitySensitive {
                    op: None,
                    expr: Some(record.id()),
                    why: "a shared record selected with a lazy function target".into(),
                }));
            }
            return Ok(selected);
        }
        if let ExprKind::App(container, args) = &f.kind
            && let Some((items, at)) = selection(container, args)
            && at + 1 == items.len()
            && let Some(c) = self.constructor(items[at], env)
            && c.binds.len() == 1
        {
            self.with_target(Entry::Value.function_target(), |s| {
                items[..at].iter().try_for_each(|e| s.discarded(e, env, st))
            })?;
            return Ok(Some(c));
        }
        Ok(self.constructor(f, env))
    }

    /// `f[args]` for a function TLC has built
    fn applied(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some((items, at)) = selection(f, args) {
            return self.with_target(Entry::Value.function_target(), |s| {
                for e in &items[..at] {
                    s.discarded(e, env, st)?;
                }
                let selected = s.value(items[at], env, st)?;
                for e in &items[at + 1..] {
                    s.discarded(e, env, st)?;
                }
                Ok(selected)
            });
        }
        let fv = self.with_target(Entry::Value.function_target(), |s| s.value(f, env, st))?;
        let fs = sorts::of(&fv);
        if !fs.is_function() && !matches!(fs, Sort::Dynamic | Sort::Symbol) {
            return unsupported("an application of a value whose sort is no function");
        }
        let k = self.key(args, env, st, id)?.value;
        if matches!(fs, Sort::Function { .. } | Sort::Dynamic) {
            // An unconverted multi-bound lambda can consume only a prefix.
            // When selection hid the constructor, even its arity is unknown.
            let wide = match &k {
                CoreVal::Static(v) => matches!(v.node(), Node::Seq(xs) if xs.len() > 2),
                CoreVal::Dynamic(_, Sort::Tuple(xs)) => xs.len() > 2,
                CoreVal::Dynamic(_, Sort::Seq(_) | Sort::Dynamic) => true,
                CoreVal::Dynamic(..) => false,
            };
            if wide
                && !self.with_target(Entry::Value.function_target(), |s| {
                    Ok(s.func_kind(st, f, env).is_built()
                        || s.form_scope(st).takes_whole_key(s.input, f, env))
                })?
            {
                return unsupported("a tuple key that may exceed the arity of a lazy function");
            }
        }
        self.apply(fv, k, id)
    }

    /// TLC's error where `key` is not in the evaluated `domain` of a function
    pub(super) fn check_domain(
        &mut self,
        key: CoreVal,
        domain: CoreVal,
        id: Option<ExprId>,
    ) -> R<()> {
        let inside = self.contains(key, domain, id)?;
        self.check_inside(inside, id)
    }

    /// TLC's error where an argument is not `inside` the domain of its function
    pub(super) fn check_inside(&mut self, inside: CoreVal, id: Option<ExprId>) -> R<()> {
        self.check(
            inside,
            FaultCause::EvalError,
            "Attempted to apply a function to an argument not in its domain".into(),
            id,
        )
    }

    /// SelectSeq returns its empty argument before checking the operator
    pub(super) fn select_sequence(
        &mut self,
        seq: &'a Expr,
        test: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let value = self.value(seq, env, st)?;
        // the binding is resolved even if the method never invokes the predicate
        let c = self.callable(test, env)?;
        let (body, outer, literal) = self.method_operand(c);
        // it converts its operand to a tuple, which a string is not, before it asks the length
        let error = "SelectSeq expected a sequence";
        match &value {
            CoreVal::Static(v) => match v.node() {
                Node::Seq([]) => return Ok(value),
                Node::Seq(_) => {}
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Rec(_)
                | Node::Fun(_) => return self.fail(FaultCause::ModuleError, error.into(), id),
            },
            CoreVal::Dynamic(_, Sort::Symbol) => {
                return self.fail(FaultCause::ModuleError, error.into(), id);
            }
            CoreVal::Dynamic(..) => {}
        }
        if literal {
            return unsupported("SelectSeq with a literal instead of an operator");
        }
        if !matches!(
            sorts::of(&value),
            Sort::Seq(_) | Sort::Tuple(_) | Sort::Dynamic
        ) {
            return unsupported("SelectSeq of a value whose sort is no sequence");
        }
        let shape = self.shape(&value);
        let cap = self.shapes.run(shape).1;
        let len = match &value {
            CoreVal::Dynamic(_, Sort::Dynamic) => {
                let site = self.site(FaultCause::ModuleError, error.into(), id);
                let tuple = CoreExpr::Arena {
                    op: ArenaOp::TupleLen,
                    args: vec![value.clone()],
                    site,
                };
                self.bind(tuple, Sort::Int)
            }
            CoreVal::Static(_) | CoreVal::Dynamic(..) => self.length(&value, id)?,
        };
        let limit = self.vector_limit();
        self.sequence_walk(len, cap, id, |s, i, acc| {
            let within = static_int(&i).is_some_and(|i| u64::try_from(i).is_ok_and(|i| i <= limit));
            let x = s.apply(value.clone(), i, id)?;
            let inner = s.push_env(&outer, vec![Bound::value(x.clone())]);
            let keep = s.callback(|s| s.unfold(|s| s.value(body, &inner, st)))?;
            // the module checks the return type after the callback has returned
            let error = (
                FaultCause::ModuleError,
                "SelectSeq expected a Boolean result".into(),
            );
            let keep = match sorts::of(&keep) {
                Sort::Bool => keep,
                Sort::Dynamic if s.has_arena() => s.of_kind(keep, Sort::Bool, error, id),
                Sort::Dynamic | Sort::Bottom => {
                    return unsupported("an unknown SelectSeq predicate result");
                }
                Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. } => return s.fail(error.0, error.1, id),
            };
            s.cond(
                keep,
                |s| {
                    let kept = s.extend(true, acc.clone(), x, id)?;
                    if !within {
                        let len = s.length(&kept, id)?;
                        s.check_vector(len, id)?;
                    }
                    Ok(kept)
                },
                |_| Ok(acc.clone()),
            )
        })
    }

    /// `Len(s)` for a value whose sort is a sequence
    pub(super) fn length(&mut self, s: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let c = match s {
            CoreVal::Static(c) => c,
            CoreVal::Dynamic(_, Sort::Dynamic | Sort::Symbol) => {
                return self.on_arena(ArenaOp::Len, [s.clone()], id);
            }
            CoreVal::Dynamic(..) => {
                return Ok(self.bind(CoreExpr::Unary(CoreUnOp::Len, s.clone()), Sort::Int));
            }
        };
        let n = self.op(ops::len(self.tree, c), id)?;
        match i32::try_from(n) {
            Ok(n) => Ok(CoreVal::Static(self.tree.int(n))),
            Err(_) => unsupported("a length past 32 bits"),
        }
    }

    /// Runs `step` at each position up to `len` in order, unrolled and stopping the run where
    /// more than `cap` are live, or as a loop where no stored form gives a `cap`
    pub(super) fn sequence_walk(
        &mut self,
        len: CoreVal,
        cap: Option<u32>,
        id: Option<ExprId>,
        step: impl Fn(&mut Self, CoreVal, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let Some(cap) = cap else {
            let seed = self.make_seq(vec![], id)?;
            let lo = self.int(1)?;
            let (bound, i) = self.bound(Domain::Interval { lo, hi: len });
            let bounds = vec![bound];
            return self.fold_loop(
                seed,
                FoldSource::Members(IterPlan { bounds }),
                id,
                |s, acc| step(s, i.clone(), acc),
            );
        };
        if cap as usize > super::MAX_UNROLL {
            return unsupported("a sequence walk too large to unroll");
        }
        self.charge(cap as usize)?;
        if (self.range_of(&len).hi).is_none_or(|hi| hi > i64::from(cap)) {
            let max = CoreVal::Static(self.tree.int(cap as i32));
            let fits = self.compare(CoreBinOp::Le, len.clone(), max, id)?;
            self.trap_unless(
                fits,
                TrapReason::Capacity,
                "a sequence longer than its register",
                id,
            )?;
        }
        let mut acc = self.make_seq(vec![], id)?;
        for j in 1..=cap {
            let i = CoreVal::Static(self.tree.int(j as i32));
            let live = self.compare(CoreBinOp::Le, i.clone(), len.clone(), id)?;
            acc = self.cond(live, |s| step(s, i, acc.clone()), |_| Ok(acc.clone()))?;
        }
        Ok(acc)
    }

    /// The argument `args` give a function: the one value, or the tuple of several
    pub(super) fn key(
        &mut self,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let mut vs = Vec::with_capacity(args.len());
        for a in args {
            let v = self.evaluated(a, env, st, Demand::Value)?;
            // an application compares it with keys of its own sort, or on the arena
            let sort = sorts::of(&v.value);
            if !self.settles(&sort, &sort) && self.may_be_unlisted(st, a, env, &v.value) {
                return mixed(id, "a function key TLC may compare by its parts".into());
            }
            if args.len() == 1 {
                return Ok(v);
            }
            vs.push(v.value);
        }
        self.make_seq(vs, id).map(Evaluated::from)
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
        let kind = self.func_kind(st, f, env);
        let domain = if kind.is_built()
            || kind == FuncKind::LazyListed
            || ((matches!(kind, FuncKind::Lazy | FuncKind::NonInterval)
                || self.form_scope(st).takes_whole_key(self.input, f, env))
                && self.constructor(f, env).is_none())
        {
            None
        } else {
            let Some(c) = self.constructor(f, env) else {
                return unsupported("EXCEPT on a possibly unconverted lazy function");
            };
            let [b] = c.binds else {
                return unsupported("EXCEPT on a multi-bound lazy function");
            };
            if self.facts.effects.at(b.set.id()).any() {
                self.require_effects()?;
                return unsupported("repeating an effectful lazy domain for EXCEPT");
            }
            if b.tuple || !c.fresh_at(f, env) {
                return unsupported("EXCEPT without a fresh, repeatable lazy function domain");
            }
            Some(self.set_val(&b.set, &c.env, st)?)
        };
        let mut fv = self.value(f, env, st)?;
        let mut prior_keys = Vec::new();
        for update in ExceptUpdate::walk(f, ups) {
            // TLC evaluates every key of the path before it selects along it
            let mut keys = Vec::with_capacity(update.path.len());
            for el in update.path {
                keys.push(match el {
                    PathEl::Field(n) => CoreVal::Static(self.string(*n)?),
                    PathEl::Idx(ix) => self.key(ix, env, st, id)?.value,
                });
            }
            if let Some(domain) = &domain
                && let Some(key) = keys.first()
            {
                if ups.len() > 1 {
                    let sort = sorts::of(key);
                    if prior_keys
                        .iter()
                        .any(|other| !comparable(&sort, other, self.types))
                    {
                        return unsupported("lazy EXCEPT clauses with incomparable keys");
                    }
                    prior_keys.push(sort);
                }
                let inside = self.member(key.clone(), domain, FuncKind::Unknown, st, id)?;
                fv = self.cond(
                    inside,
                    |s| s.except_at(UpdateBase::InDomain(fv.clone()), update, &keys, env, st, id),
                    |_| Ok(fv.clone()),
                )?;
            } else {
                fv = self.except_at(UpdateBase::Graph(fv), update, &keys, env, st, id)?;
            }
        }
        Ok(fv)
    }

    /// One update of an EXCEPT at the path `keys`: where the path leaves the function's
    /// domain TLC evaluates no new value and keeps the function as it is
    fn except_at(
        &mut self,
        base: UpdateBase,
        clause: ExceptUpdate<'a>,
        keys: &[CoreVal],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let x = clause.value;
        let Some((k, rest)) = keys.split_first() else {
            return unsupported("an EXCEPT with an empty path");
        };
        let (f, graph) = match base {
            UpdateBase::InDomain(f) => (f, None),
            UpdateBase::Graph(f) => {
                let depth = clause.path.len() - keys.len();
                let kind = self.func_kind_at(st, clause, env, depth);
                let Some(kind) = kind
                    .graph_keys()
                    .or_else(|| self.agreed_keys(kind, &f, k))
                    .or_else(|| {
                        (depth == 0
                            && self.exact_tuple_key(&f, k)
                            && self
                                .form_scope(st)
                                .updates_whole_key(self.input, clause, env))
                        .then_some(GraphKeys::Listed)
                    })
                else {
                    return unsupported("EXCEPT on a possibly unconverted lazy function");
                };
                (f, Some(kind))
            }
        };
        let f = if graph == Some(GraphKeys::Mixed)
            && matches!(sorts::of(&f), Sort::Function { .. })
            && sorts::of(k) != Sort::Int
            && self.empty_function(&f).is_none()
        {
            let dom = self.domain(f.clone(), id)?;
            let empty = self.is_empty_set(&dom, id)?;
            self.cond(
                empty,
                |_| {
                    mixed(
                        id,
                        "an EXCEPT whose key's kind depends on the empty function's form".into(),
                    )
                },
                |_| Ok(f.clone()),
            )?
        } else {
            f
        };
        // a tuple, record or interval function has no such key, so this one lists its domain
        let graph = match (graph, sorts::of(&f)) {
            (Some(GraphKeys::Mixed), Sort::Function { dom, .. })
                if matches!(
                    *dom,
                    Sort::Set(_) | Sort::Model | Sort::Bool | Sort::Tuple(_)
                ) && self.empty_function(&f) != Some(true) =>
            {
                Some(GraphKeys::Listed)
            }
            _ => graph,
        };
        // RecordValue.select checks the key before looking for the field.
        // A function with the same string domain compares by value instead.
        let f = if graph == Some(GraphKeys::Record) && sorts::of(k) != Sort::Str {
            let label = "Attempted to access record by a non-string argument";
            if !matches!(k, CoreVal::Dynamic(_, Sort::Symbol | Sort::Dynamic)) {
                return self.fail(FaultCause::EvalError, label.into(), id);
            }
            let string = self.on_arena(ArenaOp::RecordKey, [k.clone()], id)?;
            self.check(string, FaultCause::EvalError, label.into(), id)?;
            // a computed string outside the packed universe is a valid missing field
            self.whole(f, id)
        } else {
            f
        };
        let key = match varies(k) && graph != Some(GraphKeys::Record) {
            true => self.key_as(&sorts::of(&f), k.clone(), id),
            false => None,
        };
        let k = key.as_ref().unwrap_or(k);
        let update = |s: &mut Self, at| {
            let new = if rest.is_empty() {
                let xenv = s.push_env_from(
                    env,
                    vec![Bound::value(at)],
                    Source::PartOf(clause, env.clone()),
                );
                s.value(x, &xenv, st)?
            } else {
                s.except_at(UpdateBase::Graph(at), clause, rest, env, st, id)?
            };
            s.except_one(f.clone(), k.clone(), new, id)
        };
        let Some(f_kind) = graph else {
            let at = self.apply(f.clone(), k.clone(), id)?;
            return update(self, at);
        };
        if matches!(f_kind, GraphKeys::Interval)
            && !matches!(sorts::of(k), Sort::Int | Sort::Dynamic | Sort::Bottom)
        {
            return self.fail(
                FaultCause::EvalError,
                "EXCEPT on a function with integer domain requires an integer key".into(),
                id,
            );
        }
        // no form of an empty function has an integer key, and none fails on one: a record has
        // at least one field
        if f_kind == GraphKeys::Mixed
            && sorts::of(k) == Sort::Int
            && self.empty_function(&f) == Some(true)
        {
            return Ok(f);
        }
        if f_kind == GraphKeys::Mixed {
            let compatible = match sorts::of(&f) {
                Sort::Seq(_) | Sort::Tuple(_) => sorts::of(k) == Sort::Int,
                Sort::Record(_) | Sort::Variants(_) => sorts::of(k) == Sort::Str,
                Sort::Function { dom, .. } => {
                    self.keyed_alike(k, &dom) && self.empty_function(&f) != Some(true)
                }
                Sort::Dynamic => sorts::of(k) == Sort::Int && self.has_arena(),
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Model
                | Sort::Symbol
                | Sort::Set(_) => false,
            };
            if !compatible {
                return mixed(
                    id,
                    "an EXCEPT whose key's kind depends on the function's form".into(),
                );
            }
        }
        if let (CoreVal::Static(g), CoreVal::Static(key)) = (&f, k) {
            match f_kind {
                GraphKeys::Tuple if !matches!(key.node(), Node::Int(_)) => {
                    return mixed(id, "an EXCEPT at a non-integer key of a tuple".into());
                }
                GraphKeys::Listed => {
                    if matches!(g.node(), Node::Seq(xs) if xs.is_empty()) {
                        return Ok(f);
                    }
                    if matches!(key.node(), Node::Model(m) if m.model_type().is_none())
                        && matches!(g.node(), Node::Seq(_) | Node::Rec(_))
                    {
                        return Ok(f);
                    }
                }
                GraphKeys::Mixed | GraphKeys::Tuple | GraphKeys::Interval | GraphKeys::Record => {}
            }
            let old = ops::except_value::<_, OpError>(self.tree, g, key);
            return match self.op(old, id)? {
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
        let has = self.has_key(&f, f_kind, k, id)?;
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
    fn has_key(
        &mut self,
        f: &CoreVal,
        f_kind: GraphKeys,
        k: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let fs = sorts::of(f);
        let ks = sorts::of(k);
        match f_kind {
            GraphKeys::Tuple | GraphKeys::Interval => {
                if ks != Sort::Int {
                    return mixed(
                        id,
                        "an EXCEPT at a non-integer key of a tuple or interval function".into(),
                    );
                }
            }
            GraphKeys::Record if ks != Sort::Str => {
                let dom = self.domain(f.clone(), id)?;
                return self.on_arena(ArenaOp::In, [k.clone(), dom], id);
            }
            GraphKeys::Listed => {
                if ks == Sort::Model
                    && model_member(k, self.types.typed()) == Some(false)
                    && matches!(
                        &fs,
                        Sort::Seq(_) | Sort::Tuple(_) | Sort::Record(_) | Sort::Variants(_)
                    )
                {
                    return Ok(self.bool(false));
                }
                if let Sort::Function { dom, .. } = &fs
                    && ks == Sort::Model
                    && model_member(k, self.types.typed()) == Some(false)
                    && !matches!(
                        **dom,
                        Sort::Model | Sort::Symbol | Sort::Dynamic | Sort::Bottom
                    )
                {
                    return Ok(self.bool(false));
                }
            }
            GraphKeys::Mixed | GraphKeys::Record => {}
        }
        // a tuple or record fails on a key of another kind where a function with the same
        // graph compares it, and the sort does not say which form TLC holds
        let same_kind = match &fs {
            Sort::Function { dom, .. } if self.keyed_alike(k, dom) => true,
            Sort::Function { dom, .. }
                if (matches!(ks, Sort::Tuple(_))
                    || matches!(k, CoreVal::Static(c) if matches!(c.node(), Node::Seq(_))))
                    && matches!(**dom, Sort::Seq(_) | Sort::Tuple(_)) =>
            {
                // compare tuple key against each domain element by length then elements in TLC order
                let dom_set = self.domain(f.clone(), id)?;
                let (bound, elem) = self.bound(Domain::Set(dom_set));
                let body = self.looped(|s| s.block(|s| s.tuple_eq(k.clone(), elem, id)))?;
                let acc = self.b.fresh_temp(Sort::Bool);
                self.b.push(Stmt::quantifier(
                    acc,
                    false,
                    IterPlan {
                        bounds: vec![bound],
                    },
                    body,
                ));
                return Ok(CoreVal::Dynamic(acc, Sort::Bool));
            }
            Sort::Function { .. } | Sort::Dynamic
                if f_kind == GraphKeys::Listed && self.has_arena() =>
            {
                let dom = self.domain(f.clone(), id)?;
                return self.on_arena_or_trap(ArenaOp::In, [k.clone(), dom], id);
            }
            Sort::Dynamic
                if matches!(
                    f_kind,
                    GraphKeys::Tuple | GraphKeys::Interval | GraphKeys::Record
                ) && self.has_arena() =>
            {
                let dom = self.domain(f.clone(), id)?;
                return self.on_arena_or_trap(ArenaOp::In, [k.clone(), dom], id);
            }
            Sort::Dynamic if ks == Sort::Int && self.has_arena() => {
                // a history stored whole has no element sort in its register. Check
                // the handle before using the sequence domain, never a layout hint
                let len = self.on_arena_or_trap(ArenaOp::TupleLen, [f.clone()], id)?;
                let positive = self.compare(CoreBinOp::Ge, k.clone(), self.int(1)?, id)?;
                let within = self.compare(CoreBinOp::Le, k.clone(), len, id)?;
                return Ok(self.connect(true, positive, within));
            }
            Sort::Function { .. } => false,
            Sort::Seq(_) | Sort::Tuple(_) => ks == Sort::Int,
            Sort::Record(_) | Sort::Variants(_) => ks == Sort::Str,
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Dynamic => false,
        };
        if !same_kind {
            return mixed(
                id,
                "an EXCEPT whose key's kind TLC answers by the function's form".into(),
            );
        }
        let dom = self.domain(f.clone(), id)?;
        self.contains(k.clone(), dom, id)
    }

    /// A present scalar tuple of the exact domain sort has the same component tests
    /// in a plain product and in its materialized graph.
    fn exact_tuple_key(&mut self, f: &CoreVal, k: &CoreVal) -> bool {
        let (Sort::Function { dom, .. }, CoreVal::Static(key)) = (sorts::of(f), k) else {
            return false;
        };
        let scalar = |s: &Sort| matches!(s, Sort::Int | Sort::Str | Sort::Bool | Sort::Model);
        (matches!(&*dom, Sort::Tuple(parts) if parts.iter().all(scalar))
            || matches!(&*dom, Sort::Seq(elem) if scalar(elem)))
            && sorts::of(k) == *dom
            && self.keyed_alike(k, &dom)
            && self
                .known_domain(f)
                .is_some_and(|d| matches!(d.node(), Node::Set(xs) if xs.contains(key)))
    }

    /// The key test of a function TLC may hold as a lambda or a graph, where no test of `k`
    /// against its domain can raise, so both answer alike
    fn agreed_keys(&self, kind: FuncKind, f: &CoreVal, k: &CoreVal) -> Option<GraphKeys> {
        if kind == FuncKind::LazyListed {
            return Some(GraphKeys::Listed);
        }
        let ks = sorts::of(k);
        let Sort::Function { dom, .. } = sorts::of(f) else {
            return None;
        };
        (matches!(kind, FuncKind::Lazy | FuncKind::NonInterval)
            && matches!(ks, Sort::Set(_) | Sort::Model | Sort::Bool)
            && self.keyed_alike(k, &dom))
        .then_some(GraphKeys::Mixed)
    }

    /// Whether TLC finds the key `k` among those of sort `dom` by value alone
    fn keyed_alike(&self, k: &CoreVal, dom: &Sort) -> bool {
        comparable(&sorts::of(k), dom, self.types)
    }

    /// `[f EXCEPT ![k] = v]` for a key in the domain, every part evaluated
    fn except_one(&mut self, f: CoreVal, k: CoreVal, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(g), CoreVal::Static(key), CoreVal::Static(nv)) = (&f, &k, &v) {
            let r = ops::except::<_, OpError>(self.tree, g, key, nv);
            return self.op(r, id).map(CoreVal::Static);
        }
        let fs = sorts::of(&f);
        let sort = except_sort(&fs, &k, &sorts::of(&v));
        let known = matches!(k, CoreVal::Static(_));
        let (f, v, sort) = match (sort, &fs) {
            // the entry replaced may take another form while the others keep theirs
            (Some(sort), Sort::Record(fields))
                if known && sorts::has_dynamic(&sorts::join(&fs, &sort)) =>
            {
                let CoreVal::Static(key) = &k else {
                    return unsupported("an EXCEPT of an unknown field");
                };
                let mut parts = Vec::with_capacity(fields.len());
                for name in fields.keys() {
                    let at = self.op(ranked(self.tree, name), id)?;
                    let part = match at == *key {
                        true => v.clone(),
                        false => self.apply(f.clone(), CoreVal::Static(at), id)?,
                    };
                    parts.push((name.clone(), part));
                }
                return Ok(self.bind(CoreExpr::MakeRecord(parts), sort));
            }
            (Some(sort), Sort::Tuple(xs))
                if known && sorts::has_dynamic(&sorts::join(&fs, &sort)) =>
            {
                let mut parts = Vec::with_capacity(xs.len());
                for i in 1..=xs.len() {
                    let at = self.int(i)?;
                    parts.push(match at == k {
                        true => v.clone(),
                        false => self.apply(f.clone(), at, id)?,
                    });
                }
                return Ok(self.bind(CoreExpr::MakeSeq(parts), sort));
            }
            (Some(sort @ (Sort::Seq(_) | Sort::Function { .. })), _)
                if if let Sort::Function { dom, .. } = &fs {
                    self.keyed_alike(&k, dom)
                } else {
                    true
                } =>
            {
                if sorts::has_dynamic(&sort) && !self.has_arena() {
                    return unsupported("an EXCEPT whose new value changes the function's shape");
                }
                let entry = sorts::apply(&sort);
                (
                    self.convert(f, &sort, id),
                    self.convert(v, &entry, id),
                    sort,
                )
            }
            (Some(sort), _)
                if !sorts::has_dynamic(&sort)
                    && !matches!(&fs, Sort::Function { dom, .. } if !self.keyed_alike(&k, dom)) =>
            {
                (f, v, sort)
            }
            (Some(_), _) | (None, Sort::Dynamic | Sort::Variants(_)) if self.has_arena() => {
                return self.on_arena(ArenaOp::Except, [f, k, v], id);
            }
            (Some(_) | None, _) => {
                return unsupported("an EXCEPT whose new value changes the function's shape");
            }
        };
        Ok(self.bind(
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
            return self.op(self.tree.set(cs), id).map(CoreVal::Static);
        }
        if (self.order == super::OperandOrder::OnDemand || vs.len() < 2)
            && self.needs_arena(&vs.iter().collect::<Vec<_>>())
        {
            let vs = vs.into_iter().map(|v| self.whole(v, id)).collect();
            return self.produce(SetSource::Listed(vs), Sort::Dynamic, id);
        }
        let sort = self.member_sort(&vs, id)?;
        self.produce(SetSource::Listed(vs), Sort::Set(Box::new(sort)), id)
    }

    /// A runtime enumeration must admit the same comparisons even if only tested for membership
    pub(super) fn member_sort(&self, vs: &[CoreVal], id: Option<ExprId>) -> R<Sort> {
        let sort = sorts::join_all(vs.iter().map(sorts::of));
        if sorts::has_dynamic(&sort) || !comparable(&sort, &sort, self.types) {
            return mixed(id, "a set of members TLC may compare by receiver".into());
        }
        Ok(sort)
    }

    pub(super) fn make_seq(&mut self, vs: Vec<CoreVal>, id: Option<ExprId>) -> R<CoreVal> {
        if let Some(cs) = all_static(&vs) {
            return self.op(self.tree.seq(cs), id).map(CoreVal::Static);
        }
        let ss: Vec<Sort> = vs.iter().map(sorts::of).collect();
        Ok(self.bind(CoreExpr::MakeSeq(vs), Sort::Tuple(ss)))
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
    pub(super) fn make_function(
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
            return self.op(self.tree.function(graph), id).map(CoreVal::Static);
        }
        match self.op(FunctionParts::new(self.tree, keyed), id)? {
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
                Ok(self.bind(CoreExpr::MakeRecord(fields), sort))
            }
            FunctionParts::Graph(graph) => {
                let dom = sorts::join_all(graph.iter().map(|(key, _)| sorts::of_value(key)));
                let range = sorts::join_all(graph.iter().map(|(_, v)| sorts::of(v)));
                let mut f = self.make_seq(Vec::new(), id)?;
                for (key, v) in graph {
                    let v = match self.has_arena() {
                        true => self.convert(v, &range, id),
                        false => v,
                    };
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
        let statics = self.unrolled(&domains);
        let known = domains.iter().filter_map(static_domain);
        // every domain is evaluated by now, and an empty one leaves no member to test, whatever
        // the others hold
        if known
            .into_iter()
            .any(|s| matches!(s.node(), Node::Set(xs) if xs.is_empty()))
        {
            return Ok(self.bool(forall));
        }
        let Some(statics) = statics else {
            if let ([bind], [Domain::Set(base)]) = (binds, domains.as_slice())
                && let Some(v) = self.static_quantifier(forall, (base, bind, body), env, st, id)?
            {
                return Ok(v);
            }
            return self.quant_loop(forall, (binds, domains), body, env, st, id);
        };
        let mut acc = self.bool(forall);
        for ctx in self.contexts(&statics)? {
            // a tuple bound is taken apart only when its context is reached
            acc = self.short(forall, acc, |s| {
                let benv = s.bind_context(binds, &ctx, env, id)?;
                s.truth(body, &benv, st, "a quantifier's body")
            })?;
            if static_bool(&acc) == Some(!forall) {
                break;
            }
        }
        Ok(acc)
    }

    /// The sets of `domains` where the members of every one are known at compile time and the
    /// quantifier over them is unrolled rather than a loop
    pub(super) fn unrolled(&mut self, domains: &[Domain]) -> Option<Vec<CanonValue>> {
        let sets = static_domains(domains)?;
        let contexts = (sets.iter())
            .map(|s| {
                if let Node::Set(xs) = s.node() {
                    xs.len()
                } else {
                    0
                }
            })
            .fold(1, usize::saturating_mul);
        // a loop holds each member in one form
        let varied = |s: &CanonValue| {
            matches!(
                sorts::elem(&sorts::of_value(s)),
                Sort::Bottom | Sort::Dynamic
            )
        };
        if contexts > self.unroll && !sets.iter().any(varied) {
            return None;
        }
        self.unrolled = self.unrolled.max(contexts);
        Some(sets)
    }

    /// A quantifier over sets known only at run time: a [`Stmt::Fold`] whose body runs per
    /// context until one decides it
    fn quant_loop(
        &mut self,
        forall: bool,
        (binds, domains): (&'a [Bind], Vec<Domain>),
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (plan, members) = self.plan(domains);
        let acc = self.b.fresh_temp(Sort::Bool);
        let body = self.looped(|s| {
            s.block(|s| {
                let benv = s.bind_members(binds, members, env, id)?;
                s.truth(body, &benv, st, "a quantifier's body")
            })
        })?;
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
        if let Some(chosen) = self.uniform_choice(b, body, env, st)? {
            return Ok(CoreVal::Static(chosen));
        }
        // CHOOSE requests normalized enumeration. Unlike direct assignment it
        // forces a lazy product (or its filtered output) before the first test.
        let domain = if let ExprKind::SetFilter(bind, pred) = &b.set.kind
            && !self.facts.effects.at(b.set.id()).any()
            && let Some(rows) = self.product_filter(bind, pred, env, st)?
        {
            self.check_listed(rows.len() as u64, id)?;
            CoreVal::Static(self.op(self.tree.set(rows), id)?)
        } else if let ExprKind::FuncSet(d, r) = &b.set.kind {
            self.func_set(d, r, Some(b.set.id()), env, st, true)?
        } else {
            self.value(&b.set, env, st)?
        };
        let sets = [self.enumerable(domain, id)?];
        let Some(statics) = all_static(&sets) else {
            let [domain] = sets;
            let chosen = if crate::pipeline::analysis::first_member(b, body) {
                domain
            } else {
                // TLC tests the members only up to the first that holds, so a test of the
                // others must do nothing it could show
                self.order_free(false, id, |s| {
                    let filter = (Collect::Filter, TupleWidth::Exact);
                    s.collect_set(filter, (binds, vec![domain]), body, env, st, id)
                })?
            };
            if let CoreVal::Static(c) = &chosen {
                return match members(c).and_then(|xs| xs.into_iter().next()) {
                    Some(x) => Ok(CoreVal::Static(x)),
                    None => self.fail(FaultCause::EvalError, CHOOSE_NONE.into(), id),
                };
            }
            let elem = sorts::elem(&sorts::of(&chosen));
            if elem == Sort::Dynamic {
                let site = self.site(ArenaOp::First.fault_cause(), CHOOSE_NONE.into(), id);
                let first = CoreExpr::Arena {
                    op: ArenaOp::First,
                    args: vec![chosen],
                    site,
                };
                return Ok(self.bind(first, elem));
            }
            let card = self.bind(CoreExpr::Unary(CoreUnOp::Card, chosen.clone()), Sort::Int);
            let zero = CoreVal::Static(self.tree.int(0));
            let found = self.bind(CoreExpr::Binary(CoreBinOp::Gt, card, zero), Sort::Bool);
            self.check(found, FaultCause::EvalError, CHOOSE_NONE.into(), id)?;
            return Ok(self.bind(CoreExpr::First(chosen), elem));
        };
        let mut found = self.bool(false);
        let mut res: Option<CoreVal> = None;
        for ctx in self.contexts(&statics)? {
            let x = CoreVal::Static(ctx[0].clone());
            let before = found.clone();
            found = self.short(false, before.clone(), |s| {
                let benv = s.bind_context(binds, &ctx, env, id)?;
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
        let computed = self.form(st, &b.set, env).reduces() == Some(true);
        self.order_free(computed, Some(e.id()), |s| s.filter(b, p, env, st, e))
    }

    fn map(
        &mut self,
        body: &'a Expr,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<Evaluated> {
        let id = Some(e.id());
        let sets = self.bind_sets(binds, env, st, id)?;
        // TLC adds a member per context to a growing vector before it normalizes them,
        // which -maxSetSize bounds even where the normalized set is small
        let listed = self.listed_contexts(st, binds, &sets, env, id)?;
        let map = (Collect::Map, TupleWidth::Exact);
        let exact = binds
            .iter()
            .all(|b| self.form(st, &b.set, env).lists_canonically());
        let count = exact && listed.is_none_or(|n| n > self.vector_limit());
        let Some(statics) = all_static(&sets) else {
            if count
                && let [domain] = sets.as_slice()
                && !self.facts.effects.at(body.id()).any()
            {
                let first = self.b.sites().len();
                let result = self.collect_set(map, (binds, sets.clone()), body, env, st, id)?;
                if self.b.sites().len() == first {
                    // A total map appends once per input, including duplicates.
                    let n = self.set_count(domain, id)?;
                    self.check_count(n.clone(), id)?;
                    return Ok(Evaluated::new(
                        result,
                        RawEntries::Exact(n, Repeats::Unknown),
                    ));
                }
                self.lists(listed, id)?;
                return Ok(Evaluated::bounded(result, listed));
            }
            self.lists(listed, id)?;
            let result = self.collect_set(map, (binds, sets), body, env, st, id)?;
            return Ok(Evaluated::bounded(result, listed));
        };
        let ctxs = self.contexts(&statics)?;
        if !count {
            self.lists(listed, id)?;
        }
        let mut vs = Vec::with_capacity(ctxs.len());
        for ctx in ctxs {
            let benv = self.bind_context(binds, &ctx, env, id)?;
            vs.push(self.value(body, &benv, st)?);
            // ValueVec grows after evaluating the body, before deduplication.
            self.check_listed(vs.len() as u64, id)?;
        }
        let sort = sorts::join_all(vs.iter().map(sorts::of));
        self.compared(&sort, &sort, id, |s| {
            !s.computed(st, body, &member_frames(binds, env))
        })?;
        Ok(Evaluated::bounded(self.make_set(vs, id)?, listed))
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
        let constructor = self.construction(
            self.facts.recursion.recursive_function(e.id()),
            binds,
            env,
            st,
        );
        let builds = constructor.builds(self.target);
        let width = TupleWidth::of_constructor(builds);
        let raising = if builds {
            self.raising.source_demoted()
        } else {
            self.raising.entry()
        };
        if let [bind] = binds
            && !bind.tuple
            && !self.kept_domains.contains_key(&bind.set.id())
            && let ExprKind::Builtin(BuiltinId::Range, endpoints) = &bind.set.kind
            && let [lo, hi] = endpoints.as_slice()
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
                    let inner =
                        self.push_env(env, vec![Bound::value(CoreVal::Static(self.tree.int(j)))]);
                    xs.push(self.raising(raising, |s| s.value(body, &inner, st))?);
                }
                return self.make_seq(xs, id);
            } else {
                let most = self.range_of(&upper).hi.map_or(SEQ_ROOM, |hi| {
                    u32::try_from(hi.max(0)).map_or(SEQ_ROOM, |hi| hi.min(SEQ_ROOM))
                });
                return self.sequence_walk(upper, Some(most), id, |s, i, acc| {
                    let inner = s.push_env(env, vec![Bound::value(i)]);
                    let x = s.raising(raising, |s| s.value(body, &inner, st))?;
                    s.extend(true, acc, x, id)
                });
            }
        }
        let sets = self.bind_sets(binds, env, st, id)?;
        // The canonical empty graph is a sequence. A multi-argument lambda
        // never is, even after conversion, and EXCEPT still checks its arity.
        if binds.len() > 1
            && !builds
            && binds.iter().zip(&sets).any(|(b, set)| match set {
                CoreVal::Static(s) => matches!(s.node(), Node::Set(xs) if xs.is_empty()),
                CoreVal::Dynamic(..) => {
                    self.form(st, &b.set, env) != SetClass::Lazy(LazyForm::Subset)
                }
            })
        {
            return unsupported("a possibly empty multi-bound lazy function loses its arity");
        }
        let Some(statics) = all_static(&sets) else {
            let ([_], [domain]) = (binds, sets.as_slice()) else {
                return self.merged_cons(binds, sets, body, env, st, (width, e.id()));
            };
            return self.varying_cons(binds, domain.clone(), body, env, st, (width, e.id()));
        };
        self.function_entries(binds, body, env, st, &statics, (width, raising))
    }

    fn function_entries(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        statics: &[CanonValue],
        (width, raising): (TupleWidth, super::Raising),
    ) -> R<CoreVal> {
        let id = Some(body.id());
        let mut keyed: Vec<(CanonValue, CoreVal)> = Vec::new();
        let base = self.entries;
        let mut largest = base;
        for ctx in self.contexts(statics)? {
            let benv = self.raising(raising, |s| s.bind_walked(binds, &ctx, width, env, id))?;
            let key = match <[CanonValue; 1]>::try_from(ctx) {
                Ok([k]) => k,
                // several bounds key the function by the tuple of their members
                Err(ks) => self.op(self.tree.seq(ks), id)?,
            };
            // Sibling keys do not receive one another's results as operands.
            self.entries = base;
            let v = self.raising(raising, |s| s.value(body, &benv, st))?;
            largest.join(self.entries);
            keyed.push((key, v));
        }
        self.entries = largest;
        self.make_function(keyed, id)
    }

    /// The entry `body` of a function whole. TLC may leave the function unbuilt, or build it
    /// later, so an error here stops the run instead ([`super::Raising::Entry`])
    fn built_entry(&mut self, body: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        self.raising(self.raising.entry(), |s| s.value(body, env, st))
    }

    /// `[x \in S |-> e]` over a set known only at run time, unrolled over every key the
    /// stored forms let the set hold, in the order TLC sorts and builds them: the body runs only
    /// at the keys the set holds
    fn varying_cons(
        &mut self,
        binds: &'a [Bind],
        domain: CoreVal,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        (width, at): (TupleWidth, ExprId),
    ) -> R<CoreVal> {
        if self.input.request.target().is_gpu() {
            return unsupported("a GPU target: a function built a key at a time");
        }
        let id = Some(at);
        let shape = self.shape(&domain);
        let elem = self.shapes.elem(shape);
        let member = sorts::elem(&sorts::of(&domain));
        let keys = self
            .shapes
            .list(elem, super::MAX_UNROLL)
            .unwrap_or_default();
        let sort = (keys.iter().map(sorts::of_value)).fold(member, |s, k| sorts::join(&s, &k));
        if keys.is_empty() || !comparable(&sort, &sort, self.types) {
            return self.merged_cons(binds, vec![domain], body, env, st, (width, at));
        }
        self.charge(keys.len())?;
        let keys = self.op(self.tree.set(keys), id)?;
        let keys = self.set_members(&keys, id)?.to_vec();
        let mut present = Vec::with_capacity(keys.len());
        for key in &keys {
            present.push(self.contains(CoreVal::Static(key.clone()), domain.clone(), id)?);
        }
        let mut acc = self.make_seq(Vec::new(), id)?;
        for (key, has) in keys.into_iter().zip(present) {
            let keep = acc.clone();
            acc = self.cond(
                has,
                |s| {
                    let benv = s.raising(s.raising.entry(), |s| {
                        s.bind_walked(binds, std::slice::from_ref(&key), width, env, id)
                    })?;
                    let v = s.built_entry(body, &benv, st)?;
                    s.insert(acc, key, v, &sort)
                },
                |_| Ok(keep),
            )?;
        }
        Ok(acc)
    }

    /// `[x \in S, ... |-> e]` over sets no stored form lists, built whole by one entry for
    /// each context the loop meets. The entries' order does not show: an error in one stops
    /// the run
    fn merged_cons(
        &mut self,
        binds: &'a [Bind],
        sets: Vec<CoreVal>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        (width, at): (TupleWidth, ExprId),
    ) -> R<CoreVal> {
        let id = Some(at);
        if !self.has_arena() {
            return unsupported("a function over a set no stored form lists");
        }
        let (plan, members) = self.plan(sets.into_iter().map(Domain::Set).collect());
        let seed = self.make_seq(Vec::new(), id)?;
        self.fold_loop(seed, FoldSource::Members(plan), id, |s, acc| {
            let inner = s.raising(s.raising.entry(), |s| {
                s.bind_loop(binds, members.clone(), width, env, id)
            })?;
            let v = s.built_entry(body, &inner, st)?;
            let key = match members.as_slice() {
                [k] => k.clone(),
                ks => s.make_seq(ks.to_vec(), id)?,
            };
            s.merged(acc, key, v, id)
        })
    }

    /// `f` with `v` at `key`, whose keys all have the sort `dom`
    fn insert(&mut self, f: CoreVal, key: CanonValue, v: CoreVal, dom: &Sort) -> R<CoreVal> {
        let entry = sorts::function(dom.clone(), sorts::of(&v));
        if self.input.request.target().is_gpu() {
            return unsupported("a GPU target: a function built a key at a time");
        }
        let sort = sorts::join(&sorts::of(&f), &entry);
        let (f, v) = if !sorts::has_dynamic(&sort) {
            (f, v)
        } else if !self.has_arena() {
            return unsupported("a function whose values have different shapes");
        } else if let Sort::Function { range, .. } = &sort {
            (self.convert(f, &sort, None), self.convert(v, range, None))
        } else {
            return self.merged(f, CoreVal::Static(key), v, None);
        };
        Ok(self.bind(
            CoreExpr::Insert {
                base: f,
                key,
                value: v,
            },
            sort,
        ))
    }

    /// For a pointwise constraint on a function, the lexicographically first
    /// solution uses the first admissible range element at every key. Check the
    /// full normalization cost before skipping any rows of the function set.
    fn uniform_choice(
        &mut self,
        bind: &'a Bind,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<CanonValue>> {
        let ExprKind::FuncSet(dom, rng) = &bind.set.kind else {
            return Ok(None);
        };
        let ExprKind::Quant(true, keys, test) = &body.kind else {
            return Ok(None);
        };
        let [key] = keys.as_slice() else {
            return Ok(None);
        };
        // The only free input of this test must be f[k]. In particular the
        // predicate cannot relate different keys, fail on a later value, or
        // observe how often we evaluate it.
        let ExprKind::Eq(lhs, rhs) = &test.kind else {
            return Ok(None);
        };
        let ExprKind::Builtin(BuiltinId::Cardinality, args) = &lhs.kind else {
            return Ok(None);
        };
        let [arg] = args.as_slice() else {
            return Ok(None);
        };
        let ExprKind::App(f, index) = &arg.kind else {
            return Ok(None);
        };
        let [k] = index.as_slice() else {
            return Ok(None);
        };
        if bind.tuple
            || key.tuple
            || !matches!(f.kind, ExprKind::Local(LocalSlot { depth: 1, idx: 0 }))
            || !matches!(k.kind, ExprKind::Local(LocalSlot { depth: 0, idx: 0 }))
            || !matches!(rhs.kind, ExprKind::Lit(Literal::Int(_)))
            || !matches!((&dom.kind, &key.set.kind), (ExprKind::Const(a), ExprKind::Const(b)) if a == b)
            || !self.enumerates_distinct(st, &bind.set, env)
        {
            return Ok(None);
        }
        let ExprKind::Builtin(BuiltinId::Subset, args) = &rng.kind else {
            return Ok(None);
        };
        let [base] = args.as_slice() else {
            return Ok(None);
        };
        if !matches!(base.kind, ExprKind::Const(_)) {
            return Ok(None);
        };
        let id = Some(bind.set.id());
        let CoreVal::Static(domain) = self.value(dom, env, st)? else {
            return unsupported("a pointwise choice with a dynamic domain");
        };
        let keys = self.set_members(&domain, id)?;
        if keys.is_empty() {
            return self.op(self.tree.seq(Vec::new()), id).map(Some);
        }
        let CoreVal::Static(base) = self.value(base, env, st)? else {
            return unsupported("a pointwise choice with a dynamic range");
        };
        let width = self.set_members(&base, id)?.len();
        let count = width
            .checked_mul(keys.len())
            .and_then(|bits| u32::try_from(bits).ok())
            .and_then(|bits| 1u64.checked_shl(bits));
        self.check_listed(count.unwrap_or(u64::MAX), id)?;
        let range = self.static_power(&base, id)?;
        for value in self.set_members(&range, id)? {
            let graph = keys.iter().map(|k| (k.clone(), value.clone())).collect();
            let candidate = self.op(self.tree.function(graph), id)?;
            let at = self.bind_context(
                std::slice::from_ref(bind),
                std::slice::from_ref(&candidate),
                env,
                id,
            )?;
            let holds = self.truth(body, &at, st, "a CHOOSE predicate")?;
            match static_bool(&holds) {
                Some(true) => return Ok(Some(candidate)),
                Some(false) => {}
                None => return unsupported("a dynamic pointwise choice"),
            }
        }
        self.fail(FaultCause::EvalError, CHOOSE_NONE.into(), id)
    }

    /// A set of functions `[d -> r]`, evaluating domain and range once in order
    fn func_set(
        &mut self,
        d: &'a Expr,
        r: &'a Expr,
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
        normalize: bool,
    ) -> R<CoreVal> {
        let dom = self.value(d, env, st)?;
        let rng = self.value(r, env, st)?;
        let dom = self.enumerable(dom, id)?;
        // TLC's `SetOfFcnsValue` yields `{<<>>}` for an empty domain without enumerating `rng`
        if let CoreVal::Static(dc) = &dom
            && matches!(dc.node(), Node::Set(xs) if xs.is_empty())
        {
            let empty_fn = self.op(self.tree.seq(Vec::new()), id)?;
            return self
                .op(self.tree.set(vec![empty_fn]), id)
                .map(CoreVal::Static);
        }
        let rng = self.enumerable(rng, id)?;
        if let (CoreVal::Static(dc), CoreVal::Static(rc)) = (&dom, &rng) {
            let keys = self.set_members(dc, id)?.to_vec();
            if normalize
                && self.form(st, d, env).reduces() == Some(true)
                && self.form(st, r, env).reduces() == Some(true)
            {
                let n = self.set_members(rc, id)?.len() as u64;
                if let Ok(power) = u32::try_from(keys.len())
                    && let Some(count) = n.checked_pow(power)
                {
                    self.check_listed(count, id)?;
                }
            }
            let choices = vec![rc.clone(); keys.len()];
            return self
                .build_static_product(keys, choices, "a set of functions", id)
                .map(CoreVal::Static);
        }
        const FUNC_SET_CASES: usize = 32;
        let ds = match &dom {
            CoreVal::Static(c) => Some(vec![c.clone()]),
            CoreVal::Dynamic(..) => {
                let shape = self.shape(&dom);
                self.shapes.list(shape, FUNC_SET_CASES)
            }
        };
        let rs = match &rng {
            CoreVal::Static(c) => Some(vec![c.clone()]),
            CoreVal::Dynamic(..) => {
                let shape = self.shape(&rng);
                self.shapes.list(shape, FUNC_SET_CASES)
            }
        };
        let Some((ds, rs)) = ds.zip(rs).filter(|(ds, rs)| {
            ds.len()
                .checked_mul(rs.len())
                .is_some_and(|n| n <= FUNC_SET_CASES)
        }) else {
            return unsupported("a set of functions over a set known only at run time");
        };
        let mut pairs = Vec::with_capacity(ds.len() * rs.len());
        for di in &ds {
            for rj in &rs {
                pairs.push((di.clone(), rj.clone()));
            }
        }
        self.func_set_cases(&dom, &rng, &pairs, id)
    }

    /// A set of records `[f1: S1, ...]`, evaluating each field set once in order
    fn record_set(
        &mut self,
        fs: &'a [(warpspec_sema::hir::Name, Expr)],
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let mut raw = Vec::with_capacity(fs.len());
        for (n, x) in fs {
            let name = self.ranked_name(self.input.program.names.text(*n))?;
            raw.push((name, (*n, self.value(x, env, st)?)));
        }
        // TLC evaluates the expressions as written, then checks the product in name order
        let fields = ranked_fields(raw)?;
        let mut names = Vec::with_capacity(fields.len());
        let mut keys = Vec::with_capacity(fields.len());
        let mut vals = Vec::with_capacity(fields.len());
        for (_, (n, value)) in fields.iter() {
            names.push(*n);
            keys.push(self.string(*n)?);
            let v = self.enumerable(value.clone(), id)?;
            // TLC's `SetOfRcdsValue` stops enumerating once a field set is empty
            if let CoreVal::Static(c) = &v
                && matches!(c.node(), Node::Set(xs) if xs.is_empty())
            {
                return self.op(self.tree.set(Vec::new()), id).map(CoreVal::Static);
            }
            vals.push(v);
        }
        if let Some(choices) = all_static(&vals) {
            return self
                .build_static_product(keys, choices, "a set of records", id)
                .map(CoreVal::Static);
        }
        self.dynamic_product(vals, id, move |s, members| {
            let fields = names.iter().copied().zip(members).collect();
            s.make_record(fields, id)
        })
    }

    /// A Cartesian product `S1 \X ... \X Sn`, evaluating each factor once in order
    fn product_set(
        &mut self,
        xs: &'a [Expr],
        id: Option<ExprId>,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let mut keys = Vec::with_capacity(xs.len());
        let mut raw = Vec::with_capacity(xs.len());
        for (i, x) in xs.iter().enumerate() {
            let Ok(i) = i32::try_from(i + 1) else {
                return unsupported("a product of more sets than 32-bit indices");
            };
            keys.push(self.tree.int(i));
            raw.push(self.value(x, env, st)?);
        }
        let mut vals = Vec::with_capacity(raw.len());
        for v in raw {
            let v = self.enumerable(v, id)?;
            // TLC's `SetOfTuplesValue` stops enumerating once a factor is empty
            if let CoreVal::Static(c) = &v
                && matches!(c.node(), Node::Set(xs) if xs.is_empty())
            {
                return self.op(self.tree.set(Vec::new()), id).map(CoreVal::Static);
            }
            vals.push(v);
        }
        if let Some(choices) = all_static(&vals) {
            return self
                .build_static_product(keys, choices, "a product of sets", id)
                .map(CoreVal::Static);
        }
        self.dynamic_product(vals, id, move |s, members| s.make_seq(members, id))
    }

    /// Lists a static function, record or Cartesian product set over `keys` and `choices`
    fn build_static_product(
        &mut self,
        keys: Vec<CanonValue>,
        choices: Vec<CanonValue>,
        what: &'static str,
        id: Option<ExprId>,
    ) -> R<CanonValue> {
        let factors = choices
            .iter()
            .map(|set| self.set_members(set, id))
            .collect::<R<Vec<_>>>()?;
        // listing the product grows a vector by every member it enumerates
        let listed =
            (factors.iter()).try_fold(1u64, |n, xs| n.checked_mul(u64::try_from(xs.len()).ok()?));
        self.lists(listed, id)?;
        let most = match self.phase {
            EffectPhase::Init | EffectPhase::InitCheck => INIT_LISTED,
            EffectPhase::Successor | EffectPhase::State => super::MAX_UNROLL,
        };
        let rows = ops::product_rows(factors, most, what);
        let rows = self.op(rows, id)?;
        let mut out = Vec::with_capacity(rows.len());
        for row in rows {
            let graph = keys.iter().cloned().zip(row).collect();
            out.push(self.op(self.tree.function(graph), id)?);
        }
        self.op(self.tree.set(out), id)
    }

    /// Builds a Cartesian product or record set whose factors include a dynamic set
    fn dynamic_product(
        &mut self,
        vals: Vec<CoreVal>,
        id: Option<ExprId>,
        build: impl FnOnce(&mut Self, Vec<CoreVal>) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let listed = vals
            .iter()
            .try_fold(1u64, |n, v| n.checked_mul(self.most(v).map(u64::from)?));
        self.lists(listed, id)?;
        let (plan, members) = self.plan(vals.into_iter().map(Domain::Set).collect());
        let body = self.looped(|s| {
            s.block(|s| {
                let v = build(s, members)?;
                Ok(match s.needs_arena(&[&v]) {
                    true => s.whole(v, id),
                    false => v,
                })
            })
        })?;
        let elem = match &body.end {
            End::Yield(v) if varies(v) => Sort::Dynamic,
            End::Yield(v) => self.member_sort(std::slice::from_ref(v), id)?,
            End::If { .. } | End::Raise(_) => {
                return unsupported("a product set without a returning body");
            }
        };
        self.produce(
            SetSource::Comprehension {
                kind: Collect::Map,
                plan,
                body,
            },
            sorts::set(elem),
            id,
        )
    }

    /// Case-splits `[dom -> rng]` over the finite sets inferred for its dynamic operand(s),
    /// trapping if a run-time value lies outside the inferred shape
    fn func_set_cases(
        &mut self,
        dom: &CoreVal,
        rng: &CoreVal,
        pairs: &[(CanonValue, CanonValue)],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some(((di, rj), rest)) = pairs.split_first() else {
            let site = self.trap(
                TrapReason::OutsideUniverse,
                "a function set operand lies outside its inferred shape".into(),
                id,
            );
            return Err(Halt::Fails(Fails::Raise(site)));
        };
        let hit = match (dom, rng) {
            (CoreVal::Dynamic(..), CoreVal::Static(_)) => {
                self.eq(dom.clone(), CoreVal::Static(di.clone()), id)?
            }
            (CoreVal::Static(_), CoreVal::Dynamic(..)) => {
                self.eq(rng.clone(), CoreVal::Static(rj.clone()), id)?
            }
            (CoreVal::Dynamic(..), CoreVal::Dynamic(..)) => {
                let d_ok = self.eq(dom.clone(), CoreVal::Static(di.clone()), id)?;
                self.short(true, d_ok, |s| {
                    s.eq(rng.clone(), CoreVal::Static(rj.clone()), id)
                })?
            }
            (CoreVal::Static(_), CoreVal::Static(_)) => self.bool(true),
        };
        self.cond(
            hit,
            |s| {
                let keys = s.set_members(di, id)?.to_vec();
                let choices = vec![rj.clone(); keys.len()];
                s.build_static_product(keys, choices, "a set of functions", id)
                    .map(CoreVal::Static)
            },
            |s| s.func_set_cases(dom, rng, rest, id),
        )
    }
}

/// The record field `name` as the key it is
fn ranked(tree: &Tree, name: &str) -> Result<CanonValue, OpError> {
    match tree.names().get(name) {
        Some(name) => Ok(tree.str(name)?),
        None => Err(Decline::NameOrder(format!("the field {name:?} has no rank")).into()),
    }
}

/// Values TLC may compare only by their Java class
pub(super) fn mixed<T>(expr: Option<ExprId>, why: String) -> R<T> {
    Err(Halt::Decline(crate::pipeline::admission::Decline::path(
        TrapReason::MixedKinds,
        DeclineReason::IdentitySensitive {
            op: None,
            expr,
            why,
        },
    )))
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
        | Sort::Symbol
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

/// Disjoint TLC value classes whose equality always raises `EvalError` regardless of receiver
/// order (excluding `Model`, `Dynamic`, and `Bottom`)
fn disjoint_value_class(s: &Sort) -> Option<u8> {
    match s {
        Sort::Bool => Some(0),
        Sort::Int => Some(1),
        Sort::Str => Some(2),
        Sort::Set(_) => Some(3),
        Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. } => Some(4),
        Sort::Bottom | Sort::Symbol | Sort::Model | Sort::Dynamic => None,
    }
}

/// Whether TLC compares values of sorts `a` and `b` by value alone, with no error a receiver
/// could raise: only where both have one shape, and model values are compared only with model
/// values and only when no two can have types of their own (`A_1` and `B_1`), which fail to compare
pub(super) fn comparable(a: &Sort, b: &Sort, types: ModelTypes) -> bool {
    let j = sorts::join(a, b);
    !sorts::has_dynamic(&j) && !(types.clash() && contains_model(&j))
}

pub(super) enum Comparison {
    ModuleSet,
    Value(CoreVal),
}

fn module_set(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Builtin(
            BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings | BuiltinId::Seq,
            _
        )
    )
}

/// The elements and selected index of a literal tuple or record projection
fn selection<'a>(f: &'a Expr, args: &[Expr]) -> Option<(Vec<&'a Expr>, usize)> {
    let [arg] = args else { return None };
    match (&f.kind, &arg.kind) {
        (ExprKind::Tuple(items), ExprKind::Lit(Literal::Int(i))) => {
            let at = usize::try_from(*i).ok()?.checked_sub(1)?;
            (at < items.len()).then(|| (items.iter().collect(), at))
        }
        (ExprKind::Record(fields), ExprKind::Lit(Literal::Str(name))) => {
            let at = fields.iter().position(|(field, _)| field == name)?;
            Some((fields.iter().map(|(_, value)| value).collect(), at))
        }
        _ => None,
    }
}

/// Whether a sort holds model values anywhere
pub(super) fn contains_model(s: &Sort) -> bool {
    match s {
        Sort::Symbol | Sort::Model | Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str => false,
        Sort::Set(e) | Sort::Seq(e) => contains_model(e),
        Sort::Tuple(xs) => xs.iter().any(contains_model),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(contains_model)),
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

/// The set `domain` is when its members are known at compile time
fn static_domain(domain: &Domain) -> Option<CanonValue> {
    match domain {
        Domain::Set(CoreVal::Static(set)) => Some(set.clone()),
        Domain::Set(CoreVal::Dynamic(..)) | Domain::Interval { .. } => None,
    }
}

/// The sets of `domains` when the members of every one are known at compile time
pub(super) fn static_domains(domains: &[Domain]) -> Option<Vec<CanonValue>> {
    domains.iter().map(static_domain).collect()
}
