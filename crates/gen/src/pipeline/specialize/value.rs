//! Value expressions, specialized to a [`CoreVal`] without branching an action
//!
//! A condition known only at run time evaluates each arm it guards as a block of its own
//! ([`Spec::cond`]): the arm's checks and effects run only where TLC evaluates that arm, its
//! bindings stay inside it, and the value it yields reaches the rest of the walk only through
//! the one join temporary its [`Stmt::If`](crate::pipeline::core_ir::Stmt::If) defines.
//! An arm that certainly fails yields nothing, and a walk whose every arm fails hands back the regions that raise ([`Halt::Fails`]).
//! `/\`, `\/`, `=>`, quantifiers and CHOOSE short-circuit the same way, as TLC does.
//!
//! A Boolean demand ([`Demand::Truth`]) is pushed into the arms of IF, CASE and LET and
//! through labels and definitions, so an arm that yields no Boolean raises where TLC does,
//! not at the join, which would fail to give the arms one sort

#![deny(clippy::wildcard_enum_match_arm)]

mod access;
mod branch;
mod build;
mod compare;
mod names;
mod quantify;
mod update;

use crate::pipeline::DeclineRule;
use names::Entered;
use warpspec_abi::FaultCause;
use warpspec_sema::builtin::Replay;
use warpspec_sema::hir::{BuiltinId, ConstId, Expr, ExprId, ExprKind, Literal, Name, OpId, VarId};
use warpspec_value::canon::CanonValue;

use super::entries::{Evaluated, RawEntries};
use super::env::Env;
use super::{Halt, R, Spec, St, admission, decline, sorts, unsupported};
use crate::pipeline::analysis::FoldMethod;
use crate::pipeline::core_ir::{CoreVal, Sort};
use crate::pipeline::types::DeclineReason;

pub(super) use access::SEQ_ROOM;
pub(super) use build::{all_static, static_domain, static_domains};
pub(super) use compare::{comparable, contains_model, mixed};
pub(super) use quantify::INIT_LISTED;

/// What a function has at a key
enum Made {
    Value(CoreVal),
    /// The entry of this function there
    Entry(CoreVal),
}

/// What a walk wants of the value it computes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Demand {
    /// The value as it is
    Value,
    /// A set TLC lists as soon as it has it, as the domain of a quantifier
    Listed,
    /// A set whose canonical members must preserve the assignment stream
    Assignment,
    /// A Boolean, TLC's error for any other value, named as the use the text says
    Truth(&'static str),
    /// IsInjective distinguishes a record set from its enumerated value.
    Injectivity(ExprId),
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
<<<<<<< HEAD
            (Self::Value | Self::Truth(_), Self::Value) => true,
||||||| 3e86a7b80
            (Self::Value | Self::Truth(_) | Self::Invariant, Self::Value) => true,
=======
            (
                Self::Value | Self::Listed | Self::Truth(_) | Self::Invariant,
                Self::Value | Self::Listed,
            ) => true,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            // once proven boolean on every reachable path, caller diagnostic text cannot fire
<<<<<<< HEAD
            (Self::Value | Self::Truth(_), Self::Truth(_)) => {
                self == needed || sorts::of(val) == Sort::Bool
            }
||||||| 3e86a7b80
            (Self::Value | Self::Truth(_) | Self::Invariant, Self::Truth(_) | Self::Invariant) => {
                self == needed || sorts::of(val) == Sort::Bool
            }
=======
            (
                Self::Value | Self::Listed | Self::Truth(_) | Self::Invariant,
                Self::Truth(_) | Self::Invariant,
            ) => self == needed || sorts::of(val) == Sort::Bool,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
    }
}

impl<'a> Spec<'a> {
    /// Specializes the value of `e` in `env`, reading the state as `st` says
    pub(super) fn value(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<CoreVal> {
        self.value_by(e, env, st, Demand::Value)
    }

    /// Specializes `e` as a Boolean, TLC's error where it is not one, naming the use `what`
    pub(super) fn truth(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        what: &'static str,
    ) -> R<CoreVal> {
        // no set a test builds outlives it
        let entries = self.entries;
        let v = self.value_by(e, env, st, Demand::Truth(what));
        self.entries = entries;
        v
    }

<<<<<<< HEAD
||||||| 3e86a7b80
    /// Specializes an invariant body as a Boolean, declining or trapping non-boolean values
    /// because the compiled invariant error bit cannot claim `NotBoolean` during replay
    pub(super) fn invariant_truth(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let entries = self.entries;
        let v = self.value_by(e, env, st, Demand::Invariant);
        self.entries = entries;
        v
    }

=======
    /// Specializes an invariant body as a Boolean, declining or trapping non-boolean values
    /// because the compiled invariant error bit cannot claim `NotBoolean` during replay
    pub(super) fn invariant_truth(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<CoreVal> {
        let entries = self.entries;
        let v = self.value_by(e, env, st, Demand::Invariant);
        self.entries = entries;
        v
    }

>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    pub(super) fn value_by(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        d: Demand,
    ) -> R<CoreVal> {
        Ok(self.evaluated(e, env, st, d)?.value)
    }

    pub(super) fn evaluated(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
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
            return unsupported(
                DeclineRule::LazyValue,
                "a lazy set that may repeat members inside an assignment value",
            );
        }
        match Entered::of(e, st) {
            Some(entered) => self.entered_value(entered, e, env, st, d),
            None => self.form_value(e, env, st, d),
        }
    }

    /// The value of a form that has it whole, before the demand
    fn form_value(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>, d: Demand) -> R<Evaluated> {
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
                    .filter_value((b, p), env, st, e, d)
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
            ExprKind::Unsupported(why) => {
                unsupported(DeclineRule::UnsupportedSyntax, why.to_string())
            }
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
            ExprKind::Field(r, n) => match self.input.setting(e) {
                Some(setting) => self.setting(setting, id),
                None => self.field(r, *n, env, st, id),
            },
            ExprKind::FuncSet(d, r) => self.func_set(d, r, id, env, st, false),
            ExprKind::RecordSet(fs) => self.record_set(fs, id, env, st),
            ExprKind::Product(xs) => self.product_set(xs, id, env, st),
            ExprKind::Unchanged(x) => self.unchanged_value(x, env, st),
            ExprKind::SquareAct(a, v) => self.square(a, v, env, st),
            ExprKind::AngleAct(a, v) => self.angle(a, v, env, st),
            ExprKind::Enabled(a) => self.enabled_value(a, env, st),
            ExprKind::Compose(a, b) => self.composed_value(a, b, env, st),
            ExprKind::Lambda(_) | ExprKind::OpRef(_) | ExprKind::Temporal(..) => unsupported(
                DeclineRule::UnsupportedActionEntry,
                "an action-level or temporal form as a value",
            ),
        };
        self.demanded(made?.into(), d, id)
    }

    /// `made` with its value as demand `d` asks for it
    pub(super) fn demanded(
        &mut self,
        made: Evaluated,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        Ok(Evaluated {
            value: self.demand(made.value, d, id)?,
            ..made
        })
    }

    /// The entry of a recursive function whose domain startup kept
    fn kept_value(
        &mut self,
        owned: (OpId, OpId),
        (key, body): (&'a Expr, &'a Expr),
        env: &Env<'a>,
        st: &St<'a>,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let entry = self.kept_entry(owned, key, body, env, st, id)?;
        self.entered(&entry, st, |s, body, env| s.evaluated(body, env, st, d))
    }

    /// The value of a built-in, with the entries TLC gives a set it combines
    fn builtin_value(
        &mut self,
        b: BuiltinId,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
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

    pub(super) fn each_value(
        &mut self,
        xs: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Vec<CoreVal>> {
        xs.iter().map(|x| self.value(x, env, st)).collect()
    }

    fn tuple_injective(
        &mut self,
        xs: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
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
            None => unsupported(
                DeclineRule::RuntimeOperand,
                "a constant startup did not compute",
            ),
        }
    }

    fn angle(&mut self, a: &'a Expr, v: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<CoreVal> {
        let a = self.truth(a, env, st, "an action")?;
        self.short(true, a, |s| {
            let same = s.unchanged_value(v, env, st)?;
            Ok(s.not(same))
        })
    }

    /// `v` as demand `d` asks for it
    fn demand(&mut self, v: CoreVal, d: Demand, id: Option<ExprId>) -> R<CoreVal> {
        match d {
            Demand::Value | Demand::Listed | Demand::Assignment => Ok(v),
            Demand::Truth(what) => self.boolean(v, what, id),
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

    /// The string `text`, ranked after startup's strings where it is none of them, as TLC ranks
    /// one it makes while it searches
    pub(super) fn made_string(&self, text: &str) -> R<CanonValue> {
        self.tree
            .str(self.tree.names().name(text))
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
}
