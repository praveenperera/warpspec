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
mod merge;
mod names;
mod quantify;
mod update;

use crate::pipeline::DeclineRule;
use names::Entered;
pub(super) use names::operator;
use warpspec_abi::FaultCause;
use warpspec_sema::builtin::Replay;
use warpspec_sema::hir::{BuiltinId, ConstId, Expr, ExprId, ExprKind, Literal, Name, OpId, VarId};
use warpspec_value::canon::{CanonValue, Held};

use super::entries::{Evaluated, RawEntries};
use super::env::Env;
use super::sets::Asked;
use super::{Halt, R, Spec, St, admission, decline, sorts, static_bool, unsupported};
use crate::pipeline::analysis::FoldMethod;
use crate::pipeline::core_ir::{CoreVal, Sort};
use crate::pipeline::types::DeclineReason;

pub(super) use access::SEQ_ROOM;
pub(super) use build::{Factored, all_static, static_domains};
pub(super) use compare::{comparable, contains_model, mixed};
pub(super) use names::Constant;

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
    /// Only evaluated for its errors and effects; any lazy set it constructs is never listed
    /// or inspected (e.g. a discarded range of `[{} -> R]`, a factor after `{}` in `{} \X R`,
    /// an element of `Len(<<...>>)`, or a syntactic set passed to `DOMAIN`)
    Evaluated,
    /// A set TLC lists as soon as it has it, which fails where it kept the set lazily for an
    /// operand that is no set
    Listed,
    /// A set TLC opens to list but may take no member of, as `\cup` does with its right operand
    /// while the left one has members. An operand that is no set fails as it is opened
    Opened,
    /// A set TLC lists whole before it looks at any member, to compare, count or sort it
    Normalized,
    /// A value of a state TLC fingerprints, which lists every set in it
    Fingerprinted,
    /// A set TLC lists whole into an enumeration it leaves as listed, as `TLCEval` does of one
    /// that reads the state or a bound name
    Converted,
    /// A set TLC lists whole to sort it, as it does before it takes the first member of a bound
    /// name's domain, which fails for any other value
    Sorted,
    /// A set compared against another set of possibly the same structural lazy class
    /// (`FuncSet`, `RecordSet`, `Product`, `Subset`): TLC calls `isEmpty()` on all non-`SUBSET`
    /// lazy sets (failing on non-set operands), while `SubsetValue.isEmpty()` does not inspect
    /// its base
    SameKind,
    /// A set whose canonical members must preserve the assignment stream
    Assignment,
    /// A Boolean, TLC's error for any other value, named as the use the text says
    Truth(&'static str),
    /// IsInjective distinguishes a record set from its enumerated value.
    Injectivity(ExprId, Held),
}

impl Demand {
    /// Whether TLC lists the set as soon as it has it
    pub(super) fn lists(self) -> bool {
        match self {
            Self::Listed
            | Self::Opened
            | Self::Normalized
            | Self::Fingerprinted
            | Self::Converted
            | Self::Sorted
            | Self::Assignment => true,
            Self::Value
            | Self::Evaluated
            | Self::SameKind
            | Self::Truth(_)
            | Self::Injectivity(..) => false,
        }
    }

    /// Whether TLC fails on a value that is no set, which a comparison may take
    pub(super) fn needs_set(self) -> bool {
        match self {
            Self::Listed | Self::Opened | Self::Sorted | Self::Assignment => true,
            Self::Normalized
            | Self::Fingerprinted
            | Self::Converted
            | Self::SameKind
            | Self::Value
            | Self::Evaluated
            | Self::Truth(_)
            | Self::Injectivity(..) => false,
        }
    }

    /// Whether TLC lists the set to its end whatever its members are
    pub(super) fn lists_whole(self) -> bool {
        match self {
            Self::Normalized | Self::Fingerprinted | Self::Converted | Self::Sorted => true,
            Self::Value
            | Self::Evaluated
            | Self::Listed
            | Self::Opened
            | Self::SameKind
            | Self::Assignment
            | Self::Truth(_)
            | Self::Injectivity(..) => false,
        }
    }

    /// Whether TLC sorts the set as it has it
    pub(super) fn sorts(self) -> bool {
        match self {
            Self::Normalized | Self::Fingerprinted | Self::Sorted => true,
            Self::Value
            | Self::Evaluated
            | Self::Listed
            | Self::Opened
            | Self::Converted
            | Self::SameKind
            | Self::Assignment
            | Self::Truth(_)
            | Self::Injectivity(..) => false,
        }
    }

    /// Whether TLC immediately lists or tests emptiness of a non-`SUBSET` lazy set
    pub(super) fn tests_empty(self) -> bool {
        match self {
            Self::Listed
            | Self::Opened
            | Self::Normalized
            | Self::Fingerprinted
            | Self::Converted
            | Self::Sorted
            | Self::SameKind
            | Self::Assignment => true,
            Self::Value | Self::Evaluated | Self::Truth(_) | Self::Injectivity(..) => false,
        }
    }

    /// What the domain of a function is asked for. TLC lists it as it converts the function, which
    /// it does to compare it with any value, and holds it as it is until then. A function that is
    /// wanted for its truth fails either way. A later conjunct may still reject the state an
    /// assignment makes
    pub(super) fn of_domain(self) -> Self {
        match self {
            Self::Listed
            | Self::Opened
            | Self::Normalized
            | Self::Fingerprinted
            | Self::Converted
            | Self::Sorted
            | Self::SameKind
            | Self::Truth(_) => Self::Listed,
            Self::Value | Self::Evaluated | Self::Assignment | Self::Injectivity(..) => Self::Value,
        }
    }

    /// Whether every use that asks for this gets one value on a path. The members an assignment
    /// walks depend on how the set is written, and what is only evaluated has no value
    pub(super) fn has_one_value(self) -> bool {
        match self {
            Self::Value
            | Self::Listed
            | Self::Opened
            | Self::Normalized
            | Self::Fingerprinted
            | Self::Converted
            | Self::Sorted
            | Self::SameKind
            | Self::Truth(_) => true,
            Self::Evaluated | Self::Assignment | Self::Injectivity(..) => false,
        }
    }

    /// Whether `v`, a value without parts, answers this as it answers any other use
    pub(super) fn takes_scalar(self, v: &CoreVal) -> bool {
        match self {
            Self::Value
            | Self::Normalized
            | Self::Fingerprinted
            | Self::Converted
            | Self::SameKind => true,
            // the error for a value of another kind names where it is computed
            Self::Truth(_) => static_bool(v).is_some(),
            Self::Evaluated
            | Self::Listed
            | Self::Opened
            | Self::Sorted
            | Self::Assignment
            | Self::Injectivity(..) => false,
        }
    }

    /// Whether the result is discarded after checking evaluation errors and effects
    pub(super) fn is_evaluated(self) -> bool {
        matches!(self, Self::Evaluated)
    }

    /// What an operand TLC lists only to list the set made of it is asked for. A set TLC computes
    /// needs the members of its operands even where nothing asks for its own
    pub(super) fn of_operand(self) -> Self {
        match self {
            Self::Listed | Self::Opened | Self::Assignment => Self::Listed,
            Self::Normalized | Self::Fingerprinted => Self::Normalized,
            Self::Converted => Self::Converted,
            Self::Sorted => Self::Sorted,
            Self::SameKind => Self::SameKind,
            Self::Value | Self::Evaluated | Self::Truth(_) | Self::Injectivity(..) => Self::Value,
        }
    }

    /// What a set TLC walks as it holds it, and never sorts, is asked for where it lists the set
    /// made of it: the base of a filter, the domain of a set of functions
    pub(super) fn of_walked(self) -> Self {
        match self {
            Self::Listed
            | Self::Opened
            | Self::Normalized
            | Self::Fingerprinted
            | Self::Converted
            | Self::Sorted
            | Self::Assignment => Self::Listed,
            Self::SameKind => Self::SameKind,
            Self::Value | Self::Evaluated | Self::Truth(_) | Self::Injectivity(..) => Self::Value,
        }
    }

    /// What the operands of a `\cup` are asked for where it is asked for `self`. Only once the
    /// left one runs out does TLC take a member of the right one, `left_empty` where it has none
    pub(super) fn of_union(self, left_empty: Option<bool>) -> Self {
        match self {
            Self::Opened => Self::Opened,
            Self::Listed | Self::SameKind | Self::Assignment => match left_empty {
                None | Some(true) => self.of_operand(),
                Some(false) => Self::Opened,
            },
            Self::Normalized
            | Self::Fingerprinted
            | Self::Converted
            | Self::Sorted
            | Self::Value
            | Self::Evaluated
            | Self::Truth(_)
            | Self::Injectivity(..) => self.of_operand(),
        }
    }

    /// What a part of a tuple, a record or a set is asked for
    pub(super) fn of_part(self) -> Self {
        match self {
            Self::Fingerprinted => Self::Fingerprinted,
            Self::Value
            | Self::Evaluated
            | Self::Listed
            | Self::Opened
            | Self::Normalized
            | Self::Converted
            | Self::Sorted
            | Self::SameKind
            | Self::Assignment
            | Self::Truth(_)
            | Self::Injectivity(..) => Self::Value,
        }
    }

    /// What a set that tests the members it lists is asked for. Opening it tests none
    pub(super) fn of_tested(self) -> Self {
        match self {
            Self::Opened => Self::Value,
            Self::Value
            | Self::Evaluated
            | Self::Listed
            | Self::Normalized
            | Self::Fingerprinted
            | Self::Converted
            | Self::Sorted
            | Self::SameKind
            | Self::Assignment
            | Self::Truth(_)
            | Self::Injectivity(..) => self,
        }
    }

    /// Whether a value already evaluated on a dominating path under `self` (yielding `val`)
    /// satisfies a later use with demand `needed`
    pub(super) fn satisfies(self, val: &CoreVal, needed: Self) -> bool {
        match (self, needed) {
            // an Evaluated walk returns a dummy placeholder and must never satisfy another use
            (Self::Evaluated, _) => false,
            // assignment streams inspect set syntax rather than reusing a cached value
            (Self::Assignment | Self::Injectivity(..), _)
            | (_, Self::Assignment | Self::Injectivity(..)) => false,
            // a dominating evaluation already produced the value and raised any errors
            (
                Self::Value
                | Self::Listed
                | Self::Opened
                | Self::Normalized
                | Self::Fingerprinted
                | Self::Converted
                | Self::Sorted
                | Self::SameKind
                | Self::Truth(_),
                Self::Value
                | Self::Evaluated
                | Self::Listed
                | Self::Opened
                | Self::Normalized
                | Self::Fingerprinted
                | Self::Converted
                | Self::Sorted
                | Self::SameKind,
            ) => true,
            // once proven boolean on every reachable path, caller diagnostic text cannot fire
            (
                Self::Value
                | Self::Listed
                | Self::Opened
                | Self::Normalized
                | Self::Fingerprinted
                | Self::Converted
                | Self::Sorted
                | Self::SameKind
                | Self::Truth(_),
                Self::Truth(_),
            ) => self == needed || sorts::of(val) == Sort::Bool,
        }
    }
}

impl<'a> Spec<'a> {
    /// Specializes the value of `e` in `env`, reading the state as `st` says
    pub(super) fn value(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        self.value_by(e, env, st, Demand::Value)
    }

    /// Specializes the set `e` where TLC lists it at once
    pub(super) fn listed(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        self.value_by(e, env, st, Demand::Listed)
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

    /// Fails where opening a set made of `base` opens `base` and it is no set, and gives what the
    /// rest of that set is asked for
    pub(super) fn opened(
        &mut self,
        base: (&'a Expr, &Env<'a>),
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Demand> {
        let (e, env) = base;
        if d == Demand::Opened
            && !self.value_class(st, e, env).always_reduces()
            && !self.facts.effects.at(e.id()).any()
            && let Some(set) = self.or_declined(|s| s.value_by(e, env, st, d))?
        {
            self.enumerable(set, id)?;
        }
        Ok(d.of_tested())
    }

    /// Evaluates `operands` where listing one could hide what evaluating a later one raises: TLC
    /// has them all before it lists any for `d`
    pub(super) fn evaluated_first(
        &mut self,
        operands: &[(&'a Expr, &Env<'a>)],
        st: &St,
        d: Demand,
    ) -> R<()> {
        let quiet = |s: &Self, e: &Expr| !s.facts.effects.at(e.id()).any();
        if !d.tests_empty() || !operands.iter().all(|(e, _)| quiet(self, e)) {
            return Ok(());
        }
        let kept =
            (operands.iter()).position(|(e, env)| !self.value_class(st, e, env).always_reduces());
        let hides = kept.is_some_and(|i| {
            (operands[i + 1..].iter()).any(|(e, _)| self.may_raise_non_eval(e, st, 16))
        });
        if hides {
            for (e, env) in operands {
                self.value_by(e, env, st, Demand::Evaluated)?;
            }
        }
        Ok(())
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
            return unsupported(
                DeclineRule::LazyValue,
                "a lazy set that may repeat members inside an assignment value",
            );
        }
        if let Some(source) = self.reads_unbuilt(e, st) {
            return self.unbuilt_value(&source, d);
        }
        if matches!(
            d,
            Demand::Normalized | Demand::Fingerprinted | Demand::Converted
        ) && matches!(
            e.kind,
            ExprKind::App(..) | ExprKind::Field(..) | ExprKind::Except(..) | ExprKind::Local(_)
        ) && self.unlistable(e, env, st)?
        {
            return self.fail(
                FaultCause::EvalError,
                "Attempted to list the domain of a function over a value that is no set".into(),
                Some(e.id()),
            );
        }
        // what is known of the values compared now says nothing of those `e` compares
        let made = self.holding_any(|s| match Entered::of(e, st) {
            Some(entered) => s.entered_value(entered, e, env, st, d),
            None => s.form_value(e, env, st, d),
        })?;
        if !d.is_evaluated() {
            self.lose_parts(e, env, st, &made.value);
        }
        Ok(made)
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
            ExprKind::Fresh(f) => self.read_var(VarId::from_index(f.slot as usize), st, e),
            // sets whose entries their form tells of
            ExprKind::SetEnum(xs) => return self.set_literal(xs, env, st, d, id),
            ExprKind::SetFilter(b, p) => {
                return self
                    .filter_value(b, p, env, st, d, e)
                    .and_then(|v| self.demanded(Evaluated::new(v, RawEntries::Distinct), d, id));
            }
            ExprKind::SetMap(body, binds) => {
                return self
                    .map(body, binds, env, st, e)
                    .and_then(|v| self.demanded(v.reducible(true), d, id));
            }
            // A literal is a TLC TupleValue, which visits pairs in position order.
            ExprKind::Tuple(xs)
                if let Demand::Injectivity(call, held) = d
                    && xs.len() <= 16 =>
            {
                return self.tuple_injective(xs, env, st, (call, held));
            }
            ExprKind::RecordSet(fs) if let Demand::Injectivity(call, held) = d => {
                return self
                    .holding_all([held], |s| s.record_set_injective(fs, env, st, Some(call)))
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
            ExprKind::Choose(b, body) => self.choose(b, body, env, st, (d, e)),
            ExprKind::FuncCons(binds, body) => self.func_cons(binds, body, env, st, (d, e)),
            // TLC puts parts together as it holds them
            ExprKind::Tuple(xs) if d.is_evaluated() => self.evaluated_parts(xs, env, st, id),
            ExprKind::Record(fs) if d.is_evaluated() => {
                self.evaluated_parts(fs.iter().map(|(_, x)| x), env, st, id)
            }
            ExprKind::Tuple(xs) => self
                .each_value(xs, env, st, d.of_part())
                .and_then(|vs| self.make_seq(vs, id)),
            ExprKind::Record(fs) => self.record(fs, env, st, (d.of_part(), id)),
            ExprKind::Except(f, ups) => self.except(f, ups, env, st, (d, e)),
            ExprKind::Field(r, n) => self.field(r, *n, env, st, (d, id)),
            ExprKind::FuncSet(dom, rng) => self.func_set([dom, rng], id, env, st, (d, false)),
            ExprKind::RecordSet(fs) => self.record_set(fs, id, env, st, d),
            ExprKind::Product(xs) => self.product_set(xs, id, env, st, d),
            ExprKind::Unchanged(x) => self.unchanged_value(x, env, st),
            ExprKind::SquareAct(a, v) => self.square(a, v, env, st),
            ExprKind::AngleAct(a, v) => self.angle(a, v, env, st),
            ExprKind::Enabled(a) => self.enabled_value(a, env, st),
            ExprKind::Compose(a, b) => self.composed_value([a, b], env, st, id),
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
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let entry = self.kept_entry(owned, key, body, env, st, id)?;
        self.entry_value(entry, st, d)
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
                self.combine_sets(b, [x, y], env, st, d, id)
            }
            // an infinite set has nothing to evaluate, and no value
            (BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings, []) if d.is_evaluated() => {
                self.discarded_set(id).map(Evaluated::from)
            }
            (BuiltinId::Seq, [base]) if d.is_evaluated() => {
                self.value_by(base, env, st, Demand::Evaluated)?;
                self.discarded_set(id).map(Evaluated::from)
            }
            (BuiltinId::ColonGt, [_, _]) if d.is_evaluated() => {
                self.evaluated_parts(args, env, st, id).map(Evaluated::from)
            }
            (BuiltinId::ColonGt, [_, _]) if d == Demand::Fingerprinted => {
                let vals = self.each_value(args, env, st, d)?;
                self.builtin_of(b, args, vals, env, st, id)
                    .map(Evaluated::from)
            }
            (BuiltinId::BigUnion, [sets]) => {
                let d = d.of_tested();
                match self.or_declined(|s| s.union_of(sets, env, st, d, id))? {
                    Some(made) => Ok(made),
                    // TLC's error where it makes the union at once of members it cannot compare
                    None => match self.loose_members(e, env, st)? {
                        Some(made) => {
                            self.listed_loosely(made, Asked::Nothing, id)?;
                            self.union_of(sets, env, st, d, id)
                        }
                        None => self.union_of(sets, env, st, d, id),
                    },
                }
            }
            (BuiltinId::Subset, [set]) => self.power_of(set, env, st, d, id).map(Evaluated::from),
            (BuiltinId::Domain, [operand]) => self
                .function_domain(operand, env, st, d, id)
                .map(Evaluated::from),
            (BuiltinId::Len, [operand]) => self.len_of(operand, env, st, id).map(Evaluated::from),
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

    fn each_value(&mut self, xs: &'a [Expr], env: &Env<'a>, st: &St, d: Demand) -> R<Vec<CoreVal>> {
        (xs.iter().map(|x| self.value_by(x, env, st, d))).collect()
    }

    /// Evaluates the parts of a value whose caller discards it, building none of them
    pub(super) fn evaluated_parts(
        &mut self,
        parts: impl IntoIterator<Item = &'a Expr>,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        for x in parts {
            self.value_by(x, env, st, Demand::Evaluated)?;
        }
        self.discarded_set(id)
    }

    fn tuple_injective(
        &mut self,
        xs: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        (call, held): (ExprId, Held),
    ) -> R<Evaluated> {
        let vs = self.each_value(xs, env, st, Demand::Value)?;
        self.holding_all([held], |s| s.pairwise_injective(&vs, Some(call)))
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

    fn angle(&mut self, a: &'a Expr, v: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let a = self.truth(a, env, st, "an action")?;
        self.short(true, a, |s| {
            let same = s.unchanged_value(v, env, st)?;
            Ok(s.not(same))
        })
    }

    /// `v` as demand `d` asks for it
    fn demand(&mut self, v: CoreVal, d: Demand, id: Option<ExprId>) -> R<CoreVal> {
        match d {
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
            Demand::Truth(what) => self.boolean(v, what, id),
            Demand::Injectivity(call, held) => {
                self.holding_all([held], |s| s.is_injective(v, Some(call)))
            }
        }
    }

    /// A placeholder for a value TLC holds unbuilt under [`Demand::Evaluated`],
    /// whose caller discards the value after checking sub-expression errors and effects
    pub(super) fn discarded_set(&mut self, id: Option<ExprId>) -> R<CoreVal> {
        self.op(self.tree.set(Vec::new()), id).map(CoreVal::Static)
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
}

/// Whether `e` syntactically evaluates to a set value in TLC (never a function, sequence,
/// Boolean, integer, string or model value). Excludes `\cup`, since `{} \cup x` returns `x`
pub(in crate::pipeline::specialize) fn is_always_set(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Label(inner) => is_always_set(inner),
        ExprKind::SetEnum(_)
        | ExprKind::SetFilter(..)
        | ExprKind::SetMap(..)
        | ExprKind::FuncSet(..)
        | ExprKind::RecordSet(_)
        | ExprKind::Product(_) => true,
        ExprKind::Builtin(b, _) => matches!(
            b,
            BuiltinId::Boolean
                | BuiltinId::Subset
                | BuiltinId::Range
                | BuiltinId::BigUnion
                | BuiltinId::Intersect
                | BuiltinId::SetMinus
                | BuiltinId::Nat
                | BuiltinId::IntSet
                | BuiltinId::Strings
                | BuiltinId::Seq
        ),
        ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Local(_)
        | ExprKind::Fresh(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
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
        | ExprKind::Tuple(_)
        | ExprKind::Record(_)
        | ExprKind::Except(..)
        | ExprKind::Field(..)
        | ExprKind::If(..)
        | ExprKind::Case(..)
        | ExprKind::Let(..)
        | ExprKind::Call(..)
        | ExprKind::CallLocal(..)
        | ExprKind::App(..)
        | ExprKind::Prime(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Enabled(_)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::Compose(..)
        | ExprKind::Temporal(..) => false,
    }
}
