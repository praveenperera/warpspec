//! How TLC holds the set an expression gives, and whether it lists one member twice

use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, Literal};
use warpspec_sema::overrides::BagCheck;
use warpspec_value::canon::CanonValue;

use super::super::effects::EffectFacts;
use super::calls::{Answer, Question};
use super::kinds::FuncKind;
use super::{Asked, Forms, LazyForm, MAX_REPEATS, SetForm, ShapeFrames, unwrap_set};
use crate::pipeline::core_ir::SetOp;

/// What the members of a set show of the kinds its parts test
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shown {
    /// Without a member there is no key to test
    Alone,
    /// A member of another part can hide that this one is empty, and it still tests every key, as
    /// a product does. A powerset is never empty, and a listed set without a member tests nothing
    Joined,
}

/// How TLC holds a value, where that value is a set
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SetClass {
    /// A `SetEnumValue`
    Enumerated,
    /// An `IntervalValue`
    Interval,
    /// A `SetEnumValue` or an `IntervalValue`, TLC's `Reducible`
    Reduced,
    /// A set TLC keeps lazily
    Lazy(LazyForm),
    /// The syntax does not tell
    Unknown,
}

/// Whether a [`SetClass`] says how TLC holds every value of its expression
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Basis {
    /// Every value is a set held so
    Set,
    /// The value, or an operand that decides how TLC holds it, may be no set. TLC's
    /// `Reducible` tests find none there, so it keeps an operation on it lazily
    IfSet,
}

/// The class of an expression's value and what it rests on
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ValueClass {
    pub class: SetClass,
    pub basis: Basis,
}

impl From<SetClass> for ValueClass {
    fn from(class: SetClass) -> Self {
        ValueClass {
            class,
            basis: Basis::Set,
        }
    }
}

impl ValueClass {
    /// Whether every value of the expression is a set TLC computes at once
    pub(crate) fn always_reduces(self) -> bool {
        self.class.reduces() == Some(true) && self.basis == Basis::Set
    }

    fn join(self, o: ValueClass) -> ValueClass {
        ValueClass {
            class: self.class.join(o.class),
            basis: self.basis.and(o.basis),
        }
    }
}

impl Basis {
    fn and(self, o: Basis) -> Basis {
        match (self, o) {
            (Basis::Set, Basis::Set) => Basis::Set,
            (Basis::IfSet, _) | (_, Basis::IfSet) => Basis::IfSet,
        }
    }
}

/// How the operands of a set operation decide what TLC makes of it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Operands {
    /// Every run finds the operands as their classes say
    Settled,
    /// The classes hold only where the operands are sets, which a run has to test
    ToTest,
    /// The syntax does not tell one that decides
    Unknown,
}

impl Operands {
    pub(super) fn of(op: SetOp, [a, b]: [ValueClass; 2]) -> Operands {
        let conditional = |x: ValueClass| x.class.reduces() == Some(true) && !x.always_reduces();
        let settled = match op {
            SetOp::Union => !conditional(a) && !conditional(b),
            SetOp::Intersect => {
                a.always_reduces() || b.always_reduces() || !conditional(a) && !conditional(b)
            }
            SetOp::Difference => !conditional(a),
        };
        if settled {
            Operands::Settled
        } else if a.class.reduces().is_some() && b.class.reduces().is_some() {
            Operands::ToTest
        } else {
            Operands::Unknown
        }
    }
}

/// The order a union TLC keeps lazily tests its operands in for membership. `Tool` hands
/// `\cup` to a reducible operand where either is one, which keeps itself first, so the
/// right operand comes first where only it is computed at once
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnionOrder {
    Written,
    Swapped,
}

impl UnionOrder {
    /// The order for a left and right operand TLC computes at once or not as `left` and
    /// `right` say; none where the order turns on a class the analysis does not know
    pub(crate) fn of(left: Option<bool>, right: Option<bool>) -> Option<UnionOrder> {
        match (left, right) {
            (Some(false), Some(true)) => Some(UnionOrder::Swapped),
            (Some(true), _) | (_, Some(false)) => Some(UnionOrder::Written),
            (Some(false) | None, None) | (None, Some(true)) => None,
        }
    }

    /// `parts`, written left then right, in this order
    pub(crate) fn arrange<T>(self, mut parts: Vec<T>) -> Vec<T> {
        if self == UnionOrder::Swapped {
            parts.reverse();
        }
        parts
    }
}

impl SetClass {
    /// Whether TLC computes with the set at once, keeps it lazily, or may do either
    pub fn reduces(self) -> Option<bool> {
        match self {
            SetClass::Enumerated | SetClass::Interval | SetClass::Reduced => Some(true),
            SetClass::Lazy(_) => Some(false),
            SetClass::Unknown => None,
        }
    }

    /// Whether TLC lists the set in canonical order, each member once
    pub fn lists_canonically(self) -> bool {
        match self {
            SetClass::Enumerated
            | SetClass::Interval
            | SetClass::Reduced
            | SetClass::Lazy(LazyForm::Subset) => true,
            SetClass::Lazy(
                LazyForm::Union
                | LazyForm::BigUnion
                | LazyForm::Intersect
                | LazyForm::Difference
                | LazyForm::Filter
                | LazyForm::Product
                | LazyForm::Infinite,
            )
            | SetClass::Unknown => false,
        }
    }

    /// The class of the domain TLC lists as it builds a function over a set of this class
    pub(in crate::pipeline::analysis) fn listed(self) -> SetClass {
        match self {
            SetClass::Enumerated | SetClass::Lazy(_) => SetClass::Enumerated,
            SetClass::Interval => SetClass::Interval,
            SetClass::Reduced | SetClass::Unknown => SetClass::Reduced,
        }
    }

    pub(super) fn join(self, o: SetClass) -> SetClass {
        match (self.reduces(), o.reduces()) {
            _ if self == o => self,
            (Some(true), Some(true)) => SetClass::Reduced,
            _ => SetClass::Unknown,
        }
    }
}

impl<'a, 'v> Forms<'a, 'v> {
    /// Whether `e` syntactically evaluates to TLC's `SetEnumValue.EmptySet` (`{}`)
    pub(super) fn is_empty_enum<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.is_empty_enum(body, &inner, next);
        }
        matches!(&e.kind, ExprKind::SetEnum(xs) if xs.is_empty())
    }

    /// The class of `e` where its value is a set
    pub(super) fn class<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> SetClass {
        self.value_class(e, frames, depth).class
    }

    pub(super) fn value_class<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> ValueClass {
        let Some(next) = self.next(depth) else {
            return SetClass::Unknown.into();
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            let ask = || Answer::Class(self.value_class(body, &inner, next));
            return match self.remembered(Question::Class, (e, body), frames, next, ask) {
                Answer::Class(class) => class,
                Answer::Kind(_) | Answer::Holds(_) => SetClass::Unknown.into(),
            };
        }
        let of = |x: &'a Expr| self.value_class(x, frames, next);
        let lazy = |form| SetClass::Lazy(form).into();
        match &e.kind {
            ExprKind::SetEnum(_) | ExprKind::SetMap(..) => SetClass::Enumerated.into(),
            ExprKind::FuncSet(..) | ExprKind::RecordSet(_) | ExprKind::Product(_) => {
                lazy(LazyForm::Product)
            }
            ExprKind::SetFilter(b, _) => {
                let base = of(&b.set);
                match base.class.reduces() {
                    Some(true) => ValueClass {
                        class: SetClass::Enumerated,
                        ..base
                    },
                    Some(false) => lazy(LazyForm::Filter),
                    None => SetClass::Unknown.into(),
                }
            }
            ExprKind::If(c, a, b) => match &c.kind {
                ExprKind::Lit(Literal::Bool(true)) => of(a),
                ExprKind::Lit(Literal::Bool(false)) => of(b),
                _ => of(a).join(of(b)),
            },
            ExprKind::Case(arms, other) => arms
                .iter()
                .map(|(_, x)| x)
                .chain(other.as_deref())
                .map(of)
                .reduce(ValueClass::join)
                .unwrap_or(SetClass::Unknown.into()),
            ExprKind::Builtin(b, args) => self.builtin_class(e, (*b, args), frames, next),
            _ => self.held(e, frames, next),
        }
    }

    /// The class of what `b` gives on `args`, the built-in expression `e`. Every built-in states
    /// its own, so a new one cannot take a set's form from its argument unnoticed
    fn builtin_class<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        (b, args): (BuiltinId, &'a [Expr]),
        frames: &F,
        next: u32,
    ) -> ValueClass {
        use BuiltinId as B;
        let of = |x: &'a Expr| self.value_class(x, frames, next);
        let lazy = |form| SetClass::Lazy(form).into();
        let held = || self.held(e, frames, next);
        match b {
            B::Range => SetClass::Interval.into(),
            B::Boolean => SetClass::Enumerated.into(),
            B::Permutations => match args {
                [x] if self.is_empty_enum(x, frames, next) => SetClass::Enumerated.into(),
                _ => held(),
            },
            B::Subset => lazy(LazyForm::Subset),
            B::Nat | B::IntSet | B::Real | B::Strings | B::Seq => lazy(LazyForm::Infinite),
            B::Union => match args {
                [a, b] => self.union_class(a, b, frames, next),
                _ => held(),
            },
            // the first operand TLC computes at once takes the other and builds a SetEnumValue
            B::Intersect => match args {
                [a, b] => {
                    let (a, b) = (of(a), of(b));
                    match (a.class.reduces(), b.class.reduces()) {
                        (Some(true), _) | (_, Some(true)) => ValueClass {
                            class: SetClass::Enumerated,
                            basis: match a.always_reduces() || b.always_reduces() {
                                true => Basis::Set,
                                false => Basis::IfSet,
                            },
                        },
                        (Some(false), Some(false)) => lazy(LazyForm::Intersect),
                        (None, _) | (_, None) => SetClass::Unknown.into(),
                    }
                }
                _ => held(),
            },
            B::SetMinus => match args {
                [a, _] => {
                    let a = of(a);
                    match a.class.reduces() {
                        Some(true) => ValueClass {
                            class: SetClass::Enumerated,
                            ..a
                        },
                        Some(false) => lazy(LazyForm::Difference),
                        None => SetClass::Unknown.into(),
                    }
                }
                _ => held(),
            },
            // UNION is computed at once only over an enumeration of enumerations
            B::BigUnion => match args {
                [x] if self.enumerates_sets(x, frames, next) => ValueClass {
                    class: SetClass::Enumerated,
                    basis: self.union_basis(x, frames, next),
                },
                [x] if self.keeps_union(x, frames, next) => lazy(LazyForm::BigUnion),
                _ => held(),
            },
            B::Domain => match args {
                [f] => self.domain_class(f, frames, next),
                _ => held(),
            },
            // `toSetEnum` converts every set but one with no enumeration
            B::TlcEval => match args {
                [x] => {
                    let x = of(x);
                    match x.class {
                        SetClass::Lazy(LazyForm::Infinite) => lazy(LazyForm::Infinite),
                        SetClass::Unknown => SetClass::Unknown.into(),
                        SetClass::Enumerated
                        | SetClass::Interval
                        | SetClass::Reduced
                        | SetClass::Lazy(_) => ValueClass {
                            class: SetClass::Enumerated,
                            ..x
                        },
                    }
                }
                _ => held(),
            },
            B::BagMethod(check) => match (check, args) {
                // BagToSet converts the bag, which keeps an interval and lists any other domain
                (BagCheck::Function, [_, body]) => {
                    let body = of(body);
                    match body.class {
                        SetClass::Lazy(_) => SetClass::Enumerated.into(),
                        SetClass::Enumerated
                        | SetClass::Interval
                        | SetClass::Reduced
                        | SetClass::Unknown => body,
                    }
                }
                // a bag or a Boolean
                _ => held(),
            },
            // the set is a part of an argument, what a callback gives, or computed in Java
            B::Concat
            | B::Append
            | B::Head
            | B::Tail
            | B::SubSeq
            | B::SelectSeq
            | B::Print
            | B::TlcGet
            | B::ColonGt
            | B::AtAt
            | B::SortSeq
            | B::RandomElement
            | B::Any
            | B::FoldSet
            | B::FoldFunction
            | B::FoldSeq
            | B::FoldFunctionOnSet
            | B::FoldLeft
            | B::FoldRight
            | B::FoldLeftDomain
            | B::FoldRightDomain
            | B::RemoveFirstMatch
            | B::FoldBag
            | B::Java(_) => held(),
            // no set
            B::Plus
            | B::Minus
            | B::Times
            | B::Div
            | B::Mod
            | B::Pow
            | B::Lt
            | B::Gt
            | B::Le
            | B::Ge
            | B::Neg
            | B::Subseteq
            | B::Len
            | B::IsFiniteSet
            | B::Cardinality
            | B::PrintT
            | B::Assert
            | B::JavaTime
            | B::TlcSet
            | B::ToString
            | B::Quantify
            | B::SelectInSeq
            | B::SelectInSubSeq
            | B::SelectLastInSeq
            | B::SelectLastInSubSeq
            | B::DotDiGraph => held(),
        }
    }

    fn union_class<F: ShapeFrames<'a>>(
        &self,
        a: &'a Expr,
        b: &'a Expr,
        frames: &F,
        next: u32,
    ) -> ValueClass {
        let of = |x: &'a Expr| self.value_class(x, frames, next);
        // TLC's `SetEnumValue.EmptySet.cup(b)` returns `b` unchanged
        if self.is_empty_enum(a, frames, next) {
            return of(b);
        }
        let (ca, cb) = (of(a), of(b));
        if self.is_empty_enum(b, frames, next) {
            return match ca.class.reduces() {
                Some(true) => ValueClass {
                    class: SetClass::Enumerated,
                    ..ca
                },
                Some(false) => SetClass::Lazy(LazyForm::Union).into(),
                None => SetClass::Unknown.into(),
            };
        }
        let basis = ca.basis.and(cb.basis);
        match (ca.class, cb.class) {
            (SetClass::Enumerated, SetClass::Enumerated) => ValueClass {
                class: SetClass::Enumerated,
                basis,
            },
            (x, y) if x.reduces() == Some(true) && y.reduces() == Some(true) => ValueClass {
                class: SetClass::Reduced,
                basis,
            },
            (x, y) if x.reduces() == Some(false) || y.reduces() == Some(false) => {
                SetClass::Lazy(LazyForm::Union).into()
            }
            _ => SetClass::Unknown.into(),
        }
    }

    /// Whether every value `levels` applications of `e` can give is built, however deep
    pub(super) fn entries<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        levels: u32,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        match &e.kind {
            ExprKind::FuncCons(binds, body) => {
                let inner = bound(frames, binds);
                binds.iter().all(|b| self.settled(&b.set, frames, next))
                    && match levels {
                        1 => self.settled(body, &inner, next),
                        _ => self.entries(body, &inner, levels - 1, next),
                    }
            }
            ExprKind::If(_, a, b) => {
                self.entries(a, frames, levels, next) && self.entries(b, frames, levels, next)
            }
            ExprKind::Case(arms, other) => {
                arms.iter()
                    .all(|(_, x)| self.entries(x, frames, levels, next))
                    && other
                        .as_deref()
                        .is_none_or(|x| self.entries(x, frames, levels, next))
            }
            ExprKind::App(f, args) => {
                args.iter().all(|x| self.settled(x, frames, next))
                    && self.entries(f, frames, levels + 1, next)
            }
            ExprKind::Call(op, _) if self.input.program.ops[*op].rec_fn => !self
                .holders()
                .results
                .contains(&self.input.program.ops[*op].body.id()),
            _ => match self.follow(e, frames) {
                Some((body, _)) if self.vars.recursion.recursive_function(body.id()) => {
                    !self.holders().results.contains(&body.id())
                }
                Some((body, inner)) if matches!(e.kind, ExprKind::Local(_)) => self
                    .under_target(FunctionTarget::KeepLazy, |s| {
                        s.entries(body, &inner, levels, next)
                    }),
                Some((body, inner)) => self.entries(body, &inner, levels, next),
                None => self.under_target(FunctionTarget::KeepLazy, |s| s.settled(e, frames, next)),
            },
        }
    }

    /// The class of `DOMAIN f` in `frames`
    pub(super) fn domain_class<F: ShapeFrames<'a>>(
        &self,
        f: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> ValueClass {
        let Some(next) = self.next(depth) else {
            return SetClass::Unknown.into();
        };
        if let Some((body, inner)) = self.follow(f, frames) {
            let ask = || {
                let class = |s: &Self| s.domain_class(body, &inner, next);
                Answer::Class(self.through_alias(f, body, frames, class))
            };
            let written = match self.remembered(Question::DomainClass, (f, body), frames, next, ask)
            {
                Answer::Class(class) => class,
                Answer::Kind(_) | Answer::Holds(_) => SetClass::Unknown.into(),
            };
            return self.vars.kept.domain_class(f, written);
        }
        if let ExprKind::FuncCons(binds, _) = &f.kind {
            let stays_lazy = self.vars.target
                == warpspec_sema::evaluation::FunctionTarget::KeepLazy
                || self.vars.recursion.recursive_function(f.id());
            return match binds.as_slice() {
                [b] => self.value_class(&b.set, frames, next),
                _ if self.func_cons_builds(f, binds, frames, next) => SetClass::Enumerated.into(),
                _ if stays_lazy
                    || binds
                        .iter()
                        .any(|b| self.class(&b.set, frames, next).reduces() == Some(false)) =>
                {
                    SetClass::Lazy(LazyForm::Product).into()
                }
                _ if binds
                    .iter()
                    .all(|b| self.class(&b.set, frames, next).reduces() == Some(true)) =>
                {
                    ValueClass {
                        class: SetClass::Enumerated,
                        basis: Basis::IfSet,
                    }
                }
                _ => SetClass::Unknown.into(),
            };
        }
        match self.func_kind(f, frames, next) {
            FuncKind::Tuple | FuncKind::Interval | FuncKind::LazyInterval => {
                SetClass::Interval.into()
            }
            FuncKind::Built | FuncKind::BuiltNonInterval => SetClass::Reduced.into(),
            FuncKind::Record | FuncKind::Listed | FuncKind::LazyListed => {
                SetClass::Enumerated.into()
            }
            FuncKind::Lazy
            | FuncKind::LazyAlike
            | FuncKind::NonInterval
            | FuncKind::NotFunction
            | FuncKind::Unknown => {
                if self.settled_as(Asked::Listed, f, frames, next) {
                    SetClass::Enumerated.into()
                } else if self.settled_as(Asked::Keyed, f, frames, next) {
                    SetClass::Reduced.into()
                } else {
                    SetClass::Unknown.into()
                }
            }
        }
    }

    pub(super) fn enumerates_distinct<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        effects: &EffectFacts,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        let Some((e, env)) = unwrap_set(self.input, self.vars, effects, e, frames) else {
            return false;
        };
        match self.class(e, &env, next) {
            SetClass::Enumerated
            | SetClass::Interval
            | SetClass::Reduced
            | SetClass::Lazy(LazyForm::Subset) => return true,
            // TLC walks each field set, factor or range as it enumerates, repeats included
            SetClass::Lazy(LazyForm::Product) => {
                let parts: Vec<&'a Expr> = if let ExprKind::RecordSet(fields) = &e.kind {
                    fields.iter().map(|(_, x)| x).collect()
                } else if let ExprKind::Product(xs) = &e.kind {
                    xs.iter().collect()
                } else if let ExprKind::FuncSet(a, b) = &e.kind {
                    vec![&**a, &**b]
                } else {
                    return false;
                };
                return parts
                    .into_iter()
                    .all(|part| self.enumerates_distinct(part, effects, &env, next));
            }
            SetClass::Lazy(LazyForm::Union | LazyForm::BigUnion | LazyForm::Infinite) => {
                return false;
            }
            SetClass::Lazy(LazyForm::Intersect | LazyForm::Difference | LazyForm::Filter)
            | SetClass::Unknown => {}
        }
        if let ExprKind::Builtin(op, args) = &e.kind
            && let [a, b] = args.as_slice()
        {
            return match op {
                BuiltinId::Intersect => self
                    .intersection_sources(a, b, &env, next)
                    .all(|x| self.enumerates_distinct(x, effects, &env, next)),
                BuiltinId::SetMinus => self.enumerates_distinct(a, effects, &env, next),
                _ => false,
            };
        }
        if let ExprKind::SetFilter(b, _) = &e.kind {
            return self.enumerates_distinct(&b.set, effects, &env, next);
        }
        false
    }

    /// Whether testing a key of the kind of the members of `e` fails nowhere that listing `e` does
    /// not. A filter or a difference tests no more of a key than it did to list it
    pub(super) fn of_one_kind<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        self.one_kind(e, frames, Shown::Alone, depth)
    }

    fn one_kind<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        shown: Shown,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.one_kind(e, &frames, shown, next);
        }
        let part = |x: &'a Expr| self.one_kind(x, frames, shown, next);
        let alone = shown == Shown::Alone;
        match &e.kind {
            ExprKind::Builtin(BuiltinId::Subset, args) => args.iter().all(part),
            ExprKind::Builtin(BuiltinId::Union | BuiltinId::Intersect, args) => args
                .iter()
                .all(|x| self.one_kind(x, frames, Shown::Joined, next)),
            ExprKind::FuncSet(from, to) => alone && part(from) && part(to),
            ExprKind::RecordSet(fields) => alone && fields.iter().all(|(_, x)| part(x)),
            ExprKind::Product(sets) => alone && sets.iter().all(part),
            ExprKind::SetFilter(b, _) => alone && !b.tuple && part(&b.set),
            ExprKind::Builtin(BuiltinId::SetMinus, args) => alone && args.first().is_some_and(part),
            _ => self.class(e, frames, next).reduces() == Some(true),
        }
    }

    pub(super) fn domain_source<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        effects: &EffectFacts,
        frames: &F,
        depth: u32,
    ) -> Option<SetForm<'a, F>> {
        let next = self.next(depth)?;
        if let ExprKind::FuncCons(binds, _) = &e.kind {
            if self.func_cons_builds(e, binds, frames, next) {
                return None;
            }
            if binds
                .iter()
                .any(|b| b.shares_set && effects.at(b.set.id()).any())
            {
                return Some(SetForm::SharedDomain);
            }
            let stays_lazy = self.vars.target
                == warpspec_sema::evaluation::FunctionTarget::KeepLazy
                || self.vars.recursion.recursive_function(e.id());
            let inspect = |b: &'a Bind| self.inspect(&b.set, effects, frames, false, next);
            return match binds.as_slice() {
                [b] => match (self.class(&b.set, frames, next).reduces(), inspect(b)) {
                    (Some(true), SetForm::IfSets(form)) if !effects.at(e.id()).any() => {
                        Some(SetForm::IfSets(form))
                    }
                    (Some(true), _) if !stays_lazy => None,
                    (_, form) => Some(form),
                },
                _ if stays_lazy
                    || binds
                        .iter()
                        .any(|b| self.class(&b.set, frames, next).reduces() == Some(false)) =>
                {
                    Some(SetForm::Product(binds.iter().map(inspect).collect()))
                }
                _ => None,
            };
        }
        let (body, inner) = self.follow(e, frames)?;
        match &e.kind {
            ExprKind::Call(op, args) if !args.is_empty() || effects.op(*op).any() => return None,
            ExprKind::Local(_) if effects.at(body.id()).any() => return None,
            ExprKind::Var(_) => return None,
            _ => {}
        }
        self.through_alias(e, body, frames, |s| {
            let source = s.domain_source(body, effects, &inner, next)?;
            // A shared lambda may already have been compared, replacing its
            // original domain with the keys of its graph.
            Some(if Self::shared_local(e, frames) {
                SetForm::SharedDomain
            } else {
                source
            })
        })
    }

    /// Whether TLC keeps the set `e` lazy wherever it has a member. `UNION {S(x) : x \in T}` of
    /// lazy sets is the empty enumeration where `T` is empty, and no member is in either form
    pub(super) fn lazy_unless_empty<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        let lazy = |x: &'a Expr, at: &F| self.class(x, at, next).reduces() == Some(false);
        if lazy(e, frames) {
            return true;
        }
        if let Some((body, inner)) = self.follow(e, frames) {
            return self
                .through_alias(e, body, frames, |s| s.lazy_unless_empty(body, &inner, next));
        }
        let sets = match &e.kind {
            ExprKind::SetFilter(b, _) => return self.lazy_unless_empty(&b.set, frames, next),
            ExprKind::Builtin(BuiltinId::BigUnion, args) => match args.as_slice() {
                [sets] => sets,
                _ => return false,
            },
            _ => return false,
        };
        let (mut sets, mut at) = (sets, frames.clone());
        for _ in 0..next {
            if let ExprKind::SetMap(body, binds) = &sets.kind {
                return lazy(body, &bound(&at, binds));
            }
            let Some((body, inner)) = self.follow(sets, &at) else {
                return false;
            };
            (sets, at) = (body, inner);
        }
        false
    }

    /// Whether `arg` is a finite enumeration (`SetMap` or `SetEnum`) whose members are finite
    /// function sets or Cartesian products over reducible operands (no filters, powersets, or
    /// record sets whose empty-function conversion depends on domain form)
    pub(super) fn is_big_union_of_products<F: ShapeFrames<'a>>(
        &self,
        arg: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        let is_plain_product = |x: &'a Expr, at: &F| -> bool {
            let x = match self.follow(x, at) {
                Some((body, inner)) => {
                    return self.is_plain_product_expr(body, &inner, next);
                }
                None => x,
            };
            self.is_plain_product_expr(x, at, next)
        };
        match &arg.kind {
            ExprKind::SetMap(body, binds) => {
                let inner = bound(frames, binds);
                is_plain_product(body, &inner)
            }
            ExprKind::SetEnum(xs) if !xs.is_empty() => {
                xs.iter().all(|x| is_plain_product(x, frames))
            }
            _ => false,
        }
    }

    fn is_plain_product_expr<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.is_plain_product_expr(body, &inner, next);
        }
        match &e.kind {
            ExprKind::If(_, yes, no) => {
                self.is_plain_product_expr(yes, frames, next)
                    && self.is_plain_product_expr(no, frames, next)
            }
            ExprKind::FuncSet(d, r) => {
                self.class(d, frames, next).reduces() == Some(true)
                    && self.class(r, frames, next).reduces() == Some(true)
            }
            ExprKind::Product(xs) => xs
                .iter()
                .all(|x| self.class(x, frames, next).reduces() == Some(true)),
            _ => self.class(e, frames, next).reduces() == Some(true),
        }
    }

    pub(super) fn enumerates_sets<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.enumerates_sets(e, &frames, next);
        }
        match &e.kind {
            ExprKind::SetEnum(xs) => xs
                .iter()
                .all(|x| self.class(x, frames, next) == SetClass::Enumerated),
            ExprKind::SetMap(body, binds) => {
                let inner = bound(frames, binds);
                self.class(body, &inner, next) == SetClass::Enumerated
            }
            _ => self.settled_as(Asked::EnumSets, e, frames, next),
        }
    }

    /// What the class of `UNION e` rests on, where `e` enumerates sets TLC enumerates
    fn union_basis<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> Basis {
        let Some(next) = self.next(depth) else {
            return Basis::IfSet;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.union_basis(e, &frames, next);
        }
        match &e.kind {
            ExprKind::SetEnum(xs) if self.may_keep_union(xs, frames, next) => Basis::IfSet,
            _ => Basis::Set,
        }
    }

    /// Whether TLC keeps `UNION e` lazily as `e` lists a set that is certainly no
    /// `SetEnumValue`
    pub(super) fn keeps_union<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.keeps_union(e, &frames, next);
        }
        let ExprKind::SetEnum(xs) = &e.kind else {
            return false;
        };
        xs.iter().any(|x| match self.class(x, frames, next) {
            SetClass::Interval | SetClass::Lazy(_) => true,
            SetClass::Enumerated | SetClass::Reduced | SetClass::Unknown => false,
        })
    }

    /// Whether TLC computes `UNION {x1, ..., xn}` at once only where each of `xs` is a set, as
    /// one of them may be none
    pub(super) fn may_keep_union<F: ShapeFrames<'a>>(
        &self,
        xs: &'a [Expr],
        frames: &F,
        depth: u32,
    ) -> bool {
        let classes: Vec<_> = xs
            .iter()
            .map(|x| self.value_class(x, frames, depth))
            .collect();
        classes.iter().all(|x| x.class.reduces() == Some(true))
            && !classes.iter().all(|x| x.always_reduces())
    }

    /// Whether the literal of `xs` writes no member twice
    pub(super) fn distinct_entries(&self, xs: &'a [Expr]) -> bool {
        if xs.len() <= 1 {
            return true;
        }
        let known: Option<Vec<CanonValue>> = xs.iter().map(|x| self.written(x)).collect();
        known.is_some_and(|vs| {
            vs.len() <= MAX_REPEATS as usize
                && vs.iter().enumerate().all(|(i, v)| !vs[..i].contains(v))
        })
    }

    pub(super) fn plain_domain<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.plain_domain(body, &inner, next);
        }
        match &e.kind {
            ExprKind::Product(xs) => xs
                .iter()
                .all(|x| self.class(x, frames, next).reduces() == Some(true)),
            _ => self.class(e, frames, next).reduces() == Some(true),
        }
    }

    pub(super) fn class_of_operands<F: ShapeFrames<'a>>(
        &self,
        args: &'a [Expr],
        frames: &F,
        depth: u32,
    ) -> bool {
        args.iter()
            .all(|a| self.class(a, frames, depth).reduces() == Some(true))
    }
}

/// `frames` inside `binds`, one frame for each
pub(in crate::pipeline::analysis) fn bound<'a, F: ShapeFrames<'a>>(
    frames: &F,
    binds: &'a [Bind],
) -> F {
    binds
        .iter()
        .fold(frames.clone(), |f, b| f.members(b, frames))
}

/// `frames` inside a function's `binds`. An application gives a name its own argument, only
/// equal to a member, which is as good as the member where every member is a scalar
pub(super) fn keyed<'a, F: ShapeFrames<'a>>(frames: &F, binds: &'a [Bind]) -> F {
    binds.iter().fold(frames.clone(), |f, b| {
        match matches!(
            b.set.kind,
            ExprKind::Builtin(
                BuiltinId::Range
                    | BuiltinId::Nat
                    | BuiltinId::IntSet
                    | BuiltinId::Boolean
                    | BuiltinId::Strings,
                _
            )
        ) {
            true => f.members(b, frames),
            false => f.values(),
        }
    })
}
