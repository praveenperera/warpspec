//! How TLC holds the set an expression gives, and whether it lists one member twice

use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, Literal};
use warpspec_sema::overrides::BagCheck;
use warpspec_value::canon::CanonValue;

use super::super::effects::EffectFacts;
use super::kinds::FuncKind;
use super::{Asked, Forms, LazyForm, MAX_REPEATS, SetForm, ShapeFrames, unwrap_set};

/// What the members of a set show of the kinds its parts test
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shown {
    /// Without a member there is no key to test
    Alone,
    /// A member of another part can hide that this one is empty, and it still tests every key, as
    /// a product does. A powerset is never empty, and a listed set without a member tests nothing
    Joined,
}

/// How TLC holds a set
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

/// How TLC holds a union it may not compute at once
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnionForm {
    /// Unbuilt, its operands tested in this order where the syntax tells it
    Lazy(Option<UnionOrder>),
    /// Unbuilt or as one enumeration, which compares the members of the operands and so may
    /// raise before any member is tested
    MayBuild,
}

impl UnionForm {
    /// The form for operands TLC computes at once or not as `left` and `right` say
    pub(crate) fn of(left: Option<bool>, right: Option<bool>) -> UnionForm {
        match (left, right) {
            (Some(false), _) | (_, Some(false)) => UnionForm::Lazy(UnionOrder::of(left, right)),
            (Some(true) | None, Some(true) | None) => UnionForm::MayBuild,
        }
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

    pub(super) fn class<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> SetClass {
        let Some(next) = self.next(depth) else {
            return SetClass::Unknown;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.class(e, &frames, next);
        }
        let of = |x: &'a Expr| self.class(x, frames, next);
        let lazy = SetClass::Lazy;
        match &e.kind {
            ExprKind::SetEnum(_) | ExprKind::SetMap(..) => SetClass::Enumerated,
            ExprKind::FuncSet(..) | ExprKind::RecordSet(_) | ExprKind::Product(_) => {
                lazy(LazyForm::Product)
            }
            ExprKind::SetFilter(b, _) => match of(&b.set).reduces() {
                Some(true) => SetClass::Enumerated,
                Some(false) => lazy(LazyForm::Filter),
                None => SetClass::Unknown,
            },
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
                .reduce(SetClass::join)
                .unwrap_or(SetClass::Unknown),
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
    ) -> SetClass {
        use BuiltinId as B;
        let of = |x: &'a Expr| self.class(x, frames, next);
        let lazy = SetClass::Lazy;
        let held = || self.held(e, frames, next);
        match b {
            B::Range => SetClass::Interval,
            B::Boolean => SetClass::Enumerated,
            B::Permutations => match args {
                [x] if self.is_empty_enum(x, frames, next) => SetClass::Enumerated,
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
                [a, b] => match (of(a).reduces(), of(b).reduces()) {
                    (Some(true), _) | (_, Some(true)) => SetClass::Enumerated,
                    (Some(false), Some(false)) => lazy(LazyForm::Intersect),
                    (None, _) | (_, None) => SetClass::Unknown,
                },
                _ => held(),
            },
            B::SetMinus => match args {
                [a, _] => match of(a).reduces() {
                    Some(true) => SetClass::Enumerated,
                    Some(false) => lazy(LazyForm::Difference),
                    None => SetClass::Unknown,
                },
                _ => held(),
            },
            // UNION is computed at once only over an enumeration of enumerations
            B::BigUnion => match args {
                [x] if self.enumerates_sets(x, frames, next) => SetClass::Enumerated,
                _ => held(),
            },
            B::Domain => match args {
                [f] => self.domain_class(f, frames, next),
                _ => held(),
            },
            // `toSetEnum` converts every set but one with no enumeration
            B::TlcEval => match args {
                [x] => match of(x) {
                    SetClass::Lazy(LazyForm::Infinite) => lazy(LazyForm::Infinite),
                    SetClass::Unknown => SetClass::Unknown,
                    SetClass::Enumerated
                    | SetClass::Interval
                    | SetClass::Reduced
                    | SetClass::Lazy(_) => SetClass::Enumerated,
                },
                _ => held(),
            },
            B::BagMethod(check) => match (check, args) {
                // BagToSet converts the bag, which keeps an interval and lists any other domain
                (BagCheck::Function, [_, body]) => match of(body) {
                    SetClass::Lazy(_) => SetClass::Enumerated,
                    class => class,
                },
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
    ) -> SetClass {
        let of = |x: &'a Expr| self.class(x, frames, next);
        // TLC's `SetEnumValue.EmptySet.cup(b)` returns `b` unchanged
        if self.is_empty_enum(a, frames, next) {
            return of(b);
        }
        let (ca, cb) = (of(a), of(b));
        if self.is_empty_enum(b, frames, next) {
            return match ca.reduces() {
                Some(true) => SetClass::Enumerated,
                Some(false) => SetClass::Lazy(LazyForm::Union),
                None => SetClass::Unknown,
            };
        }
        match (ca, cb) {
            (SetClass::Enumerated, SetClass::Enumerated) => SetClass::Enumerated,
            (x, y) if x.reduces() == Some(true) && y.reduces() == Some(true) => SetClass::Reduced,
            (x, y) if x.reduces() == Some(false) || y.reduces() == Some(false) => {
                SetClass::Lazy(LazyForm::Union)
            }
            _ => SetClass::Unknown,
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
    ) -> SetClass {
        let Some(next) = self.next(depth) else {
            return SetClass::Unknown;
        };
        if let Some((body, inner)) = self.follow(f, frames) {
            let written =
                self.through_alias(f, body, frames, |s| s.domain_class(body, &inner, next));
            return self.vars.kept.domain_class(f, written);
        }
        if let ExprKind::FuncCons(binds, _) = &f.kind {
            return match binds.as_slice() {
                [b] => self.class(&b.set, frames, next),
                _ if self.func_cons_builds(f, binds, frames, next) => SetClass::Enumerated,
                _ => SetClass::Lazy(LazyForm::Product),
            };
        }
        match self.func_kind(f, frames, next) {
            FuncKind::Tuple | FuncKind::Interval | FuncKind::LazyInterval => SetClass::Interval,
            FuncKind::Built | FuncKind::BuiltNonInterval => SetClass::Reduced,
            FuncKind::Record | FuncKind::Listed | FuncKind::LazyListed => SetClass::Enumerated,
            FuncKind::Lazy
            | FuncKind::LazyAlike
            | FuncKind::NonInterval
            | FuncKind::NotFunction
            | FuncKind::Unknown => {
                if self.settled_as(Asked::Listed, f, frames, next) {
                    SetClass::Enumerated
                } else if self.settled_as(Asked::Keyed, f, frames, next) {
                    SetClass::Reduced
                } else {
                    SetClass::Unknown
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
            SetClass::Lazy(LazyForm::Union | LazyForm::Infinite) => return false,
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
            let inspect = |b: &'a Bind| self.inspect(&b.set, effects, frames, false, next);
            return match binds.as_slice() {
                [b] if self.class(&b.set, frames, next).reduces() == Some(true) => None,
                [b] => Some(inspect(b)),
                _ => Some(SetForm::Product(binds.iter().map(inspect).collect())),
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
