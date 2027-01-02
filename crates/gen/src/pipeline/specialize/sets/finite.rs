//! `IsFiniteSet` of a set TLC keeps lazily, which asks the operands and lists none of them

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};

use super::super::env::Env;
use super::super::undo::Trial;
use super::super::value::{Demand, all_static};
use super::super::{
    Halt, R, Spec, St, is_set, members, sorts, static_bool, static_int, unsupported,
};
use super::choice::{Arm, Choice};
use super::structure::ranked_fields;
use crate::pipeline::analysis::{LazySet, SetClass, SetForm};
use crate::pipeline::core_ir::{CoreVal, SetOp, Sort};

/// What `Value.isFinite` gives
#[derive(Clone, Copy, PartialEq, Eq)]
enum Finite {
    Yes,
    No,
    /// TLC's error: a value that is no set, or an operation that bounds no infinite operand
    Fails,
    /// Not told by the form
    Unknown,
}

impl Finite {
    /// `SetCupValue`, `SetCapValue` and `SetDiffValue.isFinite`. Each asks the left operand
    /// first, and the right one only where the left does not settle the answer
    fn of_operation(op: SetOp, left: Self, right: Self) -> Self {
        match (op, left, right) {
            (_, Self::Fails | Self::Unknown, _) => left,
            (SetOp::Union, Self::Yes, _) => right,
            (SetOp::Union, Self::No, _) => Self::No,
            (SetOp::Intersect | SetOp::Difference, Self::Yes, _) => Self::Yes,
            (SetOp::Intersect, Self::No, Self::No) => Self::Fails,
            (SetOp::Difference, Self::No, Self::Yes) => Self::No,
            (SetOp::Difference, Self::No, Self::No) => Self::Fails,
            (SetOp::Intersect | SetOp::Difference, Self::No, _) => right,
        }
    }

    /// `SetPredValue.isFinite` over this base
    fn of_filter(self) -> Self {
        match self {
            Self::Yes | Self::Unknown => self,
            Self::No | Self::Fails => Self::Fails,
        }
    }
}

/// What is told of a set, apart for each set an `IF` or a `CASE` in it chooses
#[derive(Clone)]
enum Told<'a, T> {
    Is(T),
    /// Nothing, as evaluating the set fails: no guard of this `CASE` holds
    NoCase(&'a Expr),
    /// What the first tells where the test holds, and the second where it does not
    Either(CoreVal, Box<[Self; 2]>),
}

/// What asking a set whether it has a member tells
#[derive(Clone, Copy, PartialEq, Eq)]
enum Emptiness {
    Empty,
    Inhabited,
    /// Not told here, though asking raises nothing
    Untold,
    /// Testing the members may raise TLC's error
    MayFail,
}

impl Emptiness {
    fn of(empty: bool) -> Self {
        match empty {
            true => Self::Empty,
            false => Self::Inhabited,
        }
    }
}

/// The sets a literal names, each with the frames it is evaluated in
type Sets<'a> = Vec<(&'a Expr, Env<'a>)>;

/// Tells something of a set by the form TLC keeps it in
type OfForm<'t, 'a, T> = dyn Fn(&mut Spec<'a>, &SetForm<'a, Env<'a>>) -> R<Told<'a, T>> + 't;

/// Tells something of the set an expression gives
type OfSet<'t, 'a, T> = dyn Fn(&mut Spec<'a>, &'a Expr, &Env<'a>) -> R<Told<'a, T>> + 't;

impl<'a, T> Told<'a, T> {
    /// What `f` tells of each
    fn then<U>(self, f: &mut dyn FnMut(T) -> R<Told<'a, U>>) -> R<Told<'a, U>> {
        match self {
            Self::Is(told) => f(told),
            Self::NoCase(case) => Ok(Told::NoCase(case)),
            Self::Either(test, arms) => {
                let [yes, no] = *arms;
                let arms = [yes.then(f)?, no.then(f)?];
                Ok(Told::Either(test, Box::new(arms)))
            }
        }
    }

    fn all(&self, f: &dyn Fn(&T) -> bool) -> bool {
        match self {
            Self::Is(told) => f(told),
            Self::NoCase(_) => true,
            Self::Either(_, arms) => arms.iter().all(|arm| arm.all(f)),
        }
    }
}

/// What the factors of a product asked so far tell
#[derive(Clone, Copy)]
enum Factors {
    /// What the product is where none of them is empty, and whether one may be
    Open { all: Finite, may_be_empty: bool },
    /// One of them settles it
    Settled(Finite),
}

impl Factors {
    /// With one more factor, `empty` where that is told. TLC asks each whether it is finite, and
    /// empty where it is
    fn and(self, finite: Finite, empty: Emptiness) -> Self {
        let Self::Open { all, may_be_empty } = self else {
            return self;
        };
        match (finite, empty) {
            (Finite::Yes, Emptiness::Empty) => Self::Settled(Finite::Yes),
            (Finite::Yes, Emptiness::Inhabited) => self,
            (Finite::Yes, Emptiness::MayFail) => Self::Settled(Finite::Unknown),
            (Finite::Yes, Emptiness::Untold) => Self::Open {
                all,
                may_be_empty: true,
            },
            (Finite::No, _) => Self::Open {
                all: Finite::No,
                may_be_empty,
            },
            (Finite::Fails, _) if !may_be_empty => Self::Settled(Finite::Fails),
            (Finite::Fails | Finite::Unknown, _) => Self::Settled(Finite::Unknown),
        }
    }

    fn finite(self) -> Finite {
        match self {
            Self::Settled(finite) => finite,
            Self::Open {
                all: Finite::No,
                may_be_empty: true,
            } => Finite::Unknown,
            Self::Open { all, .. } => all,
        }
    }
}

fn named<'a>(sets: &'a [Expr], env: &Env<'a>) -> Sets<'a> {
    sets.iter().map(|set| (set, env.clone())).collect()
}

impl<'a> Spec<'a> {
    /// `IsFiniteSet(set)` where the form TLC keeps `set` in settles it, none where TLC or the
    /// compiler has to list the set first
    pub(in crate::pipeline::specialize) fn finite_lazy(
        &mut self,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<Option<CoreVal>> {
        let id = Some(e.id());
        if self.facts.effects.at(set.id()).any() {
            return Ok(None);
        }
        if let Some((chosen, at)) = self.unwrap_set_tracked(st, set, env)
            && let Some(choice) = Choice::of(chosen, at)
        {
            let finite = self.chosen(&choice, st, &|s, (set, at)| {
                s.builtin(BuiltinId::IsFiniteSet, std::slice::from_ref(set), at, st, e)
            });
            return finite.map(Some);
        }
        let form = self.inspected(set, env, st);
        let told = self.probe(|s| {
            let told = s.finite(&form, st)?;
            Ok(
                match told.all(&|finite: &Finite| *finite != Finite::Unknown) {
                    true => Trial::Kept(Some(told)),
                    false => Trial::Proof(None),
                },
            )
        });
        let told = match told {
            Ok(Some(told)) => told,
            Ok(None) | Err(Halt::Fails(_) | Halt::Decline(_)) => {
                // TLC asks nothing where evaluating an operand fails
                let evaluated = |s: &mut Self| s.value_by(set, env, st, Demand::Evaluated);
                if let Err(Halt::Fails(_)) = self.trial(evaluated) {
                    evaluated(self)?;
                }
                return Ok(None);
            }
            Err(h @ Halt::Halted(_)) => return Err(h),
        };
        // TLC evaluates the operands, and fails where one of them does, before it asks
        self.value_by(set, env, st, Demand::Evaluated)?;
        self.told_finite(&told, id).map(Some)
    }

    fn told_finite(&mut self, told: &Told<'a, Finite>, id: Option<ExprId>) -> R<CoreVal> {
        match told {
            Told::Is(Finite::Yes) => Ok(self.bool(true)),
            Told::Is(Finite::No) => Ok(self.bool(false)),
            Told::Is(Finite::Fails) => self.fail(
                FaultCause::EvalError,
                "Attempted to check if an operation on a value that is no set is finite".into(),
                id,
            ),
            Told::Is(Finite::Unknown) => {
                unsupported(DeclineRule::LazyValue, "whether a set is finite")
            }
            Told::NoCase(case) => self.no_case(case),
            Told::Either(test, arms) => self.cond(
                test.clone(),
                |s| s.told_finite(&arms[0], id),
                |s| s.told_finite(&arms[1], id),
            ),
        }
    }

    /// What `tell` tells of each set `form` chooses, or of `form` itself
    fn told_each<T>(
        &mut self,
        form: &SetForm<'a, Env<'a>>,
        st: &St,
        tell: &OfForm<'_, 'a, T>,
    ) -> R<Told<'a, T>> {
        if let SetForm::Value { expr, frames, .. } = form
            && let Some((chosen, at)) = self.unwrap_set_tracked(st, expr, frames)
            && let Some(choice) = Choice::of(chosen, at)
        {
            return self.told_choice(&choice, st, &|s, set, env| {
                let form = s.inspected(set, env, st);
                s.told_each(&form, st, tell)
            });
        }
        tell(self, form)
    }

    fn told_choice<T>(
        &mut self,
        choice: &Choice<'a>,
        st: &St,
        tell: &OfSet<'_, 'a, T>,
    ) -> R<Told<'a, T>> {
        self.charge(1)?;
        let arm = |s: &mut Self, set: &'a Expr| tell(s, set, &choice.env);
        match choice.first() {
            Arm::Tested { test, set, rest } => {
                // TLC evaluates the test with the operands, which the caller does before it uses
                // what is told. So the test must do nothing here that it would show first
                let sites = self.b.sites().len();
                let test = self.truth(test, &choice.env, st, choice.what())?;
                if self.b.sites().len() != sites {
                    return unsupported(
                        DeclineRule::LazyValue,
                        "whether a set is finite that a failing test chooses",
                    );
                }
                match static_bool(&test) {
                    Some(true) => arm(self, set),
                    Some(false) => self.told_choice(&rest, st, tell),
                    None => {
                        let arms = [arm(self, set)?, self.told_choice(&rest, st, tell)?];
                        Ok(Told::Either(test, Box::new(arms)))
                    }
                }
            }
            Arm::Other(set) => arm(self, set),
            Arm::None(case) => Ok(Told::NoCase(case)),
        }
    }

    fn finite(&mut self, form: &SetForm<'a, Env<'a>>, st: &St) -> R<Told<'a, Finite>> {
        self.told_each(form, st, &|s, form| s.finite_form(form, st))
    }

    fn finite_form(&mut self, form: &SetForm<'a, Env<'a>>, st: &St) -> R<Told<'a, Finite>> {
        Ok(Told::Is(match form {
            SetForm::Interval { .. } => Finite::Yes,
            SetForm::Nat | SetForm::Int | SetForm::Strings => Finite::No,
            // TLC asks whether the elements are finite, and then whether there are none
            SetForm::Sequences(base) => {
                let base = self.finite_and_empty(base, st)?;
                return base.then(&mut |(finite, empty)| {
                    Ok(Told::Is(match (finite, empty) {
                        (Finite::Yes, Emptiness::Empty) => Finite::Yes,
                        (Finite::Yes, Emptiness::Inhabited) => Finite::No,
                        (Finite::Yes, Emptiness::Untold | Emptiness::MayFail) => Finite::Unknown,
                        (Finite::No | Finite::Fails | Finite::Unknown, _) => finite,
                    }))
                });
            }
            SetForm::Sourced(base) | SetForm::Subset(base) => return self.finite(base, st),
            SetForm::Union { parts, .. } => {
                let mut all = Told::Is(Finite::Yes);
                for part in parts {
                    let part = self.finite(part, st)?;
                    all = Self::operated(SetOp::Union, all, &part)?;
                }
                return Ok(all);
            }
            SetForm::Intersect(a, b) => {
                return self.finite_operation(SetOp::Intersect, [a, b], st);
            }
            SetForm::Difference(a, b) => {
                return self.finite_operation(SetOp::Difference, [a, b], st);
            }
            SetForm::Filter { base, .. } => return self.finite_filter(base, st),
            SetForm::IfSets(form) => match &form.lazy {
                // what TLC computes of finite sets at once is finite, where computing it does
                // not fail, which evaluating it tells
                LazySet::Operation(op, [a, b]) => {
                    return self.finite_operation(*op, [a, b], st);
                }
                LazySet::Filter { base, .. } => return self.finite_filter(base, st),
                LazySet::BigUnion { sets, frames, .. } => {
                    return self.finite_union(&named(sets, frames), st);
                }
            },
            SetForm::FuncSet(a, b) => {
                let product = self.finite_product(&mut [&**a, &**b].into_iter(), st)?;
                return product.then(&mut |finite| {
                    Ok(Told::Is(match finite {
                        // one function is finite over any domain where its range has one member
                        Finite::No => Finite::Unknown,
                        Finite::Yes | Finite::Fails | Finite::Unknown => finite,
                    }))
                });
            }
            SetForm::Product(parts) => return self.finite_product(&mut parts.iter(), st),
            SetForm::RecordSet(fields) => {
                let mut named = Vec::with_capacity(fields.len());
                for (name, set) in fields {
                    named.push((self.ranked_name(self.input.program.names.text(*name))?, set));
                }
                let ranked = ranked_fields(named)?;
                return self.finite_product(&mut ranked.iter().map(|(_, set)| *set), st);
            }
            SetForm::BigUnion { sets, frames, .. } => {
                return self.finite_union(&named(sets, frames), st);
            }
            SetForm::Value { expr, frames, .. } | SetForm::Converted { expr, frames } => {
                let class = self.value_class(st, expr, frames);
                // a set TLC lists already is finite, whether or not one value holds its members
                if class.always_reduces() {
                    return Ok(Told::Is(Finite::Yes));
                }
                if let Some(finite) = self.finite_literal_union(expr, frames, st)? {
                    return Ok(finite);
                }
                self.finite_value(expr, frames, class.class, st)?
            }
            SetForm::BigUnionProduct { expr, frames } => {
                match self.finite_literal_union(expr, frames, st)? {
                    Some(finite) => return Ok(finite),
                    None => Finite::Unknown,
                }
            }
            SetForm::SharedDomain => Finite::Unknown,
        }))
    }

    fn finite_filter(&mut self, base: &SetForm<'a, Env<'a>>, st: &St) -> R<Told<'a, Finite>> {
        let base = self.finite(base, st)?;
        base.then(&mut |finite| Ok(Told::Is(finite.of_filter())))
    }

    fn finite_operation(
        &mut self,
        op: SetOp,
        [a, b]: [&SetForm<'a, Env<'a>>; 2],
        st: &St,
    ) -> R<Told<'a, Finite>> {
        let (a, b) = (self.finite(a, st)?, self.finite(b, st)?);
        Self::operated(op, a, &b)
    }

    fn operated(op: SetOp, a: Told<'a, Finite>, b: &Told<'a, Finite>) -> R<Told<'a, Finite>> {
        a.then(&mut |a| {
            let of = &mut |b| Ok(Told::Is(Finite::of_operation(op, a, b)));
            b.clone().then(of)
        })
    }

    /// Whether `e` is finite where it is a `UNION` of sets a literal names
    fn finite_literal_union(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Told<'a, Finite>>> {
        let ExprKind::Builtin(BuiltinId::BigUnion, args) = &e.kind else {
            return Ok(None);
        };
        let [sets] = args.as_slice() else {
            return Ok(None);
        };
        let Some((sets, at)) = self.unwrap_set_tracked(st, sets, env) else {
            return Ok(None);
        };
        let ExprKind::SetEnum(sets) = &sets.kind else {
            return Ok(None);
        };
        self.finite_union(&named(sets, &at), st).map(Some)
    }

    /// `UnionValue.isFinite`. It lists the sets, which sorts several and so lists each of them,
    /// and then asks one after the other. A union made at once is finite where that fails nowhere
    fn finite_union(&mut self, sets: &Sets<'a>, st: &St) -> R<Told<'a, Finite>> {
        for (i, (set, env)) in sets.iter().enumerate() {
            if let Some((chosen, at)) = self.unwrap_set_tracked(st, set, env)
                && let Some(choice) = Choice::of(chosen, at)
            {
                return self.told_choice(&choice, st, &|s, set, env| {
                    let mut sets = sets.clone();
                    sets[i] = (set, env.clone());
                    s.finite_union(&sets, st)
                });
            }
        }
        let parts: Vec<_> = (sets.iter())
            .map(|(set, env)| self.inspected(set, env, st))
            .collect();
        if sets.len() > 1 {
            match self.sorts_sets(sets, &parts, st)? {
                Some(true) => {}
                Some(false) => return Ok(Told::Is(Finite::Fails)),
                None => return Ok(Told::Is(Finite::Unknown)),
            }
        }
        let mut all = Told::Is(Finite::Yes);
        for part in &parts {
            let part = self.finite(part, st)?;
            all = all.then(&mut |all| {
                part.clone().then(&mut |part| {
                    Ok(Told::Is(match (all, part) {
                        (Finite::Yes, told) | (told, Finite::Yes) => told,
                        (Finite::No, Finite::No) => Finite::No,
                        (Finite::Fails, Finite::Fails) => Finite::Fails,
                        // the first of them TLC asks settles it
                        (Finite::No, Finite::Fails) | (Finite::Fails, Finite::No) => {
                            Finite::Unknown
                        }
                        (Finite::Unknown, _) | (_, Finite::Unknown) => Finite::Unknown,
                    }))
                })
            })?;
        }
        Ok(all)
    }

    /// Whether TLC sorts `sets`, of the forms `parts`, or fails, where that is told
    fn sorts_sets(
        &mut self,
        sets: &Sets<'a>,
        parts: &[SetForm<'a, Env<'a>>],
        st: &St,
    ) -> R<Option<bool>> {
        let id = sets.first().map(|(set, _)| set.id());
        let listed = |s: &mut Self| -> R<Vec<CoreVal>> {
            (sets.iter())
                .map(|(set, env)| s.value_by(set, env, st, Demand::Normalized))
                .collect()
        };
        if self.each_raises(1, |s, _| listed(s).map(|_| s.bool(true)))? {
            return Ok(Some(false));
        }
        // an infinite set compares with others and with model values alone, and a listed set with
        // no infinite one. So no order of the two is found without comparing such a pair
        let infinite = |part: &SetForm<'a, Env<'a>>| {
            matches!(
                part,
                SetForm::Nat | SetForm::Int | SetForm::Strings | SetForm::Sequences(_)
            )
        };
        if parts.iter().any(infinite) {
            for (set, env) in sets {
                let set = self.told_quietly(|s| s.value(set, env, st))?;
                if matches!(set, Some(CoreVal::Static(v)) if is_set(&v)) {
                    return Ok(Some(false));
                }
            }
            return Ok(None);
        }
        let Some(values) = self.told_quietly(listed)? else {
            return Ok(None);
        };
        let Some(values) = all_static(&values) else {
            return Ok(None);
        };
        let order = self.told_quietly(|s| s.set_order(&values, id))?;
        Ok(order.flatten().map(|_| true))
    }

    /// What `f` gives where it is certain to and can raise nothing
    fn told_quietly<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        let quiet = self.trial(|s| {
            let sites = s.b.sites().len();
            let told = f(s)?;
            Ok((s.b.sites().len() == sites).then_some(told))
        });
        match quiet {
            Ok(told) => Ok(told),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
            Err(h @ Halt::Halted(_)) => Err(h),
        }
    }

    /// Whether a set is finite, and whether it is empty
    fn finite_and_empty(
        &mut self,
        form: &SetForm<'a, Env<'a>>,
        st: &St,
    ) -> R<Told<'a, (Finite, Emptiness)>> {
        self.told_each(form, st, &|s, form| {
            let empty = match s.told_empty(form, st)? {
                Some(empty) => Emptiness::of(empty),
                None if Self::tests_members(form) => Emptiness::MayFail,
                None => Emptiness::Untold,
            };
            let finite = s.finite_form(form, st)?;
            finite.then(&mut |finite| Ok(Told::Is((finite, empty))))
        })
    }

    /// A product of sets asks each, and whether it is empty, which an operation that tests its
    /// members may fail to tell
    fn finite_product(
        &mut self,
        factors: &mut dyn Iterator<Item = &SetForm<'a, Env<'a>>>,
        st: &St,
    ) -> R<Told<'a, Finite>> {
        let mut all = Told::Is(Factors::Open {
            all: Finite::Yes,
            may_be_empty: false,
        });
        for factor in factors {
            let factor = self.finite_and_empty(factor, st)?;
            all = all.then(&mut |all| {
                let of = &mut |(finite, empty)| Ok(Told::Is(all.and(finite, empty)));
                factor.clone().then(of)
            })?;
        }
        all.then(&mut |all| Ok(Told::Is(all.finite())))
    }

    /// Whether TLC tests the members of `form` to find one
    fn tests_members(form: &SetForm<'a, Env<'a>>) -> bool {
        match form {
            SetForm::Filter { .. }
            | SetForm::Intersect(..)
            | SetForm::Difference(..)
            | SetForm::IfSets(_)
            | SetForm::BigUnion { .. }
            | SetForm::BigUnionProduct { .. }
            | SetForm::SharedDomain => true,
            SetForm::Value { class, .. } => class.reduces() != Some(true),
            SetForm::Union { parts, .. } | SetForm::Product(parts) => {
                parts.iter().any(Self::tests_members)
            }
            SetForm::FuncSet(a, b) => Self::tests_members(a) || Self::tests_members(b),
            SetForm::RecordSet(fields) => fields.iter().any(|(_, set)| Self::tests_members(set)),
            SetForm::Sourced(set) => Self::tests_members(set),
            SetForm::Nat
            | SetForm::Int
            | SetForm::Strings
            | SetForm::Interval { .. }
            | SetForm::Sequences(_)
            | SetForm::Subset(_)
            | SetForm::Converted { .. } => false,
        }
    }

    /// Whether TLC finds a factor empty, where it asks that without sorting it
    fn told_empty(&mut self, factor: &SetForm<'a, Env<'a>>, st: &St) -> R<Option<bool>> {
        if let SetForm::Nat | SetForm::Int | SetForm::Strings | SetForm::Sequences(_) = factor {
            return Ok(Some(false));
        }
        if let SetForm::Interval { lo, hi, frames, .. } = factor {
            let ends =
                self.or_declined(|s| Ok([s.value(lo, frames, st)?, s.value(hi, frames, st)?]))?;
            return Ok(ends.and_then(|[lo, hi]| Some(static_int(&lo)? > static_int(&hi)?)));
        }
        if let SetForm::BigUnion { sets, frames, .. } = factor {
            let mut empty = true;
            for set in *sets {
                let Some(CoreVal::Static(v)) = self.or_declined(|s| s.value(set, frames, st))?
                else {
                    return Ok(None);
                };
                let Some(xs) = members(&v) else {
                    return Ok(None);
                };
                empty &= xs.is_empty();
            }
            return Ok(Some(empty));
        }
        if let SetForm::Value { expr, frames, .. } | SetForm::BigUnionProduct { expr, frames } =
            factor
        {
            if let ExprKind::SetEnum(xs) = &expr.kind {
                return Ok(Some(xs.is_empty()));
            }
            if let Some(CoreVal::Static(v)) = self.or_declined(|s| s.value(expr, frames, st))? {
                return Ok(members(&v).map(|xs| xs.is_empty()));
            }
        }
        Ok(None)
    }

    fn finite_value(&mut self, e: &'a Expr, env: &Env<'a>, class: SetClass, st: &St) -> R<Finite> {
        let v = self.trial(|s| s.value(e, env, st))?;
        let set = match &v {
            // TLC calls a tuple or a record finite, and some functions it holds
            _ if sorts::kind_of(&v) == Some(sorts::Kind::Function) => None,
            CoreVal::Static(c) => Some(is_set(c)),
            CoreVal::Dynamic(_, Sort::Set(_)) => Some(true),
            CoreVal::Dynamic(..) => (sorts::kind_of(&v).is_some()).then_some(false),
        };
        Ok(match set {
            Some(true) if class.reduces() == Some(true) => Finite::Yes,
            Some(false) => Finite::Fails,
            Some(true) | None => Finite::Unknown,
        })
    }
}
