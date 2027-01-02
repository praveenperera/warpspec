//! `IsFiniteSet` of a set TLC keeps lazily, which asks the operands and lists none of them

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind};

use super::super::env::Env;
use super::super::undo::Trial;
use super::super::value::{Demand, all_static};
use super::super::{Halt, R, Spec, St, members, sorts, static_int};
use super::choice::{Arm, Choice};
use crate::pipeline::analysis::{LazySet, SetClass, SetForm};
use crate::pipeline::core_ir::{CoreVal, SetOp, Sort};

/// What `Value.isFinite` gives
#[derive(Clone, Copy, PartialEq, Eq)]
enum Finite {
    Yes,
    No,
    /// TLC's error: a value that is no set, or an operation that bounds no infinite operand
    Fails,
    /// Not told without the run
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
            return self.finite_choice(&choice, st, e).map(Some);
        }
        let form = self.inspected(set, env, st);
        let form = if let SetForm::Sourced(inner) = form {
            *inner
        } else {
            form
        };
        let finite = self.probe(|s| s.finite(form, st).map(Trial::Proof));
        let finite = match finite {
            Ok(finite) => finite,
            Err(Halt::Fails(_) | Halt::Decline(_)) => Finite::Unknown,
            Err(h @ Halt::Halted(_)) => return Err(h),
        };
        if finite == Finite::Unknown {
            return Ok(None);
        }
        // TLC evaluates the operands, and fails where one of them does, before it asks
        self.value_by(set, env, st, Demand::Evaluated)?;
        match finite {
            Finite::Yes => Ok(Some(self.bool(true))),
            Finite::No => Ok(Some(self.bool(false))),
            Finite::Fails => self.fail(
                FaultCause::EvalError,
                "Attempted to check if an operation on a value that is no set is finite".into(),
                id,
            ),
            Finite::Unknown => Ok(None),
        }
    }

    /// `IsFiniteSet` of the set each branch of `choice` gives
    fn finite_choice(&mut self, choice: &Choice<'a>, st: &St, e: &'a Expr) -> R<CoreVal> {
        let finite = |s: &mut Self, set: &'a Expr| {
            let set = std::slice::from_ref(set);
            s.builtin(BuiltinId::IsFiniteSet, set, &choice.env, st, e)
        };
        match choice.first() {
            Arm::Tested { test, set, rest } => {
                let test = self.truth(test, &choice.env, st, choice.what())?;
                self.cond(test, |s| finite(s, set), |s| s.finite_choice(&rest, st, e))
            }
            Arm::Other(set) => finite(self, set),
            Arm::None(case) => self.no_case(case),
        }
    }

    fn finite(&mut self, form: SetForm<'a, Env<'a>>, st: &St) -> R<Finite> {
        Ok(match form {
            SetForm::Interval(..) => Finite::Yes,
            SetForm::Nat | SetForm::Int | SetForm::Strings => Finite::No,
            SetForm::Sourced(base) | SetForm::Subset(base) => self.finite(*base, st)?,
            SetForm::Union { parts, .. } => {
                let mut all = Finite::Yes;
                for part in parts {
                    all = Finite::of_operation(SetOp::Union, all, self.finite(part, st)?);
                }
                all
            }
            SetForm::Intersect(a, b) => {
                let (a, b) = (self.finite(*a, st)?, self.finite(*b, st)?);
                Finite::of_operation(SetOp::Intersect, a, b)
            }
            SetForm::Difference(a, b) => {
                let (a, b) = (self.finite(*a, st)?, self.finite(*b, st)?);
                Finite::of_operation(SetOp::Difference, a, b)
            }
            SetForm::Filter { base, .. } => self.finite(*base, st)?.of_filter(),
            SetForm::IfSets(form) => match form.lazy {
                // what TLC computes of finite sets at once is finite, where computing it does
                // not fail, which evaluating it tells
                LazySet::Operation(op, [a, b]) => {
                    let (a, b) = (self.finite(a, st)?, self.finite(b, st)?);
                    Finite::of_operation(op, a, b)
                }
                LazySet::Filter { base, .. } => self.finite(base, st)?.of_filter(),
                LazySet::BigUnion {
                    sets,
                    parts,
                    frames,
                } => self.finite_union(sets, parts, &frames, st)?,
            },
            // a product of sets asks each, and whether it is empty, which an operation that
            // tests its members may fail to tell
            SetForm::FuncSet(a, b) => match self.finite_product([*a, *b], st)? {
                // one function is finite over any domain where its range has one member
                Finite::No => Finite::Unknown,
                told @ (Finite::Yes | Finite::Fails | Finite::Unknown) => told,
            },
            SetForm::Product(parts) => self.finite_product(parts, st)?,
            SetForm::RecordSet(fields) => {
                self.finite_product(fields.into_iter().map(|(_, s)| s), st)?
            }
            SetForm::BigUnion {
                sets,
                parts,
                frames,
            } => self.finite_union(sets, parts, &frames, st)?,
            SetForm::Value {
                expr,
                frames,
                class,
            } => self.finite_value(expr, &frames, class, st)?,
            SetForm::SharedDomain | SetForm::Sequences(_) | SetForm::BigUnionProduct { .. } => {
                Finite::Unknown
            }
        })
    }

    /// `UnionValue.isFinite`. It lists the sets, which sorts several and so lists each of them,
    /// and then asks one after the other. A union made at once is finite where that fails nowhere
    fn finite_union(
        &mut self,
        sets: &'a [Expr],
        parts: Vec<SetForm<'a, Env<'a>>>,
        env: &Env<'a>,
        st: &St,
    ) -> R<Finite> {
        let id = sets.first().map(Expr::id);
        if sets.len() > 1 {
            let sorting = |s: &mut Self, _| {
                s.listed_sets(sets, env, st)?;
                Ok(s.bool(true))
            };
            if self.each_raises(1, sorting)? {
                return Ok(Finite::Fails);
            }
            let first = self.b.sites().len();
            let values = self.listed_sets(sets, env, st)?;
            let sorted = match all_static(&values) {
                Some(values) => self.set_order(&values, id)?.is_some(),
                None => false,
            };
            if !sorted || self.b.sites().len() != first {
                return Ok(Finite::Unknown);
            }
        }
        let mut all = Finite::Yes;
        for part in parts {
            all = match (all, self.finite(part, st)?) {
                (Finite::Yes, told) | (told, Finite::Yes) => told,
                (Finite::No, Finite::No) => Finite::No,
                (Finite::Fails, Finite::Fails) => Finite::Fails,
                // the first of them TLC asks settles it
                (Finite::No, Finite::Fails) | (Finite::Fails, Finite::No) => Finite::Unknown,
                (Finite::Unknown, _) | (_, Finite::Unknown) => Finite::Unknown,
            };
        }
        Ok(all)
    }

    fn finite_product(
        &mut self,
        factors: impl IntoIterator<Item = SetForm<'a, Env<'a>>>,
        st: &St,
    ) -> R<Finite> {
        // what it gives where no factor is empty, and whether one before may be
        let (mut all, mut may_be_empty) = (Finite::Yes, false);
        for factor in factors {
            let empty = self.told_empty(&factor, st)?;
            let finite = self.finite(factor, st)?;
            match (finite, empty) {
                (Finite::Yes, Some(true)) => return Ok(Finite::Yes),
                (Finite::Yes, Some(false)) => {}
                (Finite::Yes, None) => may_be_empty = true,
                (Finite::No, _) => all = Finite::No,
                (Finite::Fails, _) if !may_be_empty => return Ok(Finite::Fails),
                (Finite::Fails | Finite::Unknown, _) => return Ok(Finite::Unknown),
            }
        }
        Ok(match (all, may_be_empty) {
            (Finite::No, true) => Finite::Unknown,
            (_, _) => all,
        })
    }

    /// Whether TLC finds a factor empty, where it asks that without sorting it
    fn told_empty(&mut self, factor: &SetForm<'a, Env<'a>>, st: &St) -> R<Option<bool>> {
        if let SetForm::Interval(lo, hi, env) = factor {
            let ends = self.or_declined(|s| Ok([s.value(lo, env, st)?, s.value(hi, env, st)?]))?;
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
        if let SetForm::Value { expr, frames, .. } = factor {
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
        // a set TLC lists already is finite, whether or not one value holds its members
        if self.value_class(st, e, env).always_reduces() {
            return Ok(Finite::Yes);
        }
        let v = self.value(e, env, st)?;
        let set = match &v {
            // TLC calls a tuple or a record finite, and some functions it holds
            _ if sorts::kind_of(&v) == Some(sorts::Kind::Function) => None,
            CoreVal::Static(c) => Some(members(c).is_some()),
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
