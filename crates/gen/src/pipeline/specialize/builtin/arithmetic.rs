//! Integer operators and intervals, each result inside the integers the run uses

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::ExprId;
use warpspec_value::canon::{CanonValue, OpError, ops};
use warpspec_value::integer::Division;
use warpspec_value::{Fault, FaultClass};

use super::super::{Halt, R, Spec, static_int, unsupported};
use crate::pipeline::analysis::Span;
use crate::pipeline::core_ir::{
    ArenaOp, Collect, CoreBinOp, CoreExpr, CoreVal, Domain, IterPlan, SetSource, Sort,
};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// How far past its known end an interval may reach where no stored form bounds the other one
const INTERVAL_ROOM: i64 = 256;

/// Most members of a set whose subsets are listed at compile time
pub(in crate::pipeline::specialize) const LISTED_POWER: usize = 16;

/// Most integers an interval whose ends are known only at run time is listed over
const TESTED_RUN: i64 = 256;

impl<'a> Spec<'a> {
    pub(in crate::pipeline::specialize) fn static_power(
        &mut self,
        set: &CanonValue,
        id: Option<ExprId>,
    ) -> R<CanonValue> {
        let width = self.set_members(set, id)?.len();
        if width > LISTED_POWER {
            return super::super::too_large("SUBSET of a set", Some(width), id);
        }
        self.op(ops::subset::<_, OpError>(self.tree, set), id)
    }

    /// `lo..hi` as the set of its members. Bounds known only at run time choose them among the
    /// integers the stored forms allow them, in the ascending order TLC lists an interval in, and
    /// one holding another integer stops the run
    pub(in crate::pipeline::specialize) fn interval(
        &mut self,
        lo: &CoreVal,
        hi: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let lo = self.integer(lo.clone(), FaultCause::EvalError, id)?;
        let hi = self.integer(hi.clone(), FaultCause::EvalError, id)?;
        if let (Some(lo), Some(hi)) = (static_int(&lo), static_int(&hi)) {
            return self.span(lo.into(), hi.into(), id).map(CoreVal::Static);
        }
        let (a, b) = (self.range_of(&lo), self.range_of(&hi));
        let (least, most) = match (a.lo, b.hi) {
            (Some(l), Some(h)) if h < l => {
                return self.op(self.tree.set(Vec::new()), id).map(CoreVal::Static);
            }
            (Some(l), Some(h)) => (l, h),
            (Some(l), None) => (l, l.saturating_add(INTERVAL_ROOM - 1)),
            (None, Some(h)) => (h.saturating_sub(INTERVAL_ROOM - 1), h),
            (None, None) => (0, INTERVAL_ROOM - 1),
        };
        if (a.lo.is_none() || b.hi.is_none())
            && self.facts.options().wider.set_whole
            && self.has_arena()
        {
            return self.on_arena_or_trap(ArenaOp::Interval, [lo, hi], id);
        }
        let int = |s: &Self, i: i64| i32::try_from(i).map(|i| CoreVal::Static(s.tree.int(i)));
        let (Ok(low), Ok(high)) = (int(self, least), int(self, most)) else {
            return super::super::too_large("an interval", None, id);
        };
        let inside = |s: &mut Self| {
            let from = s.compare(CoreBinOp::Ge, lo.clone(), low, id)?;
            let to = s.compare(CoreBinOp::Le, hi.clone(), high, id)?;
            let fits = s.connect(true, from, to);
            // an empty interval lists nothing, wherever its bounds lie
            let empty = s.compare(CoreBinOp::Gt, lo.clone(), hi.clone(), id)?;
            Ok::<_, Halt>(s.connect(false, empty, fits))
        };
        let covered = Span::new(least, most);
        if a.lo.is_none_or(|l| covered.lo.is_some_and(|c| l < c))
            || b.hi.is_none_or(|h| covered.hi.is_some_and(|c| h > c))
        {
            let fits = inside(self)?;
            self.trap_unless(
                fits,
                TrapReason::IntervalRoom,
                "an interval wider than its register",
                id,
            )?;
        }
        if !usize::try_from(most - least).is_ok_and(|n| n < self.max_listed()) {
            return super::super::too_large("an interval", None, id);
        }
        // a few integers are tested against the bounds, and a loop goes over the others
        let listed = most - least < TESTED_RUN;
        let domain = match listed {
            true => Domain::Set(CoreVal::Static(self.span(least, most, id)?)),
            false => Domain::Interval {
                lo: lo.clone(),
                hi: hi.clone(),
            },
        };
        let (bound, x) = self.bound(domain);
        let plan = IterPlan {
            bounds: vec![bound],
        };
        let kind = if listed {
            Collect::Filter
        } else {
            Collect::Map
        };
        let body = self.looped(|s| {
            if !listed {
                return s.block(|_| Ok(x));
            }
            s.block(|s| {
                let from = s.compare(CoreBinOp::Ge, x.clone(), lo, id)?;
                s.short(true, from, |s| s.compare(CoreBinOp::Le, x, hi, id))
            })
        })?;
        self.produce(
            SetSource::Comprehension { kind, plan, body },
            Sort::Set(Box::new(Sort::Int)),
            id,
        )
    }

    /// The most members `lo..hi` may have, none where no stored form bounds its ends
    pub(in crate::pipeline::specialize) fn interval_most(
        &mut self,
        lo: &CoreVal,
        hi: &CoreVal,
    ) -> Option<u64> {
        let (least, most) = (self.range_of(lo).lo?, self.range_of(hi).hi?);
        u64::try_from(most.saturating_sub(least).saturating_add(1).max(0)).ok()
    }

    /// How many members `lo..hi` has, as `IntervalValue.size` counts them. A run whose interval
    /// has more than 32 bits count stops
    pub(in crate::pipeline::specialize) fn interval_size(
        &mut self,
        lo: &CoreVal,
        hi: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (Some(l), Some(h)) = (static_int(lo), static_int(hi)) {
            let n = (i64::from(h) - i64::from(l) + 1).max(0);
            return match i32::try_from(n) {
                Ok(n) => Ok(CoreVal::Static(self.tree.int(n))),
                Err(_) => super::super::too_large("an interval", usize::try_from(n).ok(), id),
            };
        }
        let fits = (self.interval_most(lo, hi)).is_some_and(|n| i32::try_from(n).is_ok());
        let empty = self.compare(CoreBinOp::Gt, lo.clone(), hi.clone(), id)?;
        self.cond(
            empty,
            |s| s.int(0),
            |s| {
                let apart = s.bind(
                    CoreExpr::Binary(CoreBinOp::Sub, hi.clone(), lo.clone()),
                    Sort::Int,
                );
                if !fits {
                    let most = CoreVal::Static(s.tree.int(i32::MAX));
                    let counted = s.bind(
                        CoreExpr::Binary(CoreBinOp::Lt, apart.clone(), most),
                        Sort::Bool,
                    );
                    s.trap_unless(
                        counted,
                        TrapReason::Capacity,
                        "an interval of more members than 32 bits count",
                        id,
                    )?;
                }
                let one = s.int(1)?;
                Ok(s.bind(CoreExpr::Binary(CoreBinOp::Add, apart, one), Sort::Int))
            },
        )
    }

    /// The set of the integers from `lo` to `hi`
    pub(in crate::pipeline::specialize) fn span(
        &mut self,
        lo: i64,
        hi: i64,
        id: Option<ExprId>,
    ) -> R<CanonValue> {
        // an empty interval has no members; a length past usize is past the cap too
        match usize::try_from((hi - lo + 1).max(0)) {
            Ok(n) if n <= self.max_listed() => {}
            Ok(n) => return super::super::too_large("an interval", Some(n), id),
            Err(_) => return super::super::too_large("an interval", None, id),
        }
        let xs = (lo..=hi)
            .map(|i| i32::try_from(i).map(|i| self.tree.int(i)))
            .collect::<Result<Vec<_>, _>>();
        let Ok(xs) = xs else {
            return super::super::too_large("an interval", None, id);
        };
        self.op(self.tree.set(xs), id)
    }

    /// Fold with the startup policy, or guard the wide result before its next use
    pub(in crate::pipeline::specialize) fn arith(
        &mut self,
        op: CoreBinOp,
        x: CoreVal,
        y: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let x = self.integer(x, FaultCause::EvalError, id)?;
        let y = self.integer(y, FaultCause::EvalError, id)?;
        if let (Some(p), Some(q)) = (static_int(&x), static_int(&y)) {
            let (p, q) = (i64::from(p), i64::from(q));
            let integers = self.input.config.integers;
            let r = match op {
                CoreBinOp::Add => integers.add(p, q),
                CoreBinOp::Sub => integers.subtract(p, q),
                CoreBinOp::Mul => integers.multiply(p, q),
                CoreBinOp::Eq
                | CoreBinOp::Ne
                | CoreBinOp::Lt
                | CoreBinOp::Le
                | CoreBinOp::Gt
                | CoreBinOp::Ge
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
                | CoreBinOp::Or => {
                    return unsupported(
                        DeclineRule::UnprovenOperation,
                        "arithmetic of another operator",
                    );
                }
            };
            return self.integer_result(r, id);
        }
        let r = self.bind(CoreExpr::Binary(op, x, y), Sort::Int);
        self.in_range(r, id)
    }

    /// Every canonical leaf fits i32, so even a product fits i64. Guard each
    /// intermediate before it can feed another operation on any target
    fn in_range(&mut self, r: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let span = self.range_of(&r);
        let fits = |x: Option<i64>| x.is_some_and(|x| i32::try_from(x).is_ok());
        if fits(span.lo) && fits(span.hi) {
            return Ok(r);
        }
        let lo = CoreVal::Static(self.tree.int(i32::MIN));
        let hi = CoreVal::Static(self.tree.int(i32::MAX));
        let ge = self.bind(CoreExpr::Binary(CoreBinOp::Ge, r.clone(), lo), Sort::Bool);
        let le = self.bind(CoreExpr::Binary(CoreBinOp::Le, r.clone(), hi), Sort::Bool);
        let ok = self.connect(true, ge, le);
        let first = self.b.sites().len();
        match self.input.config.integers {
            warpspec_sema::IntegerPolicy::Math => self.trap_unless(
                ok,
                TrapReason::Capacity,
                "integer exceeds the canonical width",
                id,
            )?,
            warpspec_sema::IntegerPolicy::Tlc32 => self.check(
                ok,
                FaultCause::ModuleError,
                "Overflow: TLC's integers are 32-bit".into(),
                id,
            )?,
        }
        (self.overflows).extend(self.b.sites()[first..].iter().map(|site| site.id));
        Ok(r)
    }

    /// `\div` (floor division, an error on 0) or `%` (the floor remainder, an error unless the
    /// divisor is positive)
    pub(in crate::pipeline::specialize) fn divide(
        &mut self,
        div: Division,
        x: CoreVal,
        y: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let x = self.integer(x, FaultCause::EvalError, id)?;
        let y = self.integer(y, FaultCause::EvalError, id)?;
        match (static_int(&x), static_int(&y), div) {
            (Some(p), Some(q), _) => {
                return self.integer_result(
                    self.input
                        .config
                        .integers
                        .divide(div, i64::from(p), i64::from(q)),
                    id,
                );
            }
            // the one quotient that can leave 32 bits is a negation
            (None, Some(-1), Division::Quotient) => {
                let zero = CoreVal::Static(self.tree.int(0));
                return self.arith(CoreBinOp::Sub, zero, x, id);
            }
            (None, Some(_), _) | (_, None, _) => {}
        }
        let (cmp, label) = match div {
            Division::Quotient => (CoreBinOp::Ne, "The second argument of \\div is 0."),
            Division::Modulo => (
                CoreBinOp::Gt,
                "The second argument of % should be a positive number",
            ),
        };
        let positive = self.range_of(&y).lo.is_some_and(|lo| lo > 0);
        if !positive {
            let zero = CoreVal::Static(self.tree.int(0));
            let ok = self.bind(CoreExpr::Binary(cmp, y.clone(), zero), Sort::Bool);
            self.check(ok, FaultCause::ModuleError, label.into(), id)?;
        }
        match div {
            // it is no further from 0 than `x`
            Division::Quotient if positive => {
                Ok(self.bind(CoreExpr::Binary(CoreBinOp::Div, x, y), Sort::Int))
            }
            Division::Quotient => {
                let r = self.bind(CoreExpr::Binary(CoreBinOp::Div, x, y), Sort::Int);
                self.in_range(r, id)
            }
            Division::Modulo => Ok(self.bind(CoreExpr::Binary(CoreBinOp::Mod, x, y), Sort::Int)),
        }
    }

    /// `x ^ y` on values known at compile time
    pub(super) fn power(&mut self, x: CoreVal, y: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let x = self.integer(x, FaultCause::EvalError, id)?;
        let y = self.integer(y, FaultCause::EvalError, id)?;
        let (Some(p), Some(q)) = (static_int(&x), static_int(&y)) else {
            return unsupported(
                DeclineRule::RuntimeOperand,
                "an exponent of values known only at run time",
            );
        };
        self.integer_result(
            self.input.config.integers.power(i64::from(p), i64::from(q)),
            id,
        )
    }

    /// The value of an integer operation on known operands, or TLC's error it raises here
    pub(super) fn integer_result(
        &mut self,
        r: Result<i64, Fault>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match r {
            Ok(v) => match i32::try_from(v) {
                Ok(v) => Ok(CoreVal::Static(self.tree.int(v))),
                Err(_) => Err(DeclineReason::IntegerWidth.into()),
            },
            Err(f) if f.is_refusal() => Err(DeclineReason::IntegerWidth.into()),
            Err(f) => match f.class() {
                FaultClass::Internal => {
                    unreachable!("pure integer operations have no engine state")
                }
                FaultClass::Module | FaultClass::Overflow => {
                    let label = f.message().to_owned();
                    self.fail(FaultCause::ModuleError, label, id)
                }
                FaultClass::Core
                | FaultClass::Sourced
                | FaultClass::Undefined
                | FaultClass::Assert
                | FaultClass::MaybeEval
                | FaultClass::Unsupported => unsupported(
                    DeclineRule::CertainFailure,
                    format!("an integer operation raising {:?}", f.class()),
                ),
            },
        }
    }
}
