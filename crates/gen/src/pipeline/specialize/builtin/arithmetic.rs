//! Integer operators and intervals, each result inside the integers the run uses

use warpspec_abi::FaultCause;
use warpspec_sema::hir::ExprId;
use warpspec_value::canon::{CanonValue, OpError, ops};
use warpspec_value::integer::Division;
use warpspec_value::{Fault, FaultClass};

use super::super::{Halt, R, Spec, static_int, unsupported};
use crate::pipeline::analysis::Span;
use crate::pipeline::core_ir::{
    Collect, CoreBinOp, CoreExpr, CoreVal, Domain, EffectPhase, IterPlan, SetSource, Sort,
};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// Most integers an interval whose bounds are known only at run time is listed over
const INTERVAL_ROOM: i64 = 256;

/// Factors after which a power of any integer but -1, 0 and 1 is outside 32 bits
const MOST_FACTORS: i32 = 32;

impl<'a> Spec<'a> {
    pub(in crate::pipeline::specialize) fn static_power(
        &mut self,
        set: &CanonValue,
        id: Option<ExprId>,
    ) -> R<CanonValue> {
        let width = self.set_members(set, id)?.len();
        if width > 16 {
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
            (Some(l), Some(h)) => (l, h.min(l.saturating_add(INTERVAL_ROOM - 1))),
            (Some(l), None) => (l, l.saturating_add(INTERVAL_ROOM - 1)),
            (None, Some(h)) => (h.saturating_sub(INTERVAL_ROOM - 1), h),
            (None, None) => (0, INTERVAL_ROOM - 1),
        };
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
        let domain = CoreVal::Static(self.span(least, most, id)?);
        let (bound, x) = self.bound(Domain::Set(domain));
        let plan = IterPlan {
            bounds: vec![bound],
        };
        let body = self.looped(|s| {
            s.block(|s| {
                let from = s.compare(CoreBinOp::Ge, x.clone(), lo, id)?;
                s.short(true, from, |s| s.compare(CoreBinOp::Le, x, hi, id))
            })
        })?;
        self.produce(
            SetSource::Comprehension {
                kind: Collect::Filter,
                plan,
                body,
            },
            Sort::Set(Box::new(Sort::Int)),
            id,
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
            Ok(n) if n <= super::super::MAX_UNROLL => {}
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
                | CoreBinOp::Or => return unsupported("arithmetic of another operator"),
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
        Ok(r)
    }

    /// `\div` (floor division, an error on 0) or `%` (the floor remainder, an error unless the
    /// divisor is positive)
    pub(super) fn divide(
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
        let zero = CoreVal::Static(self.tree.int(0));
        let ok = self.bind(CoreExpr::Binary(cmp, y.clone(), zero), Sort::Bool);
        self.check(ok, FaultCause::ModuleError, label.into(), id)?;
        match div {
            Division::Quotient => {
                let r = self.bind(CoreExpr::Binary(CoreBinOp::Div, x, y), Sort::Int);
                self.in_range(r, id)
            }
            Division::Modulo => Ok(self.bind(CoreExpr::Binary(CoreBinOp::Mod, x, y), Sort::Int)),
        }
    }

    /// `x ^ y`, by repeated multiplication where an operand is known only at run time
    pub(super) fn power(&mut self, x: CoreVal, y: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let x = self.integer(x, FaultCause::EvalError, id)?;
        let y = self.integer(y, FaultCause::EvalError, id)?;
        if let (Some(p), Some(q)) = (static_int(&x), static_int(&y)) {
            return self.integer_result(
                self.input.config.integers.power(i64::from(p), i64::from(q)),
                id,
            );
        }
        let int = |s: &Self, i: i32| CoreVal::Static(s.tree.int(i));
        let (zero, one, two) = (int(self, 0), int(self, 1), int(self, 2));
        let natural = self.compare(CoreBinOp::Ge, y.clone(), zero.clone(), id)?;
        let label = "The second argument of ^ should be a natural number".into();
        self.check(natural, FaultCause::ModuleError, label, id)?;
        let raised = self.compare(CoreBinOp::Gt, y.clone(), zero.clone(), id)?;
        let below = self.compare(CoreBinOp::Lt, x.clone(), zero.clone(), id)?;
        let above = self.compare(CoreBinOp::Gt, x.clone(), zero, id)?;
        let nonzero = self.connect(false, below, above);
        let defined = self.connect(false, raised.clone(), nonzero);
        let label = "0^0 is undefined.".into();
        self.check(defined, FaultCause::ModuleError, label, id)?;

        // the powers of -1, 0 and 1 repeat, so one or two factors give the power. Those of any
        // other integer grow and leave 32 bits by the 32nd factor, which ends the walk there
        let low = self.compare(CoreBinOp::Ge, x.clone(), int(self, -1), id)?;
        let high = self.compare(CoreBinOp::Le, x.clone(), one.clone(), id)?;
        let repeats = self.connect(true, low, high);
        let factors = self.cond(
            repeats,
            |s| {
                let odd = s.divide(Division::Modulo, y.clone(), two.clone(), id)?;
                let repeated = s.arith(CoreBinOp::Sub, two, odd, id)?;
                s.cond(raised, |_| Ok(repeated), |s| s.int(0))
            },
            |s| {
                let most = int(s, MOST_FACTORS);
                let fits = s.compare(CoreBinOp::Le, y.clone(), most.clone(), id)?;
                s.select(fits, y.clone(), most)
            },
        )?;
        let shape = self.shapes.int(Span::new(0, MOST_FACTORS.into()));
        let factors = self.held_as(factors, shape);
        self.position_walk(one, factors, None, id, |s, _, power| {
            s.arith(CoreBinOp::Mul, power, x.clone(), id)
        })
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
            Err(Fault::Overflow(_)) if self.phase == EffectPhase::State => {
                Err(DeclineReason::StateArithmetic.into())
            }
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
                | FaultClass::Unsupported => {
                    unsupported(format!("an integer operation raising {:?}", f.class()))
                }
            },
        }
    }
}
