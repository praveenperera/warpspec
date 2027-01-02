//! `Cardinality` of a set TLC counts from its parts
//!
//! TLC's `size()` lists no interval, powerset, or set of functions, records or tuples: it asks
//! its parts whether they are empty and how many members they have. [`Parts`] asks them in the
//! order the interpreter's `tlc_size` does in `crates/tlc-value/src/val/size.rs`, so a set larger
//! than this pass lists has its count, and a count past the selected integers its error

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Expr, ExprId};
use warpspec_sema::startup::IntegerPolicy;
use warpspec_value::canon::{CanonValue, Node, RankedFields};

use super::super::env::Env;
use super::super::sets::ranked_fields;
use super::super::{Halt, R, Spec, St, static_int, unsupported};
use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::SetForm;
use crate::pipeline::core_ir::CoreVal;
use crate::pipeline::types::DeclineReason;

/// A set known at compile time, by what TLC asks of it to count it
enum Parts {
    NoSet,
    Listed(u64),
    Interval(i32, i32),
    Subset(Box<Parts>),
    Functions(Box<Parts>, Box<Parts>),
    Records(RankedFields<Parts>),
    Tuples(Vec<Parts>),
}

/// Why a set has no count
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Uncounted {
    NoSet,
    /// More members than the selected integers count
    Past,
}

/// The counts the selected integers hold
#[derive(Clone, Copy)]
struct Counts {
    most: u64,
}

impl Counts {
    fn of(integers: IntegerPolicy) -> Self {
        Self {
            most: integers.range().end().unsigned_abs(),
        }
    }

    fn checked(self, n: Option<u64>) -> Result<u64, Uncounted> {
        n.filter(|n| *n <= self.most).ok_or(Uncounted::Past)
    }

    fn is_empty(self, set: &Parts) -> Result<bool, Uncounted> {
        match set {
            Parts::NoSet => Err(Uncounted::NoSet),
            Parts::Listed(n) => Ok(*n == 0),
            Parts::Interval(..) => Ok(self.size(set)? == 0),
            Parts::Subset(_) => Ok(false),
            Parts::Functions(domain, range) => Ok(!self.is_empty(domain)? && self.is_empty(range)?),
            Parts::Records(fields) => self.any_empty(fields.iter().map(|(_, s)| s)),
            Parts::Tuples(parts) => self.any_empty(parts.iter()),
        }
    }

    fn any_empty<'p>(self, parts: impl Iterator<Item = &'p Parts>) -> Result<bool, Uncounted> {
        for part in parts {
            if self.is_empty(part)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn size(self, set: &Parts) -> Result<u64, Uncounted> {
        match set {
            Parts::NoSet => Err(Uncounted::NoSet),
            Parts::Listed(n) => Ok(*n),
            Parts::Interval(lo, hi) => {
                let (lo, hi) = (i64::from(*lo), i64::from(*hi));
                self.checked(Some((hi - lo + 1).max(0).unsigned_abs()))
            }
            Parts::Subset(base) => {
                let n = self.size(base)?;
                self.checked(u32::try_from(n).ok().and_then(|n| 1u64.checked_shl(n)))
            }
            Parts::Functions(domain, range) => {
                if self.is_empty(domain)? {
                    return Ok(1);
                }
                if self.is_empty(range)? {
                    return Ok(0);
                }
                let range = self.size(range)?;
                if range == 1 {
                    return Ok(1);
                }
                let domain = self.size(domain)?;
                self.checked(
                    u32::try_from(domain)
                        .ok()
                        .and_then(|n| range.checked_pow(n)),
                )
            }
            Parts::Records(fields) => {
                self.product(&fields.iter().map(|(_, s)| s).collect::<Vec<_>>())
            }
            Parts::Tuples(parts) => self.product(&parts.iter().collect::<Vec<_>>()),
        }
    }

    fn product(self, parts: &[&Parts]) -> Result<u64, Uncounted> {
        if self.any_empty(parts.iter().copied())? {
            return Ok(0);
        }
        parts.iter().try_fold(1u64, |n, part| {
            self.checked(n.checked_mul(self.size(part)?))
        })
    }
}

impl<'a> Spec<'a> {
    /// `Cardinality(set)` from the parts of a set TLC never lists to count it, or none where
    /// `set` is another kind of set or its parts are not all known here
    pub(super) fn counted(
        &mut self,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        if self.facts.effects.at(set.id()).any() {
            return Ok(None);
        }
        let mut form = self.inspected(set, env, st);
        while let SetForm::Sourced(inner) = form {
            form = *inner;
        }
        if !matches!(
            form,
            SetForm::Interval(..)
                | SetForm::Subset(_)
                | SetForm::FuncSet(..)
                | SetForm::RecordSet(_)
                | SetForm::Product(_)
        ) {
            return Ok(None);
        }
        let parts = match self.attempt(|s| s.parts(form, st)) {
            Ok(parts) => parts,
            // evaluating the set whole gives the same error or its own refusal
            Err(Halt::Fails(_) | Halt::Decline(_)) => return Ok(None),
            Err(h @ Halt::Halted(_)) => return Err(h),
        };
        let integers = self.input.config.integers;
        match Counts::of(integers).size(&parts) {
            Ok(n) => self.count(n).map(Some),
            Err(Uncounted::NoSet) => self.fail(
                FaultCause::EvalError,
                "Attempted to compute the number of elements of a value that is not a set".into(),
                id,
            ),
            Err(Uncounted::Past) => match integers {
                IntegerPolicy::Math => Err(DeclineReason::IntegerWidth.into()),
                IntegerPolicy::Tlc32 => self.fail(
                    FaultCause::EvalError,
                    "Overflow when computing the number of elements in a set".into(),
                    id,
                ),
            },
        }
    }

    /// `n` as a compiled integer
    pub(super) fn count(&mut self, n: u64) -> R<CoreVal> {
        match i32::try_from(n) {
            Ok(n) => Ok(CoreVal::Static(self.tree.int(n))),
            Err(_) => Err(DeclineReason::IntegerWidth.into()),
        }
    }

    fn parts(&mut self, form: SetForm<'a, Env<'a>>, st: &St) -> R<Parts> {
        self.charge(1)?;
        Ok(match form {
            SetForm::Sourced(inner) | SetForm::KeptDomain { source: inner, .. } => {
                self.parts(*inner, st)?
            }
            SetForm::Interval(lo, hi, env) => {
                let lo = self.bound_of(lo, &env, st)?;
                let hi = self.bound_of(hi, &env, st)?;
                Parts::Interval(lo, hi)
            }
            SetForm::Subset(base) => Parts::Subset(Box::new(self.parts(*base, st)?)),
            SetForm::FuncSet(domain, range) => {
                let domain = self.parts(*domain, st)?;
                let range = self.parts(*range, st)?;
                Parts::Functions(Box::new(domain), Box::new(range))
            }
            SetForm::RecordSet(fields) => {
                let mut out = Vec::with_capacity(fields.len());
                for (n, s) in fields {
                    let name = self.ranked_name(self.input.program.names.text(n))?;
                    out.push((name, self.parts(s, st)?));
                }
                Parts::Records(ranked_fields(out)?)
            }
            SetForm::Product(parts) => Parts::Tuples(
                parts
                    .into_iter()
                    .map(|p| self.parts(p, st))
                    .collect::<R<_>>()?,
            ),
            SetForm::Value { expr, frames, .. } => match self.value(expr, &frames, st)? {
                CoreVal::Static(v) => listed(&v),
                CoreVal::Dynamic(..) => return unknown_parts(),
            },
            SetForm::SharedDomain
            | SetForm::Nat
            | SetForm::Int
            | SetForm::Strings
            | SetForm::Sequences(_)
            | SetForm::Union { .. }
            | SetForm::Intersect(..)
            | SetForm::Difference(..)
            | SetForm::Filter { .. }
            | SetForm::BigUnionProduct { .. } => return unknown_parts(),
        })
    }

    fn bound_of(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<i32> {
        let v = self.value(e, env, st)?;
        let v = self.integer(v, FaultCause::EvalError, Some(e.id()))?;
        static_int(&v).map_or_else(unknown_parts, Ok)
    }
}

fn unknown_parts<T>() -> R<T> {
    unsupported(
        DeclineRule::RuntimeOperand,
        "the size of a set whose parts only the run knows",
    )
}

fn listed(v: &CanonValue) -> Parts {
    match v.node() {
        Node::Set(xs) => Parts::Listed(xs.len() as u64),
        Node::Bool(_)
        | Node::Int(_)
        | Node::Str(_)
        | Node::Model(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => Parts::NoSet,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TLC: Counts = Counts {
        most: i32::MAX as u64,
    };
    const MATH: Counts = Counts {
        most: i64::MAX as u64,
    };

    fn interval(n: i32) -> Parts {
        Parts::Interval(1, n)
    }

    fn tuples<const N: usize>(parts: [Parts; N]) -> Parts {
        Parts::Tuples(parts.into())
    }

    fn functions(domain: Parts, range: Parts) -> Parts {
        Parts::Functions(Box::new(domain), Box::new(range))
    }

    #[test]
    fn each_integer_policy_counts_up_to_its_last_integer() {
        let square = || tuples([interval(65_536), interval(65_536)]);
        let subset = |n| Parts::Subset(Box::new(interval(n)));
        let wide = || Parts::Interval(-2_147_483_647, 1);
        let cases = [
            (interval(65_537), Ok(65_537), Ok(65_537)),
            (interval(0), Ok(0), Ok(0)),
            (wide(), Err(Uncounted::Past), Ok(2_147_483_649)),
            (square(), Err(Uncounted::Past), Ok(1 << 32)),
            (subset(30), Ok(1 << 30), Ok(1 << 30)),
            (subset(31), Err(Uncounted::Past), Ok(1 << 31)),
            (subset(62), Err(Uncounted::Past), Ok(1 << 62)),
            (subset(63), Err(Uncounted::Past), Err(Uncounted::Past)),
            (subset(64), Err(Uncounted::Past), Err(Uncounted::Past)),
            (
                functions(interval(40), Parts::Listed(2)),
                Err(Uncounted::Past),
                Ok(1 << 40),
            ),
            (
                functions(wide(), Parts::Listed(1)),
                Err(Uncounted::Past),
                Ok(1),
            ),
            (functions(square(), Parts::Listed(1)), Ok(1), Ok(1)),
            (functions(interval(9), Parts::Listed(0)), Ok(0), Ok(0)),
            (functions(Parts::Listed(0), square()), Ok(1), Ok(1)),
            // an empty part is found before any size is multiplied, and an interval past the
            // range before the empty part after it
            (tuples([square(), Parts::Listed(0)]), Ok(0), Ok(0)),
            (
                tuples([wide(), Parts::Listed(0)]),
                Err(Uncounted::Past),
                Ok(0),
            ),
            (tuples([Parts::Listed(0), Parts::NoSet]), Ok(0), Ok(0)),
            (
                tuples([interval(2), Parts::NoSet]),
                Err(Uncounted::NoSet),
                Err(Uncounted::NoSet),
            ),
        ];
        for (i, (set, tlc, math)) in cases.iter().enumerate() {
            assert_eq!(TLC.size(set), *tlc, "case {i} with 32-bit integers");
            assert_eq!(MATH.size(set), *math, "case {i} with 64-bit integers");
        }
    }
}
