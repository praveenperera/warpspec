//! `Cardinality` of a set TLC counts from its parts

use warpspec_abi::FaultCause;
use warpspec_sema::IntegerPolicy;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
use warpspec_value::canon::CanonValue;

use super::super::env::Env;
use super::super::{Halt, R, Spec, St, members, static_int};
use crate::pipeline::core_ir::{CoreVal, End};
use crate::pipeline::types::DeclineReason;

/// What TLC's `size` gives for a set it does not list
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Size {
    Members(i64),
    /// More members than the integers count, where TLC still tells that there is one
    Past,
    /// An interval of that many, which TLC sizes to tell whether it is empty
    PastInterval,
}

/// The sizes of sets made of parts, in integers that end at `max`
#[derive(Clone, Copy)]
struct Sizes {
    max: i64,
}

impl Sizes {
    fn of(self, n: Option<i64>) -> Size {
        n.filter(|n| *n <= self.max)
            .map_or(Size::Past, Size::Members)
    }

    /// `lo..hi`
    fn interval(self, lo: i32, hi: i32) -> Size {
        match (i64::from(hi) - i64::from(lo) + 1).max(0) {
            n if n > self.max => Size::PastInterval,
            n => Size::Members(n),
        }
    }

    /// The subsets of a set of `base` members
    fn power(self, base: Size) -> Size {
        match base {
            Size::Members(n @ 0..63) => self.of(Some(1 << n)),
            Size::Members(_) | Size::Past | Size::PastInterval => Size::Past,
        }
    }

    /// The functions from a set of `domain` members to one of `range`. TLC asks the domain and
    /// then the range whether it is empty, and answers for a range of one value before it
    /// counts the domain
    fn functions(self, domain: Size, range: Size) -> Size {
        match (domain, range) {
            (Size::PastInterval, _) => Size::Past,
            (Size::Members(0), _) => Size::Members(1),
            (_, Size::Members(0)) => Size::Members(0),
            (_, Size::Members(1)) => Size::Members(1),
            (Size::Members(keys), Size::Members(values)) => {
                let keys = u32::try_from(keys).ok();
                self.of(keys.and_then(|keys| values.checked_pow(keys)))
            }
            (Size::Past, _) | (_, Size::Past | Size::PastInterval) => Size::Past,
        }
    }

    /// One member from each of `parts`. TLC asks each in order whether it is empty, until one
    /// is, before it multiplies
    fn product(self, parts: &[Size]) -> Size {
        let asked =
            (parts.iter()).find(|part| matches!(part, Size::Members(0) | Size::PastInterval));
        match asked {
            Some(Size::Members(n)) => return Size::Members(*n),
            Some(Size::Past | Size::PastInterval) => return Size::Past,
            None => {}
        }
        parts
            .iter()
            .fold(Size::Members(1), |size, part| match (size, part) {
                (Size::Members(size), Size::Members(part)) => self.of(size.checked_mul(*part)),
                (Size::Past | Size::PastInterval, _) | (_, Size::Past | Size::PastInterval) => {
                    Size::Past
                }
            })
    }
}

impl<'a> Spec<'a> {
    /// `Cardinality(e)` where `e` is an interval, a power set, a function set, a product or a
    /// record set of parts known at compile time. TLC multiplies the sizes of the parts and
    /// builds no member, so neither `-maxSetSize` nor how many members the compiler lists says
    /// anything about it. None for any other set, whose members are counted one by one
    pub(in crate::pipeline::specialize) fn unlisted_count(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        if self.facts.effects.at(e.id()).any() {
            return Ok(None);
        }
        let size = match self.try_fold(|s| s.size_of_parts(e, env, st)) {
            // what fails or declines here does so again, with its site, where it is evaluated
            Err(Halt::Fails(_) | Halt::Decline(_)) => None,
            size => size?,
        };
        match size {
            None => Ok(None),
            Some(Size::Members(n)) => match i32::try_from(n) {
                Ok(n) => Ok(Some(CoreVal::Static(self.tree.int(n)))),
                Err(_) => Err(DeclineReason::IntegerWidth.into()),
            },
            Some(Size::Past | Size::PastInterval) => match self.input.config.integers {
                IntegerPolicy::Math => Err(DeclineReason::IntegerWidth.into()),
                IntegerPolicy::Tlc32 => {
                    let why = "Overflow when computing the number of elements in a set";
                    self.fail(FaultCause::EvalError, why.into(), id)
                }
            },
        }
    }

    /// The size of the set `e` is, where TLC tells it from the parts
    fn size_of_parts(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<Size>> {
        let sizes = Sizes {
            max: *self.input.config.integers.range().end(),
        };
        let Some((e, env)) = self.unwrap_set_tracked(st, e, env) else {
            return Ok(None);
        };
        if let ExprKind::Builtin(BuiltinId::Range, args) = &e.kind
            && let [lo, hi] = args.as_slice()
        {
            let (lo, hi) = (self.known(lo, &env, st)?, self.known(hi, &env, st)?);
            let end = |v: Option<CanonValue>| static_int(&CoreVal::Static(v?));
            return Ok((end(lo).zip(end(hi))).map(|(lo, hi)| sizes.interval(lo, hi)));
        }
        if let ExprKind::Builtin(BuiltinId::Subset, args) = &e.kind
            && let [base] = args.as_slice()
        {
            return Ok(self
                .part_size(base, &env, st)?
                .map(|base| sizes.power(base)));
        }
        if let ExprKind::FuncSet(domain, range) = &e.kind {
            let domain = self.part_size(domain, &env, st)?;
            let range = self.part_size(range, &env, st)?;
            return Ok((domain.zip(range)).map(|(domain, range)| sizes.functions(domain, range)));
        }
        let (parts, ordered): (Vec<&Expr>, bool) = if let ExprKind::Product(xs) = &e.kind {
            (xs.iter().collect(), true)
        } else if let ExprKind::RecordSet(fields) = &e.kind {
            (fields.iter().map(|(_, x)| x).collect(), false)
        } else {
            return Ok(None);
        };
        let parts: R<Option<Vec<Size>>> = (parts.into_iter())
            .map(|part| self.part_size(part, &env, st))
            .collect();
        let Some(parts) = parts? else {
            return Ok(None);
        };
        // TLC asks the fields in the order it keeps their names in, which decides whether it
        // finds the empty one before the interval it cannot size
        if !ordered && parts.contains(&Size::Members(0)) && parts.contains(&Size::PastInterval) {
            return Ok(None);
        }
        Ok(Some(sizes.product(&parts)))
    }

    /// The size of one part, which may be another such set
    fn part_size(&mut self, part: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<Size>> {
        if let Some(size) = self.size_of_parts(part, env, st)? {
            return Ok(Some(size));
        }
        let set = self.known(part, env, st)?;
        let listed = set.and_then(|set| members(&set));
        Ok(listed
            .and_then(|xs| i64::try_from(xs.len()).ok())
            .map(Size::Members))
    }

    /// The value of `e` where compile time knows it and evaluating it takes no code
    pub(super) fn known(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<CanonValue>> {
        let block = self.block(|s| s.value(e, env, st))?;
        Ok(match block.end {
            End::Yield(CoreVal::Static(v)) if block.stmts.is_empty() => Some(v),
            End::Yield(_) | End::Raise(_) | End::If { .. } => None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Size::{Members, Past, PastInterval};
    use super::Sizes;

    #[test]
    fn sizes_follow_tlcs_order_of_tests() {
        let tlc = Sizes {
            max: i32::MAX.into(),
        };
        assert_eq!(tlc.interval(5, 1), Members(0));
        assert_eq!(tlc.interval(1, i32::MAX), Members(i32::MAX.into()));
        assert_eq!(tlc.interval(0, i32::MAX), PastInterval);
        assert_eq!(tlc.power(Members(0)), Members(1));
        assert_eq!(tlc.power(Members(30)), Members(1 << 30));
        assert_eq!(tlc.power(Members(31)), Past);
        assert_eq!(tlc.functions(Members(0), PastInterval), Members(1));
        assert_eq!(tlc.functions(Past, Members(1)), Members(1));
        assert_eq!(tlc.functions(Past, Members(0)), Members(0));
        assert_eq!(tlc.functions(PastInterval, Members(1)), Past);
        assert_eq!(tlc.functions(PastInterval, Members(0)), Past);
        assert_eq!(tlc.functions(Members(6), Members(10)), Members(1_000_000));
        assert_eq!(tlc.functions(Members(10), Members(10)), Past);
        assert_eq!(tlc.functions(Members(1 << 40), Members(2)), Past);
        assert_eq!(tlc.product(&[Past, Members(0)]), Members(0));
        assert_eq!(tlc.product(&[Members(0), PastInterval]), Members(0));
        assert_eq!(tlc.product(&[PastInterval, Members(0)]), Past);
        assert_eq!(tlc.product(&[Members(100_000); 2]), Past);
        assert_eq!(tlc.product(&[Members(3_000); 2]), Members(9_000_000));
        assert_eq!(tlc.product(&[]), Members(1));
    }

    #[test]
    fn wide_integers_count_further() {
        let math = Sizes { max: i64::MAX };
        assert_eq!(math.interval(i32::MIN, i32::MAX), Members(1 << 32));
        assert_eq!(math.power(Members(62)), Members(1 << 62));
        assert_eq!(math.power(Members(63)), Past);
        assert_eq!(
            math.functions(Members(10), Members(10)),
            Members(10_000_000_000)
        );
        assert_eq!(math.product(&[Members(1 << 32); 2]), Past);
    }
}
