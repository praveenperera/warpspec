//! `Cardinality` of a set TLC counts from its parts

use warpspec_abi::FaultCause;
use warpspec_sema::IntegerPolicy;
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind};
use warpspec_value::canon::{CanonValue, Node};

use super::super::env::Env;
use super::super::value::Demand;
use super::super::{Halt, R, Spec, St, static_int};
use super::choice::{Arm, Choice};
use crate::pipeline::analysis::SetForm;
use crate::pipeline::core_ir::{CoreVal, End};
use crate::pipeline::types::DeclineReason;

/// Why TLC's `size` fails for a set
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Uncounted {
    /// It has more members than the integers count
    Past,
    /// `Nat`, `Int`, `STRING` or a `Seq(S)` has no list of its members
    Infinite,
    /// TLC cannot sort its members
    Unsorted,
}

/// What TLC's `size` gives for a set it does not list
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Size {
    Members(i64),
    /// `size` fails, and `isEmpty` still tells that there is a member
    Nonempty(Uncounted),
    /// `size` and `isEmpty` both fail
    Unsized(Uncounted),
}

/// The sizes of sets made of parts, in integers that end at `max`
#[derive(Clone, Copy)]
struct Sizes {
    max: i64,
}

impl Sizes {
    fn of(self, n: Option<i64>) -> Size {
        n.filter(|n| *n <= self.max)
            .map_or(Size::Nonempty(Uncounted::Past), Size::Members)
    }

    /// `lo..hi`, which TLC sizes to tell whether it is empty
    fn interval(self, lo: i32, hi: i32) -> Size {
        match (i64::from(hi) - i64::from(lo) + 1).max(0) {
            n if n > self.max => Size::Unsized(Uncounted::Past),
            n => Size::Members(n),
        }
    }

    /// The subsets of a set of `base` members
    fn power(self, base: Size) -> Size {
        match base {
            Size::Members(n @ 0..63) => self.of(Some(1 << n)),
            Size::Members(_) => Size::Nonempty(Uncounted::Past),
            Size::Nonempty(why) | Size::Unsized(why) => Size::Nonempty(why),
        }
    }

    /// The functions from a set of `domain` members to one of `range`. TLC asks the domain and
    /// then the range whether it is empty, and answers for a range of one value before it
    /// counts the domain
    fn functions(self, domain: Size, range: Size) -> Size {
        match (domain, range) {
            (Size::Unsized(_), _) => domain,
            (Size::Members(0), _) => Size::Members(1),
            (_, Size::Members(0 | 1) | Size::Nonempty(_) | Size::Unsized(_)) => range,
            (Size::Nonempty(_), Size::Members(_)) => domain,
            (Size::Members(keys), Size::Members(values)) => {
                let keys = u32::try_from(keys).ok();
                self.of(keys.and_then(|keys| values.checked_pow(keys)))
            }
        }
    }

    /// One member from each of `parts`. TLC asks each in order whether it is empty, until one
    /// is, before it multiplies
    fn product(self, parts: &[Size]) -> Size {
        let asked = (parts.iter()).find(|part| matches!(part, Size::Members(0) | Size::Unsized(_)));
        if let Some(settled) = asked {
            return *settled;
        }
        parts
            .iter()
            .fold(Size::Members(1), |size, part| match (size, part) {
                (Size::Members(size), Size::Members(part)) => self.of(size.checked_mul(*part)),
                (Size::Members(_), failed) => *failed,
                (failed, _) => failed,
            })
    }
}

impl<'a> Spec<'a> {
    /// `Cardinality(set)`, which is `call`, where `set` is an interval, a power set, a function
    /// set, a product or a record set of parts known at compile time, or a set TLC fails to list.
    /// TLC multiplies the sizes of the parts and builds no member, so neither `-maxSetSize` nor
    /// how many members the compiler lists says anything about it. None for any other set, whose
    /// members are counted one by one
    pub(in crate::pipeline::specialize) fn unlisted_count(
        &mut self,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
        call: &'a Expr,
    ) -> R<Option<CoreVal>> {
        if self.facts.effects.at(set.id()).any() {
            return Ok(None);
        }
        let id = Some(call.id());
        let size = match self.try_fold(|s| s.size_of_parts(set, env, st)) {
            // what fails or declines here does so again, with its site, where it is evaluated
            Err(Halt::Fails(_) | Halt::Decline(_)) => None,
            size => size?,
        };
        let failed = match size {
            None => {
                return match self.wide_count(set, env, st, id)? {
                    Some(count) => Ok(Some(count)),
                    None => self.uncounted_choice(set, env, st, call),
                };
            }
            Some(Size::Members(n)) => {
                return match i32::try_from(n) {
                    Ok(n) => Ok(Some(CoreVal::Static(self.tree.int(n)))),
                    Err(_) => Err(DeclineReason::IntegerWidth.into()),
                };
            }
            Some(Size::Nonempty(why) | Size::Unsized(why)) => why,
        };
        match (failed, self.input.config.integers) {
            (Uncounted::Past, IntegerPolicy::Math) => Err(DeclineReason::IntegerWidth.into()),
            (Uncounted::Past, IntegerPolicy::Tlc32) => {
                let why = "Overflow when computing the number of elements in a set";
                self.fail(FaultCause::EvalError, why.into(), id)
            }
            (Uncounted::Infinite, IntegerPolicy::Math | IntegerPolicy::Tlc32) => {
                // TLC evaluates the operands, and fails where one of them does, before it counts
                self.value_by(set, env, st, Demand::Evaluated)?;
                let named = self.unwrap_set_tracked(st, set, env);
                let (cause, why) = match named.is_some_and(|(set, _)| is_infinite(set)) {
                    true => (
                        FaultCause::ModuleError,
                        "Attempted to compute cardinality of a value that is not enumerable",
                    ),
                    false => (
                        FaultCause::EvalError,
                        "Attempted to compute the number of elements in an infinite set",
                    ),
                };
                self.fail(cause, why.into(), id)
            }
            (Uncounted::Unsorted, IntegerPolicy::Math | IntegerPolicy::Tlc32) => {
                self.value_by(set, env, st, Demand::Evaluated)?;
                let why = "Attempted to sort a set of members TLC cannot compare";
                self.fail(FaultCause::EvalError, why.into(), id)
            }
        }
    }

    /// Whether the product of `factors` is known to be empty, which TLC tells before it lists any
    pub(in crate::pipeline::specialize) fn empty_product(
        &mut self,
        factors: &'a [Expr],
        env: &Env<'a>,
        st: &St,
    ) -> R<bool> {
        let size = self.try_fold(|s| {
            let parts: R<Option<Vec<Size>>> = (factors.iter())
                .map(|factor| s.part_size(factor, env, st))
                .collect();
            Ok(parts?.map(|parts| s.sizes().product(&parts)))
        });
        match size {
            Ok(size) => Ok(size == Some(Size::Members(0))),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(false),
            Err(h @ Halt::Halted(_)) => Err(h),
        }
    }

    fn sizes(&self) -> Sizes {
        Sizes {
            max: *self.input.config.integers.range().end(),
        }
    }

    /// `Cardinality(set)`, which is `call`, where `set` chooses between sets and TLC fails to
    /// count one of them, which has no value to choose
    fn uncounted_choice(
        &mut self,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
        call: &'a Expr,
    ) -> R<Option<CoreVal>> {
        let Some((chosen, at)) = self.unwrap_set_tracked(st, set, env) else {
            return Ok(None);
        };
        match Choice::of(chosen, at) {
            Some(choice) if self.chooses_infinite(&choice, st)? => {
                self.count_choice(&choice, st, call).map(Some)
            }
            Some(_) | None => Ok(None),
        }
    }

    fn chooses_infinite(&mut self, choice: &Choice<'a>, st: &St) -> R<bool> {
        for set in choice.sets() {
            let infinite = self.trial(|s| {
                s.charge(1)?;
                let size = s.size_of_parts(set, &choice.env, st)?;
                if let Some(Size::Nonempty(why) | Size::Unsized(why)) = size {
                    return Ok(why == Uncounted::Infinite);
                }
                let inner = s.unwrap_set_tracked(st, set, &choice.env);
                match inner.and_then(|(set, env)| Choice::of(set, env)) {
                    Some(inner) => s.chooses_infinite(&inner, st),
                    None => Ok(false),
                }
            });
            match infinite {
                Ok(true) => return Ok(true),
                Ok(false) | Err(Halt::Fails(_) | Halt::Decline(_)) => {}
                Err(h @ Halt::Halted(_)) => return Err(h),
            }
        }
        Ok(false)
    }

    fn count_choice(&mut self, choice: &Choice<'a>, st: &St, call: &'a Expr) -> R<CoreVal> {
        let count = |s: &mut Self, set: &'a Expr| {
            let set = std::slice::from_ref(set);
            s.builtin(BuiltinId::Cardinality, set, &choice.env, st, call)
        };
        match choice.first() {
            Arm::Tested { test, set, rest } => {
                let test = self.truth(test, &choice.env, st, choice.what())?;
                self.cond(test, |s| count(s, set), |s| s.count_choice(&rest, st, call))
            }
            Arm::Other(set) => count(self, set),
            Arm::None(case) => self.no_case(case),
        }
    }

    /// The size of the set `e` is, where TLC tells it from the parts
    fn size_of_parts(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<Size>> {
        let sizes = self.sizes();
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
        if is_infinite(e) {
            return Ok(Some(Size::Nonempty(Uncounted::Infinite)));
        }
        let (parts, ordered): (Vec<&Expr>, bool) = if let ExprKind::Product(xs) = &e.kind {
            (xs.iter().collect(), true)
        } else if let ExprKind::RecordSet(fields) = &e.kind {
            (fields.iter().map(|(_, x)| x).collect(), false)
        } else {
            let form = self.inspected(e, &env, st);
            return Ok(unlistable(&form).then_some(Size::Unsized(Uncounted::Infinite)));
        };
        let parts: R<Option<Vec<Size>>> = (parts.into_iter())
            .map(|part| self.part_size(part, &env, st))
            .collect();
        let Some(parts) = parts? else {
            return Ok(None);
        };
        // TLC asks the fields in the order it keeps their names in, which decides whether it
        // finds the empty one before the one it cannot size
        let is_unsized = |part: &Size| matches!(part, Size::Unsized(_));
        if !ordered && parts.contains(&Size::Members(0)) && parts.iter().any(is_unsized) {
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
        Ok(set.and_then(|set| match set.node() {
            Node::Set(xs) => i64::try_from(xs.len()).ok().map(Size::Members),
            Node::Unsorted(_) => Some(Size::Nonempty(Uncounted::Unsorted)),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        }))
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

/// Whether `e` names a set that is no `Enumerable` in TLC
fn is_infinite(e: &Expr) -> bool {
    matches!(
        &e.kind,
        ExprKind::Builtin(
            BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings | BuiltinId::Seq,
            _
        )
    )
}

/// Whether listing a set of this form is certain to fail, as TLC starts with an infinite set.
/// It takes the lists of both operands of a union, and that of one operand of the others
fn unlistable<F>(form: &SetForm<'_, F>) -> bool {
    match form {
        SetForm::Nat | SetForm::Int | SetForm::Strings | SetForm::Sequences(_) => true,
        SetForm::Sourced(set) | SetForm::KeptDomain { source: set, .. } | SetForm::Subset(set) => {
            unlistable(set)
        }
        SetForm::Union { parts, .. } => parts.iter().any(unlistable),
        SetForm::Intersect(a, b) => match (is_enumerable(a), is_enumerable(b)) {
            (true, _) => unlistable(a),
            (false, true) => unlistable(b),
            (false, false) => true,
        },
        SetForm::Difference(base, _) | SetForm::Filter { base, .. } => unlistable(base),
        SetForm::BigUnion { parts, .. } => match parts.as_slice() {
            [only] => unlistable(only),
            _ => false,
        },
        SetForm::SharedDomain
        | SetForm::Interval { .. }
        | SetForm::FuncSet(..)
        | SetForm::RecordSet(_)
        | SetForm::Product(_)
        | SetForm::IfSets(_)
        | SetForm::BigUnionProduct { .. }
        | SetForm::Converted { .. }
        | SetForm::Value { .. } => false,
    }
}

/// Whether TLC asks a set of this form for its members, though it may then fail to list them
fn is_enumerable<F>(form: &SetForm<'_, F>) -> bool {
    match form {
        SetForm::Nat | SetForm::Int | SetForm::Strings | SetForm::Sequences(_) => false,
        SetForm::Sourced(set) | SetForm::KeptDomain { source: set, .. } => is_enumerable(set),
        SetForm::SharedDomain
        | SetForm::Interval { .. }
        | SetForm::Subset(_)
        | SetForm::FuncSet(..)
        | SetForm::RecordSet(_)
        | SetForm::Product(_)
        | SetForm::Union { .. }
        | SetForm::BigUnion { .. }
        | SetForm::Intersect(..)
        | SetForm::Difference(..)
        | SetForm::IfSets(_)
        | SetForm::Filter { .. }
        | SetForm::BigUnionProduct { .. }
        | SetForm::Converted { .. }
        | SetForm::Value { .. } => true,
    }
}

#[cfg(test)]
mod tests {
    use super::Size::{Members, Nonempty, Unsized};
    use super::Sizes;
    use super::Uncounted::{Infinite, Past, Unsorted};

    #[test]
    fn sizes_follow_tlcs_order_of_tests() {
        let tlc = Sizes {
            max: i32::MAX.into(),
        };
        assert_eq!(tlc.interval(5, 1), Members(0));
        assert_eq!(tlc.interval(1, i32::MAX), Members(i32::MAX.into()));
        assert_eq!(tlc.interval(0, i32::MAX), Unsized(Past));
        assert_eq!(tlc.power(Members(0)), Members(1));
        assert_eq!(tlc.power(Members(30)), Members(1 << 30));
        assert_eq!(tlc.power(Members(31)), Nonempty(Past));
        assert_eq!(tlc.functions(Members(0), Unsized(Past)), Members(1));
        assert_eq!(tlc.functions(Nonempty(Past), Members(1)), Members(1));
        assert_eq!(tlc.functions(Nonempty(Infinite), Members(1)), Members(1));
        assert_eq!(
            tlc.functions(Nonempty(Infinite), Members(2)),
            Nonempty(Infinite)
        );
        assert_eq!(tlc.functions(Members(0), Nonempty(Infinite)), Members(1));
        assert_eq!(
            tlc.functions(Members(1), Nonempty(Infinite)),
            Nonempty(Infinite)
        );
        assert_eq!(
            tlc.functions(Unsized(Infinite), Members(1)),
            Unsized(Infinite)
        );
        assert_eq!(tlc.power(Nonempty(Infinite)), Nonempty(Infinite));
        assert_eq!(tlc.power(Unsized(Infinite)), Nonempty(Infinite));
        assert_eq!(tlc.product(&[Nonempty(Infinite), Members(0)]), Members(0));
        assert_eq!(
            tlc.product(&[Members(1), Nonempty(Infinite)]),
            Nonempty(Infinite)
        );
        assert_eq!(
            tlc.product(&[Unsized(Infinite), Members(0)]),
            Unsized(Infinite)
        );
        assert_eq!(tlc.functions(Nonempty(Past), Members(0)), Members(0));
        assert_eq!(tlc.functions(Unsized(Past), Members(1)), Unsized(Past));
        assert_eq!(tlc.functions(Unsized(Past), Members(0)), Unsized(Past));
        assert_eq!(tlc.functions(Members(6), Members(10)), Members(1_000_000));
        assert_eq!(tlc.functions(Members(10), Members(10)), Nonempty(Past));
        assert_eq!(tlc.functions(Members(1 << 40), Members(2)), Nonempty(Past));
        assert_eq!(tlc.product(&[Nonempty(Past), Members(0)]), Members(0));
        assert_eq!(tlc.product(&[Members(0), Unsized(Past)]), Members(0));
        assert_eq!(tlc.product(&[Unsized(Past), Members(0)]), Unsized(Past));
        assert_eq!(tlc.functions(Nonempty(Unsorted), Members(1)), Members(1));
        assert_eq!(tlc.product(&[Nonempty(Unsorted), Members(0)]), Members(0));
        assert_eq!(
            tlc.product(&[Nonempty(Unsorted), Nonempty(Infinite)]),
            Nonempty(Unsorted)
        );
        assert_eq!(tlc.product(&[Members(100_000); 2]), Nonempty(Past));
        assert_eq!(tlc.product(&[Members(3_000); 2]), Members(9_000_000));
        assert_eq!(tlc.product(&[]), Members(1));
    }

    #[test]
    fn wide_integers_count_further() {
        let math = Sizes { max: i64::MAX };
        assert_eq!(math.interval(i32::MIN, i32::MAX), Members(1 << 32));
        assert_eq!(math.power(Members(62)), Members(1 << 62));
        assert_eq!(math.power(Members(63)), Nonempty(Past));
        assert_eq!(
            math.functions(Members(10), Members(10)),
            Members(10_000_000_000)
        );
        assert_eq!(math.product(&[Members(1 << 32); 2]), Nonempty(Past));
    }
}
