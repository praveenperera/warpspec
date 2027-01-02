//! The boundary between a value's own operation and the operation's caller
//!
//! TLC's sets run `equals`, `compareTo`, `size`, `member`, `fingerPrint` and `toString` inside
//! a handler of the receiver, which wraps any exception in a `FingerprintException` where the
//! receiver has a source. The handler belongs to the receiver alone: `toSetEnum` has none, so a
//! fault listing the right operand of `a.equals(b)` leaves through `a`

use crate::SetSource;
use warpspec_value::error::Fault;
use warpspec_value::error::R;

use super::Value;
use super::budget::Budget;
use super::lazy::{Lazy, LazySet};

/// A fault raised inside a receiver's operation, before the receiver's handler
///
/// Only this module turns one back into a [`Fault`], so an operation that returns
/// [`Raised`] cannot reach its caller without the handler
pub(super) struct Unhandled(Fault);

impl From<Fault> for Unhandled {
    fn from(fault: Fault) -> Self {
        Self(fault)
    }
}

/// The result of an operation still inside its receiver
pub(super) type Raised<T> = Result<T, Unhandled>;

impl LazySet {
    /// Run `operation` as this set's own
    pub(super) fn receive<T>(
        &self,
        budget: Budget<'_>,
        operation: impl FnOnce() -> Raised<T>,
    ) -> R<T> {
        operation().map_err(|Unhandled(fault)| self.handled(fault, budget))
    }

    // CallStackTool copies SetPredValue without its source. A held set
    // delegates to the original object, which still owns its source
    fn handled(&self, fault: Fault, budget: Budget<'_>) -> Fault {
        match &**self {
            Lazy::Any
            | Lazy::Perms(_)
            | Lazy::Held(..)
            | Lazy::Filter(_)
            | Lazy::FailedFilter(..) => fault,
            Lazy::Interval(..)
            | Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Seq(_)
            | Lazy::Subset(_)
            | Lazy::FunSet(..)
            | Lazy::RecSet(_)
            | Lazy::Product(_)
            | Lazy::Cup(..)
            | Lazy::Cap(..)
            | Lazy::Diff(..)
            | Lazy::Union(_)
            | Lazy::Unreduced(..) => self.caught(fault, budget),
        }
    }
}

impl Value {
    /// Run `operation` as this value's own
    ///
    /// Only a lazy set records whether it has a source. For any other set, tuple, record or
    /// function, the evaluator tells it through `source`, asked once a fault needs it
    #[inline]
    pub(super) fn receive<T>(
        &self,
        budget: Budget<'_>,
        source: impl FnOnce() -> SetSource,
        operation: impl FnOnce() -> Raised<T>,
    ) -> R<T> {
        operation().map_err(|Unhandled(fault)| match self {
            Value::Lazy(set) => set.handled(fault, budget),
            Value::Set(_) | Value::Seq(..) | Value::Rec(..) | Value::Fun(..) => match source() {
                SetSource::Expression => budget.caught(fault, |fault| fault.wrapped().sourced()),
                SetSource::None => fault,
            },
            Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::LazyFun(_)
            | Value::Misread(_) => fault,
        })
    }
}

impl Value {
    /// Run `operation`, an operation of this value that the evaluator does part of itself
    ///
    /// `source` tells whether TLC gave this value a source. A lazy set records its own
    #[inline]
    pub fn receiving<T>(
        &self,
        source: impl FnOnce() -> SetSource,
        budget: Budget<'_>,
        operation: impl FnOnce() -> R<T>,
    ) -> R<T> {
        self.receive(budget, source, || Ok(operation()?))
    }
}

/// The source of a value whose evaluator is not there to tell it
pub(super) fn unrecorded() -> SetSource {
    SetSource::None
}

/// A fault raised inside a receiver's operation
pub(super) fn raise<T>(fault: Fault) -> Raised<T> {
    Err(fault.into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::val::ValueSources;

    /// With no sources no handler runs, so an error keeps the class it was raised with whatever
    /// set it leaves. Where a handler runs, only a set an expression built replaces the class
    #[test]
    fn only_a_source_replaces_the_class_an_error_was_raised_with() {
        let interval = || Value::Lazy(LazySet::new(Lazy::Interval(1, 2)));
        let of_a_module = [
            Lazy::Interval(1, 2),
            Lazy::Nat,
            Lazy::Int,
            Lazy::Strings,
            Lazy::Seq(interval()),
        ];
        let of_an_expression = [
            Lazy::Subset(interval()),
            Lazy::FunSet(interval(), interval()),
            Lazy::Product(vec![interval(), interval()]),
            Lazy::cup(interval(), interval()),
        ];
        let raised = [
            Fault::eval("core"),
            Fault::Method("method".into()),
            Fault::undefined("undefined"),
            Fault::module("module"),
            Fault::overflow("overflow"),
            Fault::assert("assert"),
        ];
        let tracked = Budget::TLC32_TEST;
        let fast = tracked.with_sources(ValueSources::None);
        let leaves = |set: &LazySet, fault: &Fault, budget| {
            set.receive(budget, || raise::<()>(fault.clone()))
                .expect_err("the fault raised inside")
        };
        for fault in &raised {
            for set in of_a_module.clone().map(LazySet::new) {
                assert_eq!(&leaves(&set, fault, fast), fault);
                assert_eq!(&leaves(&set, fault, tracked), fault);
            }
            for set in of_an_expression.clone().map(LazySet::new) {
                assert_eq!(&leaves(&set, fault, fast), fault);
                let wrapped = Fault::Sourced(fault.message().into());
                assert_eq!(leaves(&set, fault, tracked), wrapped);
            }
        }
        let refusal = Fault::unsupported("refusal");
        for set in of_an_expression.map(LazySet::new) {
            assert_eq!(leaves(&set, &refusal, tracked), refusal);
        }
    }
}
