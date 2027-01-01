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
use super::budget::{Budget, ValueSources};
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

    /// Run `operation` as this set's test of the member `x`
    pub(super) fn receive_member(
        &self,
        x: &Value,
        budget: Budget<'_>,
        operation: impl FnOnce() -> Raised<bool>,
    ) -> R<bool> {
        operation().map_err(|Unhandled(fault)| match (budget.sources, &**self, x) {
            // FastTool calls the function before the replay that attaches a
            // source to the product. Its error class decides the initial trace.
            (ValueSources::InitialInvariant, Lazy::Product(_), Value::LazyFun(_)) => fault,
            _ => self.handled(fault, budget),
        })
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
                SetSource::Expression => budget
                    .sources
                    .caught(fault, |fault| fault.wrapped().sourced()),
                SetSource::None => fault,
            },
            Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::LazyFun(_) => fault,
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
