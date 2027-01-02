//! Lazy functions and filters the evaluator owns, and the callbacks that force them

use std::hash::Hash;
use warpspec_value::error::Fault;
use warpspec_value::error::R;
use warpspec_value::error::TlcError;

use super::Value;
use super::budget::Budget;
use super::items::Items;

/// Opaque handle to a lazy function (`FcnLambdaValue`) owned by the evaluator
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LazyFunId(pub u32);

/// Opaque handle to a lazy set filter (`SetPredValue`) owned by the evaluator
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LazyFilterId(pub u32);

/// Why a [`Lazy::FailedFilter`] stops: what its predicate raised on the member after the ones
/// that passed
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FilterFailure {
    error: TlcError,
    filter: FailedFilterUse,
}

/// The filter a [`FilterFailure`] came from, and what raising the failure does with it
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum FailedFilterUse {
    /// Nothing keeps the filter, as in a state another worker sent
    Lost,
    /// The filter tests a member the failure alone says nothing of
    Tests(LazyFilterId),
    /// The filter also meets the failure again where each use raises it
    Raises(LazyFilterId),
}

impl FilterFailure {
    /// A failure of a filter nothing keeps, which every use raises as it was met
    pub fn new(error: TlcError) -> Self {
        Self {
            error,
            filter: FailedFilterUse::Lost,
        }
    }

    /// A failure of `filter` every use raises as it was met
    pub fn of(error: TlcError, filter: LazyFilterId) -> Self {
        Self {
            error,
            filter: FailedFilterUse::Tests(filter),
        }
    }

    /// A failure each use of `filter` meets again by running the predicate where the use is, so
    /// that TLC's call stack there holds the predicate's expressions
    pub fn met_again(error: TlcError, filter: LazyFilterId) -> Self {
        Self {
            error,
            filter: FailedFilterUse::Raises(filter),
        }
    }

    /// What the predicate raised
    pub fn error(&self) -> &TlcError {
        &self.error
    }

    /// The filter that failed, where something keeps it
    pub fn filter(&self) -> Option<LazyFilterId> {
        match self.filter {
            FailedFilterUse::Lost => None,
            FailedFilterUse::Tests(id) | FailedFilterUse::Raises(id) => Some(id),
        }
    }

    /// Whether a use that reaches the failure runs the predicate again to raise it
    pub fn met_again_by_use(&self) -> bool {
        matches!(self.filter, FailedFilterUse::Raises(_))
    }

    /// Raises the failure for a use that reached it
    pub fn raise(&self, budget: Budget<'_>) -> Fault {
        let filter = match self.filter {
            FailedFilterUse::Lost | FailedFilterUse::Tests(_) => return self.error.to_fault(),
            FailedFilterUse::Raises(filter) => filter,
        };
        match budget
            .lazy_eval()
            .and_then(|eval| eval.filter_elements(filter))
        {
            Err(fault) => fault,
            Ok(_) => Fault::Internal("a filter whose predicate failed before lists".into()),
        }
    }
}

/// Evaluator callbacks for opaque lazy functions (`FcnLambdaValue`) and lazy set filters
/// (`SetPredValue`) held inside [`Value`]
pub trait LazyEval {
    /// `x \in filter`: tests `x \in S` then `P(x)` as TLC's `SetPredValue.member` does
    fn filter_member(&self, id: LazyFilterId, x: &Value) -> R<bool>;
    /// Base set `S` of `{x \in S : P}`
    fn filter_base(&self, id: LazyFilterId) -> R<Value>;
    /// Lists a lazy filter to a `Value::Set` (TLC's `SetPredValue.toSetEnum`), raising
    /// `Fault::Eval` when `S` is non-enumerable
    fn filter_materialize(&self, id: LazyFilterId) -> R<Value>;
    /// The entries TLC's `SetPredValue.elements()` meets: each entry of `S`'s own walk, repeats
    /// included, whose predicate holds, with no growing vector
    fn filter_elements(&self, id: LazyFilterId) -> R<Items<Value>>;
    /// Whether a lazy filter has no elements (TLC's `SetPredValue.isEmpty()`), evaluating
    /// `P` only up to the first passing element and raising `Fault::Eval` on non-enumerable `S`
    fn filter_is_empty(&self, id: LazyFilterId) -> R<bool>;
    /// `DOMAIN f` for a lazy function (TLC's `FcnLambdaValue.getDomain`)
    fn fun_domain(&self, id: LazyFunId) -> R<Value>;
    /// What the pending `EXCEPT`s of an unbuilt function hold, each one's value and then the keys
    /// of its path, as `FcnLambdaValue.deepNormalize` visits them
    fn fun_updates(&self, _id: LazyFunId) -> Vec<Value> {
        Vec::new()
    }
    /// A filter TLC cannot list as `SetPredValue.toString` writes it, none where the
    /// evaluator does not know the constructor's source
    fn filter_source(&self, _id: LazyFilterId) -> R<Option<String>> {
        Ok(None)
    }
    /// A function TLC cannot list as `FcnLambdaValue.toString` writes it, none where the
    /// evaluator does not know the constructor's source
    fn fun_source(&self, _id: LazyFunId) -> R<Option<String>> {
        Ok(None)
    }
    /// `f[k]` for a lazy function (TLC's `FcnLambdaValue.select`): `Ok(None)` outside domain
    fn fun_select(&self, id: LazyFunId, k: &Value) -> R<Option<Value>>;
    /// Try TupleValue conversion without publishing a function graph
    fn fun_tuple(&self, id: LazyFunId, b: Budget<'_>) -> R<Option<Items<Value>>> {
        let domain = self.fun_domain(id)?;
        if !crate::tlc_enumerable(&domain) {
            return Err(Fault::eval(
                r"To convert a function of form [x \in S |-> f(x)] to a tuple, the set S must be enumerable.",
            ));
        }
        let mut items = Vec::new();
        for (i, key) in domain.members(b)?.iter().enumerate() {
            if !matches!(key, Value::Int(n) if *n > 0 && usize::try_from(*n).ok() == i.checked_add(1))
            {
                return Ok(None);
            }
            let Some(item) = self.fun_select(id, key)? else {
                return Ok(None);
            };
            b.push(&mut items, item)?;
        }
        b.items(items).map(Some)
    }
    /// The graph a lazy function was already converted to
    fn fun_graph(&self, _id: LazyFunId) -> Option<Value> {
        None
    }
    /// The graph every later use of the function reads, where TLC is known to have built it.
    /// None while TLC may hold the function unbuilt, or where its parameters still decide an
    /// operation the graph alone does not
    fn fun_built(&self, _id: LazyFunId) -> Option<Value> {
        None
    }
    /// Evaluate entries without attaching a graph to the function.
    fn fun_graph_copy(&self, id: LazyFunId) -> R<Value> {
        if let Some(graph) = self.fun_graph(id) {
            return Ok(graph);
        }
        let Value::LazyFun(copy) = self.fun_print_copy(id)? else {
            return Err(Fault::unsupported("a lambda copied as another value"));
        };
        self.fun_materialize(copy)
    }
    /// Copy a function for printing without converting the original
    fn fun_print_copy(&self, _id: LazyFunId) -> R<Value> {
        Err(Fault::unsupported(
            "copying a lazy function without its evaluator",
        ))
    }
    /// Materializes a lazy function to a concrete function value (TLC's `FcnLambdaValue.toFcnRcd`),
    /// raising `Fault::Eval` when a domain is non-enumerable or overflows 32 bits
    fn fun_materialize(&self, id: LazyFunId) -> R<Value>;

    /// FcnLambdaValue.toString attempts conversion even inside a diagnostic.
    /// A model error selects the constructor text, not a different error.
    fn fun_for_message(&self, id: LazyFunId) -> R<Option<Value>> {
        match self.fun_materialize(id) {
            Ok(graph) => Ok(Some(graph)),
            Err(f) if f.is_tlc_error() => Ok(None),
            Err(f) => Err(f),
        }
    }
}
