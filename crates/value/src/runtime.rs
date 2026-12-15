//! TLC runtime identity and observable order, independent of the canonical graph
use crate::{Budget, Dom, Fault, Lazy, Origin, R, RecordForm, Value, cmp, fun_sorted, try_sort_by};

/// Source attachment on a TLC set object
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum SetSource {
    None,
    Expression,
}

/// The outer TLC class used for dispatch, including Java user sets
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum RuntimeClass {
    Bool,
    Int,
    String,
    Model,
    Tuple,
    Record,
    FcnRcd,
    FcnLambda,
    SetEnum,
    Interval,
    Nat,
    Integers,
    Strings,
    Sequences,
    Any,
    Subset,
    SetOfFcns,
    SetOfRecords,
    SetOfTuples,
    SetCup,
    SetCap,
    SetDiff,
    Union,
    SetPred,
}

/// Whether the current object exposes construction order, a lazy description or sorted entries
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Normalization {
    Insertion,
    Lazy,
    Normalized,
}

impl Value {
    /// Class of the original TLC object even when a listing is cached
    pub fn runtime_class(&self) -> RuntimeClass {
        use RuntimeClass as C;
        match self {
            Self::Bool(_) => C::Bool,
            Self::Int(_) => C::Int,
            Self::Str(_) => C::String,
            Self::Model(_) => C::Model,
            Self::Seq(_, Dom::Tuple) => C::Tuple,
            Self::Rec(_, RecordForm::Record) => C::Record,
            Self::Rec(xs, RecordForm::Function) if xs.0.unbuilt() => C::FcnLambda,
            Self::LazyFun(_) | Self::Seq(_, Dom::Unbuilt) | Self::Fun(_, Dom::Unbuilt) => {
                C::FcnLambda
            }
            Self::Seq(..) | Self::Fun(..) | Self::Rec(..) => C::FcnRcd,
            Self::Set(_) => C::SetEnum,
            Self::Lazy(l) => match &**l {
                Lazy::Any => C::Any,
                Lazy::Perms(_) => C::SetEnum,
                Lazy::Nat => C::Nat,
                Lazy::Int => C::Integers,
                Lazy::Strings => C::Strings,
                Lazy::Seq(_) => C::Sequences,
                Lazy::Interval(..) => C::Interval,
                Lazy::Subset(_) => C::Subset,
                Lazy::FunSet(..) => C::SetOfFcns,
                Lazy::RecSet(_) => C::SetOfRecords,
                Lazy::Product(_) => C::SetOfTuples,
                Lazy::Cup(..) => C::SetCup,
                Lazy::Union(_) => C::Union,
                Lazy::Held(_, base) => base.runtime_class(),
                Lazy::Cap(..) | Lazy::Unreduced(_, _, Origin::Cap(..)) => C::SetCap,
                Lazy::Diff(..) | Lazy::Unreduced(_, _, Origin::Diff(..)) => C::SetDiff,
                Lazy::Unreduced(_, _, Origin::Enum) => C::SetEnum,
                Lazy::Filter(_)
                | Lazy::FailedFilter(..)
                | Lazy::Unreduced(_, _, Origin::Filter(..)) => C::SetPred,
            },
        }
    }

    /// Domain representation of an explicit function or tuple
    pub fn domain_form(&self) -> Option<Dom> {
        match self {
            Self::Seq(_, d) | Self::Fun(_, d) => Some(*d),
            Self::Rec(xs, RecordForm::Function) => Some(if xs.0.unbuilt() {
                Dom::Unbuilt
            } else {
                Dom::Listed
            }),
            Self::LazyFun(_) => Some(Dom::Unbuilt),
            _ => None,
        }
    }

    /// Current iteration state shared by copies of the same function
    pub fn normalization(&self) -> Normalization {
        match self {
            Self::Lazy(l) => match &**l {
                Lazy::Held(..) | Lazy::Interval(..) => Normalization::Normalized,
                _ if l.union_listing().is_some_and(crate::Listed::known) => {
                    Normalization::Normalized
                }
                Lazy::Unreduced(_, _, Origin::Filter(_, listed)) if listed.known() => {
                    Normalization::Normalized
                }
                Lazy::Unreduced(_, _, Origin::Enum) => Normalization::Insertion,
                _ => Normalization::Lazy,
            },
            _ if self.domain_form() == Some(Dom::Unbuilt) => Normalization::Lazy,
            _ if self.insertion_order().is_some() || self.sort_fault().is_some() => {
                Normalization::Insertion
            }
            _ => Normalization::Normalized,
        }
    }

    /// Build a FcnRcdValue while retaining its original key order for Java snapshots
    pub fn insertion_function(entries: Vec<(Self, Self)>, b: Budget<'_>) -> R<Self> {
        if entries.is_empty() {
            return fun_sorted(entries, Dom::Listed, b);
        }
        let mut indices = b.collect(0..entries.len())?;
        if let Err(fault) = try_sort_by(&mut indices, b, |&i, &j| {
            let (x, y) = (&entries[i].0, &entries[j].0);
            let order = cmp(x, y, b)?;
            if cmp(y, x, b)? != order.reverse() {
                return Err(Fault::unsupported("inconsistent function key order"));
            }
            if i != j && order.is_eq() {
                return Err(Fault::eval("duplicate function key"));
            }
            Ok(order)
        }) {
            // a snapshot can inspect the range without ever comparing the keys
            let fault = fault.into_deferred().map_err(crate::Refusal::into_fault)?;
            let kv = b.items(entries)?;
            kv.0.defer_sort(fault);
            return Ok(Self::Fun(kv, Dom::Listed));
        }
        let mut order = b.collect(0..entries.len())?;
        for (slot, &i) in indices.iter().enumerate() {
            order[i] = slot;
        }
        let sorted = b.collect(indices.into_iter().map(|i| entries[i].clone()))?;
        let v = fun_sorted(sorted, Dom::Listed, b)?;
        match &v {
            Self::Seq(xs, _) => xs.0.retain_order(order),
            Self::Rec(xs, _) => xs.0.retain_order(order),
            Self::Fun(xs, _) => xs.0.retain_order(order),
            _ => unreachable!(),
        }
        Ok(v)
    }

    pub(crate) fn snapshot_iter<'a, T>(&'a self, xs: &'a [T]) -> impl Iterator<Item = &'a T> {
        let order = self.insertion_order();
        (0..xs.len()).map(move |i| &xs[order.map_or(i, |p| p[i])])
    }
    // the tuple test sorts a copy only after all keys pass its integer check
    pub(crate) fn print_entries<'a>(
        &'a self,
        kv: &'a [(Self, Self)],
        strict: bool,
    ) -> R<impl Iterator<Item = &'a (Self, Self)>> {
        let order = if kv.iter().all(|(k, _)| matches!(k, Self::Int(_))) {
            if strict && let Some(f) = self.sort_fault() {
                return Err(f.to_fault());
            }
            None
        } else {
            self.insertion_order()
        };
        Ok((0..kv.len()).map(move |i| &kv[order.map_or(i, |p| p[i])]))
    }

    pub(crate) fn insertion_order(&self) -> Option<&[usize]> {
        match self {
            Self::Seq(xs, _) => xs.0.insertion_order(),
            Self::Rec(xs, _) => xs.0.insertion_order(),
            Self::Fun(xs, _) => xs.0.insertion_order(),
            _ => None,
        }
    }

    pub(crate) fn sort_fault(&self) -> Option<&crate::DeferredFault> {
        if let Self::Fun(xs, _) = self {
            xs.0.sort_fault()
        } else {
            None
        }
    }

    /// Normalize the shared function domain or raise its deferred comparison fault
    pub fn normalize_order(&self) -> R<()> {
        if let Some(f) = self.sort_fault() {
            return Err(f.to_fault());
        }
        self.mark_normalized();
        Ok(())
    }

    pub(crate) fn mark_normalized(&self) {
        match self {
            Self::Seq(xs, _) => xs.0.mark_normalized(),
            Self::Rec(xs, _) => xs.0.mark_normalized(),
            Self::Fun(xs, _) => xs.0.mark_normalized(),
            _ => {}
        }
    }

    /// Snapshot in the order Java visits the domain, without normalizing the original
    pub fn snapshot(&self, b: Budget<'_>) -> R<Option<Vec<(Self, Self)>>> {
        if let Self::LazyFun(id) = self {
            return b.lazy_eval()?.fun_materialize(*id)?.snapshot(b);
        }
        if let Self::Fun(kv, _) = self {
            return b.collect(self.snapshot_iter(kv).cloned()).map(Some);
        }
        let graph = self.graph(b)?;
        if let (Some(kv), Some(order)) = (&graph, self.insertion_order()) {
            return b.collect(order.iter().map(|&i| kv[i].clone())).map(Some);
        }
        Ok(graph)
    }

    /// Force just the outer object, leaving the contents and shared domain metadata intact
    pub fn force(&self, b: Budget<'_>) -> R<Self> {
        match self {
            Self::Lazy(_) => self.members(b).map(Self::Set),
            Self::LazyFun(id) => b.lazy_eval()?.fun_materialize(*id),
            _ => {
                self.normalize_order()?;
                Ok(self.clone())
            }
        }
    }
}

/// Construct a module exception only after TLC has printed the offending argument
pub fn module_argument(op: &str, expected: &str, value: &Value, b: Budget<'_>) -> Fault {
    match value.to_tla_string(b) {
        Ok(s) => Fault::module(format!(
            "{op} expected {expected}, got {}",
            crate::formats::ppr(&s)
        )),
        Err(f) => f,
    }
}

/// Whether structural equality can replace TLC equality in either direction without forcing
pub fn flat_comparable(a: &Value, b: &Value) -> bool {
    use crate::{Clash, Facts, clash};
    if let (Some(x), Some(y)) = (a.scalar_top(), b.scalar_top()) {
        return clash(x, y) != Some(Clash::Error);
    }
    if a.normalization() != Normalization::Normalized
        || b.normalization() != Normalization::Normalized
    {
        return false;
    }
    match (a, b) {
        (Value::Seq(xs, _), Value::Seq(ys, _)) => {
            xs.len() != ys.len() || xs.iter().zip(ys.iter()).all(|(x, y)| flat_comparable(x, y))
        }
        (Value::Rec(xs, _), Value::Rec(ys, _)) => {
            xs.len() != ys.len()
                || xs.iter().zip(ys.iter()).any(|(x, y)| x.0 != y.0)
                || xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| flat_comparable(&x.1, &y.1))
        }
        _ => false,
    }
}
