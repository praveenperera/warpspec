//! TLC runtime identity and observable order, independent of the canonical graph
use crate::{Budget, Dom, Lazy, Origin, RecordForm, Value, fun_sorted, try_sort_by};
use warpspec_value::{Fault, R};

/// Source attachment on a TLC set object
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum SetSource {
    None,
    Expression,
}

/// The outer TLC class used for dispatch, including Java user sets
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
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
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum Normalization {
    Insertion,
    Lazy,
    Normalized,
}

impl<T> crate::Items<(Value, T)> {
    // comparing keys while sorting a domain also normalizes the keys themselves
    fn normalize_keys(&self, b: Budget<'_>) -> R<()> {
        if let Some(f) = self.0.sort_fault() {
            return Err(f.to_fault());
        }
        if self.len() > 1 && self.0.insertion_order().is_some() {
            for (key, _) in self.snapshot_iter() {
                key.normalize_order_in(b)?;
            }
        }
        Ok(())
    }

    /// Normalize the listed domain of a graph with staged images as TLC's getDomain does
    pub fn listed_domain(&self, b: Budget<'_>) -> R<Value> {
        self.normalize_keys(b)?;
        self.0.mark_normalized(b)?;
        Ok(Value::set_sorted(b.items_from(
            self.len(),
            self.iter().map(|(k, _)| k.clone()),
        )?))
    }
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
                _ if l.permutation_listing().is_some_and(crate::Listed::known) => {
                    Normalization::Normalized
                }
                _ if l.permutation_listing().is_some() => Normalization::Insertion,
                Lazy::Held(..) | Lazy::Interval(..) => Normalization::Normalized,
                _ if l.union_listing().is_some_and(crate::Listed::known) => {
                    Normalization::Normalized
                }
                Lazy::Unreduced(_, _, Origin::Filter(_, listed)) if listed.known() => {
                    Normalization::Normalized
                }
                Lazy::Unreduced(_, _, Origin::Enum) if l.sorted_literal().is_some() => {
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

    /// Construct a RecordValue in file order, with canonical fields for lookup and hashing
    pub fn insertion_record(fields: Vec<(crate::Atom, Self)>, b: Budget<'_>) -> R<Self> {
        Self::ordered_record(fields, b, |list, order| {
            if order.is_identity() {
                list.retain_normalized_order();
            } else {
                list.retain_order(order);
            }
        })
    }

    /// Keep the field order recorded by a search whose interner is no longer available
    pub fn replayed_record(fields: Vec<(crate::Atom, Self)>, b: Budget<'_>) -> R<Self> {
        Self::ordered_record(fields, b, crate::list::List::retain_observed)
    }

    fn ordered_record(
        fields: Vec<(crate::Atom, Self)>,
        b: Budget<'_>,
        retain: impl FnOnce(&crate::list::List<(crate::Atom, Self)>, crate::list::InsertionOrder),
    ) -> R<Self> {
        if fields.len() <= 1 {
            return Ok(Self::Rec(b.items(fields)?, RecordForm::Record));
        }
        let mut indices = b.collect(0..fields.len())?;
        try_sort_by(&mut indices, b, |&i, &j| Ok(fields[i].0.cmp(&fields[j].0)))?;
        if indices
            .windows(2)
            .any(|pair| fields[pair[0]].0 == fields[pair[1]].0)
        {
            return Err(Fault::unsupported("duplicate record fields"));
        }
        let order = crate::list::InsertionOrder::invert(&indices, b)?;
        let sorted = b.items_from(fields.len(), indices.into_iter().map(|i| fields[i].clone()))?;
        retain(&sorted.0, order);
        Ok(Self::Rec(sorted, RecordForm::Record))
    }

    /// TLC tuple conversion, including an empty RecordValue and a function on 1..n
    pub fn tuple_items(&self, b: Budget<'_>) -> R<Option<crate::Items<Self>>> {
        match self.tuple_candidate(b)? {
            Self::Seq(xs, _) => Ok(Some(xs)),
            Self::Rec(fs, RecordForm::Record) if fs.is_empty() => Ok(Some(crate::Items::empty())),
            _ => Ok(None),
        }
    }

    // JSON needs the original graph if the tuple check falls through to record conversion
    pub(crate) fn tuple_candidate(&self, b: Budget<'_>) -> R<Self> {
        let Self::LazyFun(id) = self else {
            return Ok(self.clone());
        };
        let eval = b.lazy_eval()?;
        if !crate::tlc_enumerable(&eval.fun_domain(*id)?) {
            return Err(Fault::eval(
                r"To convert a function of form [x \in S |-> f(x)] to a tuple, the set S must be enumerable.",
            ));
        }
        eval.fun_materialize(*id)
    }

    /// Build a FcnRcdValue while retaining its original key order for Java snapshots
    pub fn insertion_function(entries: Vec<(Self, Self)>, b: Budget<'_>) -> R<Self> {
        if entries.len() <= 1 {
            return fun_sorted(entries, Dom::Listed, b);
        }
        let (sorted, order) = match crate::function::prepare_insertion(entries, b)? {
            crate::function::PreparedGraph::Failed(kv) => return Ok(Self::Fun(kv, Dom::Listed)),
            crate::function::PreparedGraph::Sorted(kv, order) => (kv, order),
        };
        let canonical = sorted.len() < crate::LINEAR_SEARCH_THRESHOLD
            && order.is_identity()
            && !sorted.iter().any(|(k, _)| k.contains_mutable_order());
        let v = fun_sorted(sorted, Dom::Listed, b)?;
        if canonical {
            match &v {
                Self::Seq(xs, _) => xs.0.retain_normalized_order(),
                Self::Rec(xs, _) => xs.0.retain_normalized_order(),
                Self::Fun(xs, _) => xs.0.retain_normalized_order(),
                _ => unreachable!(),
            }
        } else {
            match &v {
                Self::Seq(xs, _) => xs.0.retain_order(order),
                Self::Rec(xs, _) => xs.0.retain_order(order),
                Self::Fun(xs, _) => xs.0.retain_order(order),
                _ => unreachable!(),
            }
        }
        Ok(v)
    }

    /// The graph in display order, including TLC's integer key sort during the tuple test
    pub fn print_graph(&self, b: Budget<'_>) -> R<Option<Vec<(Self, Self)>>> {
        match self {
            Self::Fun(kv, _) => b.collect(self.print_entries(kv, false)?.cloned()).map(Some),
            Self::Seq(..) => self.graph(b),
            _ => self.snapshot(b),
        }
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

    /// Whether a comparison can change this container's own iteration order
    pub fn has_mutable_order(&self) -> bool {
        match self {
            Self::Seq(xs, _) => xs.0.has_mutable_order(),
            Self::Rec(xs, _) => xs.0.has_mutable_order(),
            Self::Fun(xs, _) => xs.0.has_mutable_order(),
            _ => false,
        }
    }

    /// Canonical slots in the original iteration order until TLC normalizes this value
    pub fn insertion_order(&self) -> Option<&[usize]> {
        match self {
            Self::Seq(xs, _) => xs.0.insertion_order(),
            Self::Rec(xs, _) => xs.0.insertion_order(),
            Self::Fun(xs, _) => xs.0.insertion_order(),
            _ => None,
        }
    }

    pub(crate) fn sort_fault(&self) -> Option<&warpspec_value::TlcError> {
        if let Self::Fun(xs, _) = self {
            xs.0.sort_fault()
        } else {
            None
        }
    }

    /// Whether this value or any nested part holds an unnormalized insertion-order container
    pub fn contains_mutable_order(&self) -> bool {
        if self.has_mutable_order() {
            return true;
        }
        match self {
            Self::Set(xs) | Self::Seq(xs, _) => xs.iter().any(Self::contains_mutable_order),
            Self::Rec(fs, _) => fs.iter().any(|(_, v)| v.contains_mutable_order()),
            Self::Fun(kv, _) => kv
                .iter()
                .any(|(k, v)| k.contains_mutable_order() || v.contains_mutable_order()),
            Self::Lazy(l) => match &**l {
                Lazy::Perms(base) | Lazy::Subset(base) | Lazy::Union(base) | Lazy::Seq(base) => {
                    base.contains_mutable_order()
                }
                Lazy::FunSet(a, b) | Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                    a.contains_mutable_order() || b.contains_mutable_order()
                }
                Lazy::RecSet(fs) => fs.iter().any(|(_, v)| v.contains_mutable_order()),
                Lazy::Product(xs) => xs.iter().any(Self::contains_mutable_order),
                Lazy::Held(xs, base) => {
                    xs.iter().any(Self::contains_mutable_order) || base.contains_mutable_order()
                }
                Lazy::Unreduced(xs, _, origin) => {
                    xs.iter().any(Self::contains_mutable_order)
                        || match origin {
                            Origin::Filter(s, _) => s.contains_mutable_order(),
                            Origin::Cap(a, b) | Origin::Diff(a, b) => {
                                a.contains_mutable_order() || b.contains_mutable_order()
                            }
                            Origin::Enum => false,
                        }
                }
                Lazy::FailedFilter(base, xs, _) => {
                    base.contains_mutable_order() || xs.iter().any(Self::contains_mutable_order)
                }
                Lazy::Any
                | Lazy::Nat
                | Lazy::Int
                | Lazy::Strings
                | Lazy::Interval(..)
                | Lazy::Filter(_) => false,
            },
            Self::Bool(_) | Self::Int(_) | Self::Str(_) | Self::Model(_) | Self::LazyFun(_) => {
                false
            }
        }
    }

    /// Whether `print_copy` shares an unnormalized container with `self`, as TLC's
    /// `SetEnumValue.deepCopy` (shared set) and `FcnRcdValue.deepCopy` (shared domain keys) do
    fn has_shared_mutable_order(&self) -> bool {
        match self {
            Self::Set(_) | Self::Lazy(_) => self.contains_mutable_order(),
            Self::Seq(xs, _) => xs.iter().any(Self::has_shared_mutable_order),
            Self::Rec(fs, _) => fs.iter().any(|(_, v)| v.has_shared_mutable_order()),
            Self::Fun(kv, _) => kv.iter().any(|(k, v)| {
                (kv.len() > 1 && k.contains_mutable_order()) || v.has_shared_mutable_order()
            }),
            Self::Bool(_) | Self::Int(_) | Self::Str(_) | Self::Model(_) | Self::LazyFun(_) => {
                false
            }
        }
    }

    /// Keep the original order at each use site if startup discards this definition
    pub fn normalize_constant(&self, b: Budget<'_>) -> R<()> {
        let local = crate::list::OrderLog::default();
        let log = b.order_log.unwrap_or(&local);
        log.try_order(|| self.deep_normalize(b.with_mutable_order().with_order_log(log)))
    }

    /// Render a normalized copy without publishing changes to the original function order
    pub fn with_print_copy<T>(
        &self,
        b: Budget<'_>,
        render: impl FnOnce(&Self, Budget<'_>) -> R<T>,
    ) -> R<T> {
        let log = crate::list::OrderLog::default();
        let copy_b = if self.has_shared_mutable_order() {
            b.with_order_log(&log)
        } else {
            b.with_mutable_order().with_order_log(&log)
        };
        log.isolated(|| {
            let copy = self.print_copy(copy_b)?;
            copy.deep_normalize(copy_b)?;
            render(&copy, copy_b)
        })
    }

    // the same function can occur as both a key and an image
    // so restoring order after rendering alone would be too late
    // SetEnumValue.deepCopy returns the set itself, including its shared listing
    fn print_copy(&self, b: Budget<'_>) -> R<Self> {
        b.tick()?;
        Ok(match self {
            Self::Seq(xs, dom) => Self::Seq(
                xs.updated(b.try_collect(xs.iter().map(|v| v.print_copy(b)))?, b)?,
                *dom,
            ),
            Self::Rec(fs, form) => Self::Rec(
                fs.updated(
                    b.try_collect(fs.iter().map(|(n, v)| Ok((n.clone(), v.print_copy(b)?))))?,
                    b,
                )?,
                *form,
            ),
            Self::Fun(kv, dom) => Self::Fun(
                kv.updated(
                    b.try_collect(kv.iter().map(|(k, v)| Ok((k.clone(), v.print_copy(b)?))))?,
                    b,
                )?,
                *dom,
            ),
            _ => self.clone(),
        })
    }

    /// Normalize nested values in snapshot order before normalizing their container
    pub fn deep_normalize(&self, b: Budget<'_>) -> R<()> {
        b.tick()?;
        let visit = |v: &Self| v.deep_normalize(b);
        match self {
            Self::Seq(xs, _) | Self::Set(xs) => xs.snapshot_iter().try_for_each(visit)?,
            Self::Rec(fs, _) => fs.snapshot_iter().try_for_each(|(_, v)| visit(v))?,
            Self::Fun(kv, _) => kv.snapshot_iter().try_for_each(|(_, v)| visit(v))?,
            Self::Lazy(l) => match &**l {
                Lazy::Perms(base) => {
                    visit(base)?;
                    l.list_permutations(b);
                }
                Lazy::Held(_, base)
                | Lazy::Union(base)
                | Lazy::Subset(base)
                | Lazy::FailedFilter(base, ..) => visit(base)?,
                Lazy::Cup(a, c, _) | Lazy::Cap(a, c) | Lazy::Diff(a, c) | Lazy::FunSet(a, c) => {
                    visit(a)?;
                    visit(c)?;
                }
                Lazy::Product(ss) => ss.iter().try_for_each(visit)?,
                Lazy::RecSet(fs) => fs.iter().try_for_each(|(_, v)| visit(v))?,
                Lazy::Unreduced(xs, _, Origin::Enum) => {
                    xs.iter().try_for_each(visit)?;
                    self.members(b)?;
                }
                Lazy::Unreduced(_, _, Origin::Filter(s, _)) => visit(s)?,
                Lazy::Unreduced(_, _, Origin::Cap(a, c) | Origin::Diff(a, c)) => {
                    visit(a)?;
                    visit(c)?;
                }
                Lazy::Filter(id) => visit(&b.lazy_eval()?.filter_base(*id)?)?,
                Lazy::Any
                | Lazy::Nat
                | Lazy::Int
                | Lazy::Strings
                | Lazy::Interval(..)
                | Lazy::Seq(_) => {}
            },
            Self::LazyFun(id) => visit(&b.lazy_eval()?.fun_domain(*id)?)?,
            Self::Bool(_) | Self::Int(_) | Self::Model(_) | Self::Str(_) => {}
        }
        self.normalize_order_in(b)
    }

    /// Normalize the shared function domain or raise its deferred comparison fault
    pub fn normalize_order(&self) -> R<()> {
        self.normalize_order_in(Budget::OUTSIDE_EVAL)
    }
    pub(crate) fn normalize_order_in(&self, b: Budget<'_>) -> R<()> {
        self.normalize_keys(b)?;
        self.mark_normalized(b)
    }

    pub(crate) fn normalize_keys(&self, b: Budget<'_>) -> R<()> {
        if let Self::Fun(kv, _) = self {
            kv.normalize_keys(b)?;
        }
        Ok(())
    }

    pub(crate) fn mark_normalized(&self, b: Budget<'_>) -> R<()> {
        match self {
            Self::Seq(xs, _) => xs.0.mark_normalized(b),
            Self::Rec(xs, _) => xs.0.mark_normalized(b),
            Self::Fun(xs, _) => xs.0.mark_normalized(b),
            _ => Ok(()),
        }
    }

    /// TLC's toFcnRcd normalizes records in place but keeps a function's current order
    pub fn to_fcn_rcd(&self, b: Budget<'_>) -> R<Option<Self>> {
        Ok(Some(match self {
            Self::LazyFun(id) => return b.lazy_eval()?.fun_materialize(*id)?.to_fcn_rcd(b),
            Self::Rec(fields, RecordForm::Record) => {
                self.normalize_order_in(b)?;
                if fields.is_empty() {
                    Self::Seq(crate::Items::empty(), Dom::Listed)
                } else {
                    Self::Rec(fields.clone(), RecordForm::Function)
                }
            }
            Self::Seq(xs, Dom::Tuple) => Self::Seq(xs.clone(), Dom::Interval),
            Self::Seq(xs, Dom::Unbuilt) => Self::Seq(xs.clone(), Dom::Listed),
            Self::Fun(kv, Dom::Unbuilt) => Self::Fun(kv.clone(), Dom::Listed),
            Self::Rec(fields, RecordForm::Function) if fields.0.unbuilt() => {
                Self::Rec(b.items_of(fields)?, RecordForm::Function)
            }
            Self::Seq(..) | Self::Fun(..) | Self::Rec(..) => self.clone(),
            _ => return Ok(None),
        }))
    }

    pub(crate) fn fcn_entries(&self, b: Budget<'_>) -> R<Option<Vec<(Self, Self)>>> {
        match self.to_fcn_rcd(b)? {
            Some(f) => f.snapshot(b),
            None => Ok(None),
        }
    }

    /// Snapshot in the order Java visits the domain, without normalizing the original
    pub fn snapshot(&self, b: Budget<'_>) -> R<Option<Vec<(Self, Self)>>> {
        if let Self::LazyFun(id) = self {
            return b.lazy_eval()?.fun_materialize(*id)?.snapshot(b);
        }
        if let Self::Fun(kv, _) = self {
            return b.collect(kv.snapshot_iter().cloned()).map(Some);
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
                self.normalize_order_in(b)?;
                Ok(self.clone())
            }
        }
    }
}

/// Construct a module exception only after TLC has printed the offending argument
pub fn module_argument(op: &str, expected: &str, value: &Value, b: Budget<'_>) -> Fault {
    match value.to_tla_string(b) {
        Ok(s) => Fault::module(format!(
            "Applying {op} to the following value,\nwhich is not {expected}:\n{}",
            crate::formats::ppr(&s)
        )),
        Err(f) => f,
    }
}

/// Whether structural equality can replace TLC equality in either direction without forcing
pub fn flat_comparable(a: &Value, b: &Value) -> bool {
    use crate::Facts;
    use warpspec_value::{Clash, clash};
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
