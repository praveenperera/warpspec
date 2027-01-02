//! TLC runtime identity and observable order, independent of the canonical graph
use crate::order::{Normalizer, Order, OrderLog, Slots};
use crate::{
    Budget, Dom, Items, Lazy, LazySet, Origin, RecordForm, Value, fun_sorted, try_sort_by,
};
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

impl crate::Items<(Value, Value)> {
    // comparing keys while sorting a domain also normalizes the keys themselves
    fn normalize_keys(&self, n: Normalizer<'_>, b: Budget<'_>) -> R<()> {
        if let Some(f) = self.order().sort_fault() {
            return Err(f.to_fault());
        }
        if self.len() > 1 && self.order().visiting().is_some() {
            for (key, _) in self.snapshot_iter() {
                key.normalize_with(n, b)?;
            }
        }
        Ok(())
    }
}

/// The values whose functions TLC converts when it prints a lazy set
enum Shown<'v> {
    /// The members of a set TLC has listed, in the order it prints them
    Members(&'v Items<Value>),
    /// The sets it is built from
    Operands(Vec<&'v Value>),
    /// None, or members only a predicate or a listing TLC has not made can name
    Opaque,
}

fn shown_set(l: &LazySet) -> Shown<'_> {
    match &**l {
        // SetEnumValue.toString sorts the set first, which a set of one member does not need
        Lazy::Unreduced(xs, _, Origin::Enum) => match l.sorted_literal() {
            Some(sorted) => Shown::Members(sorted),
            None if xs.len() <= 1 => Shown::Members(xs),
            None => Shown::Opaque,
        },
        Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => Shown::Members(xs),
        Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => {
            Shown::Operands(vec![s])
        }
        Lazy::FunSet(x, y) | Lazy::Cup(x, y, _) | Lazy::Cap(x, y) | Lazy::Diff(x, y) => {
            Shown::Operands(vec![x, y])
        }
        Lazy::RecSet(fs) => Shown::Operands(fs.iter().map(|(_, s)| s).collect()),
        Lazy::Product(ss) => Shown::Operands(ss.iter().collect()),
        Lazy::Any
        | Lazy::Interval(..)
        | Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Filter(_)
        | Lazy::FailedFilter(..) => Shown::Opaque,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CopyMode {
    Print,
    Graph,
}

impl RuntimeClass {
    /// The class as TLC's errors name it
    pub fn java_name(self) -> &'static str {
        use RuntimeClass as C;
        match self {
            C::Bool => "tlc2.value.impl.BoolValue",
            C::Int => "tlc2.value.impl.IntValue",
            C::String => "tlc2.value.impl.StringValue",
            C::Model => "tlc2.value.impl.ModelValue",
            C::Tuple => "tlc2.value.impl.TupleValue",
            C::Record => "tlc2.value.impl.RecordValue",
            C::FcnRcd => "tlc2.value.impl.FcnRcdValue",
            C::FcnLambda => "tlc2.value.impl.FcnLambdaValue",
            C::SetEnum => "tlc2.value.impl.SetEnumValue",
            C::Interval => "tlc2.value.impl.IntervalValue",
            C::Nat | C::Integers | C::Strings | C::Sequences | C::Any => {
                "tlc2.value.impl.UserValue"
            }
            C::Subset => "tlc2.value.impl.SubsetValue",
            C::SetOfFcns => "tlc2.value.impl.SetOfFcnsValue",
            C::SetOfRecords => "tlc2.value.impl.SetOfRcdsValue",
            C::SetOfTuples => "tlc2.value.impl.SetOfTuplesValue",
            C::SetCup => "tlc2.value.impl.SetCupValue",
            C::SetCap => "tlc2.value.impl.SetCapValue",
            C::SetDiff => "tlc2.value.impl.SetDiffValue",
            C::Union => "tlc2.value.impl.UnionValue",
            C::SetPred => "tlc2.value.impl.SetPredValue",
        }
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
            Self::Misread(m) => m.look().runtime_class(),
            Self::Seq(_, Dom::Tuple) => C::Tuple,
            Self::Rec(_, RecordForm::Record) => C::Record,
            Self::Rec(xs, RecordForm::Function) if xs.order().is_unbuilt() => C::FcnLambda,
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
            Self::Rec(xs, RecordForm::Function) => Some(if xs.order().is_unbuilt() {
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
                _ if l.converted() => Normalization::Normalized,
                Lazy::Unreduced(_, _, Origin::Enum) if l.sorted_literal().is_some() => {
                    Normalization::Normalized
                }
                Lazy::Unreduced(_, _, Origin::Enum) => Normalization::Insertion,
                _ => Normalization::Lazy,
            },
            _ if self.domain_form() == Some(Dom::Unbuilt) => Normalization::Lazy,
            _ if self.visiting_slots().is_some() || self.sort_fault().is_some() => {
                Normalization::Insertion
            }
            _ => Normalization::Normalized,
        }
    }

    /// A RecordValue TLC holds in the order its fields are given, which `fields` lists, with
    /// canonical fields for lookup and hashing: [`Order::Written`] unless they are given in
    /// TLC's order of their names already
    pub fn insertion_record(fields: Vec<(crate::Atom, Self)>, b: Budget<'_>) -> R<Self> {
        Self::ordered_record(fields, b, |slots, _| {
            if slots.is_identity() {
                Order::Sorted
            } else {
                Order::written(slots)
            }
        })
    }

    /// [`Self::insertion_record`] for a record whose Java array of field names other records
    /// hold too, as the rows of one `CSVRead` do. Out of TLC's order of the names, it cannot be
    /// normalized in place ([`Order::shared_names`])
    pub fn shared_names_record(fields: Vec<(crate::Atom, Self)>, b: Budget<'_>) -> R<Self> {
        Self::ordered_record(fields, b, |slots, _| {
            if slots.is_identity() {
                Order::Sorted
            } else {
                Order::shared_names(slots)
            }
        })
    }

    /// [`Self::insertion_record`] for a record whose names TLC's Java holds in the array
    /// `names` with those of other records. Once one of those was normalized, the names are
    /// sorted under the new record too, whose values keep the order `fields` gives them
    pub fn sharing_record(
        fields: Vec<(crate::Atom, Self)>,
        names: &crate::order::SharedNames,
        b: Budget<'_>,
    ) -> R<Self> {
        Self::ordered_record(fields, b, |slots, sorted| {
            if slots.is_identity() {
                Order::Sorted
            } else {
                Order::written_sharing(slots, sorted, names)
            }
        })
    }

    fn ordered_record(
        fields: Vec<(crate::Atom, Self)>,
        b: Budget<'_>,
        order: impl FnOnce(Slots, &[(crate::Atom, Self)]) -> Order,
    ) -> R<Self> {
        if fields.len() <= 1 {
            return Ok(Self::Rec(
                b.entries(fields, Order::Sorted)?.noting_misread(),
                RecordForm::Record,
            ));
        }
        let mut indices = b.collect(0..fields.len())?;
        try_sort_by(&mut indices, b, |&i, &j| Ok(fields[i].0.cmp(&fields[j].0)))?;
        if indices
            .windows(2)
            .any(|pair| fields[pair[0]].0 == fields[pair[1]].0)
        {
            return Err(Fault::unsupported("duplicate record fields"));
        }
        let slots = Slots::invert(&indices, b)?;
        let sorted = b.collect(indices.into_iter().map(|i| fields[i].clone()))?;
        let order = order(slots, &sorted);
        Ok(Self::Rec(
            b.entries(sorted, order)?.noting_misread(),
            RecordForm::Record,
        ))
    }

    /// TLC tuple conversion, including an empty RecordValue and a function on 1..n
    pub fn tuple_items(&self, b: Budget<'_>) -> R<Option<crate::Items<Self>>> {
        match self {
            Self::LazyFun(id) => b.lazy_eval()?.fun_tuple(*id, b),
            Self::Seq(xs, _) => Ok(Some(xs.clone())),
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
        let (sorted, slots) = match crate::function::prepare_insertion(entries, b)? {
            crate::function::PreparedGraph::Failed(kv) => return Ok(Self::Fun(kv, Dom::Listed)),
            crate::function::PreparedGraph::Sorted(kv, slots) => (kv, slots),
        };
        let order = crate::function::graph_order(&sorted, slots);
        crate::val::fun_in_order(sorted, Dom::Listed, order, b)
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
            self.visiting_slots()
        };
        Ok((0..kv.len()).map(move |i| &kv[order.map_or(i, |p| p[i])]))
    }

    /// The order TLC holds this record, sequence or function in, None for any other value
    pub fn order(&self) -> Option<&Order> {
        match self {
            Self::Seq(xs, _) => Some(xs.order()),
            Self::Rec(xs, _) => Some(xs.order()),
            Self::Fun(xs, _) => Some(xs.order()),
            Self::Bool(_)
            | Self::Int(_)
            | Self::Str(_)
            | Self::Model(_)
            | Self::Set(_)
            | Self::LazyFun(_)
            | Self::Lazy(_)
            | Self::Misread(_) => None,
        }
    }

    /// Whether TLC holds this container as built, so a comparison can normalize it in place
    pub fn has_mutable_order(&self) -> bool {
        self.order().is_some_and(Order::is_written)
    }

    /// The storage positions of the entries in the order TLC visits them now, None where it
    /// visits them in storage order (see [`Order::visiting`])
    pub fn visiting_slots(&self) -> Option<&[usize]> {
        self.order().and_then(Order::visiting)
    }

    /// [`Value::visiting_slots`], as the compiler reads it
    pub fn insertion_order(&self) -> Option<&[usize]> {
        self.visiting_slots()
    }

    pub(crate) fn sort_fault(&self) -> Option<&warpspec_value::TlcError> {
        match self {
            Self::Fun(xs, _) => xs.order().sort_fault(),
            _ => None,
        }
    }

    /// Whether this value or any nested part holds an unnormalized insertion-order container
    pub fn contains_mutable_order(&self) -> bool {
        if self.has_mutable_order() {
            return true;
        }
        match self {
            Self::Set(xs) | Self::Seq(xs, _) => {
                xs.stored().iter().any(Self::contains_mutable_order)
            }
            Self::Rec(fs, _) => fs.stored().iter().any(|(_, v)| v.contains_mutable_order()),
            Self::Fun(kv, _) => (kv.stored().iter())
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
            Self::Misread(m) => m.either(Self::contains_mutable_order),
        }
    }

    /// Whether `print_copy` shares an unnormalized container with `self`, as TLC's
    /// `SetEnumValue.deepCopy` (shared set) and `FcnRcdValue.deepCopy` (shared domain keys) do
    fn has_shared_mutable_order(&self) -> bool {
        match self {
            Self::Set(_) | Self::Lazy(_) => self.contains_mutable_order(),
            Self::Seq(xs, _) => xs.stored().iter().any(Self::has_shared_mutable_order),
            Self::Rec(fs, _) => fs
                .stored()
                .iter()
                .any(|(_, v)| v.has_shared_mutable_order()),
            Self::Fun(kv, _) => kv.stored().iter().any(|(k, v)| {
                (kv.len() > 1 && k.contains_mutable_order()) || v.has_shared_mutable_order()
            }),
            Self::Bool(_) | Self::Int(_) | Self::Str(_) | Self::Model(_) | Self::LazyFun(_) => {
                false
            }
            Self::Misread(m) => m.either(Self::has_shared_mutable_order),
        }
    }

    /// Keep the original order at each use site if startup discards this definition
    pub fn normalize_constant(&self, b: Budget<'_>) -> R<()> {
        let local = OrderLog::default();
        let log = b.order_log.unwrap_or(&local);
        log.try_order(|| self.deep_normalize(b.with_mutable_order().with_order_log(log)))
    }

    /// Renders the copy TLC prints, `deepCopy()` then `deepNormalize()`. A tuple, record or
    /// function is a new object there, so its own order stays as it was. A set is the same
    /// object, so what it holds stays normalized, for every holder
    pub fn with_print_copy<T>(
        &self,
        b: Budget<'_>,
        render: impl FnOnce(&Self, Budget<'_>) -> R<T>,
    ) -> R<T> {
        let copy_b = if self.has_shared_mutable_order() {
            b
        } else {
            b.with_mutable_order()
        };
        let copy = self.copy_for(CopyMode::Print, copy_b)?;
        copy.deep_normalize(copy_b)?;
        render(&copy, copy_b)
    }

    /// [`Self::with_print_copy`] for a reader TLC does not run, which leaves every order as it
    /// was
    pub fn with_isolated_copy<T>(
        &self,
        b: Budget<'_>,
        read: impl FnOnce(&Self, Budget<'_>) -> R<T>,
    ) -> R<T> {
        let log = OrderLog::default();
        log.isolated(|| self.with_print_copy(b.with_order_log(&log), read))
    }

    /// This value with a copy of each function in its tuples, records and functions that TLC holds
    /// unbuilt, as `CallStackTool.eval` returns one
    pub fn with_own_functions(&self, b: Budget<'_>) -> R<Self> {
        self.copy_for(CopyMode::Print, b)
    }

    /// Read stored entries without publishing the conversion to the search.
    pub fn graph_copy(&self, b: Budget<'_>) -> R<Self> {
        self.copy_for(CopyMode::Graph, b)
    }

    /// TLC prints the initial state itself before diagnostic replay. If an entry
    /// fails, the printed constructor remains a lambda.
    pub fn convert_shown(&self, b: Budget<'_>) -> R<bool> {
        if !self.has_opaque_lazy() {
            return Ok(false);
        }
        b.tick()?;
        let mut changed = false;
        let mut visit = |v: &Self| -> R<()> {
            changed |= v.convert_shown(b)?;
            Ok(())
        };
        match self {
            Self::LazyFun(id) => {
                let lazy = b.lazy_eval()?;
                if let Some(graph) = lazy.fun_graph(*id) {
                    visit(&graph)?;
                } else if let Some(graph) = lazy.fun_for_message(*id)? {
                    visit(&graph)?;
                    return Ok(true);
                }
            }
            Self::Seq(xs, _) | Self::Set(xs) => xs.iter().try_for_each(visit)?,
            Self::Rec(fs, _) => fs.stored().iter().try_for_each(|(_, v)| visit(v))?,
            Self::Fun(kv, _) => kv.iter().try_for_each(|(k, v)| {
                visit(k)?;
                visit(v)
            })?,
            Self::Lazy(l) => match shown_set(l) {
                Shown::Members(xs) => xs.iter().try_for_each(visit)?,
                Shown::Operands(operands) => operands.into_iter().try_for_each(visit)?,
                Shown::Opaque => {}
            },
            Self::Bool(_) | Self::Int(_) | Self::Str(_) | Self::Model(_) => {}
            Self::Misread(m) => visit(m.look())?,
        }
        Ok(changed)
    }

    fn graph_items(xs: &Items<Self>, b: Budget<'_>) -> R<Items<Self>> {
        xs.updated(b.try_collect(xs.iter().map(|v| v.graph_copy(b)))?, b)
    }

    /// The lazy set `l` over converted functions, or `l` itself where TLC would have to list
    /// it again to show its members
    fn graph_set(l: &LazySet, b: Budget<'_>) -> R<Self> {
        let copy = |v: &Self| v.graph_copy(b);
        let set = match &**l {
            Lazy::Unreduced(_, _, Origin::Enum) => {
                return Ok(match shown_set(l) {
                    Shown::Members(xs) => Self::Set(Self::graph_items(xs, b)?),
                    Shown::Operands(_) | Shown::Opaque => Self::Lazy(l.clone()),
                });
            }
            Lazy::Unreduced(xs, walk, origin) => {
                let origin = match origin {
                    Origin::Filter(s, listed) => Origin::Filter(copy(s)?, listed.clone()),
                    Origin::Cap(x, y) => Origin::Cap(copy(x)?, copy(y)?),
                    Origin::Diff(x, y) => Origin::Diff(copy(x)?, copy(y)?),
                    Origin::Enum => Origin::Enum,
                };
                Lazy::Unreduced(Self::graph_items(xs, b)?, *walk, origin)
            }
            Lazy::Held(xs, base) => Lazy::Held(Self::graph_items(xs, b)?, copy(base)?),
            Lazy::Perms(s) => Lazy::Perms(copy(s)?),
            Lazy::Subset(s) => Lazy::Subset(copy(s)?),
            Lazy::Seq(s) => Lazy::Seq(copy(s)?),
            Lazy::Union(s) => Lazy::Union(copy(s)?),
            Lazy::FunSet(x, y) => Lazy::FunSet(copy(x)?, copy(y)?),
            Lazy::Cup(x, y, listed) => Lazy::Cup(copy(x)?, copy(y)?, listed.clone()),
            Lazy::Cap(x, y) => Lazy::Cap(copy(x)?, copy(y)?),
            Lazy::Diff(x, y) => Lazy::Diff(copy(x)?, copy(y)?),
            Lazy::RecSet(fs) => {
                Lazy::RecSet(b.try_collect(fs.iter().map(|(n, s)| Ok((n.clone(), copy(s)?))))?)
            }
            Lazy::Product(ss) => Lazy::Product(b.try_collect(ss.iter().map(copy))?),
            Lazy::Any
            | Lazy::Interval(..)
            | Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Filter(_)
            | Lazy::FailedFilter(..) => return Ok(Self::Lazy(l.clone())),
        };
        Ok(Self::Lazy(LazySet::new(set)))
    }

    // the same function can occur as both a key and an image
    // so restoring order after rendering alone would be too late
    // SetEnumValue.deepCopy returns the set itself, including its shared listing
    fn copy_for(&self, mode: CopyMode, b: Budget<'_>) -> R<Self> {
        if mode == CopyMode::Graph && !self.has_opaque_lazy() {
            return Ok(self.clone());
        }
        b.tick()?;
        Ok(match self {
            Self::LazyFun(id) => {
                let lazy = b.lazy_eval()?;
                match mode {
                    CopyMode::Print => lazy.fun_print_copy(*id)?,
                    CopyMode::Graph => lazy.fun_graph_copy(*id)?.graph_copy(b)?,
                }
            }
            Self::Set(xs) if mode == CopyMode::Graph => Self::Set(Self::graph_items(xs, b)?),
            Self::Lazy(l) if mode == CopyMode::Graph => Self::graph_set(l, b)?,
            Self::Seq(xs, dom) => Self::Seq(
                xs.updated(b.try_collect(xs.iter().map(|v| v.copy_for(mode, b)))?, b)?,
                *dom,
            ),
            Self::Rec(fs, form) => Self::Rec(
                fs.updated(
                    b.try_collect(
                        fs.stored()
                            .iter()
                            .map(|(n, v)| Ok((n.clone(), v.copy_for(mode, b)?))),
                    )?,
                    b,
                )?,
                *form,
            ),
            Self::Fun(kv, dom) => Self::Fun(
                kv.updated(
                    b.try_collect(kv.iter().map(|(k, v)| {
                        Ok((
                            match mode {
                                CopyMode::Print => k.clone(),
                                CopyMode::Graph => k.graph_copy(b)?,
                            },
                            v.copy_for(mode, b)?,
                        ))
                    }))?,
                    b,
                )?,
                *dom,
            ),
            _ => self.clone(),
        })
    }

    /// TLC's `deepNormalize()` of this value in place, as the evaluation `b` runs it
    pub fn deep_normalize(&self, b: Budget<'_>) -> R<()> {
        crate::order::deep_normalize(self, b)
    }

    /// Normalizes this container in place as TLC's `normalize` does, under `b`
    pub fn normalize_order_in(&self, b: Budget<'_>) -> R<()> {
        self.normalize_with(Normalizer::of(b), b)
    }

    /// Normalizes this container as `n` does, a function's keys first as comparing them while
    /// sorting the domain does
    pub(crate) fn normalize_with(&self, n: Normalizer<'_>, b: Budget<'_>) -> R<()> {
        if let Self::Fun(kv, _) = self {
            kv.normalize_keys(n, b)?;
        }
        self.order().map_or(Ok(()), |order| n.normalize(order))
    }

    /// Normalizes a function's keys as comparing them while sorting its domain does, leaving
    /// the function as it is
    pub(crate) fn normalize_keys(&self, b: Budget<'_>) -> R<()> {
        match self {
            Self::Fun(kv, _) => kv.normalize_keys(Normalizer::of(b), b),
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
            // TLC builds the function over the set it was built on, which it holds normalized
            Self::Rec(fields, RecordForm::Function) if fields.order().is_unbuilt() => {
                Self::Rec(b.entries_of(fields, Order::Sorted)?, RecordForm::Function)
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
        if let (Some(kv), Some(order)) = (&graph, self.visiting_slots()) {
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
    match value.argument_text(b) {
        Ok(s) => Fault::module(format!(
            "Applying {op} to the following value,\nwhich is not {expected}:\n{}",
            crate::formats::ppr(&s)
        )),
        Err(f) => f,
    }
}
