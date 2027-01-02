//! Values in one canonical form, with TLC's equality, order and printing
//!
//! A set is sorted in TLC's order and holds no duplicates; a function on `1..n` (or on the
//! empty set) is a [`Value::Seq`], a record or nonempty string function a [`Value::Rec`], and any
//! other a [`Value::Fun`] sorted by key. So two equal TLA+ values are equal Rust values, and
//! a state hashes and compares structurally. Strings and model values are [`Atom`]s ranked by
//! when TLC interns them, which is the order TLC sorts them in
//!
//! A sequence or function also keeps the [`Dom`] form its domain was built in, which only
//! `DOMAIN` shows and equality, order and hashing ignore, as TLC prints the domain of
//! `[i \in {1, 2} |-> 0]` as `{1, 2}` and that of the equal `<<0, 0>>` as `1..2`
//!
//! Sets too large or infinite to list, such as `Nat`, `SUBSET S` or `[S -> T]`, are
//! [`Value::Lazy`] until something needs their members. Inside another value or a state a
//! lazy set is either an interval, kept as written, or [`Lazy::Held`]: listed, so it equals,
//! orders and hashes as that listing, while keeping the set TLC holds there, which is no set
//! enumeration and which TLC tests a member against
//!
//! This module holds the forms themselves and how each is built. What a value does is one module
//! per question:
//! - `compare`, `member`, `size`: TLC's own operations, which can fail and can sort or list
//!   what they read
//! - `identity`: the structural equality, order and hashing of Rust collections, which do neither
//! - `lazy`, `classify`, `iterate`, `first`: sets kept unlisted, what TLC can tell without listing
//!   one, and the order it walks one in
//! - `convert`, `sort`, `graph`: listing a set, sorting members, and functions as graphs
//! - `budget`, `receiver`, `closure`, `report`, `write`: limits, faults on their way out of a
//!   value, the evaluator's callbacks, deferred errors, and text

mod budget;
mod classify;
mod closure;
mod compare;
mod convert;
mod first;
mod graph;
mod identity;
mod items;
mod iterate;
mod lazy;
mod member;
mod receiver;
mod report;
mod shape;
mod size;
mod sort;
#[cfg(test)]
mod tests;
mod write;

use crate::SetSource;
use std::rc::Rc;
use warpspec_sema::Atom;
use warpspec_value::error::Fault;
use warpspec_value::error::R;

use crate::function::{KeyWalk, sort_built};
use crate::order::Misread;
use convert::normalize_in_place;
use items::no_values;
use shape::sort_alike;
use sort::{ConcreteOrder, concrete_order, permute};

pub use budget::{Budget, Cancel, Cutoff, TICKS_PER_CLOCK, TICKS_PER_MEMORY, ValueSources};
pub use classify::{
    any_lazy_filter, definitely_non_enumerable, finite, finite_val, is_empty_reducible,
    is_reducible, is_set_enum, is_unlisted, set_enum_items, tlc_enumerable, union_walk_refused,
    unsorted_enum,
};
pub use closure::{FilterFailure, LazyEval, LazyFilterId, LazyFunId};
pub use compare::{cmp, eq, model_type, same};
pub use convert::{
    IntervalNarrow, fun_sorted, materialize, narrow_interval_pair, subset_at, to_set_enum,
};
pub(crate) use convert::{Listing, fun_in_order};
pub(crate) use graph::IntervalCheck;
pub(crate) use identity::{interval_len, oversized_interval};
pub use items::Items;
pub(crate) use lazy::mark_converted;
pub use lazy::{Lazy, LazySet, Listed, Origin, SetOrder, Walk};
pub use member::{member, search_set, subseteq, union_finite, walkable};
pub use report::{
    check_diagnostic, contains_failed_filter, failed_filter_error, filter_failure,
    holds_unlisted_union, holds_unsorted, may_print_described, tlc_prints, unprintable_initial,
    unsorted_error,
};
pub use size::{
    SetCount, check_interval_size, holds_unsized, lazy_count, lazy_len, listing_size, set_count,
    set_len, tlc_is_empty, tlc_size,
};
pub use sort::{ModelUpdate, sort_dedup_with, strictly_sorted, try_sort_by};
pub(crate) use sort::{concrete, unsorted, untyped_model};
pub use write::TLC_LISTED_SUBSET_BASE;

/// TLC keeps the constructor for printing and serialization, outside value identity
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecordForm {
    /// A RecordValue prints its field names verbatim
    Record,
    /// A FcnRcdValue prints pairs unless all keys are names
    Function,
}

/// A TLA+ value
#[derive(Clone)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Str(Atom),
    Model(Atom),
    /// Members sorted in TLC's order, without duplicates
    Set(Items<Value>),
    /// A tuple, a sequence, or any function on `1..n`, with the form its domain was built in
    Seq(Items<Value>, Dom),
    /// A record (including the empty record) or nonempty string function, sorted by field
    Rec(Items<(Atom, Value)>, RecordForm),
    /// An explicit function in key order, or a snapshot with a deferred sort error. Its domain is
    /// [`Dom::Interval`] only when its keys are consecutive integers
    Fun(Items<(Value, Value)>, Dom),
    /// A function TLC keeps unbuilt (`FcnLambdaValue`), held as an opaque evaluator handle
    LazyFun(LazyFunId),
    /// A set not listed
    Lazy(LazySet),
    /// What a record field gives whose name TLC's Java sorted away from its value. Only what
    /// passes a value on without looking at it asks for one ([`Value::held`])
    Misread(Rc<Misread>),
}

/// The form a function keeps its domain in, as shown by `DOMAIN`: TLC keeps the interval
/// a function was built on, which prints as `a..b`, and the keys of any other, which print as
/// `{a, ..., b}`. A tuple, a sequence operator's result and a function built on an interval
/// (`[i \in 1..2 |-> e]`, a member of `[1..2 -> S]`) have an interval domain; a function built
/// on a set listed in any other way (`[i \in {1, 2} |-> e]`, `1 :> e @@ 2 :> e`) has its keys.
/// `EXCEPT` keeps the form. Structural `PartialEq` and hashing ignore it, while TLC's
/// `cmp` and `eq` enforce `IntervalValue`'s integer-key check when either side is
/// [`Dom::Interval`] or [`Dom::Tuple`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Dom {
    /// A tuple, whose domain is an interval but whose empty value converts to a record
    Tuple,
    /// Built on an interval, so `DOMAIN` is that interval
    Interval,
    /// Built on its keys listed, so `DOMAIN` is the set of its keys
    Listed,
    /// Built on a set TLC does not reduce (neither a set enumeration nor an interval), which
    /// TLC holds unbuilt, as a `FcnLambdaValue`, until it normalizes it: it tests a key
    /// against the set it was built on, so applying or `EXCEPT` at a key outside the domain is
    /// TLC's error or not by whether it normalized the function. `DOMAIN` lists its keys
    Unbuilt,
}

impl Dom {
    /// The form of a function built on `set`: an interval when `set` is one as written
    pub fn of(set: &Value) -> Dom {
        if set.interval().is_some() {
            Dom::Interval
        } else {
            Dom::Listed
        }
    }

    /// The domain form TLC's `SetOfFcnsValue.randomElement` assigns to a drawn function:
    /// TLC lists the keys before constructing `FcnRcdValue`, so `DOMAIN` prints `{a, ..., b}`
    /// rather than `a..b`
    pub const fn for_random_element() -> Dom {
        Dom::Listed
    }
}

impl warpspec_value::kind::HasSetRep for Value {
    fn set_rep(&self) -> warpspec_value::kind::SetRep {
        match self {
            Value::Lazy(l) if matches!(**l, Lazy::Interval(..)) => {
                warpspec_value::kind::SetRep::Interval
            }
            Value::Lazy(l) if matches!(**l, Lazy::Perms(_)) => warpspec_value::kind::SetRep::Enum,
            Value::Lazy(_) => warpspec_value::kind::SetRep::Lazy,
            _ => warpspec_value::kind::SetRep::Enum,
        }
    }
}

/// The kinds of value TLC tells apart
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Bool,
    Int,
    Str,
    Model,
    Set,
    Fcn,
}

impl Value {
    pub const TRUE: Value = Value::Bool(true);
    pub const FALSE: Value = Value::Bool(false);

    /// The empty set
    pub fn empty_set() -> Value {
        Value::Set(no_values())
    }

    /// The empty sequence
    pub fn empty_seq() -> Value {
        Value::Seq(no_values(), Dom::Tuple)
    }

    /// A tuple, whose domain is the interval `1..n`
    pub fn tuple(xs: Items<Value>) -> Value {
        Value::Seq(xs.noting_misread(), Dom::Tuple)
    }

    pub fn kind(&self) -> Kind {
        match self {
            Value::Bool(_) => Kind::Bool,
            Value::Int(_) => Kind::Int,
            Value::Str(_) => Kind::Str,
            Value::Model(_) => Kind::Model,
            Value::Set(_) | Value::Lazy(_) => Kind::Set,
            Value::Seq(..) | Value::Rec(..) | Value::Fun(..) | Value::LazyFun(_) => Kind::Fcn,
            Value::Misread(m) => m.look().kind(),
        }
    }

    /// What TLC calls the value in an error
    pub fn describe(&self) -> &'static str {
        match self {
            Value::Bool(_) => "boolean",
            Value::Int(_) => "integer",
            Value::Str(_) => "string",
            Value::Model(_) => "model value",
            Value::Set(_) | Value::Lazy(_) => "set",
            Value::Seq(..) => "tuple",
            Value::Rec(..) => "record",
            Value::Fun(..) | Value::LazyFun(_) => "function",
            Value::Misread(m) => m.look().describe(),
        }
    }

    pub fn as_bool(&self) -> R<bool> {
        match self {
            Value::Bool(b) => Ok(*b),
            v => Err(Fault::eval(format!(
                "A non-boolean expression ({} {}) was used as a formula",
                v.describe(),
                v
            ))),
        }
    }

    pub fn as_int(&self) -> R<i64> {
        match self {
            Value::Int(i) => Ok(*i),
            v => Err(Fault::eval(format!(
                "Attempted to use {} {} as an integer",
                v.describe(),
                v
            ))),
        }
    }

    /// [`Self::enumeration`] of the sets a `UNION` walks in turn. TLC lists a set of functions
    /// there only to order it among the others, which their sizes alone decide where no two are
    /// equal, so those sets stay unlisted
    pub fn union_operand(xs: Vec<Value>, budget: Budget<'_>) -> R<Value> {
        let sizes = (xs.iter())
            .map(|x| compare::listed_len(x, budget))
            .collect::<Option<Vec<_>>>();
        if let Some(mut sizes) = sizes {
            sizes.sort_unstable();
            if sizes.windows(2).all(|w| w[0] < w[1])
                && xs.iter().any(|x| matches!(x, Value::Lazy(_)))
            {
                return Ok(Self::unreduced_walk(budget.items(xs)?, false, Origin::Enum));
            }
        }
        Self::enumeration(xs, budget)
    }

    /// A set from members in any order, sorted and deduplicated in TLC's order under `budget`,
    /// checked against TLC's `ValueVec` bound (`max(10, max_set_size)`). When `strict_cmp` is
    /// true (a nonempty union that TLC eagerly compares), a comparison failure stays a TLC
    /// evaluation error; otherwise it becomes `MaybeEval`
    pub fn set(xs: Vec<Value>, budget: Budget<'_>, strict_cmp: bool) -> R<Value> {
        let len = xs.len() as u64;
        budget.check_set_size(len)?;
        Self::set_unsized(xs, budget, strict_cmp)
    }

    /// A set TLC keeps lazy (a filter, intersection, difference or union it normalizes only
    /// when it must) built from `origin`, whose members, `xs`, the interpreter met in TLC's
    /// `elements()` order: sorted and without repeats where `sorted` says the walk was. It is
    /// kept apart from a listed set so `-maxSetSize` bounds it only where TLC normalizes it
    pub fn unreduced_walk(xs: Items<Value>, sorted: bool, origin: Origin) -> Value {
        let walk = if sorted { Walk::Sorted } else { Walk::Elements };
        Value::Lazy(LazySet::new(Lazy::Unreduced(xs, walk, origin)))
    }

    /// A set enumeration (`SetEnumValue`) of the entries `xs`, a literal's or a map's: listed
    /// where its members compare and repeat none. TLC holds the entries as written, repeats
    /// included, until something normalizes the set in place, and an eager `\cup` copies them
    /// all, so a set with a repeat keeps them; one whose members cannot be compared keeps
    /// written order
    pub fn enumeration(mut xs: Vec<Value>, budget: Budget<'_>) -> R<Value> {
        let storage = budget.for_storage();
        for x in &mut xs {
            budget.tick()?;
            normalize_in_place(x, storage)?;
        }
        match concrete_order(&xs, budget)? {
            ConcreteOrder::Incomparable | ConcreteOrder::Sorted { repeats: true, .. } => {
                Ok(Self::unreduced_walk(budget.items(xs)?, false, Origin::Enum))
            }
            ConcreteOrder::Sorted {
                order,
                repeats: false,
            } => {
                permute(&mut xs, order, budget.for_storage())?;
                Ok(Self::Set(budget.items(xs)?))
            }
        }
    }

    /// A set from members in any order, sorted and deduplicated in TLC's order under `budget`,
    /// without a `ValueVec` growth check (for literal `{e1, ..., en}` which TLC pre-allocates
    /// with `new ValueVec(alen)`, and sets whose `ValueVec` pushes were already checked)
    pub fn set_unsized(mut xs: Vec<Value>, budget: Budget<'_>, strict_cmp: bool) -> R<Value> {
        for x in &mut xs {
            budget.tick()?;
            normalize_in_place(x, budget)?;
        }
        let r = sort_dedup_with(&mut xs, budget);
        if strict_cmp {
            r?;
        } else {
            unsorted(r, "a set")?;
        }
        Ok(Value::Set(budget.items(xs)?))
    }

    /// A set from members already sorted and deduplicated
    pub fn set_sorted(xs: Items<Value>) -> Value {
        Value::Set(xs)
    }

    /// A sequence or tuple
    pub fn seq(mut xs: Vec<Value>, budget: Budget<'_>) -> R<Value> {
        for x in &mut xs {
            normalize_in_place(x, budget)?;
        }
        Ok(Value::tuple(budget.items(xs)?))
    }

    /// The function `FcnLambdaValue.toFcnRcd` builds of `kv`, its keys distinct and in the order
    /// `walk` gives. TLC sorts the keys again whatever order the domain holds, by other
    /// comparisons than sorting the domain made, so this can raise where the domain sorted
    pub fn built_function(
        mut kv: Vec<(Value, Value)>,
        walk: KeyWalk,
        dom: Dom,
        budget: Budget<'_>,
    ) -> R<Value> {
        for (k, v) in &mut kv {
            normalize_in_place(k, budget)?;
            normalize_in_place(v, budget)?;
        }
        let alike = sort_alike(kv.iter().map(|(k, _)| k), budget)?;
        let kv = match (alike, walk) {
            (true, KeyWalk::Sorted) => kv,
            (true, KeyWalk::Domain) => return Self::fun(kv, dom, budget),
            // sorting the domain has already published what comparing its members does
            (false, KeyWalk::Sorted) => sort_built(kv, budget.for_storage())?,
            (false, KeyWalk::Domain) => sort_built(kv, budget)?,
        };
        fun_sorted(kv, dom, budget)
    }

    /// A function from its graph, keys in any order and distinct, in its canonical form, its
    /// domain in form `dom`
    pub fn fun(mut kv: Vec<(Value, Value)>, dom: Dom, budget: Budget<'_>) -> R<Value> {
        for (k, v) in &mut kv {
            normalize_in_place(k, budget)?;
            normalize_in_place(v, budget)?;
        }
        unsorted(
            try_sort_by(&mut kv, budget, |a, b| {
                let order = cmp(&a.0, &b.0, budget)?;
                if cmp(&b.0, &a.0, budget)? != order.reverse() {
                    return Err(Fault::unsupported("inconsistent function key order"));
                }
                Ok(order)
            }),
            "a function's keys",
        )?;
        fun_sorted(kv, dom, budget)
    }

    /// A record from its fields, in any order and distinct
    pub fn rec(fs: Vec<(Atom, Value)>, budget: Budget<'_>) -> R<Value> {
        Self::rec_with_form(fs, RecordForm::Record, budget)
    }

    pub(crate) fn rec_with_form(
        mut fs: Vec<(Atom, Value)>,
        form: RecordForm,
        budget: Budget<'_>,
    ) -> R<Value> {
        for (_, v) in &mut fs {
            normalize_in_place(v, budget)?;
        }
        if fs.is_empty() {
            return Ok(Value::empty_seq());
        }
        fs.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(Value::Rec(budget.items(fs)?.noting_misread(), form))
    }

    /// A record literal in written field order, as TLC's RcdConstructor builds it: the
    /// canonical fields serve lookup and hashing while display keeps the source order until
    /// a comparison normalizes it
    pub fn written_record(mut fs: Vec<(Atom, Value)>, budget: Budget<'_>) -> R<Value> {
        for (_, v) in &mut fs {
            normalize_in_place(v, budget)?;
        }
        if fs.is_empty() {
            return Ok(Value::empty_seq());
        }
        Value::insertion_record(fs, budget)
    }

    /// This value, just made, with whether TLC gives it a source. Its call-stack tool gives one
    /// to each tuple, record and set a literal makes, which the value keeps as a part deep
    /// inside another, and a module's Java or an `EXCEPT` makes one without
    pub fn with_source(self, sourced: bool) -> Value {
        match &self {
            // empty parts may be shared
            Self::Set(parts) | Self::Seq(parts, Dom::Tuple) if !parts.is_empty() => {
                parts.0.set_sourced(sourced);
            }
            Self::Lazy(l) => {
                if let Lazy::Unreduced(written, _, Origin::Enum) = &**l {
                    written.0.set_sourced(sourced);
                }
            }
            Self::Rec(fields, RecordForm::Record) => fields.0.set_sourced(sourced),
            _ => {}
        }
        self
    }

    /// Whether TLC gives this value itself, not its parts, a source, `None` where that is
    /// unknown. It gives none to a scalar or to a function it has built
    pub fn sourced(&self) -> Option<bool> {
        match self {
            Self::Bool(_) | Self::Int(_) | Self::Str(_) | Self::Model(_) | Self::Fun(..) => {
                Some(false)
            }
            Self::Set(parts) | Self::Seq(parts, Dom::Tuple) => parts.0.sourced(),
            Self::Rec(fields, RecordForm::Record) => fields.0.sourced(),
            Self::Seq(..) | Self::Rec(_, RecordForm::Function) => Some(false),
            Self::Lazy(l) => match (l.source(), &**l) {
                (SetSource::None, _) => Some(false),
                (SetSource::Expression, Lazy::Unreduced(written, _, Origin::Enum)) => {
                    written.0.sourced()
                }
                (SetSource::Expression, _) => None,
            },
            Self::LazyFun(_) => None,
            Self::Misread(m) => match m.readings().map(Self::sourced) {
                [own, beside] if own == beside => own,
                _ => None,
            },
        }
    }

    /// The value a set operator returned, as the new set with a source of its own that TLC makes:
    /// its members are copied where an operand may share them
    pub fn with_operator_source(self, budget: Budget<'_>) -> R<Value> {
        let set = match &self {
            Self::Set(xs) => Self::Set(budget.items_of(xs)?),
            Self::Lazy(l) => match &**l {
                Lazy::Unreduced(written, Walk::Elements, Origin::Enum) => {
                    Self::unreduced_walk(budget.items_of(written)?, false, Origin::Enum)
                }
                _ => self,
            },
            _ => self,
        };
        Ok(set.with_source(true))
    }

    /// Calls `f` on this value and each part of it that is already listed
    pub fn each_listed_part(&self, f: &mut impl FnMut(&Value)) {
        f(self);
        match self {
            Self::Set(xs) | Self::Seq(xs, _) => xs.iter().for_each(|x| x.each_listed_part(f)),
            Self::Rec(fs, _) => fs.iter().for_each(|(_, x)| x.each_listed_part(f)),
            Self::Fun(kv, _) => kv.iter().for_each(|(k, x)| {
                k.each_listed_part(f);
                x.each_listed_part(f);
            }),
            Self::Lazy(l) => {
                if let Lazy::Unreduced(written, _, Origin::Enum) = &**l {
                    written.iter().for_each(|x| x.each_listed_part(f));
                    if let Some(sorted) = l.sorted_literal() {
                        f(&Self::set_sorted(sorted.clone()));
                    }
                }
            }
            Self::Misread(m) => m.look().each_listed_part(f),
            Self::Bool(_) | Self::Int(_) | Self::Str(_) | Self::Model(_) | Self::LazyFun(_) => {}
        }
    }

    /// Whether a value is a set, listed or not
    pub fn is_set(&self) -> bool {
        matches!(self, Value::Set(_) | Value::Lazy(_))
    }

    /// Whether a value is a function, a record or a sequence
    pub fn is_fcn(&self) -> bool {
        matches!(
            self,
            Value::Seq(..) | Value::Rec(..) | Value::Fun(..) | Value::LazyFun(_)
        )
    }

    /// Whether this value (or any nested part) holds an unlisted lazy set or lazy function,
    /// or a container whose order a comparison can still change, that must be normalized
    /// when fingerprinted
    pub fn needs_fingerprint_norm(&self) -> bool {
        if self.has_mutable_order()
            || self.insertion_order().is_some()
            || self.sort_fault().is_some()
        {
            return true;
        }
        match self {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
            Value::Set(xs) | Value::Seq(xs, _) => xs.needs_fingerprint_norm(),
            Value::Rec(fs, _) => fs.needs_fingerprint_norm(),
            Value::Fun(kv, _) => kv.needs_fingerprint_norm(),
            Value::LazyFun(_) => true,
            Value::Misread(_) => true,
            Value::Lazy(l) => match &**l {
                Lazy::Interval(a, b) => oversized_interval(*a, *b),
                Lazy::Held(xs, _) => xs.needs_fingerprint_norm(),
                Lazy::Unreduced(_, _, Origin::Enum) => true,
                _ => true,
            },
        }
    }

    /// The members of a listed set: a set enumeration, or a set TLC holds lazily that the
    /// interpreter listed to keep inside a value or state, which equals its listing
    pub fn listed(&self) -> Option<&Items<Value>> {
        match self {
            Value::Set(xs) => Some(xs),
            Value::Lazy(l) => match &**l {
                Lazy::Held(xs, _) => Some(xs),
                _ => None,
            },
            _ => None,
        }
    }

    /// The ends of an interval
    pub(crate) fn interval(&self) -> Option<(i64, i64)> {
        match self {
            Value::Lazy(l) => match **l {
                Lazy::Interval(a, b) => Some((a, b)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether TLC holds this function unbuilt ([`Dom::Unbuilt`])
    pub fn unbuilt(&self) -> bool {
        self.domain_form() == Some(Dom::Unbuilt) && !matches!(self, Value::LazyFun(_))
    }
}
