//! Constant TLA+ values, known when the model is generated
//!
//! Records and functions on TLC field names have one canonical form. A record
//! with other keys needs a distinct representation and stays in the interpreter.
//! Infinite or large sets that are only ever tested for membership stay symbolic
//!
//! Values are ordered as TLC orders them, which decides `CHOOSE` and the order sets are
//! listed and ranged over: tuples, records, functions and sets by size first, then
//! element by element (a record's names before its values, a function's domain before
//! its values), and tuples, records and functions against each other as functions. An
//! untyped model value comes before any other value. Strings, record names and model
//! values are ordered by when TLC interned each (`name_cmp`), so a record's fields are
//! stored, packed and printed in that order, and values of other different kinds, which
//! TLC stops on comparing, keep a fixed order

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;
use std::hash::Hash;

use crate::stage::TlcOrder;

/// Name checks for records that enter a compiled layout
pub struct Record;

/// Generation must stop even if startup would normally retry a failed definition.
/// Only a finalizer can read an interpreted record without packing it
#[derive(Clone, Copy)]
pub(crate) enum RecordMode<'a> {
    Compile,
    Startup(&'a std::cell::OnceCell<Fault>, &'a TlcOrder),
    Search(&'a TlcOrder),
    Replay,
}

impl Record {
    /// Convert shared operator results to staged sets and keep non-name domains as functions
    pub(crate) fn for_layout(value: &Value, order: &TlcOrder) -> R<Value> {
        order.tlc(|b| Self::for_layout_in(value, order, b))
    }

    fn for_layout_in(value: &Value, order: &TlcOrder, b: Budget<'_>) -> R<Value> {
        let convert = |v: &Value| Self::for_layout(v, order);
        Ok(match value {
            Value::Rec(fields, RecordForm::Function)
                if fields.iter().any(|(name, _)| !Self::accepts(name)) =>
            {
                let graph = b.try_collect(
                    fields
                        .iter()
                        .map(|(key, image)| Ok((Value::Str(key.clone()), convert(image)?))),
                )?;
                Value::Fun(
                    fields.updated(graph, b)?,
                    value.domain_form().expect("a field function"),
                )
            }
            Value::Rec(fs, form) => {
                let entries =
                    b.try_collect(fs.iter().map(|(k, v)| Ok((k.clone(), convert(v)?))))?;
                Value::Rec(fs.updated(entries, b)?, *form)
            }
            Value::Fun(graph, dom) => {
                let entries =
                    b.try_collect(graph.iter().map(|(k, v)| Ok((convert(k)?, convert(v)?))))?;
                Value::Fun(graph.updated(entries, b)?, *dom)
            }
            Value::Seq(xs, dom) => {
                Value::Seq(xs.updated(b.try_collect(xs.iter().map(convert))?, b)?, *dom)
            }
            Value::Set(xs) => Value::Set(xs.updated(b.try_collect(xs.iter().map(convert))?, b)?),
            Value::Lazy(set) => order.tracker.describe(match &**set {
                // staging stores a canonical index even when TLC searches the literal
                // linearly. Consumers check for comparison faults when TLC lists it
                Lazy::Unreduced(xs, _, Origin::Enum) => {
                    let members = b.try_collect(xs.iter().map(convert))?;
                    order.require_order(&members)?;
                    return Ok(order.tracker.stage_set(members));
                }
                Lazy::Cap(..)
                | Lazy::Unreduced(..)
                | Lazy::Held(..)
                | Lazy::Filter(..)
                | Lazy::FailedFilter(..) => {
                    return Err(Fault::unsupported("an interpreter set in a compiled value"));
                }
                // a symbolic set can itself contain a function with non-name keys
                Lazy::Perms(v) => Lazy::Perms(convert(v)?),
                Lazy::Subset(v) => Lazy::Subset(convert(v)?),
                Lazy::Seq(v) => Lazy::Seq(convert(v)?),
                Lazy::Union(v) => Lazy::Union(convert(v)?),
                Lazy::FunSet(a, b) => Lazy::FunSet(convert(a)?, convert(b)?),
                Lazy::Cup(a, b, listed) => Lazy::Cup(convert(a)?, convert(b)?, listed.clone()),
                Lazy::Diff(a, b) => Lazy::Diff(convert(a)?, convert(b)?),
                Lazy::RecSet(fs) => Lazy::RecSet(
                    b.try_collect(fs.iter().map(|(k, v)| Ok((k.clone(), convert(v)?))))?,
                ),
                Lazy::Product(xs) => Lazy::Product(b.try_collect(xs.iter().map(convert))?),
                Lazy::Any | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Interval(..) => {
                    (**set).clone()
                }
            }),
            Value::LazyFun(_) => {
                return Err(Fault::unsupported(
                    "an interpreter function in a compiled value",
                ));
            }
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => value.clone(),
        })
    }

    /// Whether a function on this key can share the compiled record representation
    pub(crate) fn accepts(name: &str) -> bool {
        warpspec_intern::is_name(name)
    }

    /// Check each new name before a record can enter a constant or a runtime shape
    pub(crate) fn check_name(name: &str) -> R<()> {
        if Self::accepts(name) {
            Ok(())
        } else {
            Err(Fault::unsupported(format!(
                "record field {name:?} is not a TLC identifier and requires the interpreter"
            )))
        }
    }

    /// Keep the caller's order for a record already ordered by TLC
    pub(crate) fn in_order(fs: Vec<(Atom, Value)>, mode: RecordMode<'_>) -> R<Value> {
        for (name, _) in &fs {
            if let Err(e) = Self::check_name(name) {
                return match mode {
                    RecordMode::Compile | RecordMode::Search(_) => Err(e),
                    RecordMode::Startup(stop, _) => Err(stop.get_or_init(|| e).clone()),
                    RecordMode::Replay => Ok(Value::record_entries(fs)),
                };
            }
        }
        if let RecordMode::Search(order) = mode
            && fs
                .iter()
                .filter(|(n, _)| order.rank(n).is_none())
                .nth(1)
                .is_some()
        {
            return Err("a record with several fields whose order depends on the search".into());
        }
        Ok(Value::record_entries(fs))
    }
}
use warpspec_tlc_value::{
    Atom, Budget, Dom, DomainOrder, FcnDomain, FcnKind, FcnSpec, Items, Origin, RecordForm,
};

/// The receiver class and domain evidence of a constant function, or an explicit-key function
/// without evidence for a value the value crate does not class as one
pub(crate) fn fcn_spec_of(c: &Value) -> FcnSpec {
    c.fcn_spec().unwrap_or(FcnSpec {
        kind: FcnKind::DomainFcn,
        order: DomainOrder::Unchecked,
    })
}
pub use warpspec_tlc_value::{Lazy, Value, flat_comparable};
fn entries<T>(xs: Vec<T>) -> Items<T> {
    Budget::OUTSIDE_EVAL
        .items(xs)
        .expect("constant list allocation")
}
/// Parts of a staged union in the order TLC tests them for membership
pub(crate) fn union_parts(union: &Lazy) -> impl DoubleEndedIterator<Item = &Value> {
    // the stager forms a UnionValue only after enumerating the outer set
    let (pair, many): (_, &[Value]) = match union {
        Lazy::Cup(a, b, _) => (Some([a, b]), &[]),
        Lazy::Union(Value::Set(sets)) => (None, sets),
        _ => unreachable!("expected a staged union"),
    };
    pair.into_iter().flatten().chain(many)
}

/// Only Print and PrintT normalize copies before requesting diagnostic text
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Formatting {
    Diagnostic,
    Print,
}

impl Formatting {
    pub(crate) fn raises_core(self, v: &Value, ord: &TlcOrder) -> R<bool> {
        let result = match self {
            Self::Diagnostic => warpspec_tlc_value::check_diagnostic(v),
            Self::Print => ord.tlc(|b| {
                v.with_print_copy(b, |copy, _| warpspec_tlc_value::check_diagnostic(copy))
                    .map_err(Fault::wrapped)
            }),
        };
        match result {
            Ok(()) => Ok(false),
            Err(f) if f.class().eval_error_kind() == Some(warpspec_value::EvalErrorKind::Core) => {
                Ok(true)
            }
            Err(f) => Err(f),
        }
    }
}

pub(crate) trait Staged {
    fn has_field_name(&self, name: &str) -> bool;
    fn check_union_enumeration(&self) -> R<()>;
    fn argument_error(&self, message: String) -> Fault;
    fn canonical_members(xs: Vec<Value>) -> Result<Vec<Value>, Vec<Value>>;
    fn tuple_entries(xs: Vec<Value>) -> Value;
    fn function_entries(kv: Vec<(Value, Value)>) -> Value;
    fn set_entries(xs: Vec<Value>) -> Value;
    fn record_entries(fs: Vec<(Atom, Value)>) -> Value;
    fn fingerprintable(&self, tlc_ints: bool, ord: &TlcOrder) -> Result<(), Unfingerprintable>;
    fn state_size(&self, tlc_ints: bool, ord: &TlcOrder) -> Result<u128, Unfingerprintable>;
    fn wrong_kind(&self, s: &Value) -> R<bool>;
    fn wrong_kind_module(&self, s: &Value) -> R<bool>;
    fn outside_fn_set(&self) -> R<bool>;
    fn outside_seq_set(&self) -> R<bool>;
    fn outside_product(&self) -> R<bool>;
    fn tuple_graph(&self) -> Option<Vec<Value>>;
    fn stage_kind(&self) -> u8;
    fn infinite_in_ints(&self) -> bool;
    fn is_nonempty(&self) -> bool;
    fn count(&self) -> Option<u128>;
    fn tlc_size(&self) -> R<u64>;
    fn tlc_size_in(&self, ord: Option<&TlcOrder>) -> R<u64>;
    fn holds_unsized_interval(&self) -> bool;
    fn tlc_is_empty(&self) -> R<bool>;
    fn tlc_is_empty_in(&self, ord: Option<&TlcOrder>) -> R<bool>;
    fn stage_listed(xs: Vec<Value>) -> Value;
    fn powerset_base(&self) -> Option<Vec<Value>>;
    fn try_rec(fs: Vec<(Atom, Value)>) -> R<Value>;
    fn input_record(fs: Vec<(Atom, Value)>, mode: RecordMode<'_>) -> R<Value>;
    fn stage_rec(fs: Vec<(Atom, Value)>) -> Value;
    /// Build a fresh listed function only. Existing functions must retain their order and form
    fn stage_fun(kv: Vec<(Value, Value)>) -> Value;
    fn sorted_graph(kv: Vec<(Value, Value)>) -> Value;
    fn numeric_record(&self) -> bool;
    fn int_extent(&self) -> Option<(i64, i64)>;
    fn stage_graph(&self) -> Option<Vec<(Value, Value)>>;
    fn record_fields(&self) -> Option<Vec<(String, Value)>>;
    /// The image at key `k` found by value, to read the shape of a value the engine built or
    /// to infer a type: no TLC comparison runs, so no answer may rest on it
    fn image_of(&self, k: &Value) -> Option<Value>;
    /// [`Staged::image_of`] at the field name `f`
    fn field_of(&self, f: &str) -> Option<Value>;
    fn elems(&self) -> R<Vec<Value>>;
    fn tlc_enumerable_class(&self) -> TlcEnumerableClass;
    fn walk(&self) -> R<Vec<Value>>;
    fn subseteq_in(&self, s: &Value, ord: Option<&TlcOrder>) -> R<bool>;
    fn is_any(&self) -> bool;
    fn stage_members(&self) -> R<Box<dyn Iterator<Item = Value>>>;
    fn too_many(&self) -> bool;
    fn brief(&self) -> String;
    fn is_empty_set(&self) -> bool;
    fn is_finite_shape(&self) -> Option<bool>;
    fn finite(&self) -> R<bool>;
    fn finite_in(&self, ord: Option<&TlcOrder>) -> R<bool>;
    fn member(&self, s: &Value, ord: &TlcOrder) -> R<bool>;
    fn holds_in(&self, s: &Value, ord: &TlcOrder) -> R<bool>;
    fn member_as(&self, s: &Value, ord: &TlcOrder) -> R<bool>;
}
impl Staged for Value {
    fn has_field_name(&self, name: &str) -> bool {
        matches!(self, Value::Set(xs) if xs.iter().any(|x| matches!(x,Value::Str(s) if s == name)))
    }
    fn check_union_enumeration(&self) -> R<()> {
        if matches!(self, Value::Lazy(s) if matches!(**s, Lazy::Cup(..) | Lazy::Union(_)))
            && warpspec_tlc_value::definitely_non_enumerable(self, Budget::OUTSIDE_EVAL)?
        {
            return Err(eval_error(format!("Attempted to enumerate {self}")));
        }
        Ok(())
    }
    fn argument_error(&self, message: String) -> Fault {
        self.module_fault(message)
    }
    fn canonical_members(xs: Vec<Value>) -> Result<Vec<Value>, Vec<Value>> {
        let set = Self::stage_listed(xs);
        if let Some(base) = set.powerset_base()
            && base.len() > LISTED_SUBSET_BASE
        {
            return Err(base);
        }
        let Self::Set(xs) = set else { unreachable!() };
        Ok(xs.to_vec())
    }
    fn tuple_entries(xs: Vec<Value>) -> Value {
        Value::Seq(entries(xs), Dom::Tuple)
    }
    fn function_entries(kv: Vec<(Value, Value)>) -> Value {
        Value::Fun(entries(kv), Dom::Listed)
    }
    fn set_entries(xs: Vec<Value>) -> Value {
        Value::Set(entries(xs))
    }
    fn record_entries(fs: Vec<(Atom, Value)>) -> Value {
        Value::Rec(entries(fs), RecordForm::Record)
    }
    /// Whether TLC can fingerprint this value as a state's: it normalizes every set it holds
    /// by listing its members, so a described set must be finite and, with `tlc_ints`, have a
    /// number of elements TLC's 32-bit integers hold, and it sorts every set and function
    /// domain, which stops on two members it cannot compare in its order `ord`
    /// (`stage::sort_stops`)
    fn fingerprintable(&self, tlc_ints: bool, ord: &TlcOrder) -> Result<(), Unfingerprintable> {
        let each = |xs: &mut dyn Iterator<Item = &Value>| {
            xs.map(|x| x.fingerprintable(tlc_ints, ord))
                .find(Result::is_err)
                .unwrap_or(Ok(()))
        };
        match self {
            warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => Ok(()),
            Value::Seq(xs, _) => each(&mut xs.iter()),
            Value::Set(_) => self.state_size(tlc_ints, ord).map(|_| ()),
            Value::Rec(fs, _) => each(&mut fs.iter().map(|(_, x)| x)),
            Value::Fun(kv, _) => {
                each(&mut kv.iter().flat_map(|(k, v)| [k, v]))?;
                let keys: Vec<Value> = kv.iter().map(|(k, _)| k.clone()).collect();
                if crate::stage::sort_stops(&keys, ord) {
                    return Err(Unfingerprintable::Unordered(self.clone()));
                }
                Ok(())
            }
            Value::Lazy(_) => self.state_size(tlc_ints, ord).map(|_| ()),
        }
    }

    /// The number of elements TLC computes for the set, past its integers an error with
    /// `tlc_ints`; its members are checked as `fingerprintable` checks them
    fn state_size(&self, tlc_ints: bool, ord: &TlcOrder) -> Result<u128, Unfingerprintable> {
        let too_large = || Unfingerprintable::TooLarge(self.clone());
        let fits = |n: Option<u128>| match n {
            Some(n) if !tlc_ints || n <= i32::MAX as u128 => Ok(n),
            _ => Err(too_large()),
        };
        // an empty factor empties the product, whatever the others hold
        let product = |xs: &mut dyn Iterator<Item = &Value>| -> Result<u128, Unfingerprintable> {
            let sizes: Vec<_> = xs.map(|x| x.state_size(tlc_ints, ord)).collect();
            if sizes.iter().any(|n| matches!(n, Ok(0))) {
                return Ok(0);
            }
            let mut n: u128 = 1;
            for k in sizes {
                n = fits(n.checked_mul(k?))?;
            }
            Ok(n)
        };
        match self {
            Value::Set(xs) => {
                xs.iter()
                    .try_for_each(|x| x.fingerprintable(tlc_ints, ord))?;
                if crate::stage::sort_stops(xs, ord) {
                    return Err(Unfingerprintable::Unordered(self.clone()));
                }
                Ok(xs.len() as u128)
            }
            Value::Lazy(s) => match &**s {
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                // TLC's Any is a set it cannot enumerate, so it fingerprints it no more than
                // an infinite one
                Lazy::Nat
                | Lazy::Int
                | Lazy::Strings
                | Lazy::Any
                | Lazy::Seq(_)
                | Lazy::Cup(..)
                | Lazy::Union(_)
                | Lazy::Diff(..) => Err(Unfingerprintable::Infinite(self.clone())),
                // TLC's SubsetValue overflows past 30 elements, as 2^31 is past its integers
                Lazy::Subset(b) => match b.state_size(tlc_ints, ord)? {
                    n if n < 31 => Ok(1 << n),
                    n if !tlc_ints && n < 127 => Ok(1 << n),
                    _ => Err(too_large()),
                },
                Lazy::FunSet(d, c) => {
                    // `[{} -> S]` is `{<<>>}`, and `[D -> {}]` empty, whatever the other side
                    let d = d.state_size(tlc_ints, ord);
                    if matches!(d, Ok(0)) {
                        return Ok(1);
                    }
                    let c = c.state_size(tlc_ints, ord);
                    if matches!(c, Ok(0)) {
                        return Ok(0);
                    }
                    let (d, c) = (d?, c?);
                    let mut n: u128 = 1;
                    for _ in 0..d {
                        n = fits(n.checked_mul(c))?;
                        if n == 0 {
                            break;
                        }
                    }
                    Ok(n)
                }
                // TLC sizes an interval as it normalizes it, which stops past 2^31 - 1 members
                Lazy::Interval(..) => match self.count() {
                    Some(n) if n <= i32::MAX as u128 => Ok(n),
                    _ => Err(too_large()),
                },
                // TLC lists a lazy set to normalize it, which fails past -maxSetSize
                Lazy::Held(_, _) => Err(too_large()),
                Lazy::RecSet(fs) => product(&mut fs.iter().map(|(_, s)| s)),
                Lazy::Product(xs) => product(&mut xs.iter()),
                Lazy::Perms(b) => {
                    let mut n: u128 = 1;
                    for k in 1..=b.state_size(tlc_ints, ord)? {
                        n = fits(n.checked_mul(k))?;
                    }
                    Ok(n)
                }
            },
            // no set, which TLC fails on elsewhere
            _ => Ok(0),
        }
    }

    /// A value that is no function tested against a set of functions: TLC holds an untyped
    /// model value outside, as it holds one outside any set, and stops on anything else rather
    /// than calling it outside, which a negation would turn into a pass
    /// TLC's test of a value of a kind the set `s` cannot hold: an untyped model value is in
    /// no such set, and any other value stops TLC (`ModelValue.modelValueMember`)
    fn wrong_kind(&self, s: &Value) -> R<bool> {
        match self {
            Value::Model(m) if model_type(m).is_none() => Ok(false),
            _ => Err(eval_error(format!(
                "Attempted to check if the value {self} is an element of {s}"
            ))),
        }
    }

    /// As [`Self::wrong_kind`], for `Nat`, `Int`, `STRING`, and `Seq(S)` whose `member()`
    /// throws a standard-module `EvalException` directly (exit 255 in Next)
    fn wrong_kind_module(&self, s: &Value) -> R<bool> {
        match self {
            Value::Model(m) if model_type(m).is_none() => Ok(false),
            _ => Err(module_error(format!(
                "Attempted to check if the value {self} is an element of {s}"
            ))),
        }
    }

    fn outside_fn_set(&self) -> R<bool> {
        match self {
            Value::Model(m) if model_type(m).is_none() => Ok(false),
            _ => Err(eval_error(format!(
                "Attempted to check if the value {self} is an element of a set of functions"
            ))),
        }
    }

    /// As [`Self::outside_fn_set`], for `Seq(S)` whose `member()` throws a standard-module
    /// `EvalException` directly (exit 255 in Next)
    fn outside_seq_set(&self) -> R<bool> {
        match self {
            Value::Model(m) if model_type(m).is_none() => Ok(false),
            _ => Err(module_error(format!(
                "Attempted to check if the value {self} is an element of a set of sequences"
            ))),
        }
    }

    /// A value that is no tuple tested against a Cartesian product, as TLC's
    /// `SetOfTuplesValue.member` tests it: an untyped model value and a function on integers
    /// other than `1..n` are outside, and anything else stops TLC rather than being outside
    fn outside_product(&self) -> R<bool> {
        match self {
            Value::Model(m) if model_type(m).is_none() => Ok(false),
            Value::Model(m) => Err(eval_error(format!(
                "Attempted to check if the typed model value {m} is an element of a set of tuples"
            ))),
            Value::Fun(g, _) if g.iter().all(|(k, _)| matches!(k, Value::Int(_))) => Ok(false),
            _ => Err(eval_error(format!(
                "Attempted to check if non-tuple\n{self}\nis in the set of tuples"
            ))),
        }
    }

    /// The graph of a function TLC's `toTuple` takes, its values in index order: its domain
    /// is exactly 1..n
    fn tuple_graph(&self) -> Option<Vec<Value>> {
        let g = self.stage_graph()?;
        let kind = self.fcn_spec()?.kind;
        FcnDomain::of(g.iter().map(|(k, _)| k), kind)
            .tuple
            .then(|| tuple_order(g.iter().map(|(k, _)| k)).map(|i| g[i].1.clone()))
            .map(Iterator::collect)
    }
    /// The rank of a value's kind, which orders values of different kinds: an untyped model
    /// value first, as TLC orders it before any other value, tuples, records and functions
    /// as one kind, since TLC compares them as functions, and listed and described finite
    /// sets as one kind, since TLC compares them by their members
    fn stage_kind(&self) -> u8 {
        match self {
            warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
            Value::Model(_) => 0,
            Value::Bool(_) => 1,
            Value::Int(_) => 2,
            Value::Str(_) => 3,
            Value::Seq(_, _) | Value::Rec(_, _) | Value::Fun(_, _) => 4,
            Value::Set(_) => 5,
            Value::Lazy(_) if self.count().is_some() => 5,
            Value::Lazy(_) => 6,
        }
    }

    /// Whether a set is infinite, if at all, only through `Nat` or `Int`: it is one of them,
    /// finite, or built from such sets as records, tuples, functions on a finite domain and
    /// unions, as a set of messages with a field `sv : Nat` is. Its members then pack once
    /// each such integer is given bits
    fn infinite_in_ints(&self) -> bool {
        let Value::Lazy(s) = self else {
            return true;
        };
        match &**s {
            Lazy::Nat | Lazy::Int => true,
            Lazy::RecSet(fs) => fs.iter().all(|(_, x)| x.infinite_in_ints()),
            Lazy::Product(xs) => xs.iter().all(Value::infinite_in_ints),
            u @ (Lazy::Cup(..) | Lazy::Union(_)) => union_parts(u).all(Value::infinite_in_ints),
            Lazy::FunSet(d, c) => d.is_finite_shape() == Some(true) && c.infinite_in_ints(),
            Lazy::Held(_, x) => x.infinite_in_ints(),
            _ => self.is_finite_shape() == Some(true),
        }
    }

    /// Whether a constant set is known to have at least one member without listing it
    fn is_nonempty(&self) -> bool {
        match self {
            Value::Set(xs) => !xs.is_empty(),
            Value::Lazy(s) => match &**s {
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                Lazy::Nat
                | Lazy::Int
                | Lazy::Strings
                | Lazy::Subset(_)
                | Lazy::Seq(_)
                | Lazy::Any => true,
                Lazy::Interval(lo, hi) => lo <= hi,
                Lazy::Product(ss) => ss.iter().all(Value::is_nonempty),
                Lazy::RecSet(fs) => fs.iter().all(|(_, s)| s.is_nonempty()),
                Lazy::FunSet(d, c) => d.is_empty_set() || c.is_nonempty(),
                u @ (Lazy::Cup(..) | Lazy::Union(_)) => union_parts(u).any(Value::is_nonempty),
                Lazy::Held(_, x) => x.is_nonempty(),
                Lazy::Perms(_) => true,
                Lazy::Diff(..) => false,
            },
            _ => false,
        }
    }

    /// How many members a finite set has, counted from its description without listing it;
    /// none for an infinite set or a count past `u128`
    fn count(&self) -> Option<u128> {
        fn product<'a>(mut xs: impl Iterator<Item = &'a Value>) -> Option<u128> {
            xs.try_fold(1u128, |acc, x| acc.checked_mul(x.count()?))
        }
        match self {
            Value::Set(xs) => Some(xs.len() as u128),
            Value::Lazy(s) => match &**s {
                Lazy::Interval(lo, hi) => Some(if hi < lo {
                    0
                } else {
                    (*hi as i128 - *lo as i128 + 1) as u128
                }),
                // the one function on an empty domain, whatever the codomain; a singleton
                // codomain also has cardinality 1 regardless of domain size
                Lazy::FunSet(d, c) => match d.count() {
                    Some(0) => Some(1),
                    Some(n) => match c.count()? {
                        0 => Some(0),
                        1 => Some(1),
                        m => m.checked_pow(u32::try_from(n).ok()?),
                    },
                    None => match c.count()? {
                        0 if d.is_nonempty() => Some(0),
                        1 => Some(1),
                        _ => None,
                    },
                },
                Lazy::RecSet(fs) => product(fs.iter().map(|(_, s)| s)),
                Lazy::Product(ss) => product(ss.iter()),
                Lazy::Subset(b) => 1u128.checked_shl(u32::try_from(b.count()?).ok()?),
                Lazy::Perms(b) => (1..=b.count()?).try_fold(1u128, |acc, k| acc.checked_mul(k)),
                _ => None,
            },
            _ => None,
        }
    }

    /// How many members TLC's `size()` counts in this constant set, raising the errors it
    /// raises: an interval of more than 2^31 - 1 members, a count past TLC's 32-bit integers,
    /// a set TLC cannot list (`Nat`, `Seq(S)`, `Nat \cup {0}`) and a value that is not a
    /// set. This is what TLC observes, which differs from the mathematical size
    /// [`Value::count`] gives: TLC asks the size or emptiness of each part of a set of
    /// functions, records or tuples in its own order, so `Cardinality([0..2147483647 -> {0}])`
    /// fails on the domain's size although it is 1. A set the generator cannot count as TLC
    /// does is refused
    fn tlc_size(&self) -> R<u64> {
        self.tlc_size_in(None)
    }

    /// [`Value::tlc_size`] with TLC's field-name interning order for record sets
    fn tlc_size_in(&self, ord: Option<&TlcOrder>) -> R<u64> {
        const MAX: u64 = i32::MAX as u64;
        let over = || {
            eval_error(format!(
                "Overflow when computing the number of elements in {self}: TLC's integers are 32-bit"
            ))
        };
        let sym = match self {
            Value::Set(xs) => {
                // TLC normalizes a listed set even when a caller only asks for its size
                if crate::stage::sort_stops(xs, ord.unwrap_or(&TlcOrder::default())) {
                    return Err(eval_error(
                        "Cardinality of a set with incomparable elements".into(),
                    ));
                }
                return Ok(i32::try_from(xs.len()).map_err(|_| over())? as u64);
            }
            Value::Lazy(sym) => sym,
            _ => {
                return Err(eval_error(format!(
                    "Attempted to compute the number of elements of {self}, which is not a set"
                )));
            }
        };
        match &**sym {
            warpspec_tlc_value::Lazy::Cap(..)
            | warpspec_tlc_value::Lazy::Filter(_)
            | warpspec_tlc_value::Lazy::FailedFilter(..)
            | warpspec_tlc_value::Lazy::Unreduced(..) => {
                unreachable!("not constructed during staging")
            }
            Lazy::Interval(lo, hi) => {
                let n = self.count().expect("an interval has a count");
                if n > MAX as u128 {
                    return Err(eval_error(format!(
                        "Size of interval value exceeds the maximum representable size (32bits): {lo}..{hi}."
                    )));
                }
                Ok(n as u64)
            }
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) | Lazy::Any | Lazy::Diff(..) => {
                Err(eval_error(format!(
                    "Attempted to compute the number of elements in {self}, which TLC cannot list"
                )))
            }
            // TLC sizes a lazy set by listing it, which fails past -maxSetSize
            Lazy::Held(_, _) => Err(format!(
                "the number of elements in {self}, which TLC lists past -maxSetSize to count"
            )
            .into()),
            // the generator keeps a union described when a side is infinite, which TLC
            // cannot list, or too large for it to list
            union @ (Lazy::Cup(..) | Lazy::Union(_)) => {
                self.check_union_enumeration()?;
                let xs = union_parts(union);
                for x in xs {
                    if !x.finite_in(ord)? {
                        return Err(eval_error(format!(
                            "Attempted to compute the number of elements in {self}, which TLC cannot list"
                        )));
                    }
                }
                Err(format!("the number of elements in the large union {self}").into())
            }
            // TLC lists Permutations(S) when it builds it
            Lazy::Perms(_) => match self.count() {
                Some(n) if n <= MAX as u128 => Ok(n as u64),
                _ => Err(format!("the number of elements in {self}").into()),
            },
            Lazy::Subset(b) => match b.tlc_size_in(ord)? {
                n if n >= 31 => Err(over()),
                n => Ok(1 << n),
            },
            Lazy::FunSet(d, c) => {
                if d.tlc_is_empty_in(ord)? {
                    return Ok(1);
                }
                if c.tlc_is_empty_in(ord)? {
                    return Ok(0);
                }
                let cn = c.tlc_size_in(ord)?;
                if cn == 1 {
                    return Ok(1);
                }
                let dn = d.tlc_size_in(ord)?;
                // cn is at least 2 here, so this stops within 32 rounds
                let mut n = 1u64;
                for _ in 0..dn {
                    n *= cn;
                    if n > MAX {
                        return Err(over());
                    }
                }
                Ok(n)
            }
            Lazy::RecSet(fs) => {
                let names: Vec<&str> = fs.iter().map(|(n, _)| n.as_str()).collect();
                if let Some(ix) = ord.and_then(|o| o.fields(&names)) {
                    let ordered: Vec<&Value> = ix.into_iter().map(|i| &fs[i].1).collect();
                    tlc_product_size(ordered.into_iter(), &over, ord)
                } else {
                    // without field order, evaluate emptiness across all fields and refuse if
                    // an empty field could mask an error on another field
                    let mut any_empty = false;
                    let mut first_err = None;
                    for (_, s) in fs {
                        match s.tlc_is_empty_in(ord) {
                            Ok(true) => any_empty = true,
                            Ok(false) => {}
                            Err(e) => {
                                first_err.get_or_insert(e);
                            }
                        }
                    }
                    if let Some(e) = first_err {
                        return Err(if any_empty {
                            format!(
                                "the number of elements in {self}, whose field order decides whether an empty field masks an error"
                            ).into()
                        } else {
                            e
                        });
                    }
                    if any_empty {
                        return Ok(0);
                    }
                    tlc_product_size(fs.iter().map(|(_, s)| s), &over, ord)
                }
            }
            Lazy::Product(ss) => tlc_product_size(ss.iter(), &over, ord),
        }
    }

    /// Whether this value is or holds a described interval of more than 2^31 - 1 members,
    /// which stops TLC wherever it sizes, lists or orders it
    fn holds_unsized_interval(&self) -> bool {
        match self {
            warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
            Value::Seq(xs, _) | Value::Set(xs) => xs.iter().any(Value::holds_unsized_interval),
            Value::Rec(fs, _) => fs.iter().any(|(_, v)| v.holds_unsized_interval()),
            Value::Fun(g, _) => g
                .iter()
                .any(|(k, v)| k.holds_unsized_interval() || v.holds_unsized_interval()),
            Value::Lazy(s) => match &**s {
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                Lazy::Interval(..) => self.tlc_size().is_err(),
                Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Any => false,
                Lazy::Seq(x) | Lazy::Subset(x) | Lazy::Perms(x) => x.holds_unsized_interval(),
                Lazy::FunSet(a, b) | Lazy::Diff(a, b) => {
                    a.holds_unsized_interval() || b.holds_unsized_interval()
                }
                Lazy::RecSet(fs) => fs.iter().any(|(_, v)| v.holds_unsized_interval()),
                Lazy::Product(xs) => xs.iter().any(Value::holds_unsized_interval),
                u @ (Lazy::Cup(..) | Lazy::Union(_)) => {
                    union_parts(u).any(Value::holds_unsized_interval)
                }
                Lazy::Held(_, x) => x.holds_unsized_interval(),
            },
        }
    }

    /// Whether this constant set is empty as TLC's `isEmpty()` tells it, raising the errors it
    /// raises: it asks an interval its size, which fails past 2^31 - 1 members, and fails on a
    /// value that is not a set and on `Any`. A union or difference, which TLC answers by
    /// listing as it built it, is refused
    fn tlc_is_empty(&self) -> R<bool> {
        self.tlc_is_empty_in(None)
    }

    /// [`Value::tlc_is_empty`] with TLC's field-name interning order for record sets
    fn tlc_is_empty_in(&self, ord: Option<&TlcOrder>) -> R<bool> {
        let sym = match self {
            Value::Set(xs) => return Ok(xs.is_empty()),
            Value::Lazy(sym) => sym,
            _ => {
                return Err(eval_error(format!(
                    "Attempted to check whether {self} is empty, which is not a set"
                )));
            }
        };
        match &**sym {
            warpspec_tlc_value::Lazy::Cap(..)
            | warpspec_tlc_value::Lazy::Filter(_)
            | warpspec_tlc_value::Lazy::FailedFilter(..)
            | warpspec_tlc_value::Lazy::Unreduced(..) => {
                unreachable!("not constructed during staging")
            }
            Lazy::Interval(..) => Ok(self.tlc_size_in(ord)? == 0),
            // `Seq(S)` holds `<<>>`, and TLC's Sequences answers by its bound, which `Seq` sets
            // to 2^31 - 1, so never empty
            Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Seq(_)
            | Lazy::Subset(_)
            | Lazy::Perms(_) => Ok(false),
            // AnySet leaves `isEmpty` to UserObj, which fails
            Lazy::Any => Err(eval_error(format!(
                "Attempted to check whether {self} is empty, which TLC does not answer"
            ))),
            Lazy::FunSet(d, c) => Ok(!d.tlc_is_empty_in(ord)? && c.tlc_is_empty_in(ord)?),
            Lazy::RecSet(fs) => {
                let names: Vec<&str> = fs.iter().map(|(n, _)| n.as_str()).collect();
                if let Some(ix) = ord.and_then(|o| o.fields(&names)) {
                    for i in ix {
                        if fs[i].1.tlc_is_empty_in(ord)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                } else {
                    let mut any_empty = false;
                    let mut first_err = None;
                    for (_, s) in fs {
                        match s.tlc_is_empty_in(ord) {
                            Ok(true) => any_empty = true,
                            Ok(false) => {}
                            Err(e) => {
                                first_err.get_or_insert(e);
                            }
                        }
                    }
                    if let Some(e) = first_err {
                        return Err(if any_empty {
                            format!(
                                "whether {self} is empty, whose field order decides whether an empty field masks an error"
                            ).into()
                        } else {
                            e
                        });
                    }
                    Ok(any_empty)
                }
            }
            Lazy::Product(ss) => {
                for s in ss {
                    if s.tlc_is_empty_in(ord)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Lazy::Cup(..) | Lazy::Union(_) | Lazy::Diff(..) | Lazy::Held(_, _) => Err(format!(
                "whether {self} is empty, which TLC answers by listing it as it built it"
            )
            .into()),
        }
    }

    /// The set of `xs`, listed whatever it is
    fn stage_listed(mut xs: Vec<Value>) -> Value {
        xs.sort();
        xs.dedup();
        Value::set_entries(xs)
    }

    /// The members of `b` when this listed set is `SUBSET b`: its members are sets, and there
    /// are 2^n of them for the n values they hold between them
    fn powerset_base(&self) -> Option<Vec<Value>> {
        let Value::Set(xs) = self else { return None };
        if !xs.len().is_power_of_two() {
            return None;
        }
        let mut all = Vec::new();
        for x in xs {
            let Value::Set(ys) = x else { return None };
            all.extend(ys.iter().cloned());
        }
        let Value::Set(b) = Value::stage_listed(all) else {
            unreachable!()
        };
        (b.len() < usize::BITS as usize && xs.len() == 1 << b.len()).then_some(b.to_vec())
    }

    /// A record read from input, before the compiler can normalize or intern it
    fn try_rec(fs: Vec<(Atom, Value)>) -> R<Value> {
        Self::input_record(fs, RecordMode::Compile)
    }

    /// Finalizers replay interpreted inputs without building a packed model
    fn input_record(mut fs: Vec<(Atom, Value)>, mode: RecordMode<'_>) -> R<Value> {
        fs.sort_by(|a, b| a.0.cmp(&b.0));
        Record::in_order(fs, mode)
    }

    /// Rebuild a record from known fields of a compiled shape or a built-in record
    fn stage_rec(fs: Vec<(Atom, Value)>) -> Value {
        Self::try_rec(fs).expect("compiled record fields are TLC identifiers")
    }

    /// A function from its graph; domain 1..n (or empty) becomes a tuple, and a nonempty
    /// domain of field names a record, which has the same printed form
    fn stage_fun(mut kv: Vec<(Value, Value)>) -> Value {
        kv.sort_by(|a, b| a.0.cmp(&b.0));
        Self::sorted_graph(kv)
    }
    fn sorted_graph(mut kv: Vec<(Value, Value)>) -> Value {
        kv.dedup_by(|a, b| a.0 == b.0);
        let is_seq = kv
            .iter()
            .enumerate()
            .all(|(i, (k, _))| *k == Value::Int(i as i64 + 1));
        if is_seq {
            return Value::Seq(
                entries(kv.into_iter().map(|(_, v)| v).collect()),
                Dom::Listed,
            );
        }
        if kv.iter().all(|(k, _)| crate::plan::is_field(k)) {
            return Value::Rec(
                entries(
                    kv.into_iter()
                        .map(|(k, v)| match k {
                            Value::Str(n) => (n, v),
                            _ => unreachable!(),
                        })
                        .collect(),
                ),
                RecordForm::Function,
            );
        }
        Value::function_entries(kv)
    }

    /// Whether this record carries an integer that arithmetic can change in a map key
    fn numeric_record(&self) -> bool {
        matches!(self, Value::Rec(_, _)) && self.int_extent().is_some()
    }

    /// The least and greatest integers anywhere in the value, through records, tuples,
    /// functions and sets; None when it holds none
    fn int_extent(&self) -> Option<(i64, i64)> {
        let join = |a: Option<(i64, i64)>, b: Option<(i64, i64)>| match (a, b) {
            (Some((l, h)), Some((m, k))) => Some((l.min(m), h.max(k))),
            (a, b) => a.or(b),
        };
        match self {
            Value::Int(i) => Some((*i, *i)),
            warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
            Value::Seq(xs, _) | Value::Set(xs) => xs.iter().map(Value::int_extent).fold(None, join),
            Value::Rec(fs, _) => fs.iter().map(|(_, x)| x.int_extent()).fold(None, join),
            Value::Fun(kv, _) => kv
                .iter()
                .map(|(k, x)| join(k.int_extent(), x.int_extent()))
                .fold(None, join),
            Value::Bool(_) | Value::Str(_) | Value::Model(_) | Value::Lazy(_) => None,
        }
    }

    /// The function's graph, viewing a tuple as a function on 1..n
    fn stage_graph(&self) -> Option<Vec<(Value, Value)>> {
        match self {
            Value::Fun(kv, _) => Some(kv.to_vec()),
            Value::Seq(xs, _) => Some(
                xs.iter()
                    .enumerate()
                    .map(|(i, v)| (Value::Int(i as i64 + 1), v.clone()))
                    .collect(),
            ),
            Value::Rec(fs, _) => Some(
                fs.iter()
                    .map(|(k, v)| (Value::Str(k.clone()), v.clone()))
                    .collect(),
            ),
            _ => None,
        }
    }

    /// The fields of this value as TLC converts it to a record: a record, or a function on strings,
    /// the empty function being the empty record. None for anything else
    fn record_fields(&self) -> Option<Vec<(String, Value)>> {
        let fs = match self {
            Value::Rec(fs, _) => fs.to_vec(),
            Value::Seq(xs, _) if xs.is_empty() => Vec::new(),
            Value::Fun(kv, _) => kv
                .iter()
                .map(|(k, v)| match k {
                    Value::Str(s) => Some((s.clone(), v.clone())),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?,
            _ => return None,
        };
        Some(fs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
    }

    /// The elements of a finite set, enumerating symbolic sets when they are finite
    fn image_of(&self, k: &Value) -> Option<Value> {
        match (self, k) {
            (Value::Seq(xs, _), Value::Int(i)) => usize::try_from(*i)
                .ok()
                .and_then(|i| i.checked_sub(1))
                .and_then(|i| xs.get(i))
                .cloned(),
            (Value::Rec(fs, _), Value::Str(n)) => {
                fs.iter().find(|(f, _)| f == n).map(|(_, v)| v.clone())
            }
            (Value::Fun(kv, _), _) => kv.iter().find(|(d, _)| d == k).map(|(_, v)| v.clone()),
            _ => None,
        }
    }

    fn field_of(&self, f: &str) -> Option<Value> {
        match self {
            Value::Rec(fs, _) => fs.iter().find(|(n, _)| n == f).map(|(_, v)| v.clone()),
            Value::Fun(kv, _) => kv
                .iter()
                .find(|(k, _)| matches!(k, Value::Str(n) if n == f))
                .map(|(_, v)| v.clone()),
            _ => None,
        }
    }

    fn elems(&self) -> R<Vec<Value>> {
        match self {
            Value::Set(xs) => Ok(xs.to_vec()),
            Value::Lazy(s) => match &**s {
                // listed one at a time by `members`, in value order
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                Lazy::FunSet(..) | Lazy::RecSet(_) | Lazy::Product(_) => {
                    let Value::Set(xs) = Value::stage_listed(self.stage_members()?.collect())
                    else {
                        unreachable!()
                    };
                    Ok(xs.to_vec())
                }
                Lazy::Subset(s) => {
                    let base = s.elems()?;
                    if base.len() > MAX_SUBSET_BASE {
                        return Err(format!(
                            "SUBSET of {} elements is too large to enumerate",
                            base.len()
                        )
                        .into());
                    }
                    let mut out = Vec::new();
                    for m in 0u64..(1 << base.len()) {
                        out.push(Value::stage_listed(
                            base.iter()
                                .enumerate()
                                .filter(|(i, _)| m >> i & 1 == 1)
                                .map(|(_, v)| v.clone())
                                .collect(),
                        ));
                    }
                    let Value::Set(xs) = Value::stage_listed(out) else {
                        unreachable!()
                    };
                    Ok(xs.to_vec())
                }
                Lazy::Perms(b) => Err(format!(
                    "Permutations of {} elements is too large to list",
                    b.elems()?.len()
                )
                .into()),
                Lazy::Nat
                | Lazy::Int
                | Lazy::Strings
                | Lazy::Seq(_)
                | Lazy::Cup(..)
                | Lazy::Union(_)
                | Lazy::Diff(..) => Err(format!("cannot enumerate the infinite set {self}").into()),
                Lazy::Held(_, _) => Err(format!(
                    "listing {self}, which TLC keeps lazy and fails to list past -maxSetSize"
                )
                .into()),
                // TLC stops on any use of Any that lists it, such as its emptiness
                Lazy::Any => Err(eval_error("Shouldn't enumerate the value ANY".into())),
                // TLC walks an interval without a `ValueVec`, so listing one is no error of
                // TLC's: an operation that walks it, as `\subseteq` does, handles it itself,
                // and the generator refuses one that would list it
                Lazy::Interval(lo, hi) => Err(format!(
                    "listing the interval {lo}..{hi}, past -maxSetSize, which the generator keeps \
                     described"
                )
                .into()),
            },
            _ => Err(format!("expected a set, got {self}").into()),
        }
    }
    /// Whether TLC's outer value class for this constant implements `Enumerable`
    fn tlc_enumerable_class(&self) -> TlcEnumerableClass {
        match self {
            Value::Set(_) => TlcEnumerableClass::Enumerable,
            warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
            Value::Lazy(sym) => match &**sym {
                Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) | Lazy::Any => {
                    TlcEnumerableClass::NonEnumerable
                }
                Lazy::Cap(..) | Lazy::Union(_) | Lazy::Filter(_) | Lazy::FailedFilter(..) | Lazy::Unreduced(..) | Lazy::Product(_)
                | Lazy::FunSet(..)
                | Lazy::RecSet(_)
                | Lazy::Subset(_)
                | Lazy::Perms(_)
                | Lazy::Cup(..)
                | Lazy::Diff(..)
                // `IntervalValue`, and the lazy `SetCapValue`, `SetDiffValue` and `UnionValue`
                // an unlisted set stands for, are each an `EnumerableValue`
                | Lazy::Interval(..)
                | Lazy::Held(_, _) => TlcEnumerableClass::Enumerable,
            },
            Value::Int(_)
            | Value::Bool(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::Seq(_, _)
            | Value::Rec(_, _)
            | Value::Fun(_, _) => TlcEnumerableClass::NonEnumerable,
        }
    }

    /// The members of a constant set in TLC's order as a quantifier, `{e : x \in S}` or
    /// `x \in S` in Init walks them: an interval past `-maxSetSize`, which TLC enumerates
    /// with no `ValueVec`, is walked up to [`MAX_INTERVAL_WALK`] members and refused past it,
    /// so a `ValueVec` the walk fills raises TLC's error where TLC does
    fn walk(&self) -> R<Vec<Value>> {
        let Value::Lazy(sym) = self else {
            return self.elems();
        };
        let Lazy::Interval(lo, hi) = **sym else {
            return self.elems();
        };
        let n = self.count().unwrap_or(u128::MAX);
        if n > MAX_INTERVAL_WALK {
            return Err(format!(
                "walking the interval {lo}..{hi} of {n} members, past the {MAX_INTERVAL_WALK} \
                 the generator walks"
            )
            .into());
        }
        Ok((lo..=hi).map(Value::Int).collect())
    }

    /// `self \subseteq s` for a constant set `self`, as TLC's `isSubsetEq` decides it: each
    /// member in order tested for membership in `s`. An interval is walked without listing
    /// it, and a walk past [`MAX_INTERVAL_WALK`] members is refused
    fn subseteq_in(&self, s: &Value, ord: Option<&TlcOrder>) -> R<bool> {
        let unknown = TlcOrder::default();
        let ord = ord.unwrap_or(&unknown);
        let Value::Lazy(sym) = self else {
            for x in self.elems()? {
                if !x.member(s, ord)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        };
        let Lazy::Interval(lo, hi) = **sym else {
            for x in self.elems()? {
                if !x.member(s, ord)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        };
        if hi < lo {
            return Ok(true);
        }
        if let Some(within) = interval_within(lo, hi, s) {
            return Ok(within);
        }
        let n = (hi as i128 - lo as i128 + 1) as u128;
        if n > MAX_INTERVAL_WALK {
            return Err(
                format!("{self} \\subseteq {s}, which tests each of its {n} members").into(),
            );
        }
        for i in lo..=hi {
            if !Value::Int(i).member(s, ord)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether this is TLC's `Any`
    fn is_any(&self) -> bool {
        matches!(self, Value::Lazy(s) if matches!(**s, Lazy::Any))
    }

    /// The members of a finite set one at a time, in the value order `elems` lists them, a
    /// described function, record or tuple set's built as they are taken rather than listed
    /// first: a filter over millions of records holds only those it keeps
    fn stage_members(&self) -> R<Box<dyn Iterator<Item = Value>>> {
        let Value::Lazy(s) = self else {
            return Ok(Box::new(self.elems()?.into_iter()));
        };
        if matches!(&**s, Lazy::FunSet(..) | Lazy::RecSet(_) | Lazy::Product(_)) && self.too_many()
        {
            return Err(match self.count() {
                Some(n) => format!(
                    "{} has {} members, too many to enumerate",
                    self.brief(),
                    grouped(n)
                )
                .into(),
                None => format!(
                    "{} has more than 2^128 members, too many to enumerate",
                    self.brief()
                )
                .into(),
            });
        }
        // each choice of one member per part, the last part stepping first, comes in value
        // order: its parts' members are, and the sets' members compare part by part, a
        // record's in the order of its sorted field names
        Ok(match &**s {
            Lazy::FunSet(d, c) => {
                let dom = Dom::of(d);
                let d = d.elems()?;
                // [{} -> C] is {<<>>} whatever C is, an infinite C included
                let c = if d.is_empty() { Vec::new() } else { c.elems()? };
                Box::new(Choices::new(vec![c; d.len()]).map(move |vs| {
                    let graph = d.iter().cloned().zip(vs).collect();
                    if dom == Dom::Interval {
                        warpspec_tlc_value::fun_sorted(graph, dom, Budget::OUTSIDE_EVAL)
                            .expect("interval enumeration")
                    } else {
                        Value::stage_fun(graph)
                    }
                }))
            }
            Lazy::RecSet(fs) => {
                let mut fs = fs.clone();
                fs.sort_by(|a, b| a.0.cmp(&b.0));
                let mut parts = Vec::new();
                for (_, s) in &fs {
                    parts.push(s.elems()?);
                }
                let names: Vec<Atom> = fs.into_iter().map(|(n, _)| n).collect();
                Box::new(
                    Choices::new(parts)
                        .map(move |vs| Value::stage_rec(names.iter().cloned().zip(vs).collect())),
                )
            }
            Lazy::Product(ss) => {
                let mut parts = Vec::new();
                for s in ss {
                    parts.push(s.elems()?);
                }
                Box::new(Choices::new(parts).map(Value::tuple_entries))
            }
            _ => Box::new(self.elems()?.into_iter()),
        })
    }

    /// Whether this finite described set has more than `MAX_LISTED` members, counted past
    /// `u128` too; false for an infinite one, which `elems` refuses for that instead
    fn too_many(&self) -> bool {
        match self.count() {
            Some(n) => n > MAX_LISTED,
            None => self.is_finite_shape() == Some(true),
        }
    }

    /// The set written short for a message, as TLC writes an interval: `a..b` for a run of
    /// consecutive integers, and a long listed set by its first members and its size
    fn brief(&self) -> String {
        let all =
            |xs: &[Value], sep: &str| xs.iter().map(Value::brief).collect::<Vec<_>>().join(sep);
        match self {
            Value::Set(xs)
                if xs.len() > 2
                    && xs.iter().enumerate().all(|(i, x)| match (x, &xs[0]) {
                        (Value::Int(x), Value::Int(lo)) => *x == lo + i as i64,
                        _ => false,
                    }) =>
            {
                format!("{}..{}", xs[0], xs[xs.len() - 1])
            }
            Value::Set(xs) if xs.len() > 8 => {
                format!("{{{}, ... ({} members)}}", all(&xs[..3], ", "), xs.len())
            }
            Value::Set(xs) => format!("{{{}}}", all(xs, ", ")),
            Value::Lazy(s) => match &**s {
                Lazy::Nat => "Nat".into(),
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                Lazy::Int => "Int".into(),
                Lazy::Strings => "STRING".into(),
                Lazy::Any => "ANY".into(),
                Lazy::Seq(e) => format!("Seq({})", e.brief()),
                Lazy::FunSet(d, c) => format!("[{} -> {}]", d.brief(), c.brief()),
                Lazy::Subset(b) => format!("SUBSET {}", b.brief()),
                Lazy::RecSet(fs) => format!(
                    "[{}]",
                    fs.iter()
                        .map(|(n, x)| format!("{n} : {}", x.brief()))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Lazy::Product(xs) => all(xs, " \\X "),
                Lazy::Union(sets) => format!("UNION {}", sets.brief()),
                Lazy::Cup(a, b, _) => all(&[a.clone(), b.clone()], " \\cup "),
                Lazy::Held(_, x) => x.brief(),
                Lazy::Diff(a, b) => format!("{} \\ {}", a.brief(), b.brief()),
                Lazy::Perms(b) => format!("Permutations({})", b.brief()),
                Lazy::Interval(lo, hi) => format!("{lo}..{hi}"),
            },
            _ => self.to_string(),
        }
    }

    /// Whether this constant set is structurally empty without listing its members
    fn is_empty_set(&self) -> bool {
        match self {
            Value::Set(xs) => xs.is_empty(),
            Value::Lazy(s) => match &**s {
                Lazy::Interval(lo, hi) => hi < lo,
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                Lazy::Product(ss) => ss.iter().any(Value::is_empty_set),
                Lazy::RecSet(fs) => fs.iter().any(|(_, x)| x.is_empty_set()),
                Lazy::FunSet(d, c) => d.is_nonempty() && c.is_empty_set(),
                u @ (Lazy::Cup(..) | Lazy::Union(_)) => union_parts(u).all(Value::is_empty_set),
                Lazy::Held(_, x) => x.is_empty_set(),
                Lazy::Nat
                | Lazy::Int
                | Lazy::Strings
                | Lazy::Subset(_)
                | Lazy::Seq(_)
                | Lazy::Perms(_)
                | Lazy::Diff(..)
                | Lazy::Any => false,
            },
            _ => false,
        }
    }

    /// Whether a constant set is mathematically finite, determined purely from its shape without
    /// invoking TLC's `isEmpty()` or `size()` evaluation rules (so internal representation checks
    /// never raise 32-bit interval overflow or `Seq` cardinality errors). Returns `None` for
    /// non-sets or sets whose finiteness is indeterminate from shape alone
    fn is_finite_shape(&self) -> Option<bool> {
        match self {
            Value::Set(_) => Some(true),
            Value::Lazy(sym) => match &**sym {
                Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Any => Some(false),
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                Lazy::Interval(..) | Lazy::Held(_, _) | Lazy::Perms(_) => Some(true),
                Lazy::Seq(e) => {
                    if e.is_empty_set() {
                        Some(true)
                    } else if e.is_nonempty() {
                        Some(false)
                    } else {
                        None
                    }
                }
                Lazy::FunSet(d, c) => {
                    if d.is_empty_set() || c.is_empty_set() || c.count() == Some(1) {
                        return Some(true);
                    }
                    match (d.is_finite_shape(), c.is_finite_shape()) {
                        (Some(true), Some(true)) => Some(true),
                        (Some(false), Some(false)) => Some(false),
                        (_, Some(false)) if d.is_nonempty() => Some(false),
                        (Some(false), Some(true)) if c.count().is_some_and(|n| n > 1) => {
                            Some(false)
                        }
                        _ => None,
                    }
                }
                Lazy::Subset(b) => b.is_finite_shape(),
                Lazy::RecSet(fs) => {
                    if fs.iter().any(|(_, x)| x.is_empty_set()) {
                        return Some(true);
                    }
                    let mut all_finite = true;
                    for (_, x) in fs {
                        match x.is_finite_shape() {
                            Some(true) => {}
                            Some(false) => all_finite = false,
                            None => return None,
                        }
                    }
                    if all_finite {
                        Some(true)
                    } else if fs.iter().all(|(_, x)| x.is_nonempty()) {
                        Some(false)
                    } else {
                        None
                    }
                }
                Lazy::Product(xs) => {
                    if xs.iter().any(Value::is_empty_set) {
                        return Some(true);
                    }
                    let mut all_finite = true;
                    for x in xs {
                        match x.is_finite_shape() {
                            Some(true) => {}
                            Some(false) => all_finite = false,
                            None => return None,
                        }
                    }
                    if all_finite {
                        Some(true)
                    } else if xs.iter().all(Value::is_nonempty) {
                        Some(false)
                    } else {
                        None
                    }
                }
                union @ (Lazy::Cup(..) | Lazy::Union(_)) => {
                    let xs = union_parts(union);
                    let mut all_finite = true;
                    for x in xs {
                        match x.is_finite_shape() {
                            Some(true) => {}
                            Some(false) => return Some(false),
                            None => all_finite = false,
                        }
                    }
                    if all_finite { Some(true) } else { None }
                }
                Lazy::Diff(a, b) => match a.is_finite_shape()? {
                    true => Some(true),
                    false => match b.is_finite_shape()? {
                        true => Some(false),
                        false => None,
                    },
                },
            },
            _ => None,
        }
    }

    /// Whether a constant set is finite, as TLC's IsFiniteSet
    fn finite(&self) -> R<bool> {
        self.finite_in(None)
    }

    /// [`Value::finite`] with TLC's field-name interning order for record sets
    fn finite_in(&self, ord: Option<&TlcOrder>) -> R<bool> {
        Ok(match self {
            Value::Set(_) => true,
            Value::Lazy(sym) => match &**sym {
                Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Any => false,
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                Lazy::Interval(..) | Lazy::Held(_, _) => true,
                // only <<>> is a sequence over the empty set; TLC's Sequences.isFinite checks
                // range.isFinite() && range.isEmpty()
                Lazy::Seq(e) => e.finite_in(ord)? && e.tlc_is_empty_in(ord)?,
                Lazy::FunSet(d, c) => {
                    let fd = d.finite_in(ord)?;
                    if fd && d.tlc_is_empty_in(ord)? {
                        return Ok(true);
                    }
                    let fc = c.finite_in(ord)?;
                    if fc && c.tlc_is_empty_in(ord)? {
                        return Ok(true);
                    }
                    if fd && fc {
                        return Ok(true);
                    }
                    fc && c.tlc_size_in(ord)? == 1
                }
                Lazy::Subset(b) => b.finite_in(ord)?,
                Lazy::RecSet(fs) => {
                    let names: Vec<&str> = fs.iter().map(|(n, _)| n.as_str()).collect();
                    if let Some(ix) = ord.and_then(|o| o.fields(&names)) {
                        let mut all = true;
                        for i in ix {
                            let x = &fs[i].1;
                            if x.finite_in(ord)? {
                                if x.tlc_is_empty_in(ord)? {
                                    return Ok(true);
                                }
                            } else {
                                all = false;
                            }
                        }
                        all
                    } else {
                        // without TLC's field order, an empty field can mask a later error;
                        // refuse only when both occur
                        let mut all = true;
                        let mut any_empty = false;
                        let mut first_err = None;
                        for (_, x) in fs {
                            let check = x.finite_in(ord).and_then(|f| {
                                if f {
                                    Ok((true, x.tlc_is_empty_in(ord)?))
                                } else {
                                    Ok((false, false))
                                }
                            });
                            match check {
                                Ok((f, empty)) => {
                                    any_empty |= empty;
                                    all &= f;
                                }
                                Err(e) => {
                                    first_err.get_or_insert(e);
                                }
                            }
                        }
                        if let Some(e) = first_err {
                            return Err(if any_empty {
                                format!(
                                    "IsFiniteSet of {self}, whose field order decides whether an empty field masks an error"
                                ).into()
                            } else {
                                e
                            });
                        }
                        any_empty || all
                    }
                }
                Lazy::Product(xs) => {
                    let mut all = true;
                    for x in xs {
                        if x.finite_in(ord)? {
                            if x.tlc_is_empty_in(ord)? {
                                return Ok(true);
                            }
                        } else {
                            all = false;
                        }
                    }
                    all
                }
                union @ (Lazy::Cup(..) | Lazy::Union(_)) => {
                    let xs = union_parts(union);
                    for x in xs {
                        if !x.finite_in(ord)? {
                            return Ok(false);
                        }
                    }
                    true
                }
                Lazy::Diff(a, b) => {
                    if a.finite_in(ord)? {
                        true
                    } else if b.finite_in(ord)? {
                        false
                    } else {
                        return Err(eval_error(format!(
                            "Attempted to check if the set {self} is finite."
                        )));
                    }
                }
                Lazy::Perms(_) => true,
            },
            _ => return Err(eval_error(format!("IsFiniteSet of a non-set {self}"))),
        })
    }

    /// Membership in a constant set, symbolic or listed, as TLC tests it: `ord` is the order
    /// it compares a record's fields in
    fn member(&self, s: &Value, ord: &TlcOrder) -> R<bool> {
        self.member_as(s, ord)
    }

    /// Membership in a constant set as a quiet test (`holds`) sees it, where the caller
    /// raises TLC's errors apart: a listed set is searched without the comparisons that may
    /// stop TLC, and a described set is tested as `member` tests it
    fn holds_in(&self, s: &Value, ord: &TlcOrder) -> R<bool> {
        match s {
            Value::Set(xs) => Ok(xs.binary_search(self).is_ok()),
            _ => self.member(s, ord),
        }
    }

    fn member_as(&self, s: &Value, ord: &TlcOrder) -> R<bool> {
        // TLC compares the value with the members it searches, and an interval of more than
        // 2^31 - 1 members stops it when sized, which the search here does not model
        if matches!(s, Value::Set(xs) if !xs.is_empty())
            && (self.holds_unsized_interval()
                || matches!(s, Value::Set(xs) if xs.iter().any(Value::holds_unsized_interval)))
        {
            return Err(format!(
                "membership of {self} in {s}, which compares an interval TLC cannot size"
            )
            .into());
        }
        match s {
            Value::Set(xs) => {
                // TLC searches a set the spec writes by asking each member whether it equals
                // the value, and stops on comparing two values it does not compare, at the top
                // or inside, as `{} \in 1..4` and `<<1>> \in {<<TRUE>>}` do
                let found = xs.binary_search(self).is_ok();
                // xs is sorted by Value::stage_kind(): Bool(1), Int(2) and Str(3) each occupy a
                // contiguous range, so a matching primitive can never stop on any member
                let same_prim = matches!(
                    (self, xs.first(), xs.last()),
                    (Value::Bool(_), Some(Value::Bool(_)), Some(Value::Bool(_)))
                        | (Value::Int(_), Some(Value::Int(_)), Some(Value::Int(_)))
                        | (Value::Str(_), Some(Value::Str(_)), Some(Value::Str(_)))
                );
                if xs.is_empty() || same_prim {
                    return Ok(found);
                }
                // members of the value's own flat shape, such as integer pairs beside `<<i, 0>>`,
                // compare with it without stopping; this pass allocates nothing, where
                // `stops_eq` builds each member's graph, so a set of many tuples tested over
                // and over stays as cheap as the copy each test already makes
                if xs.iter().all(|m| flat_comparable(m, self)) {
                    return Ok(found);
                }
                let stops = xs.iter().filter(|x| stops_eq(x, self, ord)).count();
                if stops == 0 {
                    return Ok(found);
                }
                // a set of mixed kinds TLC scans in the order the spec wrote it, so one that
                // lacks the value meets each member; otherwise which members TLC meets before
                // it finds the value, or as it searches a sorted set, only that order decides
                let mixed = xs.iter().any(|x| top_cv(x) != top_cv(&xs[0]));
                if stops == xs.len() || (!found && mixed) {
                    return Err(eval_error(format!(
                        "{self} compared with the members of {s}"
                    )));
                }
                Err(format!(
                    "{self} \\in {s}: whether TLC compares {self} with a member it cannot compare it with depends on the order the spec wrote the set in, which the generator does not keep"
                ).into())
            }
            Value::Lazy(sym) => match &**sym {
                warpspec_tlc_value::Lazy::Cap(..)
                | warpspec_tlc_value::Lazy::Filter(_)
                | warpspec_tlc_value::Lazy::FailedFilter(..)
                | warpspec_tlc_value::Lazy::Unreduced(..) => {
                    unreachable!("not constructed during staging")
                }
                Lazy::Any => Ok(true),
                // TLC tests membership in a lazy set without listing it
                Lazy::Held(_, x) => self.member(x, ord),
                Lazy::Interval(lo, hi) => match self {
                    Value::Int(i) => Ok(*lo <= *i && *i <= *hi),
                    Value::Model(m) if model_type(m).is_none() => Ok(false),
                    _ if hi < lo => Ok(false),
                    _ => Err(eval_error(format!(
                        "{self} compared with the members of {s}"
                    ))),
                },
                // Nat, Int, STRING and Seq(S) are UserObj module sets whose member() throws
                // EvalException directly (exit 255 in Next), whereas composite set values wrap
                // inner exceptions in FingerprintException (exit 75 in Next)
                Lazy::Nat | Lazy::Int | Lazy::Strings => match (&**sym, self) {
                    (Lazy::Nat, Value::Int(i)) => Ok(*i >= 0),
                    (Lazy::Int, Value::Int(_)) | (Lazy::Strings, Value::Str(_)) => Ok(true),
                    // an untyped model value is in none of them, and a typed one stops TLC
                    // ("Attempted to check if the typed model value a_A is an element of")
                    _ => self.wrong_kind_module(s),
                },
                // TLC takes only a function on 1..n, stopping with a module error on any other
                // and propagating each element's own membership error without wrapping
                Lazy::Seq(e) => match self.tuple_graph() {
                    Some(xs) => {
                        for x in xs {
                            if !x.member(e, ord)? {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    None => self.wrong_kind_module(s),
                },
                Lazy::FunSet(d, c) => {
                    let Some(g) = self.stage_graph() else {
                        return self.outside_fn_set();
                    };
                    let dom = Value::stage_listed(g.iter().map(|(k, _)| k.clone()).collect());
                    if !fn_domain_eq(&dom, d, ord).map_err(demote_module_err)? {
                        return Ok(false);
                    }
                    let keys: Vec<&Value> = g.iter().map(|(k, _)| k).collect();
                    if let Some(order) = ord.members(&keys) {
                        for i in order {
                            if !g[i].1.member(c, ord).map_err(demote_module_err)? {
                                return Ok(false);
                            }
                        }
                        return Ok(true);
                    }
                    let (mut failed, mut missing) = (None, false);
                    for (_, v) in &g {
                        match v.member(c, ord).map_err(demote_module_err) {
                            Ok(true) => {}
                            Ok(false) => missing = true,
                            Err(m) if m.is_tlc_error() => {
                                failed.get_or_insert(m);
                            }
                            Err(m) => return Err(m),
                        }
                    }
                    match (failed, missing) {
                        (Some(_), true) => Err(format!(
                            "{self} \\in {s}: whether TLC finds a value outside the codomain before one whose test stops it depends on TLC's domain order, which the generator does not know"
                        ).into()),
                        (Some(m), false) => Err(m),
                        (None, missing) => Ok(!missing),
                    }
                }
                Lazy::Subset(b) => {
                    let owned;
                    let xs: &[Value] = match self {
                        Value::Set(xs) => xs,
                        // an interval past -maxSetSize is walked in its order, never listed
                        Value::Lazy(i) if matches!(**i, Lazy::Interval(..)) => {
                            return self.subseteq_in(b, Some(ord)).map_err(demote_module_err);
                        }
                        // a described set, such as SUBSET (1..13), by its members, refused when it
                        // has too many to list
                        Value::Lazy(_) => {
                            owned = self.elems()?;
                            &owned
                        }
                        _ => return self.wrong_kind(s),
                    };
                    // when no member of either set can fail comparison with any other, binary
                    // search matches TLC in O(|xs| log |bs|) instead of scanning bs per element
                    if let Value::Set(bs) = b
                        && !SortShape::all(xs.iter())
                            .unify(SortShape::all(bs.iter()))
                            .bad()
                    {
                        return Ok(xs.iter().all(|x| bs.binary_search(x).is_ok()));
                    }
                    if let Some(sorted) = ord.sort(xs) {
                        for x in sorted {
                            if !x.member(b, ord).map_err(demote_module_err)? {
                                return Ok(false);
                            }
                        }
                        return Ok(true);
                    }
                    let (mut failed, mut missing) = (None, false);
                    for x in xs {
                        match x.member(b, ord).map_err(demote_module_err) {
                            Ok(true) => {}
                            Ok(false) => missing = true,
                            Err(m) if m.is_tlc_error() => {
                                failed.get_or_insert(m);
                            }
                            Err(m) => return Err(m),
                        }
                    }
                    match (failed, missing) {
                        (Some(_), true) => Err(format!(
                            "{self} \\in {s}: whether TLC finds an element outside {b} before one whose test stops it depends on TLC's element order, which the generator does not know"
                        ).into()),
                        (Some(m), false) => Err(m),
                        (None, missing) => Ok(!missing),
                    }
                }
                // TLC takes only a function whose `toRcd()` succeeds, stopping on any other
                Lazy::RecSet(fs) => match (self.stage_graph(), FcnDomain::of_value(self)) {
                    (Some(g), Some(dom)) if dom.record => {
                        let rf: Vec<(String, Value)> = g
                            .into_iter()
                            .filter_map(|(k, v)| match k {
                                Value::Str(n) => Some((n.to_string(), v)),
                                _ => None,
                            })
                            .collect();
                        if rf.len() != fs.len() {
                            return Ok(false);
                        }
                        // TLC normalizes both field lists into its interned-name order and walks
                        // them together, stopping at the first name mismatch or failing field test
                        let rf_names: Vec<&str> = rf.iter().map(|(n, _)| n.as_str()).collect();
                        let fs_names: Vec<&str> = fs.iter().map(|(n, _)| n.as_str()).collect();
                        if let (Some(ro), Some(fo)) = (ord.fields(&rf_names), ord.fields(&fs_names))
                        {
                            for (&ri, &fi) in ro.iter().zip(&fo) {
                                if rf[ri].0 != fs[fi].0
                                    || !rf[ri]
                                        .1
                                        .member(&fs[fi].1, ord)
                                        .map_err(demote_module_err)?
                                {
                                    return Ok(false);
                                }
                            }
                            return Ok(true);
                        }
                        let mut by_name: BTreeMap<&str, &Value> =
                            fs.iter().map(|(m, fset)| (m.as_str(), fset)).collect();
                        let (mut failed, mut missing) = (None, false);
                        for (n, v) in rf {
                            let Some(fset) = by_name.remove(n.as_str()) else {
                                missing = true;
                                continue;
                            };
                            match v.member(fset, ord).map_err(demote_module_err) {
                                Ok(true) => {}
                                Ok(false) => missing = true,
                                Err(e) if e.is_tlc_error() => {
                                    failed.get_or_insert(e);
                                }
                                Err(e) => return Err(e),
                            }
                        }
                        match (failed, missing) {
                            (Some(_), true) => Err(format!(
                                "{self} \\in {s}: whether TLC tests a field whose membership stops it before one that differs depends on TLC's string interning order, which the generator does not know"
                            ).into()),
                            (Some(e), false) => Err(e),
                            (None, missing) => Ok(!missing),
                        }
                    }
                    _ => self.wrong_kind(s),
                },
                union @ (Lazy::Cup(..) | Lazy::Union(_)) => {
                    let ss = union_parts(union);
                    for s in ss {
                        if self.member(s, ord).map_err(demote_module_err)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Lazy::Diff(a, b) => Ok(self.member(a, ord).map_err(demote_module_err)?
                    && !self.member(b, ord).map_err(demote_module_err)?),
                // a bijection on b: its domain is b and its values are b, each once
                Lazy::Perms(b) => {
                    let Some(g) = self.stage_graph() else {
                        return Ok(false);
                    };
                    let dom = Value::stage_listed(g.iter().map(|(k, _)| k.clone()).collect());
                    let range = Value::stage_listed(g.iter().map(|(_, v)| v.clone()).collect());
                    Ok(set_eq(&dom, b)? && set_eq(&range, b)?)
                }
                // TLC takes a tuple, finds any other function on integers outside, and stops
                // on any other value
                Lazy::Product(ss) => match (self.tuple_graph(), self.stage_graph()) {
                    (Some(xs), _) if xs.len() == ss.len() => {
                        for (x, s) in xs.iter().zip(ss) {
                            if !x.member(s, ord).map_err(demote_module_err)? {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    (Some(_), _) => Ok(false),
                    _ => self.outside_product(),
                },
            },
            _ => Err(eval_error(format!("membership in a non-set {s}"))),
        }
    }
}
pub use warpspec_value::{Fault, FaultClass, R, TlcException};

pub use warpspec_sema::{MadeAt, model_type};
pub use warpspec_value::{
    Clash, DEFAULT_MAX_SET_SIZE, EvalErrorKind, LISTED_SUBSET_BASE, MAX_LISTED, MAX_SUBSET_BASE,
    SetRep, Top, clash,
};

/// The most members of a constant interval the generator walks one by one, for
/// `\subseteq` or a quantifier, past which it is refused
const MAX_INTERVAL_WALK: u128 = warpspec_value::LIST_LIMIT as u128;

/// Whether each member of the nonempty interval `lo..hi` is in `s`, told from `s`'s
/// description where every member's membership test answers without an error, as TLC's
/// `member` answers on each: `None` where the members must be tested one by one. A union
/// tests its first operand first, so it is told only from that operand
fn interval_within(lo: i64, hi: i64, s: &Value) -> Option<bool> {
    let Value::Lazy(sym) = s else {
        return None;
    };
    match &**sym {
        Lazy::Interval(a, b) => Some(*a <= lo && hi <= *b),
        Lazy::Nat => Some(lo >= 0),
        Lazy::Int | Lazy::Any => Some(true),
        u @ (Lazy::Cup(..) | Lazy::Union(_)) => union_parts(u)
            .next()
            .and_then(|p| interval_within(lo, hi, p).filter(|w| *w)),
        _ => None,
    }
}

/// The most members a described finite set may have for a SUBSET of it to list it as its base
const MAX_LISTED_BASE: u128 = 1 << 16;

/// The kind of the constant `c`
pub fn top_cv(c: &Value) -> Top {
    match c {
        Value::Int(_) => Top::Int,
        warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
        Value::Bool(_) => Top::Bool,
        Value::Str(_) => Top::Str,
        Value::Model(m) => Top::Model(model_type(m)),
        Value::Seq(_, _) | Value::Rec(_, _) | Value::Fun(_, _) => Top::Fcn,
        Value::Lazy(s) if matches!(**s, Lazy::Any) => Top::Any,
        Value::Set(_) | Value::Lazy(_) => Top::Set,
    }
}

/// Why TLC cannot fingerprint a value, which it must to store it in a state
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unfingerprintable {
    /// An infinite set, which TLC cannot enumerate
    Infinite(Value),
    /// `--tlc-ints`: a set whose number of elements is past TLC's 32-bit integers, which it
    /// fails computing as it enumerates the set (`EC.TLC_MODULE_OVERFLOW`)
    TooLarge(Value),
    /// A set, or a function's domain, holding two values TLC cannot compare, such as
    /// `{1, TRUE}`, which its sort stops on as it normalizes the value
    Unordered(Value),
}

/// The positions of a tuple's keys 1..n in index order
pub(crate) fn tuple_order<'c>(
    keys: impl IntoIterator<Item = &'c Value>,
) -> impl Iterator<Item = usize> {
    let mut at: Vec<(i64, usize)> = keys
        .into_iter()
        .enumerate()
        .map(|(i, k)| match k {
            Value::Int(n) => (*n, i),
            _ => (i64::MAX, i),
        })
        .collect();
    at.sort_unstable();
    at.into_iter().map(|(_, i)| i)
}

/// TLC's test that a function on the domain `dom` has the domain `d` of `[d -> r]`
/// (`SetEnumValue.equals`): sets of different sizes are unequal, and sets of one size compare
/// their sorted members pairwise, stopping on two it cannot compare, as `1` and `"a"`
pub(crate) fn fn_domain_eq(dom: &Value, d: &Value, ord: &TlcOrder) -> R<bool> {
    if eq_stops(d, dom, ord)? {
        return Err(eval_error(format!(
            "Attempted to check equality of the domain {dom} of a function with {d}"
        )));
    }
    set_eq(dom, d)
}

/// TLC's outer `Enumerable` value-class classification (`val instanceof Enumerable` in
/// `SetCapValue$Enumerator`), independent of whether enumerating inner operands succeeds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlcEnumerableClass {
    /// Implements `tlc2.value.impl.Enumerable` (`SetEnumValue`, `IntervalValue`, `SetCapValue`,
    /// `SetDiffValue`, `SetCupValue`, `SetPredValue`, `SetOfTuplesValue`, `SetOfFcnsValue`,
    /// `SetOfRcdsValue`, `SubsetValue`, `UnionValue`)
    Enumerable,
    /// Does not implement `Enumerable` (`UserValue` such as `Int`, `Nat`, `STRING`, `Seq(S)`,
    /// `ANY`, and non-set values)
    NonEnumerable,
    /// Outer `Enumerable` class varies across runtime values and cannot be fixed statically
    Unknown,
}

/// Which operand TLC's `SetCapValue$Enumerator` enumerates
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapSide {
    Left,
    Right,
}

/// Chooses which operand TLC's `SetCapValue$Enumerator` lists, matching
/// `if (set1 instanceof Enumerable) ... else if (set2 instanceof Enumerable) ...`
pub fn cap_enumerated_side(left: TlcEnumerableClass, right: TlcEnumerableClass) -> R<CapSide> {
    match (left, right) {
        (TlcEnumerableClass::Enumerable, _) => Ok(CapSide::Left),
        (TlcEnumerableClass::NonEnumerable, TlcEnumerableClass::Enumerable) => Ok(CapSide::Right),
        (TlcEnumerableClass::NonEnumerable, TlcEnumerableClass::NonEnumerable) => {
            Err("cannot enumerate intersection when neither operand is Enumerable in TLC".into())
        }
        (TlcEnumerableClass::Unknown, _)
        | (TlcEnumerableClass::NonEnumerable, TlcEnumerableClass::Unknown) => {
            Err("cannot determine whether intersection operand implements Enumerable in TLC".into())
        }
    }
}

/// Whether TLC's `a = b` stops with its error: on two kinds it does not compare, at the top
/// or at a pair of members it reaches, in its order `ord`, before the first that differ.
/// Where that order is not known, a pair that stops TLC is taken to stop it wherever it is,
/// so the order never hides an error
pub fn eq_stops(a: &Value, b: &Value, ord: &TlcOrder) -> R<bool> {
    Ok(stops_eq(a, b, ord))
}

/// `eq_stops` in the form of `<<>>` the caller chose
fn stops_eq(a: &Value, b: &Value, ord: &TlcOrder) -> bool {
    match clash(top_cv(a), top_cv(b)) {
        Some(Clash::Error) => return true,
        Some(Clash::Unequal) => return false,
        None => {}
    }
    match (a, b) {
        // two sets of sequences compare their element sets
        (Value::Lazy(x), Value::Lazy(y))
            if matches!((&**x, &**y), (Lazy::Seq(_), Lazy::Seq(_))) =>
        {
            let (Lazy::Seq(p), Lazy::Seq(q)) = (&**x, &**y) else {
                unreachable!()
            };
            stops_eq(p, q, ord)
        }
        (Value::Lazy(x), Value::Lazy(y)) => match (java_set(x), java_set(y)) {
            (Some(p), Some(q)) => p != q,
            (None, None) => false,
            _ => true,
        },
        (Value::Lazy(x), _) | (_, Value::Lazy(x)) => java_set(x).is_some(),
        // TLC normalizes both sets before it compares their sizes, so either one it cannot
        // sort stops it, as `{1, TRUE} = {1, TRUE}` does
        (Value::Set(xs), Value::Set(ys)) => {
            crate::stage::sort_stops(xs, ord)
                || crate::stage::sort_stops(ys, ord)
                || xs.len() == ys.len()
                    && ordered_stop(
                        &xs.iter().collect::<Vec<_>>(),
                        &ys.iter().collect::<Vec<_>>(),
                        ord,
                    )
        }
        _ => match (a.stage_graph(), b.stage_graph()) {
            (Some(g), Some(h)) => {
                let ks: Vec<&Value> = g.iter().map(|(k, _)| k).collect();
                let ls: Vec<&Value> = h.iter().map(|(l, _)| l).collect();
                let (sa, sb) = (fcn_spec_of(a), fcn_spec_of(b));
                if ord.stops(|budget| sa.domains_stop(&ks, sb, &ls, budget)) {
                    return true;
                }
                if ks != ls {
                    return false;
                }
                match ord.members(&ks) {
                    Some(order) => pairs_stop(order.iter().map(|&i| (&g[i].1, &h[i].1)), ord),
                    None => g.iter().zip(&h).any(|((_, v), (_, w))| stops_eq(v, w, ord)),
                }
            }
            _ => false,
        },
    }
}

/// Whether TLC stops comparing two equally long lists of a set's elements or a domain's
/// keys, which it walks in its order `ord`; where either order is not known, any pair that
/// would stop it counts
fn ordered_stop(xs: &[&Value], ys: &[&Value], ord: &TlcOrder) -> bool {
    match (ord.members(xs), ord.members(ys)) {
        (Some(i), Some(j)) => pairs_stop(i.iter().zip(&j).map(|(&p, &q)| (xs[p], ys[q])), ord),
        _ => xs.iter().any(|x| ys.iter().any(|y| stops_eq(x, y, ord))),
    }
}

/// Which of the sets TLC implements in Java, which compare with no set but one of their own
/// kind, `s` is; Nat and Int compare with each other
pub(crate) fn java_set(s: &Lazy) -> Option<u8> {
    match s {
        Lazy::Nat | Lazy::Int => Some(0),
        Lazy::Strings => Some(1),
        Lazy::Seq(_) => Some(2),
        Lazy::Any => Some(3),
        _ => None,
    }
}

/// The shape of a value for checking whether TLC can compare and sort values without
/// stopping: a function carries its domain's shape and per-argument value shapes, since TLC
/// compares two functions' domains, then their values argument by argument
#[derive(Clone, PartialEq)]
pub(crate) enum SortShape {
    /// an untyped model value or an empty collection, which compares with anything
    Any,
    Bool,
    Int,
    Str,
    /// a typed model value, by its type
    Model(char),
    Set(Box<SortShape>),
    Fun(Box<SortShape>, BTreeMap<Value, SortShape>),
    /// values TLC may fail to compare
    Bad,
}

impl SortShape {
    pub(crate) fn of(c: &Value) -> SortShape {
        let fun =
            |dom: SortShape, kv: BTreeMap<Value, SortShape>| SortShape::Fun(Box::new(dom), kv);
        match c {
            Value::Bool(_) => SortShape::Bool,
            warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
            Value::Int(_) => SortShape::Int,
            Value::Str(_) => SortShape::Str,
            Value::Model(m) => model_type(m).map_or(SortShape::Any, SortShape::Model),
            Value::Seq(xs, _) => fun(
                if xs.is_empty() {
                    SortShape::Any
                } else {
                    SortShape::Int
                },
                (1..)
                    .zip(xs)
                    .map(|(i, x)| (Value::Int(i), SortShape::of(x)))
                    .collect(),
            ),
            Value::Rec(fs, _) => fun(
                if fs.is_empty() {
                    SortShape::Any
                } else {
                    SortShape::Str
                },
                fs.iter()
                    .map(|(n, x)| (Value::Str(n.clone()), SortShape::of(x)))
                    .collect(),
            ),
            Value::Fun(kv, _) => fun(
                SortShape::all(kv.iter().map(|(k, _)| k)),
                kv.iter()
                    .map(|(k, x)| (k.clone(), SortShape::of(x)))
                    .collect(),
            ),
            Value::Set(xs) => SortShape::Set(Box::new(SortShape::all(xs.iter()))),
            // Java sets such as `Seq({})` compare only with their own kind even when finite
            Value::Lazy(s) if java_set(s).is_some() => SortShape::Bad,
            Value::Lazy(_) => match (c.is_finite_shape(), c.elems()) {
                (Some(true), Ok(xs)) => SortShape::of(&Value::set_entries(xs)),
                _ => SortShape::Bad,
            },
        }
    }

    /// The shape of values that compare with every one of `xs`
    pub(crate) fn all<'c>(xs: impl Iterator<Item = &'c Value>) -> SortShape {
        xs.fold(SortShape::Any, |a, x| a.unify(SortShape::of(x)))
    }

    pub(crate) fn unify(self, o: SortShape) -> SortShape {
        match (self, o) {
            (SortShape::Any, x) | (x, SortShape::Any) => x,
            (SortShape::Set(a), SortShape::Set(b)) => SortShape::Set(Box::new(a.unify(*b))),
            (SortShape::Fun(d1, mut m1), SortShape::Fun(d2, m2)) => {
                for (k, x) in m2 {
                    let y = match m1.remove(&k) {
                        Some(y) => y.unify(x),
                        None => x,
                    };
                    m1.insert(k, y);
                }
                SortShape::Fun(Box::new(d1.unify(*d2)), m1)
            }
            (a, b) if a == b && a != SortShape::Bad => a,
            _ => SortShape::Bad,
        }
    }

    pub(crate) fn bad(&self) -> bool {
        match self {
            SortShape::Bad => true,
            SortShape::Set(x) => x.bad(),
            SortShape::Fun(d, m) => d.bad() || m.values().any(SortShape::bad),
            _ => false,
        }
    }
}

/// Whether TLC stops comparing the pairs in order, which it does until two differ
fn pairs_stop<'a>(pairs: impl Iterator<Item = (&'a Value, &'a Value)>, ord: &TlcOrder) -> bool {
    for (p, q) in pairs {
        if stops_eq(p, q, ord) {
            return true;
        }
        if p != q {
            return false;
        }
    }
    false
}
/// Names and unresolved comparisons shared by one generation
#[derive(Clone, Debug, Default)]
pub(crate) struct OrderTracker {
    pub(crate) domain: Option<std::rc::Rc<()>>,
    pub(crate) ranks: warpspec_sema::TlcNameOrder,
    pub(crate) pending: std::rc::Rc<RefCell<Option<String>>>,
}

impl OrderTracker {
    // changing a function's images does not rebuild or sort its domain
    pub(crate) fn fold_graph<T>(&self, original: &Items<T>, graph: Vec<(Value, Value)>) -> Value {
        use crate::plan::Shape;
        use warpspec_tlc_value::DomainOrder;
        let b = Budget::OUTSIDE_EVAL;
        let shape = match original.domain_order() {
            DomainOrder::Insertion | DomainOrder::Failed => Shape::Fun,
            DomainOrder::Normalized | DomainOrder::Unchecked => {
                Shape::of(&graph.iter().map(|(k, _)| k).collect::<Vec<_>>())
            }
        };
        match shape {
            Shape::Seq => Value::Seq(
                original
                    .updated(graph.into_iter().map(|(_, v)| v).collect(), b)
                    .expect("staged sequence"),
                Dom::Listed,
            ),
            Shape::Rec => Value::Rec(
                original
                    .updated(
                        graph
                            .into_iter()
                            .map(|(key, v)| {
                                let Value::Str(name) = key else {
                                    unreachable!("a field name")
                                };
                                (name, v)
                            })
                            .collect(),
                        b,
                    )
                    .expect("staged field function"),
                RecordForm::Function,
            ),
            Shape::Fun => Value::Fun(
                original.updated(graph, b).expect("staged graph"),
                Dom::Listed,
            ),
        }
    }

    /// Build an enumerated function on the domain the function set supplies
    pub(crate) fn function_member(&self, graph: Vec<(Value, Value)>, dom: Dom) -> R<Value> {
        match dom {
            Dom::Listed => Ok(self.stage_fun(graph)),
            Dom::Interval => warpspec_tlc_value::fun_sorted(graph, dom, Budget::OUTSIDE_EVAL),
            Dom::Tuple | Dom::Unbuilt => Err(Fault::unsupported("an invalid function set domain")),
        }
    }

    /// A fresh listed function only, never a replacement for an existing function's images
    /// TLC's comparisons give the order when keys of several kinds meet
    pub(crate) fn stage_fun(&self, mut kv: Vec<(Value, Value)>) -> Value {
        self.ranks.sort_value_by(&mut kv, |a, b| a.0.cmp(&b.0));
        kv.dedup_by(|a, b| a.0 == b.0);
        let scalar = kv.iter().all(|(k, _)| matches!(k, Value::Int(_)))
            || kv.iter().all(|(k, _)| matches!(k, Value::Bool(_)))
            || kv.iter().all(|(k, _)| matches!(k, Value::Str(_)));
        if !scalar {
            let keys: Vec<&Value> = kv.iter().map(|(k, _)| k).collect();
            match self.tlc(|b| warpspec_tlc_value::tlc_order(&keys, b)) {
                Ok(order) => kv = order.into_iter().map(|i| kv[i].clone()).collect(),
                Err(f) => self.refuse(f.message().to_string()),
            }
        }
        Value::sorted_graph(kv)
    }

    /// Runs a `warpspec_value` comparison, equality, lookup or sort on staged values, the one
    /// way the generator asks TLC's semantics: a TLC error stays one, and comparing two names
    /// whose interning order is not known refuses rather than answer in their text order. Gen
    /// holds listed sets sorted by `Ord`, so each set a comparison reaches is first sorted as
    /// TLC sorts it
    pub(crate) fn tlc<T>(&self, run: impl FnOnce(Budget<'_>) -> R<T>) -> R<T> {
        self.ranks
            .observe(|| run(Budget::OUTSIDE_EVAL.immutable_order().with_storage_sets()))
            .map_err(Fault::unsupported)?
    }
    /// The set of `xs`; a powerset of more than `LISTED_SUBSET_BASE` elements takes its
    /// `SUBSET b` form, the one `self.powerset` gives it
    pub(crate) fn stage_set(&self, xs: Vec<Value>) -> Value {
        let mut xs = xs;
        self.ranks.sort_value_by(&mut xs, Ord::cmp);
        xs.dedup();
        let s = Value::set_entries(xs);
        match s.powerset_base() {
            Some(b) if b.len() > LISTED_SUBSET_BASE => {
                self.describe(Lazy::Subset(Value::set_entries(b)))
            }
            _ => s,
        }
    }

    /// `SUBSET b`, listed when `b` is listed with at most `LISTED_SUBSET_BASE` elements and
    /// held as `SUBSET b` otherwise, so the two forms never hold the same value
    pub(crate) fn powerset(&self, b: Value) -> Value {
        // a finite base held as a description, such as [a : {1}], is listed first, so equal
        // powersets share one base
        let b = match b {
            Value::Lazy(_)
                if b.count().is_some_and(|n| n <= MAX_LISTED_BASE) && !SortShape::of(&b).bad() =>
            {
                b.elems().map(Value::set_entries).unwrap_or(b)
            }
            b => b,
        };
        // keep SUBSET b symbolic when b has incomparable members (such as {1, TRUE}): TLC's
        // SubsetValue tests `{} \in SUBSET {1, TRUE}` by subset (vacuously TRUE) without
        // normalizing {1, TRUE}, unlike a literal listed set {{}, {TRUE}, {1}, {TRUE, 1}}
        let small = matches!(&b, Value::Set(xs) if xs.len() <= LISTED_SUBSET_BASE && !SortShape::of(&b).bad());
        let sub = self.describe(Lazy::Subset(b));
        if !small {
            return sub;
        }
        match sub.elems() {
            Ok(xs) => Value::set_entries(xs),
            Err(_) => sub,
        }
    }
    /// Union in TLC order (the first reducible operand comes first,
    /// then the other; otherwise `a` then `b`)
    pub(crate) fn cup(&self, a: Value, b: Value) -> R<Value> {
        if let (Ok(x), Ok(y)) = (a.elems(), b.elems()) {
            return Ok(self.stage_set(x.into_iter().chain(y).collect()));
        }
        self.cup_described(a, b)
    }

    /// `a \cup b` kept described, as TLC keeps a `SetCupValue` it builds lazily, which only
    /// membership tests: its operands, a Reducible one first as TLC puts it, unions taken
    /// apart and empty listed operands left out
    pub(crate) fn cup_described(&self, a: Value, b: Value) -> R<Value> {
        let reducible = |v: &Value| {
            matches!(v, Value::Set(_))
                || matches!(v, Value::Lazy(s) if matches!(**s, Lazy::Interval(..)))
        };
        let ordered = if !reducible(&a) && reducible(&b) {
            [b, a]
        } else {
            [a, b]
        };
        match ordered {
            [a, b]
                if matches!(a, Value::Set(_) | Value::Lazy(_))
                    && matches!(b, Value::Set(_) | Value::Lazy(_)) =>
            {
                Ok(self.describe(Lazy::cup(a, b)))
            }
            _ => Err("union of a non-set".into()),
        }
    }
    pub(crate) fn take(&self) -> Option<String> {
        self.pending.take()
    }
    pub(crate) fn undecided(&self) -> bool {
        self.pending.borrow().is_some()
    }
    pub(crate) fn describe(&self, set: Lazy) -> Value {
        Value::Lazy(warpspec_tlc_value::LazySet::staged(
            set,
            std::rc::Rc::new(self.clone()),
        ))
    }
    /// Defers a refusal to the end of generation, which stops it there, for a predicate that
    /// cannot return one
    pub(crate) fn refuse(&self, why: String) {
        self.pending.borrow_mut().get_or_insert(why);
    }

    fn record(&self, a: &Value, b: &Value) {
        self.refuse(format!(
            "TLC orders the sets {} and {} by their members, but their order or representation is uncertain",
            a.brief(),
            b.brief()
        ));
    }
}

impl warpspec_tlc_value::val::SetOrder for OrderTracker {
    /// Keep layout keys distinct until the generator can refuse an ambiguous representation
    fn compare(&self, a: &Value, b: &Value) -> Option<Ordering> {
        let size = match (a.count(), b.count()) {
            (Some(x), Some(y)) => x.cmp(&y),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => return None,
        };
        if size.is_ne() || a == b {
            return Some(size);
        }
        let listing = |v: &Value| match v {
            Value::Set(xs) => Some(xs.to_vec()),
            _ if v.count()? <= 1 << 16 => v.elems().ok(),
            _ => None,
        };
        let order = match (listing(a), listing(b)) {
            (Some(x), Some(y)) => {
                let ord = TlcOrder {
                    tracker: self.clone(),
                };
                if ord.cmp_list(&x, &y).is_none() {
                    self.record(a, b);
                }
                let order = x.cmp(&y);
                if order.is_ne() {
                    return Some(order);
                }
                Ordering::Equal
            }
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => Ordering::Equal,
        };
        self.record(a, b);
        order.is_ne().then_some(order)
    }
}

/// Compare same-sized finite descriptions only when their members have known TLC order
pub(crate) fn compare_descriptions(a: &Value, b: &Value, ord: &TlcOrder) -> Option<Ordering> {
    let compare = || {
        if a.count()? > 1 << 16 {
            return None;
        }
        let x = ord.sort(&a.elems().ok()?)?;
        let y = ord.sort(&b.elems().ok()?)?;
        ord.cmp_list(&x, &y)
    };
    let order = compare();
    if order.is_none_or(|o| o.is_eq()) && a != b {
        ord.tracker.record(a, b);
    }
    order
}

/// `a = b` as TLC's `IntervalValue.equals` begins it when `a` is a described interval: it
/// takes `a`'s size first, which stops TLC on an interval of more than 2^31 - 1 members
/// whatever `b` is, and answers another interval by its bounds, so `(0..5) = (0..2^31-1)` is
/// FALSE while the reverse stops TLC. None where `a` is no described interval or `b` is no
/// interval, which TLC compares as the set it lists
pub fn interval_tlc_eq(a: &Value, b: &Value) -> R<Option<bool>> {
    let Value::Lazy(x) = a else { return Ok(None) };
    let Lazy::Interval(lo, hi) = **x else {
        return Ok(None);
    };
    // a described interval is never empty, so TLC never sizes `b`
    a.tlc_size()?;
    Ok(match b {
        Value::Lazy(y) if let Lazy::Interval(c, d) = **y => Some((lo, hi) == (c, d)),
        _ => None,
    })
}

/// Set equality where either side may be symbolic but finite
pub fn set_eq(a: &Value, b: &Value) -> R<bool> {
    if let Some(e) = interval_tlc_eq(a, b)? {
        return Ok(e);
    }
    // TLC sizes or lists an interval it compares, which stops it past 2^31 - 1 members even
    // where the two are the same value
    if a.holds_unsized_interval() || b.holds_unsized_interval() {
        return Err(
            format!("comparing {a} with {b}, which holds an interval TLC cannot size").into(),
        );
    }
    // TLC's Any compares with nothing, itself included; Any against another value fails
    // below, as the generator cannot list Any
    if let (Value::Lazy(x), Value::Lazy(y)) = (a, b)
        && matches!((&**x, &**y), (Lazy::Any, Lazy::Any))
    {
        return Err(eval_error(
            "Attempted to compare ANY with the value\nANY".into(),
        ));
    }
    if let (Value::Lazy(x), Value::Lazy(y)) = (a, b)
        && let (Lazy::Subset(p), Lazy::Subset(q)) = (&**x, &**y)
    {
        return Ok(
            if matches!(p, Value::Lazy(_)) || matches!(q, Value::Lazy(_)) {
                set_eq(p, q)?
            } else {
                p == q
            },
        );
    }
    if a == b {
        return Ok(true);
    }
    Ok(a.elems()? == b.elems()?)
}

/// Every choice of one item from each of `parts`, one at a time, the first part varying
/// slowest; none when a part is empty, and one empty choice of no parts
struct Choices<T> {
    parts: Vec<Vec<T>>,
    /// The item of each part the next choice takes, none once every choice is taken
    at: Option<Vec<usize>>,
}

impl<T> Choices<T> {
    fn new(parts: Vec<Vec<T>>) -> Self {
        let at = (!parts.iter().any(Vec::is_empty)).then(|| vec![0; parts.len()]);
        Choices { parts, at }
    }
}

impl<T: Clone> Iterator for Choices<T> {
    type Item = Vec<T>;

    fn next(&mut self) -> Option<Vec<T>> {
        let at = self.at.as_mut()?;
        let out = at
            .iter()
            .zip(&self.parts)
            .map(|(&i, p)| p[i].clone())
            .collect();
        // the last part steps first, carrying into the ones before it
        let mut k = at.len();
        loop {
            if k == 0 {
                self.at = None;
                break;
            }
            k -= 1;
            at[k] += 1;
            if at[k] < self.parts[k].len() {
                break;
            }
            at[k] = 0;
        }
        Some(out)
    }
}

/// `n` with its digits grouped in threes, as `25,937,424,601`
fn grouped(n: u128) -> String {
    let d = n.to_string();
    let mut out = String::new();
    for (i, c) in d.chars().enumerate() {
        if i > 0 && (d.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// The integers an inferred universe's members listed from a runtime value's possible values
/// may hold (see `stage::want_listed`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IntRoom {
    /// Init's integers, with `slack` values past each side
    pub span: (i64, i64),
    /// The encoding's slack, `2^bits - 1`
    pub slack: i64,
    /// Whether members past `span` still widen the universe: a finite set Next builds from
    /// other values, as `s' = {x + 100}` lists, widens it, but a universe that creeps on past
    /// `span` from its own members is held to `span` (see `stage::PAST_ROOM`)
    pub open: bool,
}

/// A finite universe of constants with an index, for enums and bitsets
pub struct Univ {
    /// The members in value order, so that ranging over a bitset's members, and `CHOOSE`
    /// taking the first that fits, follow TLC's order
    pub list: Vec<Value>,
    /// Keyed by `Value`'s equality, which holds apart no runtime identity, so a code is read
    /// only through `code_of`, which does
    idx: BTreeMap<Value, usize>,
    /// For a universe inferred from Init rather than declared by TypeOK, the name that
    /// a request to widen it is filed under (see `stage::WIDEN`)
    pub tag: Option<String>,
    /// For an inferred universe, the integers a member listed from a runtime value's possible
    /// values may hold for it to widen the universe (see `stage::want_listed`)
    pub room: Option<IntRoom>,
    /// When built from runtime images (`set_of_picked`), the integer extent of ONLY the
    /// runtime-valued sub-expressions that produced each member `list[i]` (ignoring constant
    /// components such as graph node IDs), so `want_listed` does not mistake constant values
    /// for creeping arithmetic
    pub runtime_extents: Option<Vec<Option<(i64, i64)>>>,
    /// Cached 128-bit identity digest when no member carries mutable insertion order
    digest: Option<std::sync::OnceLock<(u64, u64)>>,
}

/// A compact cycle key for a value with repeated universes
pub(crate) struct DigestFmt<'a, T: ?Sized>(pub(crate) &'a T);

impl<T: fmt::Debug + ?Sized> fmt::Display for DigestFmt<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:-?}", self.0)
    }
}

impl fmt::Debug for Univ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.sign_minus() {
            let compute = || {
                use std::hash::{Hash, Hasher};
                // two hashers seeded apart
                let mut h = [
                    std::hash::DefaultHasher::new(),
                    std::hash::DefaultHasher::new(),
                ];
                h[1].write_u8(1);
                for h in &mut h {
                    self.list.len().hash(h);
                    for x in &self.list {
                        x.hash_runtime_identity(h);
                    }
                }
                (h[0].finish(), h[1].finish())
            };
            let (a, b) = match &self.digest {
                Some(cell) => *cell.get_or_init(compute),
                None => compute(),
            };
            return write!(f, "Univ#{a:016x}{b:016x}{:?}{:?}", self.tag, self.room);
        }
        f.debug_struct("Univ")
            .field("list", &self.list)
            .field("idx", &self.idx)
            .field("tag", &self.tag)
            .field("room", &self.room)
            .finish()
    }
}

impl Univ {
    /// A universe of `list`'s members, sorted and deduplicated
    pub fn new(mut list: Vec<Value>) -> Self {
        list.sort();
        list.dedup();
        let idx = list
            .iter()
            .enumerate()
            .map(|(i, v)| (v.clone(), i))
            .collect();
        let digest =
            (!list.iter().any(Value::contains_mutable_order)).then(std::sync::OnceLock::new);
        Univ {
            list,
            idx,
            tag: None,
            room: None,
            runtime_extents: None,
            digest,
        }
    }

    /// The code of the member equal to `x`, refusing where that member is a value TLC holds
    /// apart from `x` (another class, domain form, normalization or key order, at any
    /// depth), as one code cannot hold both
    pub fn code_of(&self, x: &Value) -> R<Option<usize>> {
        match self.idx.get(x) {
            Some(&i) if self.list[i].same_runtime_identity(x) => Ok(Some(i)),
            Some(&i) => Err(Fault::unsupported(format!(
                "{x} and {}, equal values TLC holds apart, in one encoded universe",
                self.list[i]
            ))),
            None => Ok(None),
        }
    }

    /// The code of member `x`, as `code_of` gives it, for a value the universe was built to
    /// hold
    pub fn code(&self, x: &Value) -> R<usize> {
        self.code_of(x)?
            .ok_or_else(|| Fault::unsupported(format!("{x} outside its encoded universe")))
    }

    /// The codes of `xs`, as `code_of` gives them, when the universe lists every one
    pub fn codes_of<'a>(&self, xs: impl IntoIterator<Item = &'a Value>) -> R<Option<Vec<usize>>> {
        let mut out = Vec::new();
        for x in xs {
            let Some(i) = self.code_of(x)? else {
                return Ok(None);
            };
            out.push(i);
        }
        Ok(Some(out))
    }

    /// The code of integer `k`, which has one runtime identity, when the universe lists it
    pub fn int_code(&self, k: i64) -> Option<usize> {
        self.idx.get(&Value::Int(k)).copied()
    }

    /// Whether a member equal to `x` is listed, whatever runtime identity it holds: what a
    /// request to widen the universe, or a test of one type covering another, asks, as a
    /// universe lists each value once and encoding `x` still goes through `code_of`
    pub fn lists(&self, x: &Value) -> bool {
        self.idx.contains_key(x)
    }

    /// Attaches per-member runtime-only integer extents (parallel to `self.list`).
    pub fn with_runtime_extents(mut self, extents: Vec<Option<(i64, i64)>>) -> Self {
        debug_assert_eq!(extents.len(), self.list.len());
        self.runtime_extents = Some(extents);
        self
    }

    /// The integer extent to check against `IntRoom` when widening with `self.list[i]`:
    /// uses the runtime-only extent when recorded, else falls back to `self.list[i].int_extent()`.
    pub fn runtime_extent(&self, i: usize) -> Option<(i64, i64)> {
        match &self.runtime_extents {
            Some(es) => es[i],
            None => self.list[i].int_extent(),
        }
    }

    pub fn tagged(list: Vec<Value>, tag: String) -> Self {
        Univ {
            tag: Some(tag),
            ..Univ::new(list)
        }
    }

    /// An inferred universe of `list`'s members whose listed members keep their integers
    /// within `room`
    pub fn roomed(list: Vec<Value>, tag: String, room: IntRoom) -> Self {
        Univ {
            room: Some(room),
            ..Univ::tagged(list, tag)
        }
    }

    pub fn len(&self) -> usize {
        self.list.len()
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    pub fn words(&self) -> usize {
        self.list.len().div_ceil(64)
    }
}

// two universes of equal values that TLC holds apart give one code different meanings, so a
// set or enum moves between them only through `code_of`
impl PartialEq for Univ {
    fn eq(&self, o: &Self) -> bool {
        self.list.len() == o.list.len()
            && self
                .list
                .iter()
                .zip(&o.list)
                .all(|(x, y)| x.same_runtime_identity(y))
    }
}

/// TLC's `size()` of a set of records or tuples with parts `parts`: 0 when one is empty, asked
/// of each in order until one is, and otherwise their product, failing past 32 bits
fn tlc_product_size<'a>(
    parts: impl Iterator<Item = &'a Value> + Clone,
    over: &dyn Fn() -> Fault,
    ord: Option<&TlcOrder>,
) -> R<u64> {
    for s in parts.clone() {
        if s.tlc_is_empty_in(ord)? {
            return Ok(0);
        }
    }
    let mut n = 1u64;
    for s in parts {
        n *= s.tlc_size_in(ord)?;
        if n > i32::MAX as u64 {
            return Err(over());
        }
    }
    Ok(n)
}

/// A core evaluation error from TLC
pub fn eval_error(message: String) -> Fault {
    Fault::eval(message)
}
/// An exception from a standard module operator
pub fn module_error(message: String) -> Fault {
    Fault::module(message)
}
/// Only errors that TLC raises can supply a verdict
pub fn eval_message(fault: &Fault) -> Option<&str> {
    fault.is_tlc_error().then(|| fault.message())
}

/// Exception class for a staged runtime check
pub fn raise_of(fault: &Fault) -> crate::stage::Raise {
    use crate::stage::Raise;
    match fault.class() {
        FaultClass::Undefined => Raise::Undefined,
        FaultClass::Assert => Raise::Core,
        class => match class.tlc_exception() {
            Some(TlcException::Eval) => Raise::Module,
            Some(TlcException::Runtime | TlcException::Fingerprint) => Raise::Core,
            None => Raise::Unknown,
        },
    }
}

/// A sourced composite wraps a module exception during membership
pub(crate) fn demote_module_err(fault: Fault) -> Fault {
    match fault {
        Fault::Module(m) | Fault::Arithmetic(_, m) | Fault::Overflow(m) => Fault::Sourced(m),
        other => other,
    }
}

/// A sourced function wraps any evaluation error during materialization
pub(crate) fn demote_all_err(fault: Fault) -> Fault {
    if fault.is_tlc_error() {
        Fault::Sourced(fault.message().to_owned())
    } else {
        fault
    }
}

#[cfg(test)]
mod tests {
    use super::{Lazy, Staged, TlcOrder, Value, eq_stops};
    use warpspec_tlc_value::{DomainOrder, FcnDomain, FcnKind, FcnSpec};

    #[test]
    fn cycle_keys_follow_runtime_identity_and_normalization() {
        use super::{DigestFmt, Univ};
        use crate::stage::V;
        use warpspec_tlc_value::{Budget, Dom, Items};
        let b = Budget::OUTSIDE_EVAL;
        let xs = Items::small(vec![Value::Int(0)]);
        let tuple = Value::Seq(xs.clone(), Dom::Tuple);
        let interval = Value::Seq(xs, Dom::Interval);
        let key = |v| format!("{}", DigestFmt(&V::C(v)));
        assert_ne!(key(tuple.clone()), key(interval.clone()));
        assert_ne!(
            format!("{}", DigestFmt(&Univ::new(vec![tuple]))),
            format!("{}", DigestFmt(&Univ::new(vec![interval])))
        );
        let graph = Items::insertion_graph(
            vec![
                (Value::Int(3), V::C(Value::Int(0))),
                (Value::Int(2), V::C(Value::Int(1))),
            ],
            b,
        )
        .unwrap();
        let f = V::Fun(graph.clone());
        let before = format!("{}", DigestFmt(&f));
        graph.listed_domain(b).unwrap();
        assert_ne!(before, format!("{}", DigestFmt(&f)));
        let c = Value::insertion_function(
            vec![
                (Value::Int(3), Value::Int(0)),
                (Value::Int(2), Value::Int(1)),
            ],
            b,
        )
        .unwrap();
        let u = Univ::new(vec![c.clone()]);
        let before = format!("{}", DigestFmt(&u));
        c.domain(b).unwrap();
        assert_ne!(before, format!("{}", DigestFmt(&u)));
        assert_eq!(crate::layout::value(&c).to_tla(), "(2 :> 1 @@ 3 :> 0)");
    }

    #[test]
    fn lazy_union_keeps_its_membership_and_size_rules() {
        let order = TlcOrder::default();
        let nat = order.tracker.describe(Lazy::Nat);
        let sets = Value::set_entries(vec![nat]);
        let union = order.tracker.describe(Lazy::Union(sets));
        assert!(Value::Int(1).member(&union, &order).unwrap());
        assert!(!Value::Int(-1).member(&union, &order).unwrap());
        assert!(!union.holds_unsized_interval());
        assert!(!union.finite().unwrap());
        assert!(union.tlc_size().unwrap_err().is_tlc_error());
        assert_eq!(union.brief(), "UNION {Nat}");
    }

    #[test]
    fn a_nested_string_function_keeps_non_identifier_keys() {
        let ord = TlcOrder::new(vec!["0".into()]);
        let key = ord.string("0".into());
        let f = ord
            .tlc(|b| Value::fun(vec![(key.clone(), Value::Int(7))], super::Dom::Listed, b))
            .unwrap();
        let value = Value::tuple_entries(vec![f]);
        let Value::Seq(xs, _) = super::Record::for_layout(&value, &ord).unwrap() else {
            panic!("expected a tuple")
        };
        let Value::Fun(graph, super::Dom::Listed) = &xs[0] else {
            panic!("expected a listed function")
        };
        assert_eq!(&graph[..], &[(key, Value::Int(7))]);
    }

    #[test]
    fn replay_preserves_record_printing_and_intern_order() {
        let ord = TlcOrder::new(vec!["z".into(), "a".into()]);
        let fields = vec![(ord.name("0".into()), Value::Int(1))];
        assert!(matches!(
            Value::try_rec(fields.clone()),
            Err(super::Fault::Unsupported(_))
        ));
        let replay = Value::input_record(fields, super::RecordMode::Replay).unwrap();
        let function = Value::stage_fun(vec![(ord.string("0".into()), Value::Int(1))]);
        let budget = warpspec_tlc_value::Budget::OUTSIDE_EVAL;
        let graph = vec![(ord.string("0".into()), Value::Int(1))];
        assert_eq!(replay.graph(budget).unwrap().as_ref(), Some(&graph));
        assert_eq!(function.graph(budget).unwrap().as_ref(), Some(&graph));
        assert_eq!(replay.to_string(), "[0 |-> 1]");
        assert_eq!(crate::layout::value(&function).to_tla(), r#"("0" :> 1)"#);
        let set = Value::stage_listed(vec![ord.string("a".into()), ord.string("z".into())]);
        assert_eq!(set.to_string(), r#"{"z", "a"}"#);
    }

    #[test]
    fn empty_interval_function_fails_to_rcd_but_accepts_to_tuple() {
        let intv_empty = FcnDomain::of(&[], FcnKind::IntervalFcn);
        assert!(!intv_empty.record);
        assert!(intv_empty.tuple);
        assert!(intv_empty.ints);

        let tup_empty = FcnDomain::of(&[], FcnKind::Tuple);
        assert!(tup_empty.record);
        assert!(tup_empty.tuple);

        let set_empty = FcnDomain::of(&[], FcnKind::DomainFcn);
        assert!(set_empty.record);
        assert!(set_empty.tuple);

        let nonseq_intv = FcnDomain::of(&[Value::Int(2), Value::Int(3)], FcnKind::IntervalFcn);
        assert!(!nonseq_intv.record);
        assert!(!nonseq_intv.tuple);
        assert!(nonseq_intv.ints);
    }

    #[test]
    fn record_equals_checks_to_rcd_directionally() {
        let ord = TlcOrder::default();
        let rec = ord.record(vec![("a".into(), Value::Int(0))]);
        let tup2 = Value::tuple_entries(vec![Value::Int(0), Value::Int(1)]);
        let empty = Value::tuple_entries(vec![]);
        let a = crate::stage::TlcOrder::default().string("a".into());

        // RecordValue.equals calls rhs.toRcd() before checking lengths
        assert!(eq_stops(&rec, &tup2, &ord).unwrap());
        assert!(!eq_stops(&tup2, &rec, &ord).unwrap());
        assert!(!eq_stops(&rec, &empty, &ord).unwrap());
        let spec = |kind| FcnSpec {
            kind,
            order: DomainOrder::Normalized,
        };
        let b = warpspec_tlc_value::Budget::OUTSIDE_EVAL;
        assert!(
            spec(FcnKind::Record)
                .domains_stop(&[&a], spec(FcnKind::IntervalFcn), &[], b)
                .unwrap()
        );
        assert!(
            !spec(FcnKind::IntervalFcn)
                .domains_stop(&[], spec(FcnKind::Record), &[&a], b)
                .unwrap()
        );

        let rec_set = crate::univ::OrderTracker::default().describe(Lazy::RecSet(vec![(
            ord.name("a".into()),
            Value::stage_listed(vec![Value::Int(0)]),
        )]));
        assert!(!empty.member(&rec_set, &ord).unwrap());
        assert!(tup2.member(&rec_set, &ord).is_err());
    }

    /// TLC's `Seq(S)` answers `isEmpty()` with FALSE, so a function set over it has one member
    /// for a singleton codomain and none for an empty one (TLC 2026.11.28)
    #[test]
    fn seq_is_never_empty() {
        let sym = |s: Lazy| crate::univ::OrderTracker::default().describe(s);
        let seq = |xs: Vec<Value>| sym(Lazy::Seq(Value::stage_listed(xs)));
        assert_eq!(seq(vec![]).tlc_is_empty(), Ok(false));
        let onto = |d: Value, r: Vec<Value>| sym(Lazy::FunSet(d, Value::stage_listed(r)));
        assert_eq!(onto(seq(vec![]), vec![Value::Int(0)]).tlc_size(), Ok(1));
        assert_eq!(onto(seq(vec![Value::Int(1)]), vec![]).tlc_size(), Ok(0));
        assert_eq!(
            onto(seq(vec![Value::Int(1)]), vec![]).tlc_is_empty(),
            Ok(true)
        );
        // AnySet leaves isEmpty to UserObj, which fails
        assert!(sym(Lazy::Any).tlc_is_empty().is_err());
    }
}
