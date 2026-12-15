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
//! values are ordered by when TLC interned each, so a record's fields are
//! stored, packed and printed in that order, and values of other different kinds, which
//! TLC stops on comparing, keep a fixed order

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;
use std::hash::{Hash, Hasher};

use crate::stage::{Forms, TlcOrder, unknown_form};

/// Immutable fields of a compiled record or a record from a completed run
#[derive(Clone, Debug, Eq)]
pub struct Record(Vec<(Name, CV)>, Option<Box<[usize]>>);

// the observed print order belongs to this occurrence, never to record identity
impl PartialEq for Record {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Hash for Record {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.0.hash(h);
    }
}

/// Generation must stop even if startup would normally retry a failed definition.
/// Only a finalizer can read an interpreted record without packing it
#[derive(Clone, Copy)]
pub(crate) enum RecordMode<'a> {
    Compile,
    Search(&'a TlcOrder),
    Startup(&'a std::cell::OnceCell<Fault>, &'a TlcOrder),
    Replay,
}

impl Record {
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
    pub(crate) fn in_order(fs: Vec<(Name, CV)>, mode: RecordMode<'_>) -> R<CV> {
        for (name, _) in &fs {
            if let Err(e) = Self::check_name(name) {
                return match mode {
                    RecordMode::Compile | RecordMode::Search(_) => Err(e),
                    RecordMode::Startup(stop, _) => Err(stop.get_or_init(|| e).clone()),
                    RecordMode::Replay => Ok(CV::ReplayRecord(Self(fs, None))),
                };
            }
        }
        // a packed record fixes its field order before the search. Multiple new
        // names can take different ranks depending on which state reads them
        if let RecordMode::Search(order) = mode
            && fs
                .iter()
                .filter(|(n, _)| order.rank(n).is_none())
                .nth(1)
                .is_some()
        {
            return Err("a record with several fields whose order depends on the search".into());
        }
        Ok(CV::Rec(Self(fs, None)))
    }

    /// Keep the order observed in a trace without assigning startup ranks
    /// to names created during the search
    pub(crate) fn from_trace(fs: Vec<(Name, CV)>) -> R<CV> {
        let mut fields: Vec<_> = fs.into_iter().enumerate().collect();
        fields.sort_by(|(_, (a, _)), (_, (b, _))| a.cmp(b));
        let mut order = vec![0; fields.len()];
        let fs = fields
            .into_iter()
            .enumerate()
            .map(|(i, (at, field))| {
                order[at] = i;
                field
            })
            .collect();
        let mut value = Self::in_order(fs, RecordMode::Replay)?;
        if let CV::Rec(rec) | CV::ReplayRecord(rec) = &mut value {
            rec.1 = Some(order.into_boxed_slice());
        }
        Ok(value)
    }

    /// The fields as observed in replay, or in normalized order for other records
    pub(crate) fn printed(&self) -> impl Iterator<Item = &(Name, CV)> {
        (0..self.len()).map(|i| &self.0[self.1.as_ref().map_or(i, |order| order[i])])
    }

    pub(crate) fn observed(&self) -> bool {
        self.1.is_some()
    }

    /// RecordValue.takeExcept replaces values in place in a copy of the field array
    pub(crate) fn with_values(&self, fields: Vec<(Name, CV)>) -> R<Self> {
        if !self.iter().map(|p| &p.0).eq(fields.iter().map(|p| &p.0)) {
            return Err("an update that changes a record's field names".into());
        }
        Ok(Self(fields, self.1.clone()))
    }

    /// Transform the values without changing any field names
    pub(crate) fn map(&self, f: impl Fn(&CV) -> CV) -> Self {
        Self(
            self.iter().map(|(n, x)| (n.clone(), f(x))).collect(),
            self.1.clone(),
        )
    }
}

impl std::ops::Deref for Record {
    type Target = [(Name, CV)];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<'a> IntoIterator for &'a Record {
    type Item = &'a (Name, CV);
    type IntoIter = std::slice::Iter<'a, (Name, CV)>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl IntoIterator for Record {
    type Item = (Name, CV);
    type IntoIter = std::vec::IntoIter<Self::Item>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

/// A constant name keeps the model order used by ordered collections
#[derive(Clone)]
pub struct Name {
    text: String,
    order: OrderTracker,
}

impl Name {
    pub(crate) fn renamed(&self, text: String) -> Self {
        Self::new(text, &self.order)
    }
    pub(crate) fn new(text: String, order: &OrderTracker) -> Self {
        Self {
            text,
            order: order.clone(),
        }
    }

    pub(crate) fn into_text(self) -> String {
        self.text
    }
}

impl std::ops::Deref for Name {
    type Target = String;
    fn deref(&self) -> &String {
        &self.text
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.text.fmt(f)
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.text.fmt(f)
    }
}

impl std::hash::Hash for Name {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.text.hash(h);
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        self.order.domain_key() == other.order.domain_key() && self.text == other.text
    }
}

impl Eq for Name {}

impl PartialEq<str> for Name {
    fn eq(&self, other: &str) -> bool {
        self.text == other
    }
}

impl PartialEq<String> for Name {
    fn eq(&self, other: &String) -> bool {
        self.text == *other
    }
}

impl PartialEq<Name> for String {
    fn eq(&self, other: &Name) -> bool {
        *self == other.text
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Name {
    fn cmp(&self, other: &Self) -> Ordering {
        // unrelated generations can have opposite name orders. Their keys
        // must never interleave, even when two names have identical text
        self.order
            .domain_key()
            .cmp(&other.order.domain_key())
            .then_with(|| self.order.ranks.cmp_names(&self.text, &other.text))
    }
}

#[derive(Clone, Debug, Eq)]
pub enum CV {
    Bool(bool),
    Int(i64),
    Str(Name),
    /// a model value from the cfg
    Model(Name),
    /// a sequence, or any function with domain 1..n
    Tup(Vec<CV>),
    Rec(Record),
    /// An external record read while replaying a completed search, never packed
    ReplayRecord(Record),
    Fun(Vec<(CV, CV)>),
    Set(Vec<CV>),
    Sym(Description),
}

// record and function keys compare by value even when a decoder must keep their forms apart
impl PartialEq for CV {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Str(a), Self::Str(b)) | (Self::Model(a), Self::Model(b)) => a == b,
            (Self::Set(a), Self::Set(b)) | (Self::Tup(a), Self::Tup(b)) => a == b,
            (Self::Sym(a), Self::Sym(b)) => a == b,
            (Self::Rec(a), Self::Rec(b)) | (Self::ReplayRecord(a), Self::ReplayRecord(b)) => a == b,
            (Self::Fun(a), Self::Fun(b)) => a == b,
            (Self::ReplayRecord(fs), Self::Fun(kv)) | (Self::Fun(kv), Self::ReplayRecord(fs)) => {
                fs.len() == kv.len()
                    && fs
                        .iter()
                        .zip(kv)
                        .all(|((name, v), (k, x))| matches!(k, Self::Str(n) if n == name) && v == x)
            }
            _ => false,
        }
    }
}

impl Hash for CV {
    fn hash<H: Hasher>(&self, h: &mut H) {
        if !matches!(self, Self::ReplayRecord(_) | Self::Fun(_)) {
            std::mem::discriminant(self).hash(h);
        }
        match self {
            Self::Bool(v) => v.hash(h),
            Self::Int(v) => v.hash(h),
            Self::Str(v) | Self::Model(v) => v.hash(h),
            Self::Tup(xs) | Self::Set(xs) => xs.hash(h),
            Self::Sym(s) => s.hash(h),
            Self::Fun(kv) => {
                kv.len().hash(h);
                for (k, x) in kv {
                    match k {
                        Self::Str(name) => name.hash(h),
                        _ => k.hash(h),
                    }
                    x.hash(h);
                }
            }
            Self::Rec(fs) => fs.hash(h),
            Self::ReplayRecord(fs) => {
                fs.len().hash(h);
                for (name, x) in fs {
                    // hash each field like the string key in the equivalent function graph
                    name.hash(h);
                    x.hash(h);
                }
            }
        }
    }
}

/// A set described rather than listed
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sym {
    Nat,
    Int,
    Str,
    Seq(CV),
    FuncSet(CV, CV),
    Subset(CV),
    RecSet(Vec<(String, CV)>),
    Product(Vec<CV>),
    /// A chain of lazy binary unions in TLC's membership order
    Cup(Vec<CV>),
    /// The outer members of a lazy `UNION S`, even when S has just one member
    Union(Vec<CV>),
    /// `a \ b` with `a` infinite and `b` listed, such as `Nat \ {0}`, which is only ever
    /// tested for membership, as TLC tests it: in `a` and not in `b`
    Diff(CV, CV),
    /// `Permutations(b)` of a listed set too large to list its bijections, which is only
    /// tested for membership and counted
    Perms(CV),
    /// TLC's `Any`, which every value is a member of and which is never enumerated
    Any,
    /// A set TLC keeps lazy (`SetCapValue`, `SetDiffValue`, `UnionValue`) whose members,
    /// listed here, pass `-maxSetSize`: TLC tests membership in it without listing it, and
    /// fails to list it anywhere it normalizes it, which the generator refuses rather than
    /// tell apart from the walks TLC makes without listing it
    Unlisted(CV),
    /// A large constant integer interval `lo..hi` (`hi >= lo`, length past `max_set_size`),
    /// kept symbolic so `Cardinality`, `IsFiniteSet` and `\in` work without listing it while
    /// keeping `CV::Set` strictly disjoint in size
    Interval(i64, i64),
}

pub use warpspec_value::{Fault, FaultClass, R, TlcException};

pub use warpspec_sema::{MadeAt, model_type};
pub use warpspec_value::{
    Clash, DEFAULT_MAX_SET_SIZE, EvalErrorKind, LISTED_SUBSET_BASE, MAX_LISTED, MAX_SUBSET_BASE,
    SetRep, Top, clash,
};

impl warpspec_value::HasSetRep for CV {
    fn set_rep(&self) -> SetRep {
        match self {
            CV::Sym(s) if matches!(**s, Sym::Perms(_)) => SetRep::Enum,
            // an interval past -maxSetSize the generator describes rather than lists
            CV::Sym(s) if matches!(**s, Sym::Interval(..)) => SetRep::Interval,
            CV::Sym(_) => SetRep::Lazy,
            _ => SetRep::Enum,
        }
    }
}

/// The most members of a constant interval the generator walks one by one, for
/// `\subseteq` or a quantifier, past which it is refused
const MAX_INTERVAL_WALK: u128 = warpspec_value::LIST_LIMIT as u128;

/// Whether each member of the nonempty interval `lo..hi` is in `s`, told from `s`'s
/// description where every member's membership test answers without an error, as TLC's
/// `member` answers on each: `None` where the members must be tested one by one. A union
/// tests its first operand first, so it is told only from that operand
fn interval_within(lo: i64, hi: i64, s: &CV) -> Option<bool> {
    let CV::Sym(sym) = s else {
        return None;
    };
    match &**sym {
        Sym::Interval(a, b) => Some(*a <= lo && hi <= *b),
        Sym::Nat => Some(lo >= 0),
        Sym::Int | Sym::Any => Some(true),
        Sym::Cup(parts) | Sym::Union(parts) => parts
            .first()
            .and_then(|p| interval_within(lo, hi, p).filter(|w| *w)),
        _ => None,
    }
}

/// The most members a described finite set may have for a SUBSET of it to list it as its base
const MAX_LISTED_BASE: u128 = 1 << 16;

/// The kind of the constant `c`
pub fn top_cv(c: &CV) -> Top {
    match c {
        CV::Int(_) => Top::Int,
        CV::Bool(_) => Top::Bool,
        CV::Str(_) => Top::Str,
        CV::Model(m) => Top::Model(model_type(m)),
        CV::Tup(_) | CV::Rec(_) | CV::ReplayRecord(_) | CV::Fun(_) => Top::Fcn,
        CV::Sym(s) if matches!(**s, Sym::Any) => Top::Any,
        CV::Set(_) | CV::Sym(_) => Top::Set,
    }
}

/// Why TLC cannot fingerprint a value, which it must to store it in a state
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unfingerprintable {
    /// An infinite set, which TLC cannot enumerate
    Infinite(CV),
    /// `--tlc-ints`: a set whose number of elements is past TLC's 32-bit integers, which it
    /// fails computing as it enumerates the set (`EC.TLC_MODULE_OVERFLOW`)
    TooLarge(CV),
    /// A set, or a function's domain, holding two values TLC cannot compare, such as
    /// `{1, TRUE}`, which its sort stops on as it normalizes the value
    Unordered(CV),
}

impl CV {
    /// Which representation of a function a value is, to break a tie between two of them
    fn fun_form(&self) -> u8 {
        match self {
            CV::Tup(_) => 0,
            CV::Rec(_) => 1,
            _ => 2,
        }
    }

    /// Whether TLC can fingerprint this value as a state's: it normalizes every set it holds
    /// by listing its members, so a described set must be finite and, with `tlc_ints`, have a
    /// number of elements TLC's 32-bit integers hold, and it sorts every set and function
    /// domain, which stops on two members it cannot compare in its order `ord`
    /// (`stage::sort_stops`)
    pub fn fingerprintable(&self, tlc_ints: bool, ord: &TlcOrder) -> Result<(), Unfingerprintable> {
        let each = |xs: &mut dyn Iterator<Item = &CV>| {
            xs.map(|x| x.fingerprintable(tlc_ints, ord))
                .find(Result::is_err)
                .unwrap_or(Ok(()))
        };
        match self {
            CV::Bool(_) | CV::Int(_) | CV::Str(_) | CV::Model(_) => Ok(()),
            CV::Tup(xs) => each(&mut xs.iter()),
            CV::Set(_) => self.state_size(tlc_ints, ord).map(|_| ()),
            CV::Rec(fs) | CV::ReplayRecord(fs) => each(&mut fs.iter().map(|(_, x)| x)),
            CV::Fun(kv) => {
                each(&mut kv.iter().flat_map(|(k, v)| [k, v]))?;
                let keys: Vec<CV> = kv.iter().map(|(k, _)| k.clone()).collect();
                if crate::stage::sort_stops(&keys, ord) {
                    return Err(Unfingerprintable::Unordered(self.clone()));
                }
                Ok(())
            }
            CV::Sym(_) => self.state_size(tlc_ints, ord).map(|_| ()),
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
        let product = |xs: &mut dyn Iterator<Item = &CV>| -> Result<u128, Unfingerprintable> {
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
            CV::Set(xs) => {
                xs.iter()
                    .try_for_each(|x| x.fingerprintable(tlc_ints, ord))?;
                if crate::stage::sort_stops(xs, ord) {
                    return Err(Unfingerprintable::Unordered(self.clone()));
                }
                Ok(xs.len() as u128)
            }
            CV::Sym(s) => match &**s {
                // TLC's Any is a set it cannot enumerate, so it fingerprints it no more than
                // an infinite one
                Sym::Nat
                | Sym::Int
                | Sym::Str
                | Sym::Any
                | Sym::Seq(_)
                | Sym::Cup(_)
                | Sym::Union(_)
                | Sym::Diff(..) => Err(Unfingerprintable::Infinite(self.clone())),
                // TLC's SubsetValue overflows past 30 elements, as 2^31 is past its integers
                Sym::Subset(b) => match b.state_size(tlc_ints, ord)? {
                    n if n < 31 => Ok(1 << n),
                    n if !tlc_ints && n < 127 => Ok(1 << n),
                    _ => Err(too_large()),
                },
                Sym::FuncSet(d, c) => {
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
                Sym::Interval(..) => match self.count() {
                    Some(n) if n <= i32::MAX as u128 => Ok(n),
                    _ => Err(too_large()),
                },
                // TLC lists a lazy set to normalize it, which fails past -maxSetSize
                Sym::Unlisted(_) => Err(too_large()),
                Sym::RecSet(fs) => product(&mut fs.iter().map(|(_, s)| s)),
                Sym::Product(xs) => product(&mut xs.iter()),
                Sym::Perms(b) => {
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
    pub(crate) fn wrong_kind(&self, s: &CV) -> R<bool> {
        match self {
            CV::Model(m) if model_type(m).is_none() => Ok(false),
            _ => Err(eval_error(format!(
                "Attempted to check if the value {self} is an element of {s}"
            ))),
        }
    }

    /// As [`Self::wrong_kind`], for `Nat`, `Int`, `STRING`, and `Seq(S)` whose `member()`
    /// throws a standard-module `EvalException` directly (exit 255 in Next)
    pub(crate) fn wrong_kind_module(&self, s: &CV) -> R<bool> {
        match self {
            CV::Model(m) if model_type(m).is_none() => Ok(false),
            _ => Err(module_error(format!(
                "Attempted to check if the value {self} is an element of {s}"
            ))),
        }
    }

    pub(crate) fn outside_fn_set(&self) -> R<bool> {
        match self {
            CV::Model(m) if model_type(m).is_none() => Ok(false),
            _ => Err(eval_error(format!(
                "Attempted to check if the value {self} is an element of a set of functions"
            ))),
        }
    }

    /// As [`Self::outside_fn_set`], for `Seq(S)` whose `member()` throws a standard-module
    /// `EvalException` directly (exit 255 in Next)
    pub(crate) fn outside_seq_set(&self) -> R<bool> {
        match self {
            CV::Model(m) if model_type(m).is_none() => Ok(false),
            _ => Err(module_error(format!(
                "Attempted to check if the value {self} is an element of a set of sequences"
            ))),
        }
    }

    /// A value that is no tuple tested against a Cartesian product, as TLC's
    /// `SetOfTuplesValue.member` tests it: an untyped model value and a function on integers
    /// other than `1..n` are outside, and anything else stops TLC rather than being outside
    pub(crate) fn outside_product(&self) -> R<bool> {
        match self {
            CV::Model(m) if model_type(m).is_none() => Ok(false),
            CV::Model(m) => Err(eval_error(format!(
                "Attempted to check if the typed model value {m} is an element of a set of tuples"
            ))),
            CV::Fun(g) if g.iter().all(|(k, _)| matches!(k, CV::Int(_))) => Ok(false),
            _ => Err(eval_error(format!(
                "Attempted to check if non-tuple\n{self}\nis in the set of tuples"
            ))),
        }
    }

    /// The graph of a function TLC's `toTuple` takes, its values in index order: its domain
    /// is exactly 1..n
    pub(crate) fn tuple_graph(&self, ord: &TlcOrder) -> Option<Vec<CV>> {
        let g = self.graph()?;
        let repr = FcnRepr::of_cv(self, ord)?;
        FcnDomain::of_repr(g.iter().map(|(k, _)| k), repr)
            .tuple
            .then(|| tuple_order(g.iter().map(|(k, _)| k)).map(|i| g[i].1.clone()))
            .map(Iterator::collect)
    }
}

/// How TLC represents a function value, which determines `toRcd()`, `toTuple()`, and
/// directional equality (`RecordValue.equals` / `FcnRcdValue.equals`):
/// - `Tuple`: `TupleValue` (`<<...>>`, `Tail`, `SubSeq`, etc.) — `toTuple()` always succeeds;
///   `toRcd()` succeeds iff empty (`<<>>`)
/// - `Record`: `RecordValue` (`[a |-> ...]`) — `toRcd()` always succeeds; `toTuple()` succeeds
///   iff empty; `RecordValue.equals(other)` calls `other.toRcd()` before comparing lengths
/// - `IntervalFcn`: `FcnRcdValue(intv != null, domain == null)` (`[i \in a..b |-> e]` and
///   elements of `[a..b -> R]`) — `toRcd()` always returns null, even when the interval is
///   empty (`2..1`, `1..0`); `toTuple()` succeeds iff empty or `1..n`
/// - `DomainFcn`: `FcnRcdValue(intv == null, domain != null)` (`[x \in S |-> e]` for
///   non-interval `S`, multi-arg functions, `:>`, `@@`, `Permutations`, elements of `[S -> R]`)
///   — `toRcd()` succeeds iff every key is a string (including empty); `toTuple()` succeeds iff
///   keys are `1..n` (including empty)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FcnRepr {
    Tuple,
    Record,
    IntervalFcn,
    DomainFcn,
}

/// Forms of folded empty functions observed during one staging pass
#[derive(Debug)]
pub(crate) struct EmptyForms {
    forms: Cell<Forms>,
    current: Cell<Option<FcnRepr>>,
    read: Cell<bool>,
    any_read: Cell<bool>,
}

impl Default for EmptyForms {
    fn default() -> Self {
        Self {
            forms: Cell::new(Forms::TUPLE),
            current: Cell::default(),
            read: Cell::default(),
            any_read: Cell::default(),
        }
    }
}

impl EmptyForms {
    pub(crate) fn was_read(&self) -> bool {
        self.any_read.get()
    }

    pub(crate) fn set(&self, forms: Forms) {
        self.forms.set(forms);
    }

    /// `op` as TLC answers it whatever form each constant `<<>>` it reads stands for: evaluated
    /// once per form it may have, refused where TLC's answers differ, since a
    /// `TupleValue` and a `FcnRcdValue` take `toRcd()` apart only where they are empty. Nested
    /// calls take the form their caller chose
    pub(crate) fn in_forms<T: PartialEq>(&self, op: impl Fn() -> R<T>) -> R<T> {
        let forms = self.forms.get();
        if forms.only_tuples() || self.current.get().is_some() {
            return op();
        }
        let run = |r: FcnRepr| {
            self.current.set(Some(r));
            let out = op();
            self.current.set(None);
            out
        };
        self.read.set(false);
        let first = run(FcnRepr::Tuple);
        if !self.read.get() {
            return first;
        }
        let same = |a: &R<T>, b: &R<T>| match (a, b) {
            (Ok(x), Ok(y)) => x == y,
            (Err(x), Err(y)) => x == y || x.is_tlc_error() && y.is_tlc_error(),
            _ => false,
        };
        for (f, r) in [
            (Forms::LISTED, FcnRepr::DomainFcn),
            (Forms::INTERVAL, FcnRepr::IntervalFcn),
        ] {
            if forms.union(f) == forms && !same(&first, &run(r)) {
                return Err(unknown_form("in a constant").into());
            }
        }
        first
    }
}

impl FcnRepr {
    /// TLC's representation of a canonical constant function; `None` for non-functions. A
    /// `<<>>` takes the form `in_forms` gives it
    pub(crate) fn of_cv(c: &CV, ord: &TlcOrder) -> Option<Self> {
        match c {
            CV::Rec(fs) | CV::ReplayRecord(fs) if !fs.is_empty() => Some(Self::Record),
            CV::Tup(xs) if xs.is_empty() => {
                ord.empty.any_read.set(true);
                Some(ord.empty.current.get().map_or(Self::Tuple, |r| {
                    ord.empty.read.set(true);
                    r
                }))
            }
            CV::Tup(_) => Some(Self::Tuple),
            CV::Rec(_) | CV::ReplayRecord(_) | CV::Fun(_) => Some(Self::DomainFcn),
            _ => None,
        }
    }

    /// The form of a canonical constant with keys `ks`, which `CV::fun` gives it
    pub(crate) fn of_keys(ks: &[&CV]) -> Self {
        if !ks.is_empty() && ks.iter().all(|k| crate::plan::is_field(k)) {
            Self::Record
        } else if ks
            .iter()
            .enumerate()
            .all(|(i, k)| **k == CV::Int(i as i64 + 1))
        {
            Self::Tuple
        } else {
            Self::DomainFcn
        }
    }

    /// Whether `toFcnRcd()` carries an `IntervalValue` domain (`intv != null`)
    pub(crate) fn has_intv(self) -> bool {
        matches!(self, Self::Tuple | Self::IntervalFcn)
    }
}

/// What TLC's sets of tuples, sequences and records make of a function from its domain and
/// representation (`toTuple`, `toRcd`, and `SetOfTuplesValue`'s integer-domain check)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FcnDomain {
    /// `toTuple` takes it: its domain is 1..n (including empty)
    pub tuple: bool,
    /// `toRcd` takes it: not an interval-domain `FcnRcdValue`, and every key is a string
    /// (which holds for `<<>>` and `[x \in {} |-> ...]` but not `[x \in 2..1 |-> ...]`)
    pub record: bool,
    /// every key is an integer, so a set of tuples finds it outside rather than stopping
    pub ints: bool,
}

impl FcnDomain {
    pub(crate) fn of_repr<'c>(keys: impl IntoIterator<Item = &'c CV>, repr: FcnRepr) -> FcnDomain {
        let (mut ints, mut all_strs, mut all_ints) = (Vec::new(), true, true);
        for k in keys {
            match k {
                CV::Int(i) => {
                    ints.push(*i);
                    all_strs = false;
                }
                CV::Str(_) => all_ints = false,
                _ => (all_ints, all_strs) = (false, false),
            }
        }
        ints.sort_unstable();
        FcnDomain {
            tuple: all_ints && ints.iter().zip(1..).all(|(&k, i)| k == i),
            record: repr != FcnRepr::IntervalFcn && all_strs,
            ints: all_ints,
        }
    }

    pub(crate) fn of_cv(c: &CV, ord: &TlcOrder) -> Option<FcnDomain> {
        let repr = FcnRepr::of_cv(c, ord)?;
        let g = c.graph()?;
        Some(Self::of_repr(g.iter().map(|(k, _)| k), repr))
    }
}

/// Whether TLC stops on `x = y` for functions, tuples or records of representations `x` and
/// `y` whose domains `xs` and `ys` differ, before it compares any value. A non-empty record `x`
/// calls `y.toRcd()` first (stopping whenever `y` is an interval-domain function — even empty —
/// or has any non-string key). Of two domains of equal size, a tuple or interval-domain
/// function stops on keys that are not integers, untyped model values included, and otherwise
/// TLC compares the keys themselves, stopping on two it cannot compare
pub(crate) fn domains_stop(xs: &[&CV], x: FcnRepr, ys: &[&CV], y: FcnRepr) -> bool {
    let ints = |ks: &[&CV]| ks.iter().all(|k| matches!(k, CV::Int(_)));
    (x == FcnRepr::Record && !xs.is_empty() && !FcnDomain::of_repr(ys.iter().copied(), y).record)
        || (xs.len() == ys.len()
            && ((x.has_intv() && !ints(ys))
                || (y.has_intv() && !ints(xs))
                || xs.iter().any(|k| {
                    ys.iter()
                        .any(|l| clash(top_cv(k), top_cv(l)) == Some(Clash::Error))
                })))
}

/// The positions of a tuple's keys 1..n in index order
pub(crate) fn tuple_order<'c>(
    keys: impl IntoIterator<Item = &'c CV>,
) -> impl Iterator<Item = usize> {
    let mut at: Vec<(i64, usize)> = keys
        .into_iter()
        .enumerate()
        .map(|(i, k)| match k {
            CV::Int(n) => (*n, i),
            _ => (i64::MAX, i),
        })
        .collect();
    at.sort_unstable();
    at.into_iter().map(|(_, i)| i)
}

/// TLC's test that a function on the domain `dom` has the domain `d` of `[d -> r]`
/// (`SetEnumValue.equals`): sets of different sizes are unequal, and sets of one size compare
/// their sorted members pairwise, stopping on two it cannot compare, as `1` and `"a"`
pub(crate) fn fn_domain_eq(dom: &CV, d: &CV, ord: &TlcOrder) -> R<bool> {
    if eq_stops(d, dom, ord)? {
        return Err(eval_error(format!(
            "Attempted to check equality of the domain {dom} of a function with {d}"
        )));
    }
    set_eq(dom, d)
}

impl CV {
    /// The rank of a value's kind, which orders values of different kinds: an untyped model
    /// value first, as TLC orders it before any other value, tuples, records and functions
    /// as one kind, since TLC compares them as functions, and listed and described finite
    /// sets as one kind, since TLC compares them by their members
    pub(crate) fn kind(&self) -> u8 {
        match self {
            CV::Model(_) => 0,
            CV::Bool(_) => 1,
            CV::Int(_) => 2,
            CV::Str(_) => 3,
            CV::Tup(_) | CV::Rec(_) | CV::ReplayRecord(_) | CV::Fun(_) => 4,
            CV::Set(_) => 5,
            CV::Sym(_) if self.count().is_some() => 5,
            CV::Sym(_) => 6,
        }
    }

    /// Whether a set is infinite, if at all, only through `Nat` or `Int`: it is one of them,
    /// finite, or built from such sets as records, tuples, functions on a finite domain and
    /// unions, as a set of messages with a field `sv : Nat` is. Its members then pack once
    /// each such integer is given bits
    pub fn infinite_in_ints(&self) -> bool {
        let CV::Sym(s) = self else {
            return true;
        };
        match &**s {
            Sym::Nat | Sym::Int => true,
            Sym::RecSet(fs) => fs.iter().all(|(_, x)| x.infinite_in_ints()),
            Sym::Product(xs) | Sym::Cup(xs) | Sym::Union(xs) => xs.iter().all(CV::infinite_in_ints),
            Sym::FuncSet(d, c) => d.is_finite_shape() == Some(true) && c.infinite_in_ints(),
            Sym::Unlisted(x) => x.infinite_in_ints(),
            _ => self.is_finite_shape() == Some(true),
        }
    }

    /// Whether a constant set is known to have at least one member without listing it
    pub fn is_nonempty(&self) -> bool {
        match self {
            CV::Set(xs) => !xs.is_empty(),
            CV::Sym(s) => match &**s {
                Sym::Nat | Sym::Int | Sym::Str | Sym::Subset(_) | Sym::Seq(_) | Sym::Any => true,
                Sym::Interval(lo, hi) => lo <= hi,
                Sym::Product(ss) => ss.iter().all(CV::is_nonempty),
                Sym::RecSet(fs) => fs.iter().all(|(_, s)| s.is_nonempty()),
                Sym::FuncSet(d, c) => d.is_empty_set() || c.is_nonempty(),
                Sym::Cup(ss) | Sym::Union(ss) => ss.iter().any(CV::is_nonempty),
                Sym::Unlisted(x) => x.is_nonempty(),
                Sym::Perms(_) => true,
                Sym::Diff(..) => false,
            },
            _ => false,
        }
    }

    /// How many members a finite set has, counted from its description without listing it;
    /// none for an infinite set or a count past `u128`
    pub fn count(&self) -> Option<u128> {
        fn product<'a>(mut xs: impl Iterator<Item = &'a CV>) -> Option<u128> {
            xs.try_fold(1u128, |acc, x| acc.checked_mul(x.count()?))
        }
        match self {
            CV::Set(xs) => Some(xs.len() as u128),
            CV::Sym(s) => match &**s {
                Sym::Interval(lo, hi) => Some(if hi < lo {
                    0
                } else {
                    (*hi as i128 - *lo as i128 + 1) as u128
                }),
                // the one function on an empty domain, whatever the codomain; a singleton
                // codomain also has cardinality 1 regardless of domain size
                Sym::FuncSet(d, c) => match d.count() {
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
                Sym::RecSet(fs) => product(fs.iter().map(|(_, s)| s)),
                Sym::Product(ss) => product(ss.iter()),
                Sym::Subset(b) => 1u128.checked_shl(u32::try_from(b.count()?).ok()?),
                Sym::Perms(b) => (1..=b.count()?).try_fold(1u128, |acc, k| acc.checked_mul(k)),
                _ => None,
            },
            _ => None,
        }
    }

    /// How many members TLC's `size()` counts in this constant set, raising the errors it
    /// raises: an interval of more than 2^31 - 1 members, a count past TLC's 32-bit integers,
    /// a set TLC cannot list (`Nat`, `Seq(S)`, `Nat \cup {0}`) and a value that is not a
    /// set. This is what TLC observes, which differs from the mathematical size
    /// [`CV::count`] gives: TLC asks the size or emptiness of each part of a set of
    /// functions, records or tuples in its own order, so `Cardinality([0..2147483647 -> {0}])`
    /// fails on the domain's size although it is 1. A set the generator cannot count as TLC
    /// does is refused
    pub fn tlc_size(&self) -> R<u64> {
        self.tlc_size_in(None)
    }

    /// [`CV::tlc_size`] with TLC's field-name interning order for record sets
    pub fn tlc_size_in(&self, ord: Option<&TlcOrder>) -> R<u64> {
        const MAX: u64 = i32::MAX as u64;
        let over = || {
            eval_error(format!(
                "Overflow when computing the number of elements in {self}: TLC's integers are 32-bit"
            ))
        };
        let sym = match self {
            CV::Set(xs) => {
                if crate::stage::sort_stops(xs, ord.unwrap_or(&TlcOrder::default())) {
                    return Err(eval_error(
                        "Cardinality of a set with incomparable elements".into(),
                    ));
                }
                return Ok(i32::try_from(xs.len()).map_err(|_| over())? as u64);
            }
            CV::Sym(sym) => sym,
            _ => {
                return Err(eval_error(format!(
                    "Attempted to compute the number of elements of {self}, which is not a set"
                )));
            }
        };
        match &**sym {
            Sym::Interval(lo, hi) => {
                let n = self.count().expect("an interval has a count");
                if n > MAX as u128 {
                    return Err(eval_error(format!(
                        "Size of interval value exceeds the maximum representable size (32bits): {lo}..{hi}."
                    )));
                }
                Ok(n as u64)
            }
            Sym::Nat | Sym::Int | Sym::Str | Sym::Seq(_) | Sym::Any | Sym::Diff(..) => {
                Err(eval_error(format!(
                    "Attempted to compute the number of elements in {self}, which TLC cannot list"
                )))
            }
            // TLC sizes a lazy set by listing it, which fails past -maxSetSize
            Sym::Unlisted(_) => Err(format!(
                "the number of elements in {self}, which TLC lists past -maxSetSize to count"
            )
            .into()),
            // the generator keeps a union described when a side is infinite, which TLC
            // cannot list, or too large for it to list
            Sym::Cup(xs) | Sym::Union(xs) => {
                self.check_union_enumeration()?;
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
            Sym::Perms(_) => match self.count() {
                Some(n) if n <= MAX as u128 => Ok(n as u64),
                _ => Err(format!("the number of elements in {self}").into()),
            },
            Sym::Subset(b) => match b.tlc_size_in(ord)? {
                n if n >= 31 => Err(over()),
                n => Ok(1 << n),
            },
            Sym::FuncSet(d, c) => {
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
            Sym::RecSet(fs) => {
                let names: Vec<&str> = fs.iter().map(|(n, _)| n.as_str()).collect();
                if let Some(ix) = ord.and_then(|o| o.fields(&names)) {
                    let ordered: Vec<&CV> = ix.into_iter().map(|i| &fs[i].1).collect();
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
            Sym::Product(ss) => tlc_product_size(ss.iter(), &over, ord),
        }
    }

    /// Whether this value is or holds a described interval of more than 2^31 - 1 members,
    /// which stops TLC wherever it sizes, lists or orders it
    pub fn holds_unsized_interval(&self) -> bool {
        match self {
            CV::Bool(_) | CV::Int(_) | CV::Str(_) | CV::Model(_) => false,
            CV::Tup(xs) | CV::Set(xs) => xs.iter().any(CV::holds_unsized_interval),
            CV::Rec(fs) | CV::ReplayRecord(fs) => {
                fs.iter().any(|(_, v)| v.holds_unsized_interval())
            }
            CV::Fun(g) => g
                .iter()
                .any(|(k, v)| k.holds_unsized_interval() || v.holds_unsized_interval()),
            CV::Sym(s) => match &**s {
                Sym::Interval(..) => self.tlc_size().is_err(),
                Sym::Nat | Sym::Int | Sym::Str | Sym::Any => false,
                Sym::Seq(x) | Sym::Subset(x) | Sym::Perms(x) => x.holds_unsized_interval(),
                Sym::FuncSet(a, b) | Sym::Diff(a, b) => {
                    a.holds_unsized_interval() || b.holds_unsized_interval()
                }
                Sym::RecSet(fs) => fs.iter().any(|(_, v)| v.holds_unsized_interval()),
                Sym::Product(xs) | Sym::Cup(xs) | Sym::Union(xs) => {
                    xs.iter().any(CV::holds_unsized_interval)
                }
                Sym::Unlisted(x) => x.holds_unsized_interval(),
            },
        }
    }

    /// Whether this constant set is empty as TLC's `isEmpty()` tells it, raising the errors it
    /// raises: it asks an interval its size, which fails past 2^31 - 1 members, and fails on a
    /// value that is not a set and on `Any`. A union or difference, which TLC answers by
    /// listing as it built it, is refused
    pub fn tlc_is_empty(&self) -> R<bool> {
        self.tlc_is_empty_in(None)
    }

    /// [`CV::tlc_is_empty`] with TLC's field-name interning order for record sets
    pub fn tlc_is_empty_in(&self, ord: Option<&TlcOrder>) -> R<bool> {
        let sym = match self {
            CV::Set(xs) => return Ok(xs.is_empty()),
            CV::Sym(sym) => sym,
            _ => {
                return Err(eval_error(format!(
                    "Attempted to check whether {self} is empty, which is not a set"
                )));
            }
        };
        match &**sym {
            Sym::Interval(..) => Ok(self.tlc_size_in(ord)? == 0),
            // `Seq(S)` holds `<<>>`, and TLC's Sequences answers by its bound, which `Seq` sets
            // to 2^31 - 1, so never empty
            Sym::Nat | Sym::Int | Sym::Str | Sym::Seq(_) | Sym::Subset(_) | Sym::Perms(_) => {
                Ok(false)
            }
            // AnySet leaves `isEmpty` to UserObj, which fails
            Sym::Any => Err(eval_error(format!(
                "Attempted to check whether {self} is empty, which TLC does not answer"
            ))),
            Sym::FuncSet(d, c) => Ok(!d.tlc_is_empty_in(ord)? && c.tlc_is_empty_in(ord)?),
            Sym::RecSet(fs) => {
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
            Sym::Product(ss) => {
                for s in ss {
                    if s.tlc_is_empty_in(ord)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Sym::Cup(_) | Sym::Union(_) | Sym::Diff(..) | Sym::Unlisted(_) => Err(format!(
                "whether {self} is empty, which TLC answers by listing it as it built it"
            )
            .into()),
        }
    }

    /// The set of `xs`; a powerset of more than `LISTED_SUBSET_BASE` elements takes its
    /// `SUBSET b` form, the one `CV::powerset` gives it
    pub fn set(tracker: &OrderTracker, xs: Vec<CV>) -> CV {
        match Self::canonical_members(xs) {
            Ok(list) => CV::Set(list),
            Err(base) => tracker.describe(Sym::Subset(CV::Set(base))),
        }
    }

    /// Sorted members, or the base if the canonical representation is symbolic
    pub(crate) fn canonical_members(xs: Vec<CV>) -> Result<Vec<CV>, Vec<CV>> {
        let set = Self::listed(xs);
        if let Some(base) = set.powerset_base()
            && base.len() > LISTED_SUBSET_BASE
        {
            return Err(base);
        }
        let CV::Set(list) = set else { unreachable!() };
        Ok(list)
    }

    /// The set of `xs`, listed whatever it is
    pub fn listed(mut xs: Vec<CV>) -> CV {
        xs.sort();
        xs.dedup();
        CV::Set(xs)
    }

    /// `SUBSET b`, listed when `b` is listed with at most `LISTED_SUBSET_BASE` elements and
    /// held as `SUBSET b` otherwise, so the two forms never hold the same value
    pub fn powerset(tracker: &OrderTracker, b: CV) -> CV {
        // a finite base held as a description, such as [a : {1}], is listed first, so equal
        // powersets share one base
        let b = match b {
            CV::Sym(_)
                if b.count().is_some_and(|n| n <= MAX_LISTED_BASE) && !SortShape::of(&b).bad() =>
            {
                b.elems().map(CV::Set).unwrap_or(b)
            }
            b => b,
        };
        // keep SUBSET b symbolic when b has incomparable members (such as {1, TRUE}): TLC's
        // SubsetValue tests `{} \in SUBSET {1, TRUE}` by subset (vacuously TRUE) without
        // normalizing {1, TRUE}, unlike a literal listed set {{}, {TRUE}, {1}, {TRUE, 1}}
        let small =
            matches!(&b, CV::Set(xs) if xs.len() <= LISTED_SUBSET_BASE && !SortShape::of(&b).bad());
        let sub = tracker.describe(Sym::Subset(b));
        if !small {
            return sub;
        }
        match sub.elems() {
            Ok(xs) => CV::Set(xs),
            Err(_) => sub,
        }
    }

    /// The members of `b` when this listed set is `SUBSET b`: its members are sets, and there
    /// are 2^n of them for the n values they hold between them
    pub fn powerset_base(&self) -> Option<Vec<CV>> {
        let CV::Set(xs) = self else { return None };
        if !xs.len().is_power_of_two() {
            return None;
        }
        let mut all = Vec::new();
        for x in xs {
            let CV::Set(ys) = x else { return None };
            all.extend(ys.iter().cloned());
        }
        let CV::Set(b) = CV::listed(all) else {
            unreachable!()
        };
        (b.len() < usize::BITS as usize && xs.len() == 1 << b.len()).then_some(b)
    }

    /// The union of two constant sets, kept described when either is infinite, in TLC's
    /// `SetCupValue` order (the first `Reducible` operand — `Set` or `Interval` — comes first,
    /// then the other; otherwise `a` then `b`)
    pub fn cup(tracker: &OrderTracker, a: CV, b: CV) -> R<CV> {
        if let (Ok(x), Ok(y)) = (a.elems(), b.elems()) {
            return Ok(CV::set(tracker, x.into_iter().chain(y).collect()));
        }
        CV::cup_described(tracker, a, b)
    }

    /// `a \cup b` kept described, as TLC keeps a `SetCupValue` it builds lazily, which only
    /// membership tests. An empty reducible operand returns the other value unchanged.
    /// Equal operands still produce a SetCupValue
    pub fn cup_described(a: CV, b: CV) -> R<CV> {
        let reducible = |v: &CV| {
            matches!(v, CV::Set(_)) || matches!(v, CV::Sym(s) if matches!(**s, Sym::Interval(..)))
        };
        let ordered = if !reducible(&a) && reducible(&b) {
            [b, a]
        } else {
            [a, b]
        };
        for s in &ordered {
            if !matches!(s, CV::Set(_) | CV::Sym(_)) {
                return Err(format!("union of a non-set {s}").into());
            }
        }
        let [first, second] = ordered;
        if reducible(&first) && first.is_empty_set() {
            return Ok(second);
        }
        // flatten binary chains without pulling apart a UnionValue. Keep the first
        // two operands even if equal so a repeated set retains its SetCupValue
        let mut parts = Vec::new();
        for s in [first, second] {
            let mut push = |part| {
                if parts.len() < 2 || !parts.contains(&part) {
                    parts.push(part);
                }
            };
            match s {
                CV::Sym(sym) => match *sym {
                    Sym::Cup(xs) => xs.into_iter().for_each(push),
                    other => push(CV::Sym(Box::new(other))),
                },
                other => push(other),
            }
        }
        Ok(CV::Sym(Box::new(Sym::Cup(parts))))
    }

    /// Both union classes implement Enumerable. Their enumerators can fail on an
    /// operand even when the union is finite, as with the sequences over an empty set
    pub(crate) fn check_union_enumeration(&self) -> R<()> {
        if matches!(self, CV::Sym(s) if matches!(**s, Sym::Cup(_) | Sym::Union(_))) {
            let budget = warpspec_value::Budget::OUTSIDE_EVAL;
            let value = self.to_value(&warpspec_value::Interner::default(), budget)?;
            if warpspec_value::definitely_non_enumerable(&value, budget)? {
                return Err(eval_error(format!("Attempted to enumerate {self}")));
            }
        }
        Ok(())
    }

    pub(crate) fn field_text(fs: &[(Name, CV)]) -> Vec<(String, CV)> {
        fs.iter().map(|(k, v)| (k.to_string(), v.clone())).collect()
    }
    pub(crate) fn has_field_name(&self, name: &str) -> bool {
        matches!(self, CV::Set(names) if names.iter().any(|x| matches!(x, CV::Str(s) if s == name)))
    }
    /// A record read from input, before the compiler can normalize or intern it
    pub fn try_rec(fs: Vec<(Name, CV)>) -> R<CV> {
        Self::input_record(fs, RecordMode::Compile)
    }

    /// Finalizers replay interpreted inputs without building a packed model
    pub(crate) fn input_record(mut fs: Vec<(Name, CV)>, mode: RecordMode<'_>) -> R<CV> {
        fs.sort_by(|a, b| a.0.cmp(&b.0));
        Record::in_order(fs, mode)
    }

    /// Rebuild a record from known fields of a compiled shape or a built-in record
    pub fn rec(fs: Vec<(Name, CV)>) -> CV {
        Self::try_rec(fs).expect("compiled record fields are TLC identifiers")
    }

    /// A function from its graph; domain 1..n (or empty) becomes a tuple, and a nonempty
    /// domain of field names a record, which has the same printed form
    pub fn fun(mut kv: Vec<(CV, CV)>) -> CV {
        kv.sort_by(|a, b| a.0.cmp(&b.0));
        kv.dedup_by(|a, b| a.0 == b.0);
        let is_seq = kv
            .iter()
            .enumerate()
            .all(|(i, (k, _))| *k == CV::Int(i as i64 + 1));
        if is_seq {
            return CV::Tup(kv.into_iter().map(|(_, v)| v).collect());
        }
        if kv.iter().all(|(k, _)| crate::plan::is_field(k)) {
            return CV::Rec(Record(
                kv.into_iter()
                    .map(|(k, v)| match k {
                        CV::Str(n) => (n, v),
                        _ => unreachable!(),
                    })
                    .collect(),
                None,
            ));
        }
        CV::Fun(kv)
    }

    pub fn as_int(&self) -> R<i64> {
        match self {
            CV::Int(i) => Ok(*i),
            _ => Err(format!("expected an integer, got {self}").into()),
        }
    }

    /// Whether this record carries an integer that arithmetic can change in a map key
    pub(crate) fn numeric_record(&self) -> bool {
        matches!(self, CV::Rec(_) | CV::ReplayRecord(_)) && self.int_extent().is_some()
    }

    /// The least and greatest integers anywhere in the value, through records, tuples,
    /// functions and sets; None when it holds none
    pub fn int_extent(&self) -> Option<(i64, i64)> {
        let join = |a: Option<(i64, i64)>, b: Option<(i64, i64)>| match (a, b) {
            (Some((l, h)), Some((m, k))) => Some((l.min(m), h.max(k))),
            (a, b) => a.or(b),
        };
        match self {
            CV::Int(i) => Some((*i, *i)),
            CV::Tup(xs) | CV::Set(xs) => xs.iter().map(CV::int_extent).fold(None, join),
            CV::Rec(fs) | CV::ReplayRecord(fs) => {
                fs.iter().map(|(_, x)| x.int_extent()).fold(None, join)
            }
            CV::Fun(kv) => kv
                .iter()
                .map(|(k, x)| join(k.int_extent(), x.int_extent()))
                .fold(None, join),
            CV::Bool(_) | CV::Str(_) | CV::Model(_) | CV::Sym(_) => None,
        }
    }

    pub fn as_bool(&self) -> R<bool> {
        match self {
            CV::Bool(b) => Ok(*b),
            _ => Err(format!("expected a boolean, got {self}").into()),
        }
    }

    /// The function's graph, viewing a tuple as a function on 1..n
    pub fn graph(&self) -> Option<Vec<(CV, CV)>> {
        match self {
            CV::Fun(kv) => Some(kv.clone()),
            CV::Tup(xs) => Some(
                xs.iter()
                    .enumerate()
                    .map(|(i, v)| (CV::Int(i as i64 + 1), v.clone()))
                    .collect(),
            ),
            CV::Rec(fs) | CV::ReplayRecord(fs) => Some(
                fs.iter()
                    .map(|(k, v)| (CV::Str(k.clone()), v.clone()))
                    .collect(),
            ),
            _ => None,
        }
    }

    /// The fields of this value as TLC converts it to a record: a record, or a function on strings,
    /// the empty function being the empty record. None for anything else
    pub(crate) fn record_fields(&self) -> Option<Vec<(String, CV)>> {
        let fs = match self {
            CV::Rec(fs) | CV::ReplayRecord(fs) => CV::field_text(fs),
            CV::Tup(xs) if xs.is_empty() => Vec::new(),
            CV::Fun(kv) => kv
                .iter()
                .map(|(k, v)| match k {
                    CV::Str(s) => Some((s.to_string(), v.clone())),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?,
            _ => return None,
        };
        Some(fs)
    }

    pub fn apply(&self, arg: &CV) -> R<CV> {
        match (self, arg) {
            (CV::Tup(xs), CV::Int(i)) if *i >= 1 && (*i as usize) <= xs.len() => {
                Ok(xs[*i as usize - 1].clone())
            }
            (CV::Rec(fs) | CV::ReplayRecord(fs), CV::Str(k)) => fs
                .iter()
                .find(|(n, _)| n == k)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| eval_error(format!("no field {k}"))),
            (CV::Fun(kv), _) => kv
                .iter()
                .find(|(k, _)| k == arg)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| eval_error(format!("{arg} not in the domain of {self}"))),
            _ => Err(eval_error(format!("cannot apply {self} to {arg}"))),
        }
    }

    pub fn field(&self, f: &str) -> R<CV> {
        match self {
            CV::Rec(fs) | CV::ReplayRecord(fs) => fs
                .iter()
                .find(|(n, _)| n == f)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| eval_error(format!("no field {f} in {self}"))),
            CV::Fun(kv) => kv
                .iter()
                .find_map(|(k, v)| matches!(k, CV::Str(n) if n == f).then(|| v.clone()))
                .ok_or_else(|| eval_error(format!("\"{f}\" not in the domain of {self}"))),
            // TLC's error, as selecting a field is applying the record to its name
            _ => Err(eval_error(format!("field {f} of a non-record {self}"))),
        }
    }

    /// The elements of a finite set, enumerating symbolic sets when they are finite
    pub fn elems(&self) -> R<Vec<CV>> {
        match self {
            CV::Set(xs) => Ok(xs.clone()),
            CV::Sym(description) => match &**description {
                // listed one at a time by `members`, in value order
                Sym::FuncSet(..) | Sym::RecSet(_) | Sym::Product(_) => {
                    let CV::Set(xs) = CV::set(&description.tracker, self.members()?.collect())
                    else {
                        unreachable!()
                    };
                    Ok(xs)
                }
                Sym::Subset(s) => {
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
                        out.push(CV::set(
                            &description.tracker,
                            base.iter()
                                .enumerate()
                                .filter(|(i, _)| m >> i & 1 == 1)
                                .map(|(_, v)| v.clone())
                                .collect(),
                        ));
                    }
                    let CV::Set(xs) = CV::listed(out) else {
                        unreachable!()
                    };
                    Ok(xs)
                }
                Sym::Perms(b) => Err(format!(
                    "Permutations of {} elements is too large to list",
                    b.elems()?.len()
                )
                .into()),
                Sym::Nat
                | Sym::Int
                | Sym::Str
                | Sym::Seq(_)
                | Sym::Cup(_)
                | Sym::Union(_)
                | Sym::Diff(..) => Err(format!("cannot enumerate the infinite set {self}").into()),
                Sym::Unlisted(_) => Err(format!(
                    "listing {self}, which TLC keeps lazy and fails to list past -maxSetSize"
                )
                .into()),
                // TLC stops on any use of Any that lists it, such as its emptiness
                Sym::Any => Err(eval_error("Shouldn't enumerate the value ANY".into())),
                // TLC walks an interval without a `ValueVec`, so listing one is no error of
                // TLC's: an operation that walks it, as `\subseteq` does, handles it itself,
                // and the generator refuses one that would list it
                Sym::Interval(lo, hi) => Err(format!(
                    "listing the interval {lo}..{hi}, past -maxSetSize, which the generator keeps \
                     described"
                )
                .into()),
            },
            _ => Err(format!("expected a set, got {self}").into()),
        }
    }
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

impl CV {
    /// Whether TLC's outer value class for this constant implements `Enumerable`
    pub fn tlc_enumerable_class(&self) -> TlcEnumerableClass {
        match self {
            CV::Set(_) => TlcEnumerableClass::Enumerable,
            CV::Sym(sym) => match &**sym {
                Sym::Nat | Sym::Int | Sym::Str | Sym::Seq(_) | Sym::Any => {
                    TlcEnumerableClass::NonEnumerable
                }
                Sym::Product(_)
                | Sym::FuncSet(..)
                | Sym::RecSet(_)
                | Sym::Subset(_)
                | Sym::Perms(_)
                | Sym::Cup(_)
                | Sym::Union(_)
                | Sym::Diff(..)
                // `IntervalValue`, and the lazy `SetCapValue`, `SetDiffValue` and `UnionValue`
                // an unlisted set stands for, are each an `EnumerableValue`
                | Sym::Interval(..)
                | Sym::Unlisted(_) => TlcEnumerableClass::Enumerable,
            },
            CV::Int(_)
            | CV::Bool(_)
            | CV::Str(_)
            | CV::Model(_)
            | CV::Tup(_)
            | CV::Rec(_)
            | CV::ReplayRecord(_)
            | CV::Fun(_) => TlcEnumerableClass::NonEnumerable,
        }
    }

    /// The members of a constant set in TLC's order as a quantifier, `{e : x \in S}` or
    /// `x \in S` in Init walks them: an interval past `-maxSetSize`, which TLC enumerates
    /// with no `ValueVec`, is walked up to [`MAX_INTERVAL_WALK`] members and refused past it,
    /// so a `ValueVec` the walk fills raises TLC's error where TLC does
    pub fn walk(&self) -> R<Vec<CV>> {
        let CV::Sym(sym) = self else {
            return self.elems();
        };
        let Sym::Interval(lo, hi) = **sym else {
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
        Ok((lo..=hi).map(CV::Int).collect())
    }

    /// `self \subseteq s` for a constant set `self`, as TLC's `isSubsetEq` decides it: each
    /// member in order tested for membership in `s`. An interval is walked without listing
    /// it, and a walk past [`MAX_INTERVAL_WALK`] members is refused
    pub fn subseteq(&self, s: &CV) -> R<bool> {
        self.subseteq_in(s, None)
    }

    /// [`CV::subseteq`] with TLC's field-name interning order for record sets
    pub fn subseteq_in(&self, s: &CV, ord: Option<&TlcOrder>) -> R<bool> {
        let unknown = TlcOrder::default();
        let ord = ord.unwrap_or(&unknown);
        let CV::Sym(sym) = self else {
            for x in self.elems()? {
                if !x.member(s, ord)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        };
        let Sym::Interval(lo, hi) = **sym else {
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
            if !CV::Int(i).member(s, ord)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether this is TLC's `Any`
    pub fn is_any(&self) -> bool {
        matches!(self, CV::Sym(s) if matches!(**s, Sym::Any))
    }

    /// The members of a finite set one at a time, in the value order `elems` lists them, a
    /// described function, record or tuple set's built as they are taken rather than listed
    /// first: a filter over millions of records holds only those it keeps
    pub fn members(&self) -> R<Box<dyn Iterator<Item = CV>>> {
        let CV::Sym(s) = self else {
            return Ok(Box::new(self.elems()?.into_iter()));
        };
        if matches!(&**s, Sym::FuncSet(..) | Sym::RecSet(_) | Sym::Product(_)) && self.too_many() {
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
            Sym::FuncSet(d, c) => {
                let d = d.elems()?;
                // [{} -> C] is {<<>>} whatever C is, an infinite C included
                let c = if d.is_empty() { Vec::new() } else { c.elems()? };
                Box::new(
                    Choices::new(vec![c; d.len()])
                        .map(move |vs| CV::fun(d.iter().cloned().zip(vs).collect())),
                )
            }
            Sym::RecSet(fs) => {
                let mut fs = fs.clone();
                s.tracker.ranks.sort_fields(&mut fs);
                let mut parts = Vec::new();
                for (_, s) in &fs {
                    parts.push(s.elems()?);
                }
                let names: Vec<Name> = fs
                    .into_iter()
                    .map(|(n, _)| Name::new(n, &s.tracker))
                    .collect();
                Box::new(
                    Choices::new(parts)
                        .map(move |vs| CV::rec(names.iter().cloned().zip(vs).collect())),
                )
            }
            Sym::Product(ss) => {
                let mut parts = Vec::new();
                for s in ss {
                    parts.push(s.elems()?);
                }
                Box::new(Choices::new(parts).map(CV::Tup))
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
    pub fn brief(&self) -> String {
        let all = |xs: &[CV], sep: &str| xs.iter().map(CV::brief).collect::<Vec<_>>().join(sep);
        match self {
            CV::Set(xs)
                if xs.len() > 2
                    && xs.iter().enumerate().all(|(i, x)| match (x, &xs[0]) {
                        (CV::Int(x), CV::Int(lo)) => *x == lo + i as i64,
                        _ => false,
                    }) =>
            {
                format!("{}..{}", xs[0], xs[xs.len() - 1])
            }
            CV::Set(xs) if xs.len() > 8 => {
                format!("{{{}, ... ({} members)}}", all(&xs[..3], ", "), xs.len())
            }
            CV::Set(xs) => format!("{{{}}}", all(xs, ", ")),
            CV::Sym(s) => match &**s {
                Sym::Nat => "Nat".into(),
                Sym::Int => "Int".into(),
                Sym::Str => "STRING".into(),
                Sym::Any => "ANY".into(),
                Sym::Seq(e) => format!("Seq({})", e.brief()),
                Sym::FuncSet(d, c) => format!("[{} -> {}]", d.brief(), c.brief()),
                Sym::Subset(b) => format!("SUBSET {}", b.brief()),
                Sym::RecSet(fs) => format!(
                    "[{}]",
                    fs.iter()
                        .map(|(n, x)| format!("{n} : {}", x.brief()))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Sym::Product(xs) => all(xs, " \\X "),
                Sym::Cup(xs) => all(xs, " \\cup "),
                Sym::Union(xs) => format!("UNION {{{}}}", all(xs, ", ")),
                Sym::Unlisted(x) => x.brief(),
                Sym::Diff(a, b) => format!("{} \\ {}", a.brief(), b.brief()),
                Sym::Perms(b) => format!("Permutations({})", b.brief()),
                Sym::Interval(lo, hi) => format!("{lo}..{hi}"),
            },
            _ => self.to_string(),
        }
    }

    /// Whether this constant set is structurally empty without listing its members
    pub fn is_empty_set(&self) -> bool {
        match self {
            CV::Set(xs) => xs.is_empty(),
            CV::Sym(s) => match &**s {
                Sym::Interval(lo, hi) => hi < lo,
                Sym::Product(ss) => ss.iter().any(CV::is_empty_set),
                Sym::RecSet(fs) => fs.iter().any(|(_, x)| x.is_empty_set()),
                Sym::FuncSet(d, c) => d.is_nonempty() && c.is_empty_set(),
                Sym::Cup(ss) | Sym::Union(ss) => ss.iter().all(CV::is_empty_set),
                Sym::Unlisted(x) => x.is_empty_set(),
                Sym::Nat
                | Sym::Int
                | Sym::Str
                | Sym::Subset(_)
                | Sym::Seq(_)
                | Sym::Perms(_)
                | Sym::Diff(..)
                | Sym::Any => false,
            },
            _ => false,
        }
    }

    /// Whether a constant set is mathematically finite, determined purely from its shape without
    /// invoking TLC's `isEmpty()` or `size()` evaluation rules (so internal representation checks
    /// never raise 32-bit interval overflow or `Seq` cardinality errors). Returns `None` for
    /// non-sets or sets whose finiteness is indeterminate from shape alone
    pub fn is_finite_shape(&self) -> Option<bool> {
        match self {
            CV::Set(_) => Some(true),
            CV::Sym(sym) => match &**sym {
                Sym::Nat | Sym::Int | Sym::Str | Sym::Any => Some(false),
                Sym::Interval(..) | Sym::Unlisted(_) | Sym::Perms(_) => Some(true),
                Sym::Seq(e) => {
                    if e.is_empty_set() {
                        Some(true)
                    } else if e.is_nonempty() {
                        Some(false)
                    } else {
                        None
                    }
                }
                Sym::FuncSet(d, c) => {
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
                Sym::Subset(b) => b.is_finite_shape(),
                Sym::RecSet(fs) => {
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
                Sym::Product(xs) => {
                    if xs.iter().any(CV::is_empty_set) {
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
                    } else if xs.iter().all(CV::is_nonempty) {
                        Some(false)
                    } else {
                        None
                    }
                }
                Sym::Cup(xs) | Sym::Union(xs) => {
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
                Sym::Diff(a, b) => match a.is_finite_shape()? {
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
    pub fn finite(&self) -> R<bool> {
        self.finite_in(None)
    }

    /// [`CV::finite`] with TLC's field-name interning order for record sets
    pub fn finite_in(&self, ord: Option<&TlcOrder>) -> R<bool> {
        Ok(match self {
            CV::Set(_) => true,
            CV::Sym(sym) => match &**sym {
                Sym::Nat | Sym::Int | Sym::Str | Sym::Any => false,
                Sym::Interval(..) | Sym::Unlisted(_) => true,
                // only <<>> is a sequence over the empty set; TLC's Sequences.isFinite checks
                // range.isFinite() && range.isEmpty()
                Sym::Seq(e) => e.finite_in(ord)? && e.tlc_is_empty_in(ord)?,
                Sym::FuncSet(d, c) => {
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
                Sym::Subset(b) => b.finite_in(ord)?,
                Sym::RecSet(fs) => {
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
                Sym::Product(xs) => {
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
                Sym::Cup(xs) | Sym::Union(xs) => {
                    for x in xs {
                        if !x.finite_in(ord)? {
                            return Ok(false);
                        }
                    }
                    true
                }
                Sym::Diff(a, b) => {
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
                Sym::Perms(_) => true,
            },
            _ => return Err(eval_error(format!("IsFiniteSet of a non-set {self}"))),
        })
    }

    /// Membership in a constant set, symbolic or listed, as TLC tests it: `ord` is the order
    /// it compares a record's fields in
    pub fn member(&self, s: &CV, ord: &TlcOrder) -> R<bool> {
        ord.empty.in_forms(|| self.member_as(s, ord))
    }

    /// Membership in a constant set as a quiet test (`holds`) sees it, where the caller
    /// raises TLC's errors apart: a listed set is searched without the comparisons that may
    /// stop TLC, and a described set is tested as `member` tests it
    pub fn holds_in(&self, s: &CV, ord: &TlcOrder) -> R<bool> {
        ord.empty.in_forms(|| match s {
            CV::Set(xs) => Ok(xs.binary_search(self).is_ok()),
            _ => self.member(s, ord),
        })
    }

    fn member_as(&self, s: &CV, ord: &TlcOrder) -> R<bool> {
        // TLC compares the value with the members it searches, and an interval of more than
        // 2^31 - 1 members stops it when sized, which the search here does not model
        if matches!(s, CV::Set(xs) if !xs.is_empty())
            && (self.holds_unsized_interval()
                || matches!(s, CV::Set(xs) if xs.iter().any(CV::holds_unsized_interval)))
        {
            return Err(format!(
                "membership of {self} in {s}, which compares an interval TLC cannot size"
            )
            .into());
        }
        match s {
            CV::Set(xs) => {
                // TLC searches a set the spec writes by asking each member whether it equals
                // the value, and stops on comparing two values it does not compare, at the top
                // or inside, as `{} \in 1..4` and `<<1>> \in {<<TRUE>>}` do
                let found = xs.binary_search(self).is_ok();
                // xs is sorted by CV::kind(): Bool(1), Int(2) and Str(3) each occupy a
                // contiguous range, so a matching primitive can never stop on any member
                let same_prim = matches!(
                    (self, xs.first(), xs.last()),
                    (CV::Bool(_), Some(CV::Bool(_)), Some(CV::Bool(_)))
                        | (CV::Int(_), Some(CV::Int(_)), Some(CV::Int(_)))
                        | (CV::Str(_), Some(CV::Str(_)), Some(CV::Str(_)))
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
            CV::Sym(sym) => match &**sym {
                Sym::Any => Ok(true),
                // TLC tests membership in a lazy set without listing it
                Sym::Unlisted(x) => self.member(x, ord),
                Sym::Interval(lo, hi) => match self {
                    CV::Int(i) => Ok(*lo <= *i && *i <= *hi),
                    CV::Model(m) if model_type(m).is_none() => Ok(false),
                    _ if hi < lo => Ok(false),
                    _ => Err(eval_error(format!(
                        "{self} compared with the members of {s}"
                    ))),
                },
                // Nat, Int, STRING and Seq(S) are UserObj module sets whose member() throws
                // EvalException directly (exit 255 in Next), whereas composite set values wrap
                // inner exceptions in FingerprintException (exit 75 in Next)
                Sym::Nat | Sym::Int | Sym::Str => match (&**sym, self) {
                    (Sym::Nat, CV::Int(i)) => Ok(*i >= 0),
                    (Sym::Int, CV::Int(_)) | (Sym::Str, CV::Str(_)) => Ok(true),
                    // an untyped model value is in none of them, and a typed one stops TLC
                    // ("Attempted to check if the typed model value a_A is an element of")
                    _ => self.wrong_kind_module(s),
                },
                // TLC takes only a function on 1..n, stopping with a module error on any other
                // and propagating each element's own membership error without wrapping
                Sym::Seq(e) => match self.tuple_graph(ord) {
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
                Sym::FuncSet(d, c) => {
                    let Some(g) = self.graph() else {
                        return self.outside_fn_set();
                    };
                    let dom = CV::set(&ord.tracker, g.iter().map(|(k, _)| k.clone()).collect());
                    if !fn_domain_eq(&dom, d, ord).map_err(demote_module_err)? {
                        return Ok(false);
                    }
                    let keys: Vec<&CV> = g.iter().map(|(k, _)| k).collect();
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
                Sym::Subset(b) => {
                    let owned;
                    let xs: &[CV] = match self {
                        CV::Set(xs) => xs,
                        // an interval past -maxSetSize is walked in its order, never listed
                        CV::Sym(i) if matches!(**i, Sym::Interval(..)) => {
                            return self.subseteq_in(b, Some(ord)).map_err(demote_module_err);
                        }
                        // a described set, such as SUBSET (1..13), by its members, refused when it
                        // has too many to list
                        CV::Sym(_) => {
                            owned = self.elems()?;
                            &owned
                        }
                        _ => return self.wrong_kind(s),
                    };
                    // when no member of either set can fail comparison with any other, binary
                    // search matches TLC in O(|xs| log |bs|) instead of scanning bs per element
                    if let CV::Set(bs) = b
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
                Sym::RecSet(fs) => match (self.graph(), FcnDomain::of_cv(self, ord)) {
                    (Some(g), Some(dom)) if dom.record => {
                        let rf: Vec<(String, CV)> = g
                            .into_iter()
                            .filter_map(|(k, v)| match k {
                                CV::Str(n) => Some((n.into_text(), v)),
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
                        let mut by_name: BTreeMap<&str, &CV> =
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
                Sym::Cup(ss) | Sym::Union(ss) => {
                    for s in ss {
                        if self.member(s, ord).map_err(demote_module_err)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Sym::Diff(a, b) => Ok(self.member(a, ord).map_err(demote_module_err)?
                    && !self.member(b, ord).map_err(demote_module_err)?),
                // a bijection on b: its domain is b and its values are b, each once
                Sym::Perms(b) => {
                    let Some(g) = self.graph() else {
                        return Ok(false);
                    };
                    let dom = CV::set(&ord.tracker, g.iter().map(|(k, _)| k.clone()).collect());
                    let range = CV::set(&ord.tracker, g.iter().map(|(_, v)| v.clone()).collect());
                    Ok(set_eq(&dom, b)? && set_eq(&range, b)?)
                }
                // TLC takes a tuple, finds any other function on integers outside, and stops
                // on any other value
                Sym::Product(ss) => match (self.tuple_graph(ord), self.graph()) {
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

/// Whether structural equality agrees with TLC in either direction without building
/// function graphs. A mismatch of record domains or tuple lengths ends the comparison
/// before any values. Otherwise every pair must compare safely in any evaluation order
pub(crate) fn flat_comparable(a: &CV, b: &CV) -> bool {
    match (a, b) {
        (
            CV::Bool(_) | CV::Int(_) | CV::Str(_) | CV::Model(_),
            CV::Bool(_) | CV::Int(_) | CV::Str(_) | CV::Model(_),
        ) => clash(top_cv(a), top_cv(b)) != Some(Clash::Error),
        (CV::Tup(xs), CV::Tup(ys)) => {
            xs.len() != ys.len() || xs.iter().zip(ys).all(|(x, y)| flat_comparable(x, y))
        }
        (CV::Rec(xs) | CV::ReplayRecord(xs), CV::Rec(ys) | CV::ReplayRecord(ys)) => {
            xs.len() != ys.len()
                || xs.iter().zip(ys).any(|((m, _), (n, _))| m != n)
                || xs
                    .iter()
                    .zip(ys)
                    .all(|((_, x), (_, y))| flat_comparable(x, y))
        }
        _ => false,
    }
}

/// Whether TLC's `a = b` stops with its error: on two kinds it does not compare, at the top
/// or at a pair of members it reaches, in its order `ord`, before the first that differ.
/// Where that order is not known, a pair that stops TLC is taken to stop it wherever it is,
/// so the order never hides an error
pub fn eq_stops(a: &CV, b: &CV, ord: &TlcOrder) -> R<bool> {
    ord.empty.in_forms(|| Ok(stops_eq(a, b, ord)))
}

/// `eq_stops` in the form of `<<>>` the caller chose
fn stops_eq(a: &CV, b: &CV, ord: &TlcOrder) -> bool {
    match clash(top_cv(a), top_cv(b)) {
        Some(Clash::Error) => return true,
        Some(Clash::Unequal) => return false,
        None => {}
    }
    match (a, b) {
        // two sets of sequences compare their element sets
        (CV::Sym(x), CV::Sym(y)) if matches!((&**x, &**y), (Sym::Seq(_), Sym::Seq(_))) => {
            let (Sym::Seq(p), Sym::Seq(q)) = (&**x, &**y) else {
                unreachable!()
            };
            stops_eq(p, q, ord)
        }
        (CV::Sym(x), CV::Sym(y)) => match (java_set(x), java_set(y)) {
            (Some(p), Some(q)) => p != q,
            (None, None) => false,
            _ => true,
        },
        (CV::Sym(x), _) | (_, CV::Sym(x)) => java_set(x).is_some(),
        // TLC normalizes both sets before it compares their sizes, so either one it cannot
        // sort stops it, as `{1, TRUE} = {1, TRUE}` does
        (CV::Set(xs), CV::Set(ys)) => {
            crate::stage::sort_stops(xs, ord)
                || crate::stage::sort_stops(ys, ord)
                || xs.len() == ys.len()
                    && ordered_stop(
                        &xs.iter().collect::<Vec<_>>(),
                        &ys.iter().collect::<Vec<_>>(),
                        ord,
                    )
        }
        _ => match (a.graph(), b.graph()) {
            (Some(g), Some(h)) => {
                let ks: Vec<&CV> = g.iter().map(|(k, _)| k).collect();
                let ls: Vec<&CV> = h.iter().map(|(l, _)| l).collect();
                if ks != ls {
                    let ra = FcnRepr::of_cv(a, ord).unwrap_or(FcnRepr::DomainFcn);
                    let rb = FcnRepr::of_cv(b, ord).unwrap_or(FcnRepr::DomainFcn);
                    if domains_stop(&ks, ra, &ls, rb) {
                        return true;
                    }
                    if ks.len() != ls.len() {
                        return false;
                    }
                    return ordered_stop(&ks, &ls, ord);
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
fn ordered_stop(xs: &[&CV], ys: &[&CV], ord: &TlcOrder) -> bool {
    match (ord.members(xs), ord.members(ys)) {
        (Some(i), Some(j)) => pairs_stop(i.iter().zip(&j).map(|(&p, &q)| (xs[p], ys[q])), ord),
        _ => xs.iter().any(|x| ys.iter().any(|y| stops_eq(x, y, ord))),
    }
}

/// Which of the sets TLC implements in Java, which compare with no set but one of their own
/// kind, `s` is; Nat and Int compare with each other
pub(crate) fn java_set(s: &Sym) -> Option<u8> {
    match s {
        Sym::Nat | Sym::Int => Some(0),
        Sym::Str => Some(1),
        Sym::Seq(_) => Some(2),
        Sym::Any => Some(3),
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
    Fun(Box<SortShape>, BTreeMap<CV, SortShape>),
    /// values TLC may fail to compare
    Bad,
}

impl SortShape {
    pub(crate) fn of(c: &CV) -> SortShape {
        let fun = |dom: SortShape, kv: BTreeMap<CV, SortShape>| SortShape::Fun(Box::new(dom), kv);
        match c {
            CV::Bool(_) => SortShape::Bool,
            CV::Int(_) => SortShape::Int,
            CV::Str(_) => SortShape::Str,
            CV::Model(m) => model_type(m).map_or(SortShape::Any, SortShape::Model),
            CV::Tup(xs) => fun(
                if xs.is_empty() {
                    SortShape::Any
                } else {
                    SortShape::Int
                },
                (1..)
                    .zip(xs)
                    .map(|(i, x)| (CV::Int(i), SortShape::of(x)))
                    .collect(),
            ),
            CV::Rec(fs) | CV::ReplayRecord(fs) => fun(
                if fs.is_empty() {
                    SortShape::Any
                } else {
                    SortShape::Str
                },
                fs.iter()
                    .map(|(n, x)| (CV::Str(n.clone()), SortShape::of(x)))
                    .collect(),
            ),
            CV::Fun(kv) => fun(
                SortShape::all(kv.iter().map(|(k, _)| k)),
                kv.iter()
                    .map(|(k, x)| (k.clone(), SortShape::of(x)))
                    .collect(),
            ),
            CV::Set(xs) => SortShape::Set(Box::new(SortShape::all(xs.iter()))),
            // Java sets such as `Seq({})` compare only with their own kind even when finite
            CV::Sym(s) if java_set(s).is_some() => SortShape::Bad,
            CV::Sym(_) => match (c.is_finite_shape(), c.elems()) {
                (Some(true), Ok(xs)) => SortShape::of(&CV::Set(xs)),
                _ => SortShape::Bad,
            },
        }
    }

    /// The shape of values that compare with every one of `xs`
    pub(crate) fn all<'c>(xs: impl Iterator<Item = &'c CV>) -> SortShape {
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
fn pairs_stop<'a>(pairs: impl Iterator<Item = (&'a CV, &'a CV)>, ord: &TlcOrder) -> bool {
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

/// Compares two functions as TLC does: by domain size, then the domains element by
/// element, then the values; `key` and `val` compare the `i`th key and value
fn cmp_fun(
    n: usize,
    m: usize,
    key: impl Fn(usize) -> Ordering,
    val: impl Fn(usize) -> Ordering,
) -> Ordering {
    n.cmp(&m)
        .then_with(|| {
            (0..n)
                .map(&key)
                .find(|o| o.is_ne())
                .unwrap_or(Ordering::Equal)
        })
        .then_with(|| {
            (0..n)
                .map(&val)
                .find(|o| o.is_ne())
                .unwrap_or(Ordering::Equal)
        })
}

impl Ord for CV {
    fn cmp(&self, o: &Self) -> Ordering {
        match (self, o) {
            (CV::Bool(a), CV::Bool(b)) => a.cmp(b),
            (CV::Int(a), CV::Int(b)) => a.cmp(b),
            (CV::Str(a), CV::Str(b)) | (CV::Model(a), CV::Model(b)) => a.cmp(b),
            (CV::Tup(a), CV::Tup(b)) | (CV::Set(a), CV::Set(b)) => {
                a.len().cmp(&b.len()).then_with(|| a.cmp(b))
            }
            (CV::Rec(a), CV::Rec(b)) | (CV::ReplayRecord(a), CV::ReplayRecord(b)) => cmp_fun(
                a.len(),
                b.len(),
                |i| a[i].0.cmp(&b[i].0),
                |i| a[i].1.cmp(&b[i].1),
            ),
            (CV::Fun(a), CV::Fun(b)) => cmp_fun(
                a.len(),
                b.len(),
                |i| a[i].0.cmp(&b[i].0),
                |i| a[i].1.cmp(&b[i].1),
            ),
            // break ties for noncanonical graphs so ordering agrees with value equality
            (
                CV::Tup(_) | CV::Rec(_) | CV::ReplayRecord(_) | CV::Fun(_),
                CV::Tup(_) | CV::Rec(_) | CV::ReplayRecord(_) | CV::Fun(_),
            ) => {
                let (a, b) = (self.graph().unwrap(), o.graph().unwrap());
                cmp_fun(
                    a.len(),
                    b.len(),
                    |i| a[i].0.cmp(&b[i].0),
                    |i| a[i].1.cmp(&b[i].1),
                )
                .then_with(|| self.fun_form().cmp(&o.fun_form()))
            }
            // values of different kinds order by kind before any form compares them, so two
            // descriptions, one finite and one not, cannot order apart from their kinds
            _ if self.kind() != o.kind() => self.kind().cmp(&o.kind()),
            _ if self.kind() == 5 => cmp_sets(self, o),
            (CV::Sym(a), CV::Sym(b)) => a.cmp(b),
            _ => self.kind().cmp(&o.kind()),
        }
    }
}

/// The most members two finite sets of one size may have for their order to list them
const MAX_ORDER_LIST: u128 = 1 << 16;

/// Records a comparison which cannot follow TLC in this generation
#[derive(Clone, Debug, Default)]
pub struct OrderTracker {
    /// Retries share a domain. Unscoped literal values use lexical order
    pub(crate) domain: Option<std::rc::Rc<()>>,
    pub(crate) ranks: warpspec_sema::TlcNameOrder,
    pub(crate) pending: std::rc::Rc<RefCell<Option<String>>>,
}

impl OrderTracker {
    fn domain_key(&self) -> Option<*const ()> {
        self.domain.as_ref().map(std::rc::Rc::as_ptr)
    }

    pub(crate) fn take(&self) -> Option<String> {
        self.pending.take()
    }

    pub(crate) fn undecided(&self) -> bool {
        self.pending.borrow().is_some()
    }

    pub(crate) fn describe(&self, value: Sym) -> CV {
        CV::Sym(Description {
            value: Box::new(value),
            tracker: self.clone(),
        })
    }

    fn record(&self, a: &CV, b: &CV) {
        if !self.undecided() {
            let short = |v: &CV| {
                let s = v.to_string();
                match s.char_indices().nth(120) {
                    Some((i, _)) => format!("{}...", &s[..i]),
                    None => s,
                }
            };
            self.pending
                .replace(Some(format!("{} and {}", short(a), short(b))));
        }
    }
}

/// A described set carries the comparison sink even inside an ordered collection
#[derive(Clone)]
pub struct Description {
    value: Box<Sym>,
    pub(crate) tracker: OrderTracker,
}

impl std::ops::Deref for Description {
    type Target = Sym;
    fn deref(&self) -> &Sym {
        &self.value
    }
}

impl AsRef<Sym> for Description {
    fn as_ref(&self) -> &Sym {
        self
    }
}

impl fmt::Debug for Description {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.value.fmt(f)
    }
}

impl PartialEq for Description {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}
impl Eq for Description {}
impl std::hash::Hash for Description {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.value.hash(state);
    }
}

/// The members of a finite set of `n` members in order, when few enough to list
fn listing(s: &CV, n: u128) -> Option<Vec<CV>> {
    match s {
        CV::Set(xs) => Some(xs.clone()),
        _ if n <= MAX_ORDER_LIST => s.elems().ok(),
        _ => None,
    }
}

/// Two finite sets, either listed or described, in TLC's order: by size, then member by
/// member in order. The order is total on the key (size, listed before unlisted, members,
/// form), so sorting stays consistent; where that key departs from TLC, between sets of
/// one size that cannot both be listed or one set held in two forms, the pair is recorded
/// by the comparison tracker
fn cmp_sets(a: &CV, b: &CV) -> Ordering {
    let (x, y) = (a.count().unwrap(), b.count().unwrap());
    x.cmp(&y).then_with(|| {
        if a == b {
            return Ordering::Equal;
        }
        let form = || match (a, b) {
            (CV::Set(p), CV::Set(q)) => p.cmp(q),
            (CV::Sym(p), CV::Sym(q)) => p.cmp(q),
            (CV::Set(_), _) => Ordering::Less,
            _ => Ordering::Greater,
        };
        // decided when both list and their members differ, as equal members are one set
        let (o, decided) = match (listing(a, x), listing(b, y)) {
            (Some(p), Some(q)) => {
                let o = p.cmp(&q);
                (o, o.is_ne())
            }
            (Some(_), None) => (Ordering::Less, false),
            (None, Some(_)) => (Ordering::Greater, false),
            (None, None) => (Ordering::Equal, false),
        };
        if !decided {
            // two listed sets compare directly in CV::cmp
            for value in [a, b] {
                if let CV::Sym(description) = value {
                    description.tracker.record(a, b);
                }
            }
        }
        o.then_with(form)
    })
}

impl PartialOrd for CV {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// `a = b` as TLC's `IntervalValue.equals` begins it when `a` is a described interval: it
/// takes `a`'s size first, which stops TLC on an interval of more than 2^31 - 1 members
/// whatever `b` is, and answers another interval by its bounds, so `(0..5) = (0..2^31-1)` is
/// FALSE while the reverse stops TLC. None where `a` is no described interval or `b` is no
/// interval, which TLC compares as the set it lists
pub fn interval_tlc_eq(a: &CV, b: &CV) -> R<Option<bool>> {
    let CV::Sym(x) = a else { return Ok(None) };
    let Sym::Interval(lo, hi) = **x else {
        return Ok(None);
    };
    // a described interval is never empty, so TLC never sizes `b`
    a.tlc_size()?;
    Ok(match b {
        CV::Sym(y) if let Sym::Interval(c, d) = **y => Some((lo, hi) == (c, d)),
        _ => None,
    })
}

/// Set equality where either side may be symbolic but finite
pub fn set_eq(a: &CV, b: &CV) -> R<bool> {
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
    if let (CV::Sym(x), CV::Sym(y)) = (a, b)
        && matches!((&**x, &**y), (Sym::Any, Sym::Any))
    {
        return Err(eval_error(
            "Attempted to compare ANY with the value\nANY".into(),
        ));
    }
    if let (CV::Sym(x), CV::Sym(y)) = (a, b)
        && let (Sym::Subset(p), Sym::Subset(q)) = (&**x, &**y)
    {
        return Ok(if matches!(p, CV::Sym(_)) || matches!(q, CV::Sym(_)) {
            set_eq(p, q)?
        } else {
            p == q
        });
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

impl fmt::Display for CV {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            CV::Bool(b) => write!(f, "{}", if *b { "TRUE" } else { "FALSE" }),
            CV::Int(i) => write!(f, "{i}"),
            CV::Str(s) => write!(f, "\"{s}\""),
            CV::Model(s) => write!(f, "{s}"),
            CV::Tup(xs) => write!(
                f,
                "<<{}>>",
                xs.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            CV::Rec(fs) | CV::ReplayRecord(fs) => write!(
                f,
                "[{}]",
                fs.iter()
                    .map(|(k, v)| format!("{k} |-> {v}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            CV::Fun(kv) => write!(
                f,
                "({})",
                kv.iter()
                    .map(|(k, v)| format!("{k} :> {v}"))
                    .collect::<Vec<_>>()
                    .join(" @@ ")
            ),
            CV::Set(xs) => write!(
                f,
                "{{{}}}",
                xs.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            CV::Sym(_) => f.write_str(&self.brief()),
        }
    }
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
    /// `span` from its own members is held to `span` (see `ctx::Feedback::past_room`)
    pub open: bool,
}

/// A finite universe of constants with an index, for enums and bitsets
pub struct Univ {
    /// The members in value order, so that ranging over a bitset's members, and `CHOOSE`
    /// taking the first that fits, follow TLC's order
    pub list: Vec<CV>,
    pub idx: BTreeMap<CV, usize>,
    /// For a universe inferred from Init rather than declared by TypeOK, the name that
    /// a request to widen it is filed under (see `ctx::Feedback::widen`)
    pub tag: Option<String>,
    /// For an inferred universe, the integers a member listed from a runtime value's possible
    /// values may hold for it to widen the universe (see `stage::want_listed`)
    pub room: Option<IntRoom>,
    /// When built from runtime images (`set_of_picked`), the integer extent of ONLY the
    /// runtime-valued sub-expressions that produced each member `list[i]` (ignoring constant
    /// components such as graph node IDs), so `want_listed` does not mistake constant values
    /// for creeping arithmetic
    pub runtime_extents: Option<Vec<Option<(i64, i64)>>>,
    /// a 128-bit digest of `list`, taken when first asked for
    digest: std::cell::OnceCell<(u64, u64)>,
}

/// Compact cycle keys for values containing repeated universes
pub(crate) struct DigestFmt<'a, T: ?Sized>(pub(crate) &'a T);

impl<T: fmt::Debug + ?Sized> fmt::Display for DigestFmt<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // derived Debug passes the minus flag to nested fields, including each universe
        write!(f, "{:-?}", self.0)
    }
}

impl fmt::Debug for Univ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.sign_minus() {
            let (a, b) = self.digest.get_or_init(|| {
                use std::hash::{Hash, Hasher};
                // two hashers seeded apart
                let mut h = [
                    std::hash::DefaultHasher::new(),
                    std::hash::DefaultHasher::new(),
                ];
                h[1].write_u8(1);
                for h in &mut h {
                    self.list.hash(h);
                }
                (h[0].finish(), h[1].finish())
            });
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
    pub fn new(mut list: Vec<CV>) -> Self {
        list.sort();
        list.dedup();
        let idx = list
            .iter()
            .enumerate()
            .map(|(i, v)| (v.clone(), i))
            .collect();
        Univ {
            list,
            idx,
            tag: None,
            room: None,
            runtime_extents: None,
            digest: Default::default(),
        }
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

    pub fn tagged(list: Vec<CV>, tag: String) -> Self {
        Univ {
            tag: Some(tag),
            ..Univ::new(list)
        }
    }

    /// An inferred universe of `list`'s members whose listed members keep their integers
    /// within `room`
    pub fn roomed(list: Vec<CV>, tag: String, room: IntRoom) -> Self {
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

impl PartialEq for Univ {
    fn eq(&self, o: &Self) -> bool {
        self.list == o.list
    }
}

/// TLC's `size()` of a set of records or tuples with parts `parts`: 0 when one is empty, asked
/// of each in order until one is, and otherwise their product, failing past 32 bits
fn tlc_product_size<'a>(
    parts: impl Iterator<Item = &'a CV> + Clone,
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

impl CV {
    /// Whether printing this argument raises a core error
    pub(crate) fn formatting_raises_core(&self) -> R<bool> {
        match warpspec_value::check_diagnostic(&self.diagnostic_value()?) {
            Ok(()) => Ok(false),
            Err(f) if f.class().eval_error_kind() == Some(warpspec_value::EvalErrorKind::Core) => {
                Ok(true)
            }
            Err(f) => Err(f),
        }
    }

    fn diagnostic_value(&self) -> R<warpspec_value::Value> {
        self.to_value(
            &warpspec_sema::Interner::default(),
            warpspec_value::Budget::OUTSIDE_EVAL,
        )
    }

    /// Classify a module error whose diagnostic formats this argument
    pub(crate) fn argument_error(&self, message: String) -> Fault {
        match self.diagnostic_value() {
            Ok(value) => Fault::module_argument(&value, message),
            Err(e) => e,
        }
    }

    /// Converts this constant value to the canonical [`warpspec_value::Value`] representation,
    /// using `interner` for TLC `UniqueString` intern order.
    pub fn to_value(
        &self,
        interner: &warpspec_sema::Interner,
        budget: warpspec_value::Budget<'_>,
    ) -> warpspec_value::R<warpspec_value::Value> {
        use warpspec_value::LazySet;
        use warpspec_value::{Dom, Lazy, Value};
        match self {
            CV::Bool(b) => Ok(Value::Bool(*b)),
            CV::Int(i) => Ok(Value::Int(*i)),
            CV::Str(s) => Ok(Value::Str(interner.atom(s))),
            CV::Model(m) => Ok(Value::Model(interner.atom(m))),
            CV::Tup(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.to_value(interner, budget)?);
                }
                Value::seq(out, budget)
            }
            CV::Rec(fs) | CV::ReplayRecord(fs) => {
                let mut out = Vec::with_capacity(fs.len());
                for (k, v) in fs {
                    out.push((interner.atom(k), v.to_value(interner, budget)?));
                }
                Value::rec(out, budget)
            }
            CV::Fun(kv) => {
                let mut out = Vec::with_capacity(kv.len());
                for (k, v) in kv {
                    out.push((k.to_value(interner, budget)?, v.to_value(interner, budget)?));
                }
                Value::fun(out, Dom::Listed, budget)
            }
            CV::Set(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.to_value(interner, budget)?);
                }
                Value::enumeration(out, budget)
            }
            CV::Sym(sym) => match &**sym {
                Sym::Nat => Ok(Value::Lazy(LazySet::new(Lazy::Nat))),
                Sym::Int => Ok(Value::Lazy(LazySet::new(Lazy::Int))),
                Sym::Str => Ok(Value::Lazy(LazySet::new(Lazy::Strings))),
                Sym::Interval(lo, hi) => Ok(Value::Lazy(LazySet::new(Lazy::Interval(*lo, *hi)))),
                Sym::Seq(s) => Ok(Value::Lazy(LazySet::new(Lazy::Seq(
                    s.to_value(interner, budget)?,
                )))),
                Sym::FuncSet(d, r) => Ok(Value::Lazy(LazySet::new(Lazy::FunSet(
                    d.to_value(interner, budget)?,
                    r.to_value(interner, budget)?,
                )))),
                Sym::Subset(b) => Ok(Value::Lazy(LazySet::new(Lazy::Subset(
                    b.to_value(interner, budget)?,
                )))),
                Sym::RecSet(fs) => {
                    let mut out = Vec::with_capacity(fs.len());
                    for (k, v) in fs {
                        out.push((interner.atom(k), v.to_value(interner, budget)?));
                    }
                    out.sort_by(|a, b| a.0.cmp(&b.0));
                    Ok(Value::Lazy(LazySet::new(Lazy::RecSet(out))))
                }
                Sym::Product(ps) => {
                    let mut out = Vec::with_capacity(ps.len());
                    for p in ps {
                        out.push(p.to_value(interner, budget)?);
                    }
                    Ok(Value::Lazy(LazySet::new(Lazy::Product(out))))
                }
                Sym::Union(parts) => {
                    let members = parts
                        .iter()
                        .map(|p| p.to_value(interner, budget))
                        .collect::<R<_>>()?;
                    let outer = Value::set(members, budget, false)?;
                    Ok(Value::Lazy(LazySet::new(Lazy::Union(outer))))
                }
                Sym::Cup(parts) => {
                    let mut it = parts.iter();
                    let Some(first) = it.next() else {
                        return Ok(Value::empty_set());
                    };
                    let mut acc = first.to_value(interner, budget)?;
                    for p in it {
                        let rhs = p.to_value(interner, budget)?;
                        acc = Value::Lazy(LazySet::new(Lazy::cup(acc, rhs)));
                    }
                    Ok(acc)
                }
                Sym::Diff(a, b) => Ok(Value::Lazy(LazySet::new(Lazy::Diff(
                    a.to_value(interner, budget)?,
                    b.to_value(interner, budget)?,
                )))),
                Sym::Unlisted(_) | Sym::Any | Sym::Perms(_) => {
                    Err(warpspec_value::Fault::unsupported(format!(
                        "converting {self} to dynamic warpspec-value"
                    )))
                }
            },
        }
    }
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
    use super::{CV, FcnDomain, FcnRepr, Sym, TlcOrder, domains_stop, eq_stops};

    #[test]
    fn cv_and_warpspec_value_agree_on_ordering_equality_and_lazy_membership() {
        let names = vec![
            "z".to_string(),
            "a".to_string(),
            "m1".to_string(),
            "a_1".to_string(),
        ];
        let ord = TlcOrder::new(names.clone());
        let interner = warpspec_sema::Interner::with_order(names);
        let budget = warpspec_value::Budget::OUTSIDE_EVAL;

        assert!(matches!(
            CV::try_rec(vec![("0".into(), CV::Int(1))]),
            Err(super::Fault::Unsupported(_))
        ));
        let function = CV::fun(vec![(CV::Str("0".into()), CV::Int(1))]);
        let replay =
            CV::input_record(vec![("0".into(), CV::Int(1))], super::RecordMode::Replay).unwrap();
        assert!(matches!(replay, CV::ReplayRecord(_)));
        assert_eq!(replay, function);
        assert_eq!(replay.to_string(), "[0 |-> 1]");
        assert_eq!(
            replay.to_value(&interner, budget).unwrap().to_string(),
            "[0 |-> 1]"
        );
        let text = r#"("0" :> 1)"#;
        assert_eq!(function.to_string(), text);
        assert_eq!(
            function.to_value(&interner, budget).unwrap().to_string(),
            text
        );
        assert_eq!(crate::layout::value(&function).to_tla(), text);

        // Strings and records sort by UniqueString intern order (z before a).
        let cv_set = CV::set(
            &Default::default(),
            vec![ord.string("a".into()), ord.string("z".into())],
        );
        let val_set = cv_set.to_value(&interner, budget).unwrap();
        assert_eq!(val_set.to_string(), "{\"z\", \"a\"}");

        let cv_rec = ord.record(vec![("a".into(), CV::Int(1)), ("z".into(), CV::Int(2))]);
        let val_rec = cv_rec.to_value(&interner, budget).unwrap();
        assert_eq!(val_rec.to_string(), "[z |-> 2, a |-> 1]");

        // Lazy SUBSET and FunSet membership agree between CV and warpspec_value::Value.
        let base = CV::set(&Default::default(), vec![CV::Int(1), CV::Int(2)]);
        let subset = crate::cv::OrderTracker::default().describe(Sym::Subset(base.clone()));
        let fset =
            crate::cv::OrderTracker::default().describe(Sym::FuncSet(base.clone(), base.clone()));
        let sub_member = CV::set(&Default::default(), vec![CV::Int(2)]);
        let fcn_member = CV::Tup(vec![CV::Int(2), CV::Int(1)]);

        assert_eq!(
            sub_member.member(&subset, &ord).unwrap(),
            warpspec_value::member(
                &sub_member.to_value(&interner, budget).unwrap(),
                &subset.to_value(&interner, budget).unwrap(),
                budget
            )
            .unwrap()
        );
        assert_eq!(
            fcn_member.member(&fset, &ord).unwrap(),
            warpspec_value::member(
                &fcn_member.to_value(&interner, budget).unwrap(),
                &fset.to_value(&interner, budget).unwrap(),
                budget
            )
            .unwrap()
        );

        // Untyped vs typed model value comparison agrees with warpspec-value.
        let untyped = CV::Model(ord.name("m1".into()));
        let typed = CV::Model(ord.name("a_1".into()));
        let int1 = CV::Int(1);
        assert!(
            !warpspec_value::eq(
                &untyped.to_value(&interner, budget).unwrap(),
                &int1.to_value(&interner, budget).unwrap(),
                budget
            )
            .unwrap()
        );
        assert!(
            warpspec_value::eq(
                &typed.to_value(&interner, budget).unwrap(),
                &int1.to_value(&interner, budget).unwrap(),
                budget
            )
            .is_err()
        );
        assert!(eq_stops(&typed, &int1, &ord).unwrap());
        assert!(!eq_stops(&untyped, &int1, &ord).unwrap());
    }

    #[test]
    fn empty_interval_function_fails_to_rcd_but_accepts_to_tuple() {
        let intv_empty = FcnDomain::of_repr(&[], FcnRepr::IntervalFcn);
        assert!(!intv_empty.record);
        assert!(intv_empty.tuple);
        assert!(intv_empty.ints);

        let tup_empty = FcnDomain::of_repr(&[], FcnRepr::Tuple);
        assert!(tup_empty.record);
        assert!(tup_empty.tuple);

        let set_empty = FcnDomain::of_repr(&[], FcnRepr::DomainFcn);
        assert!(set_empty.record);
        assert!(set_empty.tuple);

        let nonseq_intv = FcnDomain::of_repr(&[CV::Int(2), CV::Int(3)], FcnRepr::IntervalFcn);
        assert!(!nonseq_intv.record);
        assert!(!nonseq_intv.tuple);
        assert!(nonseq_intv.ints);
    }

    #[test]
    fn record_equals_checks_to_rcd_directionally() {
        let ord = TlcOrder::default();
        let rec = ord.record(vec![("a".into(), CV::Int(0))]);
        let tup2 = CV::Tup(vec![CV::Int(0), CV::Int(1)]);
        let empty = CV::Tup(vec![]);
        let a = ord.string("a".into());

        // RecordValue.equals calls rhs.toRcd() before checking lengths
        assert!(eq_stops(&rec, &tup2, &ord).unwrap());
        assert!(!eq_stops(&tup2, &rec, &ord).unwrap());
        assert!(!eq_stops(&rec, &empty, &ord).unwrap());
        assert!(domains_stop(
            &[&a],
            FcnRepr::Record,
            &[],
            FcnRepr::IntervalFcn
        ));
        assert!(!domains_stop(
            &[],
            FcnRepr::IntervalFcn,
            &[&a],
            FcnRepr::Record
        ));

        let rec_set = crate::cv::OrderTracker::default().describe(Sym::RecSet(vec![(
            "a".into(),
            CV::set(&Default::default(), vec![CV::Int(0)]),
        )]));
        assert!(!empty.member(&rec_set, &ord).unwrap());
        assert!(tup2.member(&rec_set, &ord).is_err());
    }

    /// TLC's `Seq(S)` answers `isEmpty()` with FALSE, so a function set over it has one member
    /// for a singleton codomain and none for an empty one (TLC 2026.11.28)
    #[test]
    fn seq_is_never_empty() {
        let sym = |s: Sym| crate::cv::OrderTracker::default().describe(s);
        let seq = |xs: Vec<CV>| sym(Sym::Seq(CV::set(&Default::default(), xs)));
        assert_eq!(seq(vec![]).tlc_is_empty(), Ok(false));
        let onto = |d: CV, r: Vec<CV>| sym(Sym::FuncSet(d, CV::set(&Default::default(), r)));
        assert_eq!(onto(seq(vec![]), vec![CV::Int(0)]).tlc_size(), Ok(1));
        assert_eq!(onto(seq(vec![CV::Int(1)]), vec![]).tlc_size(), Ok(0));
        assert_eq!(onto(seq(vec![CV::Int(1)]), vec![]).tlc_is_empty(), Ok(true));
        // AnySet leaves isEmpty to UserObj, which fails
        assert!(sym(Sym::Any).tlc_is_empty().is_err());
    }
}
