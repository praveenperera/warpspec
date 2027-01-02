//! Structural equality, order and hashing, which Rust collections key states by
//!
//! These never fail and never publish a listing. TLC's own fallible comparisons are in
//! `compare`

use crate::list::{List, Part, mix};
use crate::order::{Order, Reading};
use std::cmp::Ordering;
use std::hash::Hash;
use std::hash::Hasher;
use warpspec_sema::Atom;
use warpspec_value::R;

use super::Value;
use super::budget::Budget;
use super::items::{Items, no_values};
use super::lazy::{Lazy, LazySet};

// Structural equality and hashing, which on canonical (listed) values is TLA+ equality. An
// interval, which a value or state keeps as written, and a held set equal and hash as their
// listed sets, so a state's identity never depends on how its sets were built
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        if matches!(self, Value::Lazy(_)) || matches!(other, Value::Lazy(_)) {
            match (self.interval(), other.interval()) {
                (Some((a, b)), Some((c, d))) => return (b < a && d < c) || (a == c && b == d),
                (Some((a, b)), None) => return lists_interval(other, a, b),
                (None, Some((c, d))) => return lists_interval(self, c, d),
                (None, None) => {}
            }
            if let (Some(a), Some(b)) = (self.listed(), other.listed()) {
                return a == b;
            }
        }
        match (self, other) {
            (Value::Rec(fs, _), Value::Seq(xs, _)) | (Value::Seq(xs, _), Value::Rec(fs, _)) => {
                fs.is_empty() && xs.is_empty()
            }
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) | (Value::Model(a), Value::Model(b)) => a == b,
            // a function's domain form is how TLC holds it, not part of the value
            (Value::Set(a), Value::Set(b)) | (Value::Seq(a, _), Value::Seq(b, _)) => a == b,
            (Value::Rec(a, _), Value::Rec(b, _)) => a == b,
            // replay can hold a JSON record alongside an explicit string
            // function when its keys cannot be compiled as field names
            (Value::Rec(..), Value::Fun(..)) | (Value::Fun(..), Value::Rec(..)) => {
                function_order(self, other).is_eq()
            }
            (Value::Fun(a, _), Value::Fun(b, _)) => a == b,
            (Value::LazyFun(a), Value::LazyFun(b)) => a == b,
            (Value::Lazy(a), Value::Lazy(b)) => **a == **b,
            _ => false,
        }
    }
}

impl Eq for Value {}

impl Hash for Value {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash64());
    }
}

/// The kinds' seeds of [`Value::hash64`], which keep a value of one kind from hashing as a
/// value of another with the same payload
const H_BOOL: u64 = 0x9e37_79b9_7f4a_7c15;
const H_INT: u64 = 0x6a09_e667_f3bc_c908;
const H_STR: u64 = 0xbb67_ae85_84ca_a73b;
const H_MODEL: u64 = 0x3c6e_f372_fe94_f82b;
const H_SET: u64 = 0xa54f_f53a_5f1d_36f1;
const H_SEQ: u64 = 0x510e_527f_ade6_82d1;
const H_FUN: u64 = 0x1f83_d9ab_fb41_bd6b;
const H_LAZY_FUN: u64 = 0x369d_ea0f_31a5_3f85;
const H_LAZY: u64 = 0x5be0_cd19_137e_2179;
const H_INTERVAL: u64 = 0x9b05_688c_2b3e_6c1f;

/// Structural hash of a non-empty integer interval `a..b` (`a <= b`), computed in O(1)
#[inline]
fn interval_hash(a: i64, b: i64) -> u64 {
    debug_assert!(a <= b);
    mix(H_INTERVAL ^ mix(a as u64) ^ mix(b as u64).rotate_left(31))
}

/// Returns `Some((a, b))` in O(1) when a sorted, deduplicated set lists the non-empty integer
/// interval `a..b` (all `Value::Int` values sit in one contiguous block in both TLC order and
/// `Ord`)
#[inline]
fn listed_interval(xs: &Items<Value>) -> Option<(i64, i64)> {
    let (Some(&Value::Int(a)), Some(&Value::Int(b))) = (xs.first(), xs.last()) else {
        return None;
    };
    (a <= b && b.abs_diff(a) == (xs.len() - 1) as u64).then_some((a, b))
}

/// Structural hash of a listed set, matching [`Lazy::Interval`] in O(1) when the set lists a
/// contiguous integer interval
#[inline]
fn set_hash(xs: &Items<Value>) -> u64 {
    if let Some((a, b)) = listed_interval(xs) {
        interval_hash(a, b)
    } else {
        mix(H_SET ^ xs.content_hash())
    }
}

impl Value {
    /// The structural hash, equal for equal values: an interval and a held set hash as the
    /// set they list, and a function's domain form is not hashed. A compound value's is
    /// computed once and kept with its entries
    pub fn hash64(&self) -> u64 {
        match self {
            Value::Bool(b) => mix(H_BOOL ^ u64::from(*b)),
            Value::Int(i) => mix(H_INT ^ *i as u64),
            Value::Str(a) => mix(H_STR ^ a.rank() as u64),
            Value::Model(a) => mix(H_MODEL ^ a.rank() as u64),
            Value::Misread(m) => m.look().hash64(),
            Value::Set(xs) => set_hash(xs),
            Value::Seq(xs, _) => mix(H_SEQ ^ xs.content_hash()),
            Value::Rec(fs, _) if fs.is_empty() => mix(H_SEQ ^ no_values().content_hash()),
            // (Atom, Value) hashes exactly like (Value::Str, Value)
            Value::Rec(fs, _) => mix(H_FUN ^ fs.content_hash()),
            Value::Fun(kv, _) => mix(H_FUN ^ kv.content_hash()),
            Value::LazyFun(id) => mix(H_LAZY_FUN ^ u64::from(id.0)),
            Value::Lazy(l) => match &**l {
                // empty intervals equal `{}`; non-empty ones hash identically to their listed set
                &Lazy::Interval(a, b) => {
                    if b < a {
                        mix(H_SET ^ no_values().content_hash())
                    } else {
                        interval_hash(a, b)
                    }
                }
                Lazy::Held(xs, _) => set_hash(xs),
                _ => {
                    let mut h = crate::list::Prehashed::default();
                    l.hash(&mut h);
                    mix(H_LAZY ^ h.finish())
                }
            },
        }
    }

    /// The [`Self::hash64`] of the sequence of `parts`, computed without building it
    pub fn seq_hash<'a>(parts: impl ExactSizeIterator<Item = &'a Value>) -> u64 {
        mix(H_SEQ ^ crate::list::hash_parts(parts))
    }

    /// Whether a model value is in the value, at any depth: a value without one is its own
    /// image under every SYMMETRY permutation. A lazy set other than an interval is taken to
    /// hold one
    pub fn has_model(&self) -> bool {
        match self {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) => false,
            Value::Model(_) => true,
            Value::Lazy(l) => !matches!(**l, Lazy::Interval(..)),
            Value::Set(xs) | Value::Seq(xs, _) => xs.has_model(),
            Value::Rec(fs, _) => fs.has_model(),
            Value::Fun(kv, _) => kv.has_model(),
            Value::LazyFun(_) => true,
            Value::Misread(m) => m.either(Value::has_model),
        }
    }
}

impl Value {
    /// Whether nothing tells `self` from `other`: equal scalars and intervals, lists of such
    /// entries held in one order, or a compound value both hold. Reads no entry as TLC does, so
    /// a record [`crate::order::SharedNames`] sorted the names of may be either
    pub fn is_one_with(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) | (Value::Model(a), Value::Model(b)) => a == b,
            (Value::Set(a), Value::Set(b)) => entries_are_one(a, b, Value::is_one_with),
            (Value::Seq(a, d), Value::Seq(b, e)) => {
                d == e && entries_are_one(a, b, Value::is_one_with)
            }
            (Value::Rec(a, f), Value::Rec(b, g)) => {
                f == g && entries_are_one(a, b, |(k, x), (l, y)| k == l && x.is_one_with(y))
            }
            (Value::Fun(a, d), Value::Fun(b, e)) => {
                d == e
                    && entries_are_one(a, b, |(k, x), (l, y)| k.is_one_with(l) && x.is_one_with(y))
            }
            (Value::LazyFun(a), Value::LazyFun(b)) => a == b,
            (Value::Lazy(a), Value::Lazy(b)) => {
                LazySet::ptr_eq(a, b)
                    || matches!((&**a, &**b), (Lazy::Interval(p, q), Lazy::Interval(r, t)) if p == r && q == t)
            }
            _ => false,
        }
    }

    /// Whether TLC reads another value than its own for this value or a part of it
    #[inline]
    pub fn holds_misread(&self) -> bool {
        match self {
            Value::Misread(_) => true,
            Value::Set(xs) | Value::Seq(xs, _) => xs.0.holds_misread_within(),
            Value::Rec(fs, _) => fs.0.holds_misread_within() || fs.order().is_misread(),
            Value::Fun(kv, _) => kv.0.holds_misread_within(),
            Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::Lazy(_)
            | Value::LazyFun(_) => false,
        }
    }

    /// The value with each [`Value::Misread`] in it read as `reading` has it. It stands for the
    /// very value, so what normalizes one normalizes both
    pub fn under(&self, reading: Reading, b: Budget<'_>) -> R<Value> {
        if !self.holds_misread() {
            return Ok(self.clone());
        }
        let under = |x: &Value| x.under(reading, b);
        Ok(match self {
            Value::Misread(read) => under(read.under(reading))?,
            Value::Set(xs) => {
                let members = b.try_collect(xs.stored().iter().map(under))?;
                Value::Set(b.entries(members, xs.order().shared())?)
            }
            Value::Seq(xs, dom) => {
                let entries = b.try_collect(xs.stored().iter().map(under))?;
                Value::Seq(b.entries(entries, xs.order().shared())?, *dom)
            }
            Value::Rec(fs, form) => {
                let fields = (fs.stored().iter().enumerate())
                    .map(|(slot, (name, _))| Ok((name.clone(), under(&fs.field(slot))?)));
                // the names were sorted under the record, which no normalization moves again
                let order = match fs.order().is_misread() {
                    true => Order::Sorted,
                    false => fs.order().shared(),
                };
                Value::Rec(b.entries(b.try_collect(fields)?, order)?, *form)
            }
            Value::Fun(kv, dom) => {
                let entries = kv.stored().iter().map(|(k, x)| Ok((k.clone(), under(x)?)));
                let entries = b.entries(b.try_collect(entries)?, kv.order().shared())?;
                Value::Fun(entries, *dom)
            }
            Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::Lazy(_)
            | Value::LazyFun(_) => self.clone(),
        })
    }

    /// Whether two values are equal and built alike: the same kind, the same domain form,
    /// and a set kept unlisted only as the one same set. A value may stand for another only
    /// where they are identical, as equal values built differently can differ in what
    /// `DOMAIN` prints, which keys a function raises on, and which set a member is tested
    /// against
    pub fn identical(&self, other: &Value) -> bool {
        if self.normalization() != other.normalization()
            || self.insertion_order() != other.insertion_order()
            || self.domain_form() != other.domain_form()
        {
            return false;
        }
        fn all<T: Part>(a: &Items<T>, b: &Items<T>, same: impl Fn(&T, &T) -> bool) -> bool {
            Items::ptr_eq(a, b)
                || (a.may_equal(b)
                    && a.len() == b.len()
                    && a.iter().zip(b.iter()).all(|(x, y)| same(x, y)))
        }
        match (self, other) {
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) | (Value::Model(a), Value::Model(b)) => a == b,
            (Value::Set(a), Value::Set(b)) => all(a, b, Value::identical),
            (Value::Seq(a, d), Value::Seq(b, e)) => d == e && all(a, b, Value::identical),
            (Value::Rec(a, d), Value::Rec(b, e)) => {
                d == e && all(a, b, |x, y| x.0 == y.0 && x.1.identical(&y.1))
            }
            (Value::Fun(a, d), Value::Fun(b, e)) => {
                d == e && all(a, b, |x, y| x.0.identical(&y.0) && x.1.identical(&y.1))
            }
            (Value::LazyFun(a), Value::LazyFun(b)) => a == b,
            (Value::Lazy(a), Value::Lazy(b)) => {
                LazySet::ptr_eq(a, b)
                    || matches!((&**a, &**b), (Lazy::Interval(p, q), Lazy::Interval(r, t)) if p == r && q == t)
            }
            _ => false,
        }
    }
}

impl Part for Value {
    fn part_hash(&self) -> u64 {
        self.hash64()
    }

    fn part_model(&self) -> bool {
        self.has_model()
    }

    fn part_needs_fp(&self) -> bool {
        self.needs_fingerprint_norm()
    }

    #[inline]
    fn part_misread(&self) -> bool {
        matches!(self, Value::Misread(_))
    }

    #[inline]
    fn holds_part_misread(&self) -> bool {
        self.holds_misread()
    }

    #[inline]
    fn look_into(list: &List<Self>) {
        if list.holds_misread() {
            look_at(list.iter());
        }
    }
}

/// Whether two lists are one list, or hold entries `one` tells to be one and no
/// normalization moves those of either
fn entries_are_one<T>(a: &Items<T>, b: &Items<T>, one: impl Fn(&T, &T) -> bool) -> bool {
    Items::ptr_eq(a, b)
        || (a.len() == b.len()
            && !a.order().may_move()
            && !b.order().may_move()
            && (a.stored().iter().zip(b.stored())).all(|(x, y)| one(x, y)))
}

/// Notes a look into each misread value directly among `xs`
#[cold]
fn look_at<'a>(xs: impl Iterator<Item = &'a Value>) {
    for x in xs {
        if let Value::Misread(m) = x {
            m.look();
        }
    }
}

impl Part for (Atom, Value) {
    fn part_hash(&self) -> u64 {
        mix(mix(H_STR ^ self.0.rank() as u64) ^ self.1.hash64().rotate_left(32))
    }

    fn part_model(&self) -> bool {
        self.1.has_model()
    }

    fn part_needs_fp(&self) -> bool {
        self.1.needs_fingerprint_norm()
    }

    #[inline]
    fn part_misread(&self) -> bool {
        self.1.part_misread()
    }

    #[inline]
    fn holds_part_misread(&self) -> bool {
        self.1.holds_misread()
    }

    // a record alone can hold names TLC sorted without its values
    #[inline]
    fn look_into(list: &List<Self>) {
        list.order().read_fields();
        if list.holds_misread() {
            look_at(list.iter().map(|(_, x)| x));
        }
    }
}

impl Part for (Value, Value) {
    fn part_hash(&self) -> u64 {
        mix(self.0.hash64() ^ self.1.hash64().rotate_left(32))
    }

    fn part_model(&self) -> bool {
        self.0.has_model() || self.1.has_model()
    }

    fn part_needs_fp(&self) -> bool {
        self.0.needs_fingerprint_norm() || self.1.needs_fingerprint_norm()
    }

    #[inline]
    fn part_misread(&self) -> bool {
        self.1.part_misread()
    }

    #[inline]
    fn holds_part_misread(&self) -> bool {
        self.1.holds_misread()
    }

    #[inline]
    fn look_into(list: &List<Self>) {
        if list.holds_misread() {
            look_at(list.iter().map(|(_, x)| x));
        }
    }
}

/// The interval length for resource limits, saturated for the full signed range
pub(crate) fn interval_len(a: i64, b: i64) -> u64 {
    if b < a {
        0
    } else {
        b.abs_diff(a).saturating_add(1)
    }
}

/// Whether `a..b` has more members than TLC's `IntervalValue.size()` can give
pub(crate) fn oversized_interval(a: i64, b: i64) -> bool {
    interval_len(a, b) > i32::MAX as u64
}

/// Whether `v` is the listed set of the members of `a..b`
fn lists_interval(v: &Value, a: i64, b: i64) -> bool {
    match v.listed() {
        Some(xs) => {
            let len = if b < a {
                0u128
            } else {
                u128::from(b.abs_diff(a)) + 1
            };
            xs.len() as u128 == len
                && xs
                    .iter()
                    .zip(a..=b)
                    .all(|(x, i)| matches!(x, Value::Int(n) if *n == i))
        }
        None => false,
    }
}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Structural order for Rust collections. TLC comparison is fallible and can normalize
/// aliases, so it cannot decide the order of keys in a collection
impl Ord for Value {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Bool(a), Self::Bool(b)) => a.cmp(b),
            (Self::Int(a), Self::Int(b)) => a.cmp(b),
            (Self::Str(a), Self::Str(b)) | (Self::Model(a), Self::Model(b)) => a.cmp(b),
            (Self::Model(_), _) => Ordering::Less,
            (_, Self::Model(_)) => Ordering::Greater,
            (Self::LazyFun(a), Self::LazyFun(b)) => a.cmp(b),
            (Self::LazyFun(_), b) if b.is_fcn() => Ordering::Greater,
            (a, Self::LazyFun(_)) if a.is_fcn() => Ordering::Less,
            (a, b) if a.is_fcn() && b.is_fcn() => function_order(a, b),
            (a, b) if a.is_set() && b.is_set() => set_order(a, b),
            _ => self.kind().cmp(&other.kind()),
        }
    }
}

// compare canonical keys before images, ignoring domain form and snapshot order
fn function_order(a: &Value, b: &Value) -> Ordering {
    let shape = |v: &Value| match v {
        Value::Seq(xs, _) => (xs.len(), 0),
        Value::Rec(fs, _) if fs.is_empty() => (0, 0),
        Value::Rec(fs, _) => (fs.len(), 1),
        Value::Fun(kv, _) => (kv.len(), 2),
        _ => unreachable!(),
    };
    let (n, left) = shape(a);
    let (m, right) = shape(b);
    let key = |v: &Value, i: usize| match v {
        Value::Seq(..) => Value::Int(i as i64 + 1),
        Value::Rec(fs, _) => Value::Str(fs[i].0.clone()),
        Value::Fun(kv, _) => kv[i].0.clone(),
        _ => unreachable!(),
    };
    n.cmp(&m).then_with(|| match (a, b) {
        (Value::Seq(x, _), Value::Seq(y, _)) => x.cmp(y),
        (Value::Rec(x, _), Value::Rec(y, _)) => x
            .iter()
            .map(|p| &p.0)
            .cmp(y.iter().map(|p| &p.0))
            .then_with(|| x.cmp(y)),
        (Value::Fun(x, _), Value::Fun(y, _)) => x
            .iter()
            .map(|p| &p.0)
            .cmp(y.iter().map(|p| &p.0))
            .then_with(|| x.cmp(y)),
        (Value::Rec(x, _), Value::Fun(y, _)) if n != 0 => x
            .iter()
            .map(|p| Value::Str(p.0.clone()))
            .cmp(y.iter().map(|p| p.0.clone()))
            .then_with(|| x.iter().map(|p| &p.1).cmp(y.iter().map(|p| &p.1))),
        (Value::Fun(..), Value::Rec(..)) if n != 0 => function_order(b, a).reverse(),
        // canonical representations normally have different domains, except at size zero
        _ => (0..n)
            .map(|i| key(a, i))
            .cmp((0..m).map(|i| key(b, i)))
            .then_with(|| left.cmp(&right)),
    })
}

fn set_order(a: &Value, b: &Value) -> Ordering {
    for x in [a, b] {
        if let Value::Lazy(set) = x
            && let Some(owner) = set.order_owner()
        {
            return owner
                .compare(a, b)
                .unwrap_or_else(|| structural_set_order(a, b));
        }
    }
    structural_set_order(a, b)
}

// distinguish descriptions when semantic comparison cannot decide
fn structural_set_order(a: &Value, b: &Value) -> Ordering {
    // intervals and held sets compare exactly as their listings, without expanding a range
    let length = |v: &Value| {
        v.listed().map(|xs| xs.len() as u128).or_else(|| {
            v.interval()
                .map(|(lo, hi)| (i128::from(hi) - i128::from(lo) + 1).max(0) as u128)
        })
    };
    match (length(a), length(b)) {
        (None, None) => match (a, b) {
            (Value::Lazy(x), Value::Lazy(y)) => x.as_ref().cmp(y.as_ref()),
            _ => unreachable!(),
        },
        (None, Some(_)) => Ordering::Greater,
        (Some(_), None) => Ordering::Less,
        (Some(n), Some(m)) => n.cmp(&m).then_with(|| match (a.interval(), b.interval()) {
            (Some((lo, _)), Some((other, _))) if n != 0 => lo.cmp(&other),
            (Some(_), Some(_)) => Ordering::Equal,
            (Some((lo, hi)), None) => (lo..=hi)
                .map(Value::Int)
                .cmp(b.listed().unwrap().iter().cloned()),
            (None, Some(_)) => structural_set_order(b, a).reverse(),
            (None, None) => a.listed().unwrap().cmp(b.listed().unwrap()),
        }),
    }
}
