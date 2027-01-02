//! TLA+ operators on canonical values, with TLC's semantics and errors
//!
//! Every operator takes values of a [`Build`] store and returns one it built through a checked
//! collection, failing where TLC's evaluation fails whatever form TLC holds the operands in: an
//! operand of the wrong kind, `Head(<<>>)`, an index or `SubSeq` bound outside the sequence, a
//! function applied outside its domain, `CHOOSE` over the empty set or integer overflow
//! ([`OpFault`]). An operator compares through [`compare`], and a set sorts as `every_two`
//! tells. It raises TLC's error where TLC does, and declines ([`Decline`]) only what depends on
//! the class or the order TLC holds a value in.
//! A store that cannot hold a result stops ([`ResourceStop`]). The error type is the caller's,
//! so an operator taking a callback (a set filter's predicate) passes the callback's own
//! errors on

use std::cmp::Ordering;

use super::checked::CheckError;
pub use super::checked::FunctionParts;
use super::order::{
    Compared, Fcn, Key, Sorting, Stuck, cmp_key, cmp_proven, compare, every_two, injective, key_of,
    lacked, member, top,
};
use super::{
    Build, CheckedFields, CheckedSeq, CheckedSet, Decline, Function, Node, OpErrorClass, OpFault,
    Read, SortId, Store, to_tlc_string,
};
use crate::error::{Refusal, ResourceStop};
use crate::kind::MAX_SUBSET_BASE;
use crate::operation::GraphDomain;
use crate::text::str_lit;

/// An error an operator may return: TLC's error, this core's decline or the store's stop
pub trait OpErr: From<OpFault> + From<Decline> + From<ResourceStop> {}

impl<E: From<OpFault> + From<Decline> + From<ResourceStop>> OpErr for E {}

fn checked<E: From<OpFault> + From<Decline>>(e: CheckError) -> E {
    match e {
        CheckError::Tlc(f) => f.into(),
        CheckError::Decline(d) => d.into(),
    }
}

fn mismatch<'s, S: Read + ?Sized>(
    s: &'s S,
    class: OpErrorClass,
    op: &'static str,
    expected: &'static str,
    v: S::Ref<'s>,
) -> OpFault {
    OpFault::TypeMismatch {
        class: printing(s, class, v),
        op,
        expected,
        got: to_tlc_string(s, v),
    }
}

/// The class of an error of `class` whose message prints `v`. TLC sorts the sets it prints, so
/// one it cannot sort raises the evaluator's error in place of a module's
fn printing<'s, S: Read + ?Sized>(s: &'s S, class: OpErrorClass, v: S::Ref<'s>) -> OpErrorClass {
    match holds_unsorted(s, v) {
        true => OpErrorClass::Core,
        false => class,
    }
}

/// Whether `v` is or holds a set TLC fails to sort
pub fn holds_unsorted<'s, S: Read + ?Sized>(s: &'s S, v: S::Ref<'s>) -> bool {
    let holds = |x: &'s S::Child| holds_unsorted(s, s.child(x));
    match s.node(v) {
        Node::Unsorted(_) | Node::Unlisted(_) => true,
        Node::Set(xs) | Node::Seq(xs) => xs.iter().any(holds),
        Node::Rec(fs) => fs.iter().any(|(_, x)| holds(x)),
        Node::Fun(kv) => kv.iter().any(|(k, x)| holds(k) || holds(x)),
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => false,
    }
}

fn set_members_as<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    op: &'static str,
    class: OpErrorClass,
) -> Result<&'s [S::Child], OpFault> {
    match s.node(v) {
        Node::Set(xs) => Ok(xs),
        Node::Unsorted(_) => Err(OpFault::Unsorted {
            value: to_tlc_string(s, v),
        }),
        Node::Unlisted(part) => Err(OpFault::Unsorted {
            value: to_tlc_string(s, s.child(part)),
        }),
        _ => Err(mismatch(s, class, op, "a set", v)),
    }
}

/// The members of a set, which TLC sorts to list: the error it raises where it cannot
pub fn set_members<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    op: &'static str,
) -> Result<&'s [S::Child], OpFault> {
    set_members_as(s, v, op, OpErrorClass::Core)
}

fn seq_elems_as<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    op: &'static str,
    class: OpErrorClass,
) -> Result<&'s [S::Child], OpFault> {
    match s.node(v) {
        Node::Seq(xs) => Ok(xs),
        _ => Err(mismatch(s, class, op, "a sequence", v)),
    }
}

/// The elements of a sequence
pub fn seq_elems<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    op: &'static str,
) -> Result<&'s [S::Child], OpFault> {
    seq_elems_as(s, v, op, OpErrorClass::Core)
}

fn fcn_as<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    op: &'static str,
    class: OpErrorClass,
) -> Result<Fcn<'s, S>, OpFault> {
    Fcn::of(s.node(v)).ok_or_else(|| mismatch(s, class, op, "a function", v))
}

/// The graph of a function: a sequence, a record or another function
pub fn fcn<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    op: &'static str,
) -> Result<Fcn<'s, S>, OpFault> {
    fcn_as(s, v, op, OpErrorClass::Core)
}

/// The integer a value is, typed with the caller operator's TLC error class
pub fn as_int_in<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    op: &'static str,
    class: OpErrorClass,
) -> Result<i32, OpFault> {
    match s.node(v) {
        Node::Int(i) => Ok(i),
        _ => Err(mismatch(s, class, op, "an integer", v)),
    }
}

/// The integer a value is (TLC core cast error on non-integer)
pub fn as_int<'s, S: Read + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Result<i32, OpFault> {
    as_int_in(s, v, "an integer operator", OpErrorClass::Core)
}

/// The Boolean a value is
pub fn as_bool<'s, S: Read + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Result<bool, OpFault> {
    match s.node(v) {
        Node::Bool(b) => Ok(b),
        _ => Err(mismatch(
            s,
            OpErrorClass::Core,
            "a Boolean operator",
            "a Boolean",
            v,
        )),
    }
}

/// The string a value is, when it is one: TLC's `Len`, `Tail`, `SubSeq` and `\o` also take
/// strings, as sequences of characters
fn as_str<'s, S: Read + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Option<&'s str> {
    match s.node(v) {
        Node::Str(x) => Some(s.str_text(x)),
        _ => None,
    }
}

fn foreign() -> Decline {
    Decline::Layout("a part of another store".into())
}

/// The sort the keys of function `f` join to; declined for a function of another store
fn key_sort<'s, S: Store + ?Sized>(
    s: &'s S,
    f: S::Ref<'s>,
    g: Fcn<'s, S>,
) -> Result<SortId, Decline> {
    if !s.owns(f) {
        return Err(foreign());
    }
    Ok(match g {
        _ if g.is_empty() => SortId::NEVER,
        Fcn::Seq(_) => SortId::INT,
        Fcn::Rec(_) => SortId::STR,
        Fcn::Fun(_) => s
            .sorts()
            .fun_key(s.sort(f))
            .expect("a graph's sort is a function sort"),
    })
}

/// An integer, refused outside TLC's 32-bit range
pub fn int<S: Build + ?Sized, E: OpErr>(s: &S, i: i64) -> Result<S::Child, E> {
    let i = i32::try_from(i).map_err(|_| OpFault::IntOverflow {
        expr: i.to_string(),
    })?;
    Ok(s.make_int(i)?)
}

fn int_op<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
    sym: &str,
    f: impl Fn(i32, i32) -> Option<i32>,
) -> Result<S::Child, E> {
    let (x, y) = (as_int(s, a)?, as_int(s, b)?);
    let r = f(x, y).ok_or_else(|| OpFault::IntOverflow {
        expr: format!("{x} {sym} {y}"),
    })?;
    Ok(s.make_int(r)?)
}

/// `a + b`, failing on 32-bit overflow as TLC does
pub fn add<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<S::Child, E> {
    int_op(s, a, b, "+", i32::checked_add)
}

/// `a - b`, failing on 32-bit overflow as TLC does
pub fn sub<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<S::Child, E> {
    int_op(s, a, b, "-", i32::checked_sub)
}

/// `a * b`, failing on 32-bit overflow as TLC does
pub fn mul<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<S::Child, E> {
    int_op(s, a, b, "*", i32::checked_mul)
}

// sequences

/// The sequence of `xs`
pub fn seq<S: Build + ?Sized, E: OpErr>(s: &S, xs: Vec<S::Child>) -> Result<S::Child, E> {
    Ok(CheckedSeq::new(s, xs)?.build()?)
}

/// `Len(s)`, of a sequence or a string (in Java's UTF-16 code units, as TLC counts them)
pub fn len<'s, S: Read + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Result<usize, OpFault> {
    if let Some(text) = as_str(s, v) {
        return Ok(text.encode_utf16().count());
    }
    Ok(seq_elems_as(s, v, "Len", OpErrorClass::Module)?.len())
}

/// `Head(s)`, an error on `<<>>`
pub fn head<'s, S: Build + ?Sized, E: OpErr>(s: &'s S, v: S::Ref<'s>) -> Result<S::Child, E> {
    match seq_elems_as(s, v, "Head", OpErrorClass::Module)?.first() {
        Some(x) => Ok(x.clone()),
        None => Err(OpFault::EmptySeq { op: "Head" }.into()),
    }
}

/// `Tail(s)`, of a sequence or a string, an error on `<<>>` or `""`; declines when slicing
/// splits a UTF-16 surrogate pair, which TLC keeps as a lone surrogate
pub fn tail<'s, S: Build + ?Sized, E: OpErr>(s: &'s S, v: S::Ref<'s>) -> Result<S::Child, E> {
    if let Some(text) = as_str(s, v) {
        let units: Vec<u16> = text.encode_utf16().collect();
        if units.is_empty() {
            return Err(OpFault::EmptySeq { op: "Tail" }.into());
        }
        let sub = String::from_utf16(&units[1..]).map_err(|_| {
            Decline::Refused(Refusal::Unsupported(
                "a string Tail cuts inside a character outside the BMP, which TLC keeps as a lone UTF-16 surrogate".into(),
            ))
        })?;
        return Ok(s.make_str(&sub)?);
    }
    match seq_elems_as(s, v, "Tail", OpErrorClass::Module)? {
        [] => Err(OpFault::EmptySeq { op: "Tail" }.into()),
        [_, rest @ ..] => seq(s, rest.to_vec()),
    }
}

/// `Append(s, x)`
pub fn append<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    v: S::Ref<'s>,
    x: S::Ref<'s>,
) -> Result<S::Child, E> {
    let xs = seq_elems_as(s, v, "Append", OpErrorClass::Module)?;
    let mut out = Vec::with_capacity(xs.len() + 1);
    out.extend_from_slice(xs);
    out.push(s.own(x));
    seq(s, out)
}

/// `s \o t`, of two sequences or two strings
pub fn concat<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    v: S::Ref<'s>,
    w: S::Ref<'s>,
) -> Result<S::Child, E> {
    if let Some(a) = as_str(s, v) {
        let b = as_str(s, w).ok_or_else(|| {
            mismatch(s, OpErrorClass::Module, "\\o", "a string after a string", w)
        })?;
        return Ok(s.make_str(&format!("{a}{b}"))?);
    }
    let (xs, ys) = (
        seq_elems_as(s, v, "\\o", OpErrorClass::Module)?,
        seq_elems_as(s, w, "\\o", OpErrorClass::Module)?,
    );
    if ys.is_empty() {
        return Ok(s.own(v));
    }
    if xs.is_empty() {
        return Ok(s.own(w));
    }
    let mut out = Vec::with_capacity(xs.len() + ys.len());
    out.extend_from_slice(xs);
    out.extend_from_slice(ys);
    seq(s, out)
}

/// That both bounds are in the domain of the sequence `v` of length `len`, which the error prints
fn check_bounds<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    [m, n]: [i64; 2],
    len: usize,
) -> Result<(), OpFault> {
    for b in [m, n] {
        if b < 1 || b > len as i64 {
            return Err(OpFault::IndexOutOfBounds {
                class: printing(s, OpErrorClass::Module, v),
                index: b,
                len,
            });
        }
    }
    Ok(())
}

/// `SubSeq(s, m, n)`, of a sequence or a string (indexed by Java's UTF-16 code units):
/// `<<>>` (or `""`) when `m > n`, otherwise both bounds must lie in `1..Len(s)`; declines
/// when a string slice splits a UTF-16 surrogate pair
pub fn subseq<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    v: S::Ref<'s>,
    m: i64,
    n: i64,
) -> Result<S::Child, E> {
    if let Some(text) = as_str(s, v) {
        if m > n {
            return Ok(s.make_str("")?);
        }
        let units: Vec<u16> = text.encode_utf16().collect();
        check_bounds(s, v, [m, n], units.len())?;
        let sub = String::from_utf16(&units[m as usize - 1..n as usize]).map_err(|_| {
            Decline::Refused(Refusal::Unsupported(
                "a string SubSeq cuts inside a character outside the BMP, which TLC keeps as a lone UTF-16 surrogate".into(),
            ))
        })?;
        return Ok(s.make_str(&sub)?);
    }
    let xs = seq_elems_as(s, v, "SubSeq", OpErrorClass::Module)?;
    if m > n {
        return seq(s, Vec::new());
    }
    check_bounds(s, v, [m, n], xs.len())?;
    seq(s, xs[m as usize - 1..n as usize].to_vec())
}

/// `s[i]`, 1-based, an error outside `1..Len(s)`
pub fn index<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    v: S::Ref<'s>,
    i: i64,
) -> Result<S::Child, E> {
    let xs = seq_elems_as(s, v, "sequence index", OpErrorClass::Core)?;
    if i < 1 || i > xs.len() as i64 {
        return Err(OpFault::IndexOutOfBounds {
            class: OpErrorClass::Core,
            index: i,
            len: xs.len(),
        }
        .into());
    }
    Ok(xs[i as usize - 1].clone())
}

/// `SelectSeq(s, Test)`: the elements for which `test` holds, in order
pub fn select_seq<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    v: S::Ref<'s>,
    mut test: impl FnMut(S::Ref<'s>) -> Result<bool, E>,
) -> Result<S::Child, E> {
    let xs = seq_elems_as(s, v, "SelectSeq", OpErrorClass::Module)?;
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        if test(s.child(x))? {
            out.push(x.clone());
        }
    }
    if out.len() == xs.len() {
        return Ok(s.own(v));
    }
    seq(s, out)
}

// sets

/// Cartesian rows in TLC context order, with the first bound varying fastest
///
/// A product with an empty factor has no rows, even if earlier factors alone
/// would exceed the limit. With no factors the single row is empty
pub fn product_rows<'a, V: Clone>(
    factors: Vec<&'a [V]>,
    limit: usize,
    what: &'static str,
) -> Result<impl ExactSizeIterator<Item = Vec<V>> + 'a, ResourceStop> {
    let total = if factors.iter().any(|xs| xs.is_empty()) {
        Some(0)
    } else {
        factors
            .iter()
            .try_fold(1usize, |n, xs| n.checked_mul(xs.len()))
    };
    let Some(total) = total.filter(|&n| n <= limit) else {
        return Err(ResourceStop::TooLarge {
            what,
            size: total
                .and_then(|n| u64::try_from(n).ok())
                .unwrap_or(u64::MAX),
        });
    };
    Ok((0..total).map(move |mut row| {
        factors
            .iter()
            .map(|xs| {
                let i = row % xs.len();
                row /= xs.len();
                xs[i].clone()
            })
            .collect()
    }))
}

/// The set of `xs`, given in the order TLC lists them. TLC sorts it only when something
/// needs it sorted, so one it cannot sort is a value too ([`Node::Unsorted`])
pub fn set<S: Build + ?Sized, E: OpErr>(s: &S, xs: Vec<S::Child>) -> Result<S::Child, E> {
    Ok(CheckedSet::new(s, xs)?.build()?)
}

/// What TLC holds for a set of functions, records, tuples or subsets that is not empty and made
/// of `part`, where it fails to sort `part`: none where it sorts it
pub fn unlisted<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    part: S::Ref<'s>,
) -> Result<Option<S::Child>, E> {
    match s.node(part) {
        Node::Unsorted(_) | Node::Unlisted(_) => {
            Ok(Some(CheckedSet::unlisted(s, s.own(part))?.build()?))
        }
        _ => {
            set_members(s, part, "listing")?;
            Ok(None)
        }
    }
}

/// `x \in s`, for a set TLC lists
pub fn mem<'s, S: Store + ?Sized, E: From<OpFault> + From<Decline>>(
    s: &'s S,
    x: S::Ref<'s>,
    set: S::Ref<'s>,
) -> Result<bool, E> {
    member(s, x, set).map_err(checked::<E>)
}

/// The members of a set enumeration as it stands, which a union, an intersection and a
/// difference read of their left operand without sorting it
pub(crate) fn held_members<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    op: &'static str,
) -> Result<&'s [S::Child], OpFault> {
    match s.node(v) {
        Node::Unsorted(xs) => Ok(xs),
        _ => set_members(s, v, op),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Merge {
    Union,
    Intersection,
    Difference,
}

fn merge<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
    operation: Merge,
) -> Result<S::Child, E> {
    let op = match operation {
        Merge::Union => "\\cup",
        Merge::Intersection => "\\cap",
        Merge::Difference => "\\",
    };
    let xs = held_members(s, a, op)?;
    let ys = match operation {
        Merge::Union => set_members(s, b, op)?,
        Merge::Intersection | Merge::Difference => held_members(s, b, op)?,
    };
    if !s.owns(a) || !s.owns(b) {
        return Err(foreign().into());
    }
    let mut out = Vec::with_capacity(xs.len() + ys.len());
    if !s.sorts().compatible(s.sort(a), s.sort(b)) {
        // TLC looks each member of one operand up in the other, and fails where one of them
        // does not compare
        let (each, other, keep) = match operation {
            Merge::Union => (ys, a, false),
            Merge::Intersection => (xs, b, true),
            Merge::Difference => (xs, b, false),
        };
        if operation == Merge::Union {
            out.extend_from_slice(xs);
        }
        for x in each {
            if member(s, s.child(x), other).map_err(checked::<E>)? == keep {
                out.push(x.clone());
            }
        }
        // the members of the left operand come as it holds them, which for a set TLC can sort
        // shows only where no order of them changes a sort
        let known = xs.len() < 2
            || matches!(s.node(a), Node::Unsorted(_))
            || s.sorts().compatible(s.sort(a), s.sort(a));
        return Ok(match known {
            true => CheckedSet::new(s, out)?,
            false => CheckedSet::in_any_order(s, out)?,
        }
        .build()?);
    }
    let (mut i, mut j) = (0, 0);
    while i < xs.len() && j < ys.len() {
        let order = cmp_proven(s, s.child(&xs[i]), s.child(&ys[j]));
        match (operation, order) {
            (Merge::Union, Ordering::Greater) => out.push(ys[j].clone()),
            (Merge::Union, Ordering::Less | Ordering::Equal)
            | (Merge::Intersection, Ordering::Equal)
            | (Merge::Difference, Ordering::Less) => out.push(xs[i].clone()),
            (Merge::Intersection, Ordering::Less | Ordering::Greater)
            | (Merge::Difference, Ordering::Equal | Ordering::Greater) => {}
        }
        i += usize::from(order != Ordering::Greater);
        j += usize::from(order != Ordering::Less);
    }
    if operation != Merge::Intersection {
        out.extend_from_slice(&xs[i..]);
    }
    if operation == Merge::Union {
        out.extend_from_slice(&ys[j..]);
    }
    // Union only adds to a. Intersection and difference only remove from it.
    if out.len() == xs.len() {
        return Ok(s.own(a));
    }
    Ok(CheckedSet::part(s, out)?.build()?)
}

/// `a \cup b`
pub fn union<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<S::Child, E> {
    merge(s, a, b, Merge::Union)
}

/// `a \cap b`
pub fn intersect<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<S::Child, E> {
    merge(s, a, b, Merge::Intersection)
}

/// `a \ b`
pub fn diff<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<S::Child, E> {
    merge(s, a, b, Merge::Difference)
}

/// `a \subseteq b`
pub fn is_subseteq<'s, S: Store + ?Sized, E: From<OpFault> + From<Decline>>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<bool, E> {
    let xs = set_members(s, a, "\\subseteq")?;
    // TLC's EnumerableValue.isSubsetEq and SubsetValue.member walk `a` first, so an empty `a`
    // succeeds vacuously without inspecting `b` (`{} \subseteq 1`, `{} \in SUBSET 1`)
    if xs.is_empty() {
        return Ok(true);
    }
    held_members(s, b, "\\subseteq")?;
    // in TLC's order to the first that is no member, whatever a later one would fail on
    for x in xs {
        if !member(s, s.child(x), b).map_err(checked::<E>)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `Cardinality(s)`
pub fn cardinality<'s, S: Read + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Result<usize, OpFault> {
    Ok(set_members_as(s, v, "Cardinality", OpErrorClass::Module)?.len())
}

/// `SUBSET s`, listed, for a set of at most [`MAX_SUBSET_BASE`] members; a larger one is
/// too large to list
pub fn subset<'s, S: Build + ?Sized, E: OpErr>(s: &'s S, v: S::Ref<'s>) -> Result<S::Child, E> {
    let xs = set_members(s, v, "SUBSET")?;
    let n = xs.len();
    if n > MAX_SUBSET_BASE {
        return Err(ResourceStop::TooLarge {
            what: "SUBSET of a set",
            size: n as u64,
        }
        .into());
    }
    // by size, then member by member: subsets of one size in lexicographic order of their
    // members' positions, as the members are sorted
    let mut out = Vec::with_capacity(1 << n);
    let mut pick = Vec::with_capacity(n);
    for k in 0..=n {
        let mut idx: Vec<usize> = (0..k).collect();
        loop {
            pick.clear();
            pick.extend(idx.iter().map(|&i| xs[i].clone()));
            out.push(CheckedSet::part(s, pick.clone())?.build()?);
            let Some(i) = (0..k).rev().find(|&i| idx[i] < n - k + i) else {
                break;
            };
            idx[i] += 1;
            for j in i + 1..k {
                idx[j] = idx[j - 1] + 1;
            }
        }
    }
    Ok(CheckedSet::part(s, out)?.build()?)
}

/// `UNION s`, for a set of sets. TLC looks each member up among those before it, so unlike a
/// set as written the union of two members that do not compare fails at once
pub fn big_union<'s, S: Build + ?Sized, E: OpErr>(s: &'s S, v: S::Ref<'s>) -> Result<S::Child, E> {
    let mut all = Vec::new();
    let mut interval = false;
    for x in held_members(s, v, "UNION")? {
        let xs = held_members(s, s.child(x), "UNION")?;
        // an interval makes the union a lazy one, which compares nothing until it is listed
        interval |= s.held().intervals
            && matches!(xs.first().map(|x| s.node(s.child(x))), Some(Node::Int(_)));
        all.extend_from_slice(xs);
    }
    match CheckedSet::in_any_order(s, all.clone()) {
        Ok(set) => Ok(set.build()?),
        Err(why) => match every_two(s, &all) {
            Sorting::Fails if !interval => Err(OpFault::Unsorted {
                value: to_tlc_string(s, v),
            }
            .into()),
            _ => Err(why.into()),
        },
    }
}

/// `{x \in s : p(x)}`
pub fn filter<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    v: S::Ref<'s>,
    mut p: impl FnMut(S::Ref<'s>) -> Result<bool, E>,
) -> Result<S::Child, E> {
    let xs = set_members(s, v, "set filter")?;
    let mut out = Vec::with_capacity(xs.len());
    crate::entries::filter(
        xs,
        |x| p(s.child(x)),
        |x| {
            out.push(x.clone());
            Ok(())
        },
    )?;
    if out.len() == xs.len() {
        return Ok(s.own(v));
    }
    Ok(CheckedSet::part(s, out)?.build()?)
}

/// `{f(x) : x \in s}`
pub fn map<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    v: S::Ref<'s>,
    mut f: impl FnMut(S::Ref<'s>) -> Result<S::Child, E>,
) -> Result<S::Child, E> {
    let xs = set_members(s, v, "set map")?;
    let mut out = Vec::with_capacity(xs.len());
    crate::entries::map(
        xs,
        |x| f(s.child(x)),
        |x| {
            out.push(x);
            Ok(())
        },
    )?;
    set(s, out)
}

/// `CHOOSE x \in s : TRUE`, the least member in TLC's order; an error on `{}`
pub fn choose_min<'s, S: Build + ?Sized, E: OpErr>(s: &'s S, v: S::Ref<'s>) -> Result<S::Child, E> {
    match set_members(s, v, "CHOOSE")?.first() {
        Some(x) => Ok(x.clone()),
        None => Err(OpFault::ChooseEmpty.into()),
    }
}

/// `CHOOSE x \in s : p(x)`, the least member in TLC's order that satisfies `p`; an error when
/// none does
pub fn choose<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    v: S::Ref<'s>,
    mut p: impl FnMut(S::Ref<'s>) -> Result<bool, E>,
) -> Result<S::Child, E> {
    for x in set_members(s, v, "CHOOSE")? {
        if p(s.child(x))? {
            return Ok(x.clone());
        }
    }
    Err(OpFault::ChooseEmpty.into())
}

// functions and records

fn key_child<'s, S: Build + ?Sized>(s: &'s S, k: Key<'s, S>) -> Result<S::Child, ResourceStop> {
    match k {
        Key::Int(i) => s.make_int(i),
        Key::Str(x) => s.make_field(x),
        Key::Val(v) => Ok(s.own(v)),
    }
}

/// `DOMAIN f`
pub fn domain<'s, S: Build + ?Sized, E: OpErr>(s: &'s S, f: S::Ref<'s>) -> Result<S::Child, E> {
    let g = fcn(s, f, "DOMAIN")?;
    let keys = (0..g.len())
        .map(|i| key_child(s, g.key(s, i)))
        .collect::<Result<Vec<_>, _>>()?;
    // keys are kept in TLC's order
    Ok(CheckedSet::part(s, keys)?.build()?)
}

fn find_field<S: Read + ?Sized>(s: &S, fs: &[(S::Str, S::Child)], name: &S::Str) -> Option<usize> {
    fs.binary_search_by(|(n, _)| s.str_cmp(n, name)).ok()
}

/// The position of key `x` in `f`'s graph, or none outside its domain. A sequence takes only
/// an integer and a record only a string, as TLC's lookup on a tuple or record does and its
/// lookup on a function of those keys fails on any other key too; any other function takes
/// a key comparable with its own, and declines one that is not
fn find<'s, S: Store + ?Sized, E: From<OpFault> + From<Decline>>(
    s: &'s S,
    f: S::Ref<'s>,
    g: Fcn<'s, S>,
    x: S::Ref<'s>,
    op: &'static str,
) -> Result<Option<usize>, E> {
    if !s.owns(f) || !s.owns(x) {
        return Err(foreign().into());
    }
    let wrong = |expected| OpFault::TypeMismatch {
        class: OpErrorClass::Core,
        op,
        expected,
        got: format!("{} applied to {}", to_tlc_string(s, f), to_tlc_string(s, x)),
    };
    match g {
        Fcn::Seq(xs) => match s.node(x) {
            Node::Int(i) if i >= 1 && (i as usize) <= xs.len() => Ok(Some(i as usize - 1)),
            Node::Int(_) => Ok(None),
            _ => Err(wrong("an integer argument for a sequence").into()),
        },
        Fcn::Rec(fs) => match s.node(x) {
            Node::Str(name) => Ok(find_field(s, fs, name)),
            _ => Err(wrong("a string argument for a record").into()),
        },
        Fcn::Fun(kv) => key_of(s, op, x, f, kv).map_err(checked::<E>),
    }
}

/// `f[x]`, an error outside `DOMAIN f`
pub fn apply<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    f: S::Ref<'s>,
    x: S::Ref<'s>,
) -> Result<S::Child, E> {
    let g = fcn(s, f, "function application")?;
    match find::<S, E>(s, f, g, x, "function application")? {
        Some(i) => Ok(g.val_child(i).clone()),
        None => Err(OpFault::NotInDomain {
            arg: to_tlc_string(s, x),
            func: to_tlc_string(s, f),
        }
        .into()),
    }
}

/// `r.name`, which TLC evaluates as `r["name"]`, so it also applies a function whose domain
/// holds the string among other values; an error outside the domain
pub fn field<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    r: S::Ref<'s>,
    name: &S::Str,
) -> Result<S::Child, E> {
    if !s.owns(r) || !s.owns_str(name) {
        return Err(foreign().into());
    }
    match s.node(r) {
        // the receiver's kind is checked before the name is made a value, so a full store
        // reports the receiver's error rather than running out of room
        Node::Fun(_) => {
            let key = s.make_field(name)?;
            apply(s, S::shorten(r), s.child(&key))
        }
        Node::Rec(fs) => match find_field(s, fs, name) {
            Some(i) => Ok(fs[i].1.clone()),
            None => Err(OpFault::NotInDomain {
                arg: str_lit(s.str_text(name)),
                func: to_tlc_string(s, r),
            }
            .into()),
        },
        _ => Err(mismatch(
            s,
            OpErrorClass::Core,
            "record field access",
            "a record or function",
            r,
        )
        .into()),
    }
}

/// `Range(f)` of the CommunityModules: `{f[x] : x \in DOMAIN f}`
pub fn range<'s, S: Build + ?Sized, E: OpErr>(s: &'s S, f: S::Ref<'s>) -> Result<S::Child, E> {
    let g = fcn(s, f, "Range")?;
    set(s, (0..g.len()).map(|i| g.val_child(i).clone()).collect())
}

fn except_index<'s, S: Store + ?Sized, E: OpErr>(
    s: &'s S,
    f: S::Ref<'s>,
    g: Fcn<'s, S>,
    x: S::Ref<'s>,
) -> Result<Option<usize>, E> {
    // TLC's EXCEPT on a tuple or record fails on a key of another kind, while on a function
    // with the same graph it compares the key with its own and leaves the function as it
    // is, and which form TLC holds is no part of the value. A function on other integers may
    // be one on an interval, whose form its evaluator keeps and decides by before this
    let domain = match g {
        _ if g.is_empty() => GraphDomain::Empty,
        Fcn::Seq(_) => GraphDomain::Sequence,
        Fcn::Rec(_) => GraphDomain::Fields,
        Fcn::Fun(_) => GraphDomain::Listed,
    };
    if !domain.agree_at(top(s, s.node(x))) {
        return Err(Decline::Identity(format!(
            "[{} EXCEPT ![{}] = ...] fails on a tuple or record but not on a function",
            to_tlc_string(s, f),
            to_tlc_string(s, x)
        ))
        .into());
    }
    find(s, f, g, x, "EXCEPT")
}

/// The old value bound to `@` by EXCEPT, or none when TLC skips the update
pub fn except_value<'s, S: Store + ?Sized, E: OpErr>(
    s: &'s S,
    f: S::Ref<'s>,
    x: S::Ref<'s>,
) -> Result<Option<S::Child>, E> {
    let g = fcn(s, f, "EXCEPT")?;
    Ok(except_index::<_, E>(s, f, g, x)?.map(|i| g.val_child(i).clone()))
}

/// `[f EXCEPT ![x] = v]`; with `x` outside `DOMAIN f` the result is `f`, as TLA+ defines it
pub fn except<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    f: S::Ref<'s>,
    x: S::Ref<'s>,
    v: S::Ref<'s>,
) -> Result<S::Child, E> {
    let g = fcn(s, f, "EXCEPT")?;
    let Some(i) = except_index::<S, E>(s, f, g, x)? else {
        return Ok(s.own(f));
    };
    if s.identical(g.val(s, i), v) {
        return Ok(s.own(f));
    }
    match g {
        Fcn::Seq(xs) => {
            let mut out = xs.to_vec();
            out[i] = s.own(v);
            seq(s, out)
        }
        Fcn::Rec(fs) => {
            let mut out = fs.to_vec();
            out[i].1 = s.own(v);
            Ok(CheckedFields::ordered(s, out)?.build()?)
        }
        Fcn::Fun(kv) => {
            let mut out = kv.to_vec();
            out[i].1 = s.own(v);
            Ok(Function::ordered(s, out, key_sort(s, f, g)?)?.build()?)
        }
    }
}

/// `Functions!IsInjective(f)`. A set of records TLC has not listed answers by its fields, which
/// its members do not tell
pub fn is_injective<'s, S: Store + ?Sized, E: From<OpFault> + From<Decline>>(
    s: &'s S,
    f: S::Ref<'s>,
) -> Result<bool, E> {
    if s.held().unlisted && matches!(s.node(f), Node::Set(_)) {
        return Err(
            Decline::Identity("IsInjective of a set TLC may not have listed".into()).into(),
        );
    }
    let graph = fcn_as(s, f, "IsInjective", OpErrorClass::Module)?;
    injective(s, graph).map_err(|stuck| match stuck {
        Stuck::Fails => {
            let values = || (0..graph.len()).map(|i| graph.val(s, i));
            let (a, b) = values()
                .enumerate()
                .flat_map(|(i, x)| values().skip(i + 1).map(move |y| (x, y)))
                .find(|(x, y)| compare(s, *x, *y) == Compared::Fails)
                .unwrap_or((f, f));
            OpFault::KindClash {
                op: "check equality of",
                a: to_tlc_string(s, a),
                b: to_tlc_string(s, b),
            }
            .into()
        }
        Stuck::Unfixed => Decline::Identity(format!(
            "IsInjective of {}, where TLC may compare two values that fail before or after two \
             that are equal",
            to_tlc_string(s, f)
        ))
        .into(),
    })
}

/// `f @@ g`: on `DOMAIN f \cup DOMAIN g`, `f`'s value where `f` is defined and `g`'s elsewhere;
/// TLC asks each key of `g` whether it equals one of `f`
pub fn merge_fcn<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    f: S::Ref<'s>,
    g: S::Ref<'s>,
) -> Result<S::Child, E> {
    let (a, b) = (
        fcn_as(s, f, "@@", OpErrorClass::Module)?,
        fcn_as(s, g, "@@", OpErrorClass::Module)?,
    );
    if b.is_empty() {
        return Ok(s.own(f));
    }
    if a.is_empty() {
        return Ok(s.own(g));
    }
    let Some(key) = s.sorts().join(key_sort(s, f, a)?, key_sort(s, g, b)?) else {
        return merge_mixed(s, a, b);
    };
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match cmp_key(s, a.key(s, i), b.key(s, j)) {
            Ordering::Less => {
                out.push((a.key(s, i), a.val_child(i)));
                i += 1;
            }
            Ordering::Greater => {
                out.push((b.key(s, j), b.val_child(j)));
                j += 1;
            }
            Ordering::Equal => {
                out.push((a.key(s, i), a.val_child(i)));
                i += 1;
                j += 1;
            }
        }
    }
    out.extend((i..a.len()).map(|i| (a.key(s, i), a.val_child(i))));
    out.extend((j..b.len()).map(|j| (b.key(s, j), b.val_child(j))));
    let kv = out
        .into_iter()
        .map(|(k, v)| Ok((key_child(s, k)?, v.clone())))
        .collect::<Result<Vec<_>, ResourceStop>>()?;
    Ok(Function::ordered(s, kv, key)?.build()?)
}

/// [`merge_fcn`] of functions whose keys are of several kinds
fn merge_mixed<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    f: Fcn<'s, S>,
    g: Fcn<'s, S>,
) -> Result<S::Child, E> {
    let keys = |f: Fcn<'s, S>| {
        let keys = (0..f.len()).map(|i| key_child(s, f.key(s, i)));
        keys.collect::<Result<Vec<_>, ResourceStop>>()
    };
    let (ks, more) = (keys(f)?, keys(g)?);
    let lacked = lacked(s, &ks, &more).map_err(checked::<E>)?;
    let mut kv: Vec<_> = (ks.into_iter().enumerate())
        .map(|(i, k)| (k, f.val_child(i).clone()))
        .collect();
    kv.extend(
        lacked
            .into_iter()
            .map(|i| (more[i].clone(), g.val_child(i).clone())),
    );
    function(s, kv)
}

/// `x :> v`, the function on `{x}`
pub fn single<'s, S: Build + ?Sized, E: OpErr>(
    s: &'s S,
    x: S::Ref<'s>,
    v: S::Ref<'s>,
) -> Result<S::Child, E> {
    function(s, vec![(s.own(x), s.own(v))])
}

// construction

/// The record with these fields, sorted by name; `[]` with no fields is the function on the
/// empty set, `<<>>`
pub fn record<S: Build + ?Sized, E: OpErr>(
    s: &S,
    fs: Vec<(S::Str, S::Child)>,
) -> Result<S::Child, E> {
    if fs.is_empty() {
        return seq(s, Vec::new());
    }
    Ok(CheckedFields::new(s, fs).map_err(checked::<E>)?.build()?)
}

/// The function with this graph, in canonical form: on `1..n` or the empty set a sequence, on
/// a nonempty set of strings a record, otherwise sorted by key in TLC's order. A key given
/// twice with one value counts once; with two it is TLC's error. Declined when two keys are
/// not comparable
pub fn function<S: Build + ?Sized, E: OpErr>(
    s: &S,
    kv: Vec<(S::Child, S::Child)>,
) -> Result<S::Child, E> {
    Ok(Function::new(s, kv).map_err(checked::<E>)?.build()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canon::{NameTable, OpError, Tree};

    #[test]
    fn product_order_and_limits_follow_the_evaluated_factors() {
        let rows = product_rows(vec![&[1, 2][..], &[3, 4]], 4, "rows").unwrap();
        assert_eq!(rows.collect::<Vec<_>>(), [[1, 3], [2, 3], [1, 4], [2, 4]]);
        assert_eq!(
            product_rows::<i32>(vec![], 1, "rows")
                .unwrap()
                .collect::<Vec<_>>(),
            [Vec::<i32>::new()]
        );
        assert_eq!(
            product_rows(vec![&[1, 2][..], &[]], 0, "rows")
                .unwrap()
                .len(),
            0
        );
        assert!(matches!(
            product_rows(vec![&[1, 2][..], &[3, 4]], 3, "rows"),
            Err(ResourceStop::TooLarge {
                what: "rows",
                size: 4
            })
        ));
    }

    #[test]
    fn except_lookup_distinguishes_absence_fault_and_refusal() {
        let t = Tree::new(NameTable::new(["field"]));
        let seq = t.seq(vec![t.int(7)]).unwrap();
        let field = t.str(t.names().name("field")).unwrap();
        let old = |f: &_, k: &_| except_value::<_, OpError>(&t, f, k);
        assert_eq!(old(&seq, &t.int(1)), Ok(Some(t.int(7))));
        assert_eq!(old(&seq, &t.int(2)), Ok(None));
        assert!(matches!(
            old(&seq, &field),
            Err(OpError::Tlc(OpFault::TypeMismatch { .. }))
        ));
        assert!(matches!(
            old(&t.seq(vec![]).unwrap(), &field),
            Err(OpError::Decline(Decline::Identity(_)))
        ));
    }

    #[test]
    fn deferred_results_follow_the_same_keys_as_built_functions() {
        let t = Tree::new(NameTable::new(["z", "a"]));
        let a = t.names().name("a");
        let z = t.names().name("z");
        let parts = FunctionParts::new(&t, vec![(t.int(2), "two"), (t.int(1), "one")]);
        assert_eq!(parts, Ok(FunctionParts::Sequence(vec!["one", "two"])));
        let fields = FunctionParts::new(
            &t,
            vec![
                (t.str(a.clone()).unwrap(), 1),
                (t.str(z.clone()).unwrap(), 2),
            ],
        );
        assert_eq!(fields, Ok(FunctionParts::Record(vec![(z, 2), (a, 1)])));
        assert!(matches!(
            FunctionParts::new(&t, vec![(t.int(1), 1), (t.int(1), 2)]),
            Err(Decline::Layout(_))
        ));
    }

    #[test]
    fn sorted_merges_match_bit_sets() {
        let t = Tree::new(NameTable::new(["a"]));
        let set = |bits: u32| {
            t.set(
                (0..4)
                    .filter(|i| bits & (1 << i) != 0)
                    .map(|i| t.int(i))
                    .collect(),
            )
            .unwrap()
        };
        for a in 0..16 {
            for b in 0..16 {
                let (x, y) = (set(a), set(b));
                assert_eq!(union::<_, OpError>(&t, &x, &y), Ok(set(a | b)));
                assert_eq!(intersect::<_, OpError>(&t, &x, &y), Ok(set(a & b)));
                assert_eq!(diff::<_, OpError>(&t, &x, &y), Ok(set(a & !b)));
            }
        }
    }

    #[test]
    fn is_subseteq_checks_inclusion_empty_sets_and_comparability() {
        let t = Tree::new(NameTable::new(["a"]));
        let other = Tree::new(NameTable::new(["a"]));
        let empty = t.set(vec![]).unwrap();
        let s1 = t.set(vec![t.int(1)]).unwrap();
        let s13 = t.set(vec![t.int(1), t.int(3)]).unwrap();
        let s123 = t.set(vec![t.int(1), t.int(2), t.int(3)]).unwrap();
        let s14 = t.set(vec![t.int(1), t.int(4)]).unwrap();
        let s_str = t.set(vec![t.str(t.names().name("a")).unwrap()]).unwrap();
        let foreign = other.set(vec![other.int(1)]).unwrap();

        let sub = |a: &_, b: &_| is_subseteq::<_, OpError>(&t, a, b);
        assert_eq!(sub(&empty, &t.int(1)), Ok(true));
        assert_eq!(sub(&s13, &empty), Ok(false));
        assert_eq!(sub(&s13, &s123), Ok(true));
        assert_eq!(sub(&s14, &s123), Ok(false));
        assert_eq!(sub(&s123, &s13), Ok(false));
        assert!(matches!(
            sub(&s13, &t.int(1)),
            Err(OpError::Tlc(OpFault::TypeMismatch { .. }))
        ));
        assert!(matches!(
            sub(&s1, &s_str),
            Err(OpError::Tlc(OpFault::KindClash { .. }))
        ));
        assert!(matches!(
            sub(&s123, &s_str),
            Err(OpError::Tlc(OpFault::KindClash { .. }))
        ));
        assert!(matches!(
            sub(&s13, &foreign),
            Err(OpError::Decline(Decline::Layout(_)))
        ));
    }

    #[test]
    fn op_faults_own_their_tlc_error_class() {
        use crate::error::{FaultClass, TlcException};

        let t = Tree::new(NameTable::new(["a", "b"]));
        let one = t.int(1);
        let two = t.int(2);
        let str_a = t.str(t.names().name("a")).unwrap();
        let empty_set = t.set(vec![]).unwrap();
        let set_one = t.set(vec![one.clone()]).unwrap();
        let set_str = t.set(vec![str_a.clone()]).unwrap();
        let empty_seq = t.seq(vec![]).unwrap();
        let seq_one = t.seq(vec![one.clone()]).unwrap();
        let rec_a = t.record(vec![(t.names().name("a"), one.clone())]).unwrap();

        let expect_class = |err: OpError, class: FaultClass, exc: TlcException| {
            let OpError::Tlc(fault) = err else {
                panic!("expected OpError::Tlc, got {err:?}");
            };
            assert_eq!(fault.fault_class(), class, "{fault:?}");
            assert_eq!(fault.tlc_exception(), exc, "{fault:?}");
        };

        // core TLC evaluator errors (TLCRuntimeException, exit 75 in Next)
        for err in [
            mem::<_, OpError>(&t, &one, &one).unwrap_err(),
            union::<_, OpError>(&t, &set_one, &one).unwrap_err(),
            intersect::<_, OpError>(&t, &set_one, &one).unwrap_err(),
            diff::<_, OpError>(&t, &set_one, &one).unwrap_err(),
            is_subseteq::<_, OpError>(&t, &one, &set_one).unwrap_err(),
            is_subseteq::<_, OpError>(&t, &set_one, &one).unwrap_err(),
            subset::<_, OpError>(&t, &one).unwrap_err(),
            big_union::<_, OpError>(&t, &one).unwrap_err(),
            big_union::<_, OpError>(&t, &set_one).unwrap_err(),
            choose_min::<_, OpError>(&t, &empty_set).unwrap_err(),
            choose_min::<_, OpError>(&t, &one).unwrap_err(),
            domain::<_, OpError>(&t, &one).unwrap_err(),
            apply::<_, OpError>(&t, &one, &one).unwrap_err(),
            apply::<_, OpError>(&t, &seq_one, &two).unwrap_err(),
            apply::<_, OpError>(&t, &seq_one, &str_a).unwrap_err(),
            field::<_, OpError>(&t, &rec_a, &t.names().name("b")).unwrap_err(),
            field::<_, OpError>(&t, &one, &t.names().name("a")).unwrap_err(),
            range::<_, OpError>(&t, &one).unwrap_err(),
            except::<_, OpError>(&t, &one, &one, &two).unwrap_err(),
            index::<_, OpError>(&t, &one, 1).unwrap_err(),
            index::<_, OpError>(&t, &seq_one, 5).unwrap_err(),
            add::<_, OpError>(&t, &one, &str_a).unwrap_err(),
            mem::<_, OpError>(&t, &one, &set_str).unwrap_err(),
            is_subseteq::<_, OpError>(&t, &set_one, &set_str).unwrap_err(),
            t.eq(&one, &str_a).map_err(OpError::from).unwrap_err(),
            t.record(vec![
                (t.names().name("a"), one.clone()),
                (t.names().name("a"), two.clone()),
            ])
            .unwrap_err(),
            OpError::Tlc(as_int(&t, &str_a).unwrap_err()),
            OpError::Tlc(as_bool(&t, &one).unwrap_err()),
        ] {
            expect_class(err, FaultClass::Core, TlcException::Runtime);
        }

        // standard module errors (EvalException, exit 255 in Next)
        for err in [
            OpError::Tlc(cardinality(&t, &one).unwrap_err()),
            OpError::Tlc(len(&t, &one).unwrap_err()),
            head::<_, OpError>(&t, &empty_seq).unwrap_err(),
            head::<_, OpError>(&t, &one).unwrap_err(),
            tail::<_, OpError>(&t, &empty_seq).unwrap_err(),
            tail::<_, OpError>(&t, &one).unwrap_err(),
            append::<_, OpError>(&t, &one, &two).unwrap_err(),
            concat::<_, OpError>(&t, &one, &seq_one).unwrap_err(),
            concat::<_, OpError>(&t, &seq_one, &one).unwrap_err(),
            concat::<_, OpError>(&t, &str_a, &seq_one).unwrap_err(),
            subseq::<_, OpError>(&t, &one, 1, 1).unwrap_err(),
            subseq::<_, OpError>(&t, &seq_one, 1, 5).unwrap_err(),
            select_seq::<_, OpError>(&t, &one, |_| Ok(true)).unwrap_err(),
            merge_fcn::<_, OpError>(&t, &one, &seq_one).unwrap_err(),
            merge_fcn::<_, OpError>(&t, &seq_one, &one).unwrap_err(),
            OpError::Tlc(as_int_in(&t, &str_a, "SubSeq", OpErrorClass::Module).unwrap_err()),
        ] {
            expect_class(err, FaultClass::Module, TlcException::Eval);
        }

        // integer overflow errors (EvalException code 2178, exit 255 in Next)
        let max_i32 = t.int(i32::MAX);
        for err in [
            int::<_, OpError>(&t, i64::from(i32::MAX) + 1).unwrap_err(),
            add::<_, OpError>(&t, &max_i32, &one).unwrap_err(),
        ] {
            expect_class(err, FaultClass::Overflow, TlcException::Eval);
        }
    }

    /// Canonical set ops do not know whether an empty canonical `{}` came from a TLC Reducible
    /// (`{}`, `1..0`) or a lazy set (`[{1} -> {}]`), so they never silently swallow non-set
    /// operands; callers that proved `SetClass::reduces() == Some(true)` short-circuit before
    /// calling them
    #[test]
    fn canonical_empty_set_ops_still_reject_non_sets_as_core() {
        use crate::{FaultClass, TlcException};

        let t = Tree::new(NameTable::new([]));
        let empty = t.set(vec![]).unwrap();
        let three = t.int(3);

        for err in [
            union::<_, OpError>(&t, &empty, &three).unwrap_err(),
            union::<_, OpError>(&t, &three, &empty).unwrap_err(),
            intersect::<_, OpError>(&t, &empty, &three).unwrap_err(),
            intersect::<_, OpError>(&t, &three, &empty).unwrap_err(),
            diff::<_, OpError>(&t, &empty, &three).unwrap_err(),
            diff::<_, OpError>(&t, &three, &empty).unwrap_err(),
        ] {
            let OpError::Tlc(fault) = err else {
                panic!("expected core OpError::Tlc, got {err:?}");
            };
            assert_eq!(fault.fault_class(), FaultClass::Core, "{fault:?}");
            assert_eq!(fault.tlc_exception(), TlcException::Runtime, "{fault:?}");
        }
    }
}
