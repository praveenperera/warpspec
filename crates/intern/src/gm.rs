//! The runtime that models written by `warpspec gen` call for interned state variables
//!
//! A generated model keeps its own [`InternArena`] (`Model`), seeded at start-up with the
//! constants the generator interned, in the generator's order, so the handle ids it wrote
//! into the model as literals name the same values here. Every operation is total: it
//! returns its value with whether it succeeded, and a failed one returns [`FAILED`] (an id no
//! value has), 0 or an empty slice, which the generated code never uses where the failure is
//! reported. An operation given [`FAILED`] fails in turn, so a failed result can never pass
//! for FALSE or any other value. The model evaluates branch-free and raises the error only
//! where TLC's evaluation would reach it
//!
//! Handles cross this boundary as raw `u32` ids, the form a state word holds them in

use std::collections::HashMap;

use crate::arena::InternArena;
use warpspec_value::canon::{Build, Fcn, Held, Node, OpErrorClass, OpFault, Read, ResourceStop};

use crate::Decline;
use crate::error::{Rt, RtError};
use crate::symmetry::Perm;
use crate::value::{ArenaVal, Handle, ModelId, StrId};

pub use crate::seed::Model;

/// One step of a model's seed, which the generator runs on its own arena to learn the id
/// it writes into the model. A compound value names its parts by the ids earlier steps
/// returned, so a part shared by many values is written once
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SeedOp {
    Bool(bool),
    Int(i32),
    /// A string value
    Str(String),
    Model(String),
    /// A string as a record field name, which returns its string id
    Field(String),
    Set(Vec<u32>),
    Seq(Vec<u32>),
    /// Fields by string id, with their values
    Rec(Vec<(u32, u32)>),
    Func(Vec<(u32, u32)>),
}

/// Runs one seed step, returning the raw id it names
pub fn seed_op(a: &InternArena, op: &SeedOp) -> Rt<u32> {
    let hs = |xs: &[u32]| xs.iter().map(|&x| h(x)).collect::<Vec<_>>();
    let pairs = |kv: &[(u32, u32)]| kv.iter().map(|&(k, v)| (h(k), h(v))).collect::<Vec<_>>();
    Ok(match op {
        SeedOp::Bool(b) => a.make_bool(*b)?.raw(),
        SeedOp::Int(i) => a.intern_int(i64::from(*i))?.raw(),
        SeedOp::Str(s) => a.intern_str(s)?.raw(),
        SeedOp::Model(m) => a.intern_model_named(m)?.raw(),
        SeedOp::Field(s) => a.str_id(s)?.raw(),
        SeedOp::Set(xs) => a.intern_set(hs(xs))?.raw(),
        SeedOp::Seq(xs) => a.intern_seq(&hs(xs))?.raw(),
        SeedOp::Rec(fs) => a
            .intern_record(
                fs.iter()
                    .map(|&(n, v)| (StrId::from_raw(n), h(v)))
                    .collect(),
            )?
            .raw(),
        SeedOp::Func(kv) => a.intern_func(pairs(kv))?.raw(),
    })
}

/// A seed as the flat stream `seed_stream` replays: per step its tag, the id it must
/// return, and its operands, a string as its index in the returned table
pub fn encode_seed(ops: &[(SeedOp, u32)]) -> (Vec<u32>, Vec<String>) {
    let (mut out, mut strs) = (Vec::new(), Vec::<String>::new());
    let mut ix: HashMap<String, u32> = HashMap::new();
    let mut str_ix = |s: &str| -> u32 {
        *ix.entry(s.to_string()).or_insert_with(|| {
            strs.push(s.to_string());
            u32::try_from(strs.len() - 1).expect("seed string index fits a word")
        })
    };
    let len = |n| u32::try_from(n).expect("seed length fits a word");
    for (op, raw) in ops {
        match op {
            SeedOp::Bool(b) => out.extend([0, *raw, u32::from(*b)]),
            SeedOp::Int(i) => out.extend([1, *raw, *i as u32]),
            SeedOp::Str(s) => out.extend([2, *raw, str_ix(s)]),
            SeedOp::Model(m) => out.extend([3, *raw, str_ix(m)]),
            SeedOp::Field(s) => out.extend([4, *raw, str_ix(s)]),
            SeedOp::Set(xs) | SeedOp::Seq(xs) => {
                let tag = if matches!(op, SeedOp::Set(_)) { 5 } else { 6 };
                out.extend([tag, *raw, len(xs.len())]);
                out.extend_from_slice(xs);
            }
            SeedOp::Rec(kv) | SeedOp::Func(kv) => {
                let tag = if matches!(op, SeedOp::Rec(_)) { 7 } else { 8 };
                out.extend([tag, *raw, len(kv.len())]);
                for &(k, v) in kv {
                    out.extend([k, v]);
                }
            }
        }
    }
    (out, strs)
}

/// Replays a seed `encode_seed` wrote, checking each step returns the id the generator saw
pub fn seed_stream(a: &InternArena, mut stream: &[u32], strs: &[&str]) -> Rt<()> {
    fn malformed() -> RtError {
        Decline::Layout("invalid arena seed".into()).into()
    }
    while !stream.is_empty() {
        let ([tag, want, arg], rest) = stream.split_first_chunk::<3>().ok_or_else(malformed)?;
        stream = rest;
        let text = || {
            strs.get(*arg as usize)
                .map(|s| s.to_string())
                .ok_or_else(malformed)
        };
        let op = match *tag {
            0 if *arg <= 1 => SeedOp::Bool(*arg == 1),
            1 => SeedOp::Int(*arg as i32),
            2 => SeedOp::Str(text()?),
            3 => SeedOp::Model(text()?),
            4 => SeedOp::Field(text()?),
            5 | 6 => {
                let (xs, rest) = stream
                    .split_at_checked(*arg as usize)
                    .ok_or_else(malformed)?;
                stream = rest;
                if *tag == 5 {
                    SeedOp::Set(xs.to_vec())
                } else {
                    SeedOp::Seq(xs.to_vec())
                }
            }
            7 | 8 => {
                let n = (*arg as usize).checked_mul(2).ok_or_else(malformed)?;
                let (pairs, rest) = stream.split_at_checked(n).ok_or_else(malformed)?;
                stream = rest;
                let kv = pairs
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|&[k, v]| (k, v))
                    .collect();
                if *tag == 7 {
                    SeedOp::Rec(kv)
                } else {
                    SeedOp::Func(kv)
                }
            }
            _ => return Err(malformed()),
        };
        if *want == FAILED || seed_op(a, &op)? != *want {
            return Err(Decline::Layout(format!("arena seed does not produce id {want}")).into());
        }
    }
    Ok(())
}

/// The raw id of [`Handle::FAILED`], what a handle-valued operation gives when it fails
pub const FAILED: u32 = Handle::FAILED.raw();

/// The value as a pair with success, `fail` on an error. The pair cannot say whether the
/// error is TLC's, so the arena keeps one that is not for the run to read
/// ([`InternArena::unanswered`]). A failed handle-valued operation gives [`FAILED`], never a
/// value, so the generated code cannot mistake it for FALSE: it raises the failure where TLC
/// would meet it, and any operation it runs on the result first fails in turn ([`on`])
#[inline]
fn ok<T>(a: &InternArena, r: Rt<T>, fail: T) -> (T, bool) {
    match r {
        Ok(v) => (v, true),
        Err(e) => {
            a.note(&e);
            (fail, false)
        }
    }
}

/// `f` over the handles `xs` name, or `fail` when one of them is [`FAILED`]. An operation on
/// a failed result fails too, noting nothing: the operation that failed noted its error,
/// which the generated code raises first, as TLC meets it before this one
#[inline]
fn on<const N: usize, T>(
    a: &InternArena,
    xs: [u32; N],
    fail: T,
    f: impl FnOnce([Handle; N]) -> Rt<T>,
) -> (T, bool) {
    if xs.contains(&FAILED) {
        return (fail, false);
    }
    ok(a, f(xs.map(h)), fail)
}

/// [`on`] for a handle-valued operation, which fails with [`FAILED`]
#[inline]
fn hon<const N: usize>(
    a: &InternArena,
    xs: [u32; N],
    f: impl FnOnce([Handle; N]) -> Rt<Handle>,
) -> (u32, bool) {
    on(a, xs, FAILED, |xs| {
        let value = f(xs)?;
        if value.is_failed() {
            return Err(RtError::InvalidHandle(value));
        }
        Ok(value.raw())
    })
}

#[inline]
fn h(raw: u32) -> Handle {
    Handle::from_raw(raw)
}

/// Handles as raw ids; `Handle` is a transparent `u32`
#[inline]
fn raws(xs: &[Handle]) -> &[u32] {
    // SAFETY: Handle is #[repr(transparent)] over u32
    unsafe { std::slice::from_raw_parts(xs.as_ptr().cast::<u32>(), xs.len()) }
}

/// The handles of a literal's parts, or none when one is [`FAILED`]
#[inline]
fn handles(xs: impl IntoIterator<Item = u32>) -> Option<Vec<Handle>> {
    xs.into_iter()
        .map(|x| (x != FAILED).then(|| h(x)))
        .collect()
}

/// The handle of a Boolean
#[inline]
pub fn boolean(a: &InternArena, b: bool) -> u32 {
    hon(a, [], |_| a.intern_bool(b)).0
}

/// The handle of an integer, which must be one of TLC's 32-bit integers
#[inline]
pub fn int(a: &InternArena, i: i64) -> (u32, bool) {
    hon(a, [], |[]| a.intern_int(i))
}

/// The largest interval `interval` builds, as `MAX_SUBSET_BASE` bounds SUBSET
pub const MAX_INTERVAL: i64 = 1 << 24;

fn interval_rt(a: &InternArena, lo: i64, hi: i64) -> Rt<Handle> {
    if hi < lo {
        return Ok(a.empty_set());
    }
    let span = hi.abs_diff(lo);
    if span >= MAX_INTERVAL as u64 {
        return Err(ResourceStop::TooLarge {
            what: "an interval",
            size: span.saturating_add(1),
        }
        .into());
    }
    let xs = (lo..=hi).map(|i| a.intern_int(i)).collect::<Rt<Vec<_>>>()?;
    a.intern_set(xs)
}

/// `lo..hi`, empty when `hi < lo`
pub fn interval(a: &InternArena, lo: i64, hi: i64) -> (u32, bool) {
    hon(a, [], |[]| interval_rt(a, lo, hi))
}

/// The integer a handle holds
#[inline]
pub fn get_int(a: &InternArena, x: u32) -> (i64, bool) {
    on(a, [x], 0, |[x]| a.rt_int(x).map(i64::from))
}

/// The Boolean a handle holds
#[inline]
pub fn get_bool(a: &InternArena, x: u32) -> (bool, bool) {
    on(a, [x], false, |[x]| a.rt_bool(x))
}

/// Whether a value is a finite function with strictly positive integer counts
pub fn is_a_bag(a: &InternArena, x: u32) -> (bool, bool) {
    on(a, [x], false, |[x]| {
        let graph = Fcn::of(Read::node(a, a.checked(x)?));
        Ok(graph.is_some_and(|g| {
            (0..g.len()).all(|i| matches!(Read::node(a, g.val(a, i)), Node::Int(1..)))
        }))
    })
}

/// `x = y`, raising TLC's error on values it cannot compare. Two failed results are not equal
/// values: the comparison fails with them
#[inline]
pub fn eq(a: &InternArena, x: u32, y: u32, held: u32) -> (bool, bool) {
    on(a, [x, y], false, |[x, y]| {
        a.holding(Held::from_bits(held)).eq(x, y)
    })
}

/// A literal built of `parts`, failing without noting when one of them is [`FAILED`]
fn literal(
    a: &InternArena,
    parts: Option<Vec<Handle>>,
    f: impl FnOnce(Vec<Handle>) -> Rt<Handle>,
) -> (u32, bool) {
    match parts {
        Some(xs) => ok(a, f(xs).map(Handle::raw), FAILED),
        None => (FAILED, false),
    }
}

/// The set of `xs`, sorted and deduplicated
pub fn set_of(a: &InternArena, xs: &[u32], held: u32) -> (u32, bool) {
    literal(a, handles(xs.iter().copied()), |xs| {
        a.holding(Held::from_bits(held)).set(xs)
    })
}

/// The sequence (tuple) of `xs`
pub fn seq_of(a: &InternArena, xs: &[u32]) -> (u32, bool) {
    literal(a, handles(xs.iter().copied()), |xs| a.intern_seq(&xs))
}

/// The record with fields named by seeded string ids
pub fn rec_of(a: &InternArena, fs: &[(u32, u32)]) -> (u32, bool) {
    literal(a, handles(fs.iter().map(|&(_, x)| x)), |xs| {
        let fs = fs
            .iter()
            .zip(xs)
            .map(|(&(n, _), x)| (StrId::from_raw(n), x));
        a.intern_record(fs.collect())
    })
}

/// The function with this graph
pub fn fun_of(a: &InternArena, kv: &[(u32, u32)], held: u32) -> (u32, bool) {
    literal(a, handles(kv.iter().flat_map(|&(k, x)| [k, x])), |xs| {
        let kv = xs.as_chunks::<2>().0.iter().map(|&[k, x]| (k, x));
        a.holding(Held::from_bits(held)).func(kv.collect())
    })
}

/// A set's members in TLC's order
#[inline]
pub fn members(a: &InternArena, s: u32) -> (&[u32], bool) {
    on(a, [s], &[], |[s]| a.set_members(s, "\\in").map(raws))
}

/// The members `ms` of a set in the order TLC walks an action-level `\\A` over it before
/// every variable is assigned: the first, then the rest last first (Tool.java
/// getNextStates, OPCODE_bf)
#[inline]
pub fn forall_walk(ms: &[u32]) -> impl Iterator<Item = &u32> {
    ms.iter().take(1).chain(ms.iter().skip(1).rev())
}

/// A sequence's elements, head first
#[inline]
pub fn elems(a: &InternArena, s: u32) -> (&[u32], bool) {
    on(a, [s], &[], |[s]| {
        a.seq_elems(s, "a sequence operator").map(raws)
    })
}

/// `x \in s`
#[inline]
pub fn mem(a: &InternArena, x: u32, s: u32, held: u32) -> (bool, bool) {
    on(a, [x, s], false, |[x, s]| {
        a.holding(Held::from_bits(held)).mem(x, s)
    })
}

pub fn union(a: &InternArena, x: u32, y: u32, held: u32) -> (u32, bool) {
    hon(a, [x, y], |[x, y]| {
        a.holding(Held::from_bits(held)).union(x, y)
    })
}

pub fn inter(a: &InternArena, x: u32, y: u32, held: u32) -> (u32, bool) {
    hon(a, [x, y], |[x, y]| {
        a.holding(Held::from_bits(held)).intersect(x, y)
    })
}

pub fn diff(a: &InternArena, x: u32, y: u32, held: u32) -> (u32, bool) {
    hon(a, [x, y], |[x, y]| {
        a.holding(Held::from_bits(held)).diff(x, y)
    })
}

pub fn subseteq(a: &InternArena, x: u32, y: u32, held: u32) -> (bool, bool) {
    on(a, [x, y], false, |[x, y]| {
        a.holding(Held::from_bits(held)).is_subseteq(x, y)
    })
}

pub fn is_injective(a: &InternArena, f: u32, held: u32) -> (bool, bool) {
    on(a, [f], false, |[f]| {
        a.holding(Held::from_bits(held)).is_injective(f)
    })
}

pub fn card(a: &InternArena, s: u32) -> (i64, bool) {
    on(a, [s], 0, |[s]| a.rt_cardinality(s).map(|n| n as i64))
}

/// `UNION s`
pub fn big_union(a: &InternArena, s: u32, held: u32) -> (u32, bool) {
    hon(a, [s], |[s]| a.holding(Held::from_bits(held)).big_union(s))
}

/// `SUBSET s`
pub fn powerset(a: &InternArena, s: u32) -> (u32, bool) {
    hon(a, [s], |[s]| a.rt_subset(s))
}

pub fn len(a: &InternArena, s: u32) -> (i64, bool) {
    on(a, [s], 0, |[s]| a.rt_len(s).map(|n| n as i64))
}

pub fn head(a: &InternArena, s: u32) -> (u32, bool) {
    hon(a, [s], |[s]| a.rt_head(s))
}

pub fn tail(a: &InternArena, s: u32) -> (u32, bool) {
    hon(a, [s], |[s]| a.rt_tail(s))
}

pub fn append(a: &InternArena, s: u32, x: u32) -> (u32, bool) {
    hon(a, [s, x], |[s, x]| a.rt_append(s, x))
}

pub fn concat(a: &InternArena, s: u32, t: u32) -> (u32, bool) {
    hon(a, [s, t], |[s, t]| a.rt_concat(s, t))
}

pub fn subseq(a: &InternArena, s: u32, m: i64, n: i64) -> (u32, bool) {
    hon(a, [s], |[s]| a.rt_subseq(s, m, n))
}

/// Whether `x` is a tuple of exactly `n` elements, as a bound `<<a, b>> \in S` needs of
/// each member of `S`; a failed result is none
#[inline]
pub fn is_tuple(a: &InternArena, x: u32, n: usize) -> bool {
    matches!(lookup(a, x), Some(ArenaVal::Seq(xs)) if xs.len() == n)
}

/// `f[x]`, a sequence index included
pub fn apply(a: &InternArena, f: u32, x: u32, held: u32) -> (u32, bool) {
    hon(a, [f, x], |[f, x]| {
        a.holding(Held::from_bits(held)).apply(f, x)
    })
}

/// `r.name`, the name a seeded string id
pub fn field(a: &InternArena, r: u32, name: u32) -> (u32, bool) {
    hon(a, [r], |[r]| a.rt_field(r, StrId::from_raw(name)))
}

/// `[f EXCEPT ![x] = v]`
pub fn except(a: &InternArena, f: u32, x: u32, v: u32, held: u32) -> (u32, bool) {
    hon(a, [f, x, v], |[f, x, v]| {
        a.holding(Held::from_bits(held)).except(f, x, v)
    })
}

/// `Range(f)`: the values of a function, sequence or record
pub fn range(a: &InternArena, f: u32, held: u32) -> (u32, bool) {
    hon(a, [f], |[f]| a.holding(Held::from_bits(held)).range(f))
}

pub fn domain(a: &InternArena, f: u32) -> (u32, bool) {
    hon(a, [f], |[f]| a.rt_domain(f))
}

/// `f @@ g`
pub fn func_merge(a: &InternArena, f: u32, g: u32, held: u32) -> (u32, bool) {
    hon(a, [f, g], |[f, g]| {
        a.holding(Held::from_bits(held)).func_merge(f, g)
    })
}

/// `x :> v`
pub fn single(a: &InternArena, x: u32, v: u32) -> (u32, bool) {
    hon(a, [x, v], |[x, v]| a.rt_override(x, v))
}

/// A set no generated model can list, tested for membership without enumerating it
#[derive(Clone, Debug)]
pub enum Lazy {
    /// A finite set the arena holds
    Fin(u32),
    Int,
    Nat,
    Str,
    /// TLC's `Any`, which holds every value
    Any,
    /// `SUBSET S`
    Subset(Box<Lazy>),
    /// `Seq(S)`
    Seq(Box<Lazy>),
    /// `[D -> R]`
    FuncSet(Box<Lazy>, Box<Lazy>),
    /// `[f1 : S1, ...]`, fields by seeded string id
    RecSet(Vec<(u32, Lazy)>),
    /// `S1 \X ... \X Sn`
    Product(Vec<Lazy>),
    /// `S1 \cup S2`
    Cup(Box<Lazy>, Box<Lazy>),
}

impl Lazy {
    /// Whether `x` is a member, failing where TLC fails to decide it: a value of a kind the
    /// set cannot hold is an error, except an untyped model value, which is in no such set
    pub fn holds(&self, a: &InternArena, x: Handle) -> Rt<bool> {
        let value = a.resolve(x)?;
        let other_kind = |class: OpErrorClass, what: &'static str| match value {
            ArenaVal::Model(m) if a.model_type(*m).is_none() => Ok(false),
            _ => Err(OpFault::TypeMismatch {
                class,
                op: "\\in",
                expected: what,
                got: a.rt_fmt_tlc(x),
            }
            .into()),
        };
        let all = |s: &Lazy, xs: &[Handle]| -> Rt<bool> {
            for &m in xs {
                if !s.holds(a, m)? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        match self {
            Lazy::Fin(s) => a.rt_mem(x, h(*s)),
            Lazy::Any => Ok(true),
            Lazy::Int | Lazy::Nat => match value {
                ArenaVal::Int(i) => Ok(matches!(self, Lazy::Int) || *i >= 0),
                _ => other_kind(OpErrorClass::Module, "an integer"),
            },
            Lazy::Str => match value {
                ArenaVal::Str(_) => Ok(true),
                _ => other_kind(OpErrorClass::Module, "a string"),
            },
            // TLC tests `SUBSET S` by enumerating `x`, so even an untyped model value fails
            Lazy::Subset(s) => match value {
                ArenaVal::Set(_) => all(s, a.set_members(x, "\\in")?),
                _ => Err(OpFault::TypeMismatch {
                    class: OpErrorClass::Core,
                    op: "\\in",
                    expected: "a set",
                    got: a.rt_fmt_tlc(x),
                }
                .into()),
            },
            // a function over `1..n` is held as a sequence, so any other function is no tuple
            Lazy::Seq(s) => match value {
                ArenaVal::Seq(xs) => all(s, xs),
                _ => other_kind(OpErrorClass::Module, "a sequence"),
            },
            Lazy::FuncSet(d, r) => {
                if !matches!(
                    value,
                    ArenaVal::Seq(_) | ArenaVal::Record(_) | ArenaVal::Func(_)
                ) {
                    return other_kind(OpErrorClass::Core, "a function");
                }
                let dom = a.rt_domain(x)?;
                if !d.same_as(a, dom, matches!(value, ArenaVal::Seq(_)))? {
                    return Ok(false);
                }
                for &k in a.set_members(dom, "\\in")? {
                    if !r.holds(a, a.rt_apply(x, k)?)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Lazy::RecSet(fs) => match value {
                ArenaVal::Record(have) => {
                    if have.len() != fs.len() {
                        return Ok(false);
                    }
                    // TLC walks both field lists in its order of names, stopping at the first
                    // name that differs or value outside its set, so that order decides
                    // which field's error it meets
                    let mut want: Vec<&(u32, Lazy)> = fs.iter().collect();
                    if want.iter().any(|(n, _)| a.strs.try_get(*n).is_none()) {
                        return Err(Decline::Layout("unknown record field".into()).into());
                    }
                    want.sort_by_key(|(n, _)| a.str_rank(StrId::from_raw(*n)));
                    for (&(m, v), (n, s)) in have.iter().zip(want) {
                        if m.raw() != *n || !s.holds(a, v)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                // `<<>>` is also the record with no fields
                ArenaVal::Seq(xs) if xs.is_empty() => Ok(fs.is_empty()),
                _ => other_kind(OpErrorClass::Core, "a record"),
            },
            Lazy::Product(ss) => match value {
                ArenaVal::Seq(xs) => {
                    if xs.len() != ss.len() {
                        return Ok(false);
                    }
                    for (s, &m) in ss.iter().zip(xs.iter()) {
                        if !s.holds(a, m)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                // TLC finds no tuple in a function over integers and fails on any other
                ArenaVal::Func(kv)
                    if kv
                        .iter()
                        .all(|&(k, _)| matches!(a.get(k), ArenaVal::Int(_))) =>
                {
                    Ok(false)
                }
                _ => other_kind(OpErrorClass::Core, "a tuple"),
            },
            Lazy::Cup(l, r) => Ok(l.holds(a, x)? || r.holds(a, x)?),
        }
    }

    /// Whether this set equals `dom`, a function's domain, as TLC's `SetOfFcnsValue.member`
    /// decides: a finite set is listed, at most as far as `dom` reaches, and compared with
    /// TLC's equality, which fails on members it cannot compare. A sequence's domain asks
    /// the set (`fcn.intv.equals`), any other function's the set asks it
    fn same_as(&self, a: &InternArena, dom: Handle, seq: bool) -> Rt<bool> {
        let n = a.set_members(dom, "\\in")?.len();
        match self.list(a, n)? {
            Listed::Set(s) if seq => a.rt_eq(dom, s),
            Listed::Set(s) => a.rt_eq(s, dom),
            Listed::Over => Ok(false),
            Listed::Unlisted => Err(ResourceStop::TooLarge {
                what: "the domain of a function set",
                size: u64::MAX,
            }
            .into()),
        }
    }

    /// This set's members interned as a set, when it is finite with at most `cap` of them
    fn list(&self, a: &InternArena, cap: usize) -> Rt<Listed> {
        Ok(match self {
            Lazy::Fin(s) => Listed::bounded(a, h(*s), cap, "a function set")?,
            Lazy::Int | Lazy::Nat | Lazy::Str | Lazy::Any | Lazy::Seq(_) => Listed::Unlisted,
            Lazy::FuncSet(d, r) => func_set(a, cap, d, r)?,
            // `2^n` subsets of `n` members, so at most `log2(cap)` members are listed
            Lazy::Subset(s) => match s.list(a, cap.max(1).ilog2() as usize)? {
                Listed::Set(b) => Listed::Set(a.rt_subset(b)?),
                other => other,
            },
            // a union holds each side, so a side past `cap` puts it past too
            Lazy::Cup(l, r) => match (l.list(a, cap)?, r.list(a, cap)?) {
                (Listed::Set(x), Listed::Set(y)) => {
                    Listed::bounded(a, a.rt_union(x, y)?, cap, "\\cup")?
                }
                (Listed::Unlisted, _) | (_, Listed::Unlisted) => Listed::Unlisted,
                _ => Listed::Over,
            },
            Lazy::Product(ss) => {
                let parts = ss.iter().map(|s| s.list(a, cap)).collect::<Rt<Vec<_>>>()?;
                product(a, cap, &parts, |xs| a.intern_seq(xs))?
            }
            Lazy::RecSet(fs) => {
                let parts = fs
                    .iter()
                    .map(|(_, s)| s.list(a, cap))
                    .collect::<Rt<Vec<_>>>()?;
                product(a, cap, &parts, |xs| {
                    let fields = fs
                        .iter()
                        .zip(xs)
                        .map(|((n, _), &x)| (StrId::from_raw(*n), x));
                    a.intern_record(fields.collect())
                })?
            }
        })
    }
}

/// Most domain members listed for `[D -> R]` with one member in `R`, which holds a single
/// function however large `D` is
const ONE_RANGE_DOMAIN: usize = 1 << 16;

/// `[D -> R]` listed: `|R|^|D|` functions, so at most `log_|R|(cap)` members of `D`
fn func_set(a: &InternArena, cap: usize, d: &Lazy, r: &Lazy) -> Rt<Listed> {
    let rl = r.list(a, cap)?;
    // past a range that is empty or not listed, only an empty domain still leaves a listing
    let dcap = match &rl {
        Listed::Set(s) => match a.set_members(*s, "a function set")?.len() {
            0 => 0,
            1 => ONE_RANGE_DOMAIN,
            m => cap.checked_ilog(m).unwrap_or(0) as usize,
        },
        _ => 0,
    };
    Ok(match (d.list(a, dcap)?, rl) {
        (Listed::Set(ds), rl) => {
            let ds = a.set_members(ds, "a function set")?;
            if ds.is_empty() {
                // the one function on `{}` lies in every function set
                product(a, cap, &[], |_| a.intern_func(Vec::new()))?
            } else {
                match rl {
                    Listed::Set(_) => product(a, cap, &vec![rl; ds.len()], |xs| {
                        a.intern_func(ds.iter().copied().zip(xs.iter().copied()).collect())
                    })?,
                    other => other,
                }
            }
        }
        // a nonempty domain has no function into `{}`
        (_, Listed::Set(rs)) if a.set_members(rs, "a function set")?.is_empty() => {
            Listed::Set(a.intern_set(Vec::new())?)
        }
        // one function on a domain too large to list could still be what is asked for
        (Listed::Over, Listed::Set(rs)) if a.set_members(rs, "a function set")?.len() == 1 => {
            Listed::Unlisted
        }
        (Listed::Unlisted, _) | (_, Listed::Unlisted) => Listed::Unlisted,
        _ => Listed::Over,
    })
}

/// What listing a set no model lists comes to
#[derive(Clone)]
enum Listed {
    /// Its members, interned as a set
    Set(Handle),
    /// Finite, with more members than were asked for
    Over,
    /// Infinite, or of a kind no listing covers
    Unlisted,
}

impl Listed {
    fn bounded(a: &InternArena, set: Handle, cap: usize, op: &'static str) -> Rt<Self> {
        Ok(if a.set_members(set, op)?.len() > cap {
            Self::Over
        } else {
            Self::Set(set)
        })
    }
}

/// The tuples or records `make` builds of one member of each of `parts`, when there are at
/// most `cap` of them
fn product(
    a: &InternArena,
    cap: usize,
    parts: &[Listed],
    make: impl Fn(&[Handle]) -> Rt<Handle>,
) -> Rt<Listed> {
    let mut members = Vec::new();
    for p in parts {
        if let Listed::Set(s) = p {
            members.push(a.set_members(*s, "\\X")?);
        }
    }
    // a part with no members leaves none, however large the others
    if members.iter().any(|m| m.is_empty()) {
        return Ok(Listed::Set(a.intern_set(Vec::new())?));
    }
    if parts.iter().any(|p| matches!(p, Listed::Unlisted)) {
        return Ok(Listed::Unlisted);
    }
    let size = members
        .iter()
        .try_fold(1usize, |n, m| n.checked_mul(m.len()));
    if members.len() < parts.len() || size.is_none_or(|n| n > cap) {
        return Ok(Listed::Over);
    }
    // every combination, the last part's member varying fastest
    let mut out = Vec::new();
    let mut ix = vec![0usize; members.len()];
    loop {
        let xs: Vec<Handle> = ix.iter().zip(&members).map(|(&i, m)| m[i]).collect();
        out.push(make(&xs)?);
        let mut k = members.len();
        loop {
            if k == 0 {
                return Ok(Listed::Set(a.intern_set(out)?));
            }
            k -= 1;
            ix[k] += 1;
            if ix[k] < members[k].len() {
                break;
            }
            ix[k] = 0;
        }
    }
}

/// `x \in L` for a set no model can list
pub fn mem_lazy(a: &InternArena, x: u32, l: &Lazy) -> (bool, bool) {
    on(a, [x], false, |[x]| l.holds(a, x))
}

/// `s \subseteq l`: every member of the set `s` is in `l`
pub fn subseteq_lazy(a: &InternArena, s: u32, l: &Lazy) -> (bool, bool) {
    on(a, [s], false, |[s]| {
        for &x in a.set_members(s, "\\subseteq")? {
            if !l.holds(a, x)? {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

/// Resolve a state handle and record even a failed result as an invalid state
pub fn get(a: &InternArena, x: u32) -> Rt<&ArenaVal> {
    a.resolve(h(x)).inspect_err(|e| a.note(e))
}

/// A speculative operation propagates a failed operand without replacing its error
pub(crate) fn lookup(a: &InternArena, x: u32) -> Option<&ArenaVal> {
    if x == FAILED {
        return None;
    }
    get(a, x).ok()
}

/// The text of a string id or a string value
pub fn str_of(a: &InternArena, s: StrId) -> &str {
    a.str(s)
}

/// A model value's name
pub fn model_name(a: &InternArena, m: ModelId) -> &str {
    a.model_name(m)
}

/// A SYMMETRY group element given as pairs of model value names, which the arena numbers
/// when it has not met them yet. A pair list that is no bijection is a generator bug
pub fn perm_named(a: &InternArena, pairs: &[(&str, &str)]) -> Rt<Perm> {
    let ids: Vec<(ModelId, ModelId)> = pairs
        .iter()
        .map(|(x, y)| Ok((a.model_id(x)?, a.model_id(y)?)))
        .collect::<Rt<_>>()?;
    Perm::new(&ids).map_err(|e| Decline::Layout(e.to_string()).into())
}

/// A sufficient proof that comparison always pairs like positions. A set or a
/// function with moving keys can reorder its entries, so use the full check there
fn aligned(a: &InternArena, x: Handle, perms: &[Perm]) -> Rt<bool> {
    let node = a.node(x);
    if !node.has_model {
        return Ok(true);
    }
    Ok(match &node.val {
        ArenaVal::Model(m) => {
            let ty = a.model_type(*m);
            for p in perms {
                let image = p.apply(*m);
                let name = a
                    .try_model(image)
                    .ok_or_else(|| Decline::Layout(format!("unknown model id {}", image.raw())))?;
                if warpspec_value::canon::model_type(name) != ty {
                    return Ok(false);
                }
            }
            true
        }
        ArenaVal::Seq(xs) => xs
            .iter()
            .try_fold(true, |ok, &v| Ok::<_, RtError>(ok && aligned(a, v, perms)?))?,
        ArenaVal::Record(fs) => fs.iter().try_fold(true, |ok, &(_, v)| {
            Ok::<_, RtError>(ok && aligned(a, v, perms)?)
        })?,
        ArenaVal::Func(kv) => kv.iter().try_fold(true, |ok, &(k, v)| {
            Ok::<_, RtError>(ok && !a.node(k).has_model && aligned(a, v, perms)?)
        })?,
        ArenaVal::Set(_) | ArenaVal::Unsorted(_) => false,
        ArenaVal::Bool(_) | ArenaVal::Int(_) | ArenaVal::Str(_) => true,
    })
}

/// Whether every pair of distinct images of this value is proven comparable, independent of
/// the order in which TLC visits variables and group elements. The flags say whether the
/// images are proven comparable and whether all required images could be built. An image the
/// value core declines, or two images it does not prove comparable, give neither: TLC may
/// reject or accept them by which pairs it happens to compare, so the search must settle it
pub fn orbit_ok(a: &InternArena, x: u32, perms: &[Perm]) -> (bool, bool) {
    if get(a, x).is_err() {
        return (false, false);
    }
    let x = h(x);
    if !a.node(x).has_model {
        return (true, true);
    }
    let aligned = match aligned(a, x, perms) {
        Ok(aligned) => aligned,
        Err(e) => {
            a.note(&e);
            return (false, false);
        }
    };
    let check_pairs = perms.len() <= 1 || !aligned;
    let mut images = vec![x];
    for p in perms {
        let img = match a.rt_permute_handle(x, p) {
            Ok(img) => img,
            Err(e @ (RtError::Decline(_) | RtError::InvalidHandle(_))) => {
                a.note(&e);
                return (false, false);
            }
            Err(e @ RtError::Stop(_)) => {
                a.note(&e);
                return (true, false);
            }
            Err(RtError::Tlc(_)) => return (true, false),
        };
        if check_pairs && !images.contains(&img) {
            for &v in &images {
                match a.rt_cmp(img, v) {
                    Ok(_) => {}
                    // a two-element orbit compares its only pair in every visit order when
                    // this handle is the sole state variable; callers with other state
                    // variables map `(false, true)` to `UnknownError` since another variable
                    // may break the tie first in TLC's variable order
                    Err(RtError::Tlc(_)) if perms.len() == 1 => return (false, true),
                    Err(e) => {
                        a.note(&e);
                        return (false, false);
                    }
                }
            }
            images.push(img);
        }
    }
    (true, true)
}

/// Records any error from a state-only helper that has no success flag to report it
pub(crate) fn note_fatal(a: &InternArena, e: RtError) {
    a.note(&match e {
        RtError::Stop(_) | RtError::Decline(_) | RtError::InvalidHandle(_) => e,
        RtError::Tlc(_) => Decline::Layout(e.to_string()).into(),
    });
}

/// Structural order within an orbit already admitted by [`orbit_ok`]
pub fn sym_less(a: &InternArena, x: u32, y: u32) -> bool {
    // this state-only comparison has no success bit to propagate a failed operand
    match a.rt_cmp(h(x), h(y)) {
        Ok(order) => order.is_lt(),
        Err(e) => {
            note_fatal(a, e);
            false
        }
    }
}

/// The image of handle `x` under `p` in an orbit admitted by [`orbit_ok`]
pub fn permute(a: &InternArena, x: u32, p: &Perm) -> u32 {
    match a.rt_permute_handle(h(x), p) {
        Ok(img) => img.raw(),
        Err(e) => {
            note_fatal(a, e);
            Handle::FAILED.raw()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::DynVal;
    use crate::{ArenaConfig, RestoreError};

    /// Every class TLC may hold an operand in
    const ANY: u32 = warpspec_value::canon::Held::ANY.bits();

    #[test]
    fn seeded_ids_survive_a_checkpoint() {
        let seven = seed_op(&InternArena::new(), &SeedOp::Int(7)).unwrap();
        let model = || Model::new(vec![], vec![1, seven, 7], vec![], ArenaConfig::default());
        let m = model();
        let a = m.get();
        let (s, okay) = set_of(a, &[seven, int(a, 3).0, seven], ANY);
        assert!(okay);
        assert_eq!(card(a, s), (2, true));
        assert_eq!(mem(a, seven, s, ANY), (true, true));
        let bytes = m.checkpoint().unwrap().to_bytes();
        let restored = model();
        restored.install(&bytes).unwrap();
        assert_eq!(restored.get().rt_fmt_tlc(h(s)), "{3, 7}");
        assert_eq!(restored.install(&bytes), Err(RestoreError::InUse));
        assert_eq!(restored.install(&[]), Err(RestoreError::InUse));
    }

    #[test]
    fn a_seed_stream_rebuilds_the_generators_ids() {
        // the generator's arena seeds every kind of constant, each step naming earlier ids
        let gen_arena = InternArena::new();
        let mut ops = Vec::new();
        let mut step = |op: SeedOp| {
            let raw = seed_op(&gen_arena, &op).unwrap();
            ops.push((op, raw));
            raw
        };
        let t = step(SeedOp::Bool(true));
        let neg = step(SeedOp::Int(-3));
        let s = step(SeedOp::Str("a\"b".into()));
        let p = step(SeedOp::Model("p1".into()));
        let f = step(SeedOp::Field("k".into()));
        let set = step(SeedOp::Set(vec![neg, p, neg]));
        let seq = step(SeedOp::Seq(vec![set, s]));
        let rec = step(SeedOp::Rec(vec![(f, seq)]));
        let fun = step(SeedOp::Func(vec![(neg, t), (p, rec)]));
        let (stream, strs) = encode_seed(&ops);
        assert_eq!(strs, ["a\"b", "p1", "k"]);
        assert_eq!(
            stream[..15],
            [0, t, 1, 1, neg, (-3i32) as u32, 2, s, 0, 3, p, 1, 4, f, 2]
        );
        assert_eq!(stream[15..26], [5, set, 3, neg, p, neg, 6, seq, 2, set, s]);
        assert_eq!(stream[26..], [7, rec, 1, f, seq, 8, fun, 2, neg, t, p, rec]);

        // a fresh arena replaying the stream returns the same ids and the same values
        let a = InternArena::new();
        let strs: Vec<&str> = strs.iter().map(String::as_str).collect();
        seed_stream(&a, &stream, &strs).unwrap();
        assert_eq!(
            a.rt_fmt_tlc(h(fun)),
            gen_arena.rt_fmt_tlc(h(fun)),
            "same value at the same id"
        );
        assert_eq!(a.rt_fmt_tlc(h(rec)), "[k |-> <<{p1, -3}, \"a\\\"b\">>]");
    }

    #[test]
    fn lazy_membership_needs_no_listing() {
        let a = InternArena::new();
        let x = a
            .intern(&DynVal::Seq(vec![
                DynVal::Set(vec![DynVal::Int(1)]),
                DynVal::Set(vec![]),
            ]))
            .unwrap();
        let one = a.intern(&DynVal::Set(vec![DynVal::Int(1)])).unwrap();
        let seq_sub = Lazy::Seq(Box::new(Lazy::Subset(Box::new(Lazy::Fin(one.raw())))));
        assert_eq!(mem_lazy(&a, x.raw(), &seq_sub), (true, true));
        let nat_seq = Lazy::Seq(Box::new(Lazy::Nat));
        assert_eq!(mem_lazy(&a, x.raw(), &nat_seq), (false, false));
        let neg = a.intern(&DynVal::Int(-1)).unwrap();
        assert_eq!(mem_lazy(&a, neg.raw(), &Lazy::Nat), (false, true));
        assert_eq!(mem_lazy(&a, neg.raw(), &Lazy::Int), (true, true));
    }

    #[test]
    fn interval_rejects_overflowing_signed_span_as_too_large() {
        let arena = InternArena::new();
        for (lo, hi) in [(-10, i64::MAX - 7), (i64::MIN, i64::MAX), (0, MAX_INTERVAL)] {
            let err = interval_rt(&arena, lo, hi);
            assert!(
                matches!(
                    err,
                    Err(RtError::Stop(ResourceStop::TooLarge {
                        what: "an interval",
                        ..
                    }))
                ),
                "expected a too-large stop for {lo}..{hi}, got {err:?}"
            );
            assert_eq!(interval(&arena, lo, hi), (FAILED, false));
        }
        assert!(matches!(
            interval_rt(&arena, i64::MIN, i64::MAX),
            Err(RtError::Stop(ResourceStop::TooLarge {
                what: "an interval",
                size: u64::MAX,
            }))
        ));
        // empty and small intervals remain representable
        assert_eq!(interval(&arena, 5, -5), (arena.empty_set().raw(), true));
        let (s, ok) = interval(&arena, -2, 2);
        assert!(ok);
        assert_eq!(card(&arena, s), (5, true));
    }

    #[test]
    fn a_failed_operation_gives_the_failed_handle_never_false() {
        let a = InternArena::new();
        let fls = boolean(&a, false);
        let one = int(&a, 1).0;
        // `Head(<<>>)` is TLC's error, which leaves nothing unanswered
        let empty = a.empty_seq().raw();
        let (failed, okay) = head(&a, empty);
        assert_eq!((failed, okay), (FAILED, false));
        assert_ne!(failed, fls, "a failed result is no FALSE");
        assert!(Handle::from_raw(failed).is_failed());
        assert!(a.unanswered().is_none());

        // every operation on it fails in turn, and none of them reads it as FALSE
        assert_eq!(get_bool(&a, failed), (false, false));
        assert_eq!(eq(&a, failed, fls, ANY), (false, false));
        assert_eq!(eq(&a, fls, failed, ANY), (false, false));
        assert_eq!(eq(&a, failed, failed, ANY), (false, false));
        assert_eq!(mem(&a, fls, failed, ANY), (false, false));
        assert_eq!(union(&a, failed, failed, ANY), (FAILED, false));
        assert_eq!(apply(&a, failed, one, ANY), (FAILED, false));
        assert_eq!(except(&a, empty, one, failed, ANY), (FAILED, false));
        assert_eq!(members(&a, failed), (&[][..], false));
        assert_eq!(card(&a, failed), (0, false));
        assert!(!is_tuple(&a, failed, 0));
        assert_eq!(mem_lazy(&a, failed, &Lazy::Any), (false, false));

        // a literal holding it fails without the decline a FALSE beside integers would meet,
        // so the failure stays TLC's error rather than leaving the run unsettled
        assert_eq!(set_of(&a, &[failed, one], ANY), (FAILED, false));
        assert_eq!(seq_of(&a, &[one, failed]), (FAILED, false));
        assert_eq!(fun_of(&a, &[(one, failed)], ANY), (FAILED, false));
        assert!(a.unanswered().is_none());

        // the same operations on live values still answer
        assert_eq!(eq(&a, fls, fls, ANY), (true, true));
        assert!(set_of(&a, &[one], ANY).1);
    }

    #[test]
    fn a_state_never_holds_the_failed_handle() {
        let a = InternArena::new();
        assert_eq!(get(&a, FAILED), Err(RtError::InvalidHandle(Handle::FAILED)));
    }

    #[test]
    fn malformed_seed_steps_are_declined_without_indexing_untrusted_ids() {
        for stream in [
            &[0, 0][..],
            &[0, 1, 2],
            &[2, 0, 7],
            &[5, 0, u32::MAX],
            &[7, 0, 1, 3],
            &[9, 0, 0],
            &[1, FAILED, 42],
            &[1, 123456, 42],
        ] {
            assert!(matches!(
                seed_stream(&InternArena::new(), stream, &[]),
                Err(RtError::Decline(Decline::Layout(_)))
            ));
        }
        assert_eq!(
            seed_stream(&InternArena::new(), &[6, 4, 1, FAILED], &[]),
            Err(RtError::InvalidHandle(Handle::FAILED))
        );
    }

    #[test]
    fn a_permutation_onto_an_unregistered_model_value_is_declined() {
        let a = InternArena::new();
        let (m, n) = (a.model_id("m").unwrap(), a.model_id("n").unwrap());
        let unknown = ModelId::from_raw(99);
        let x = a.intern_model(m).unwrap();
        // the model value itself, and one held where only the images are compared
        let held = a.intern_seq(&[x]).unwrap();
        let known = Perm::new(&[(m, n), (n, m)]).unwrap();
        let bad = Perm::new(&[(m, unknown), (unknown, m)]).unwrap();
        for v in [x, held] {
            assert_eq!(aligned(&a, v, std::slice::from_ref(&known)), Ok(true));
            assert_eq!(
                aligned(&a, v, std::slice::from_ref(&bad)),
                Err(Decline::Layout("unknown model id 99".into()).into())
            );
        }
        assert_eq!(orbit_ok(&a, held.raw(), &[known]), (true, true));
        assert_eq!(a.unanswered(), None);
        assert_eq!(orbit_ok(&a, held.raw(), &[bad]), (false, false));
        assert!(a.unanswered().is_some(), "the run must end with no verdict");
    }

    #[test]
    fn state_only_symmetry_helpers_record_tlc_errors_as_unanswered() {
        let a = InternArena::new();
        let one = int(&a, 1).0;
        let text = a.intern(&DynVal::Str("a".into())).unwrap().raw();
        assert!(!sym_less(&a, one, text));
        assert!(matches!(
            a.unanswered(),
            Some(crate::Unanswered::Declined(Decline::Layout(_)))
        ));

        let b = InternArena::new();
        let a1 = b.intern(&DynVal::Model("a_1".into())).unwrap();
        let a2 = b.intern(&DynVal::Model("a_2".into())).unwrap();
        let b1 = b.intern(&DynVal::Model("b_1".into())).unwrap();
        let pair = set_of(&b, &[a1.raw(), a2.raw()], ANY).0;
        let id_a1 = match b.get(a1) {
            ArenaVal::Model(id) => *id,
            _ => unreachable!(),
        };
        let id_b1 = match b.get(b1) {
            ArenaVal::Model(id) => *id,
            _ => unreachable!(),
        };
        let swap = Perm::new(&[(id_a1, id_b1), (id_b1, id_a1)]).unwrap();
        assert_eq!(permute(&b, pair, &swap), FAILED);
        assert!(matches!(
            b.unanswered(),
            Some(crate::Unanswered::Declined(_))
        ));
    }
}
