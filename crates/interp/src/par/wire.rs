//! The flat bytes states and values cross threads in, and their comparison with the values a
//! thread holds without decoding them

use std::ops::Range;

use crate::action::Succ;
use crate::error::R;
use crate::list::List;
use crate::value::{
    self, Atom, Budget, Dom, Interner, Items, Lazy, LazySet, Listed, Origin, Value, Walk,
};
use warpspec_tlc_value::RecordForm;
use warpspec_tlc_value::order::{self, Order};

const TAG_FALSE: u8 = 0;
const TAG_TRUE: u8 = 1;
const TAG_INT_SMALL: u8 = 2; // i8
const TAG_INT64: u8 = 3; // i64 LE
const TAG_STR_RANK: u8 = 4; // u32 LE
const TAG_STR_FRESH: u8 = 5; // u32 len + bytes
const TAG_MODEL_RANK: u8 = 6; // u32 LE
const TAG_MODEL_FRESH: u8 = 7; // u32 len + bytes
const TAG_SET: u8 = 8; // u32 len + values
// each compound's entries go in storage order, after its order (`order::encode_order`)
const TAG_SEQ: u8 = 9; // u8 dom + u32 len + order + values
const TAG_REC: u8 = 10; // u8 form + u32 len + order + (atom_tag + rank/str, value)
const TAG_FUN: u8 = 11; // u8 dom + u32 len + order + (k, v)
const TAG_INTERVAL: u8 = 12; // i64 lo + i64 hi
const TAG_HELD: u8 = 13; // u32 len + values + held value
const TAG_LAZY_OTHER: u8 = 14; // subtag + payload
const TAG_SAME_AS_PARENT: u8 = 15; // top-level variable slot identical to parent
const TAG_VAR_REF: u8 = 16; // u8 var index referencing the successor state's own variable (e.g. VIEW)
const TAG_CONVERTED: u8 = 17; // a lazy set TLC replaced by its sorted listing in place

#[inline]
fn form_to_u8(form: RecordForm) -> u8 {
    match form {
        RecordForm::Record => 0,
        RecordForm::Function => 1,
    }
}

#[inline]
fn u8_to_form(b: u8) -> RecordForm {
    match b {
        0 => RecordForm::Record,
        _ => RecordForm::Function,
    }
}

// a compound's header: its length, then its order
fn write_compound<T>(buf: &mut Vec<u8>, xs: &Items<T>) {
    write_u32(buf, wire_len(xs.len()));
    order::encode_order(xs.order(), buf);
}

// a list of 2^32 entries or more would outgrow any machine the interpreter runs on
fn wire_len(n: usize) -> u32 {
    u32::try_from(n).expect("a list length fits in 32 bits")
}

const LAZY_NAT: u8 = 0;
const LAZY_INT: u8 = 1;
const LAZY_STRINGS: u8 = 2;
const LAZY_SUBSET: u8 = 3;
const LAZY_FUNSET: u8 = 4;
const LAZY_RECSET: u8 = 5;
const LAZY_PRODUCT: u8 = 6;
const LAZY_SEQ: u8 = 7;
const LAZY_CUP: u8 = 8;
const LAZY_DIFF: u8 = 9;
const LAZY_UNREDUCED: u8 = 10;
const LAZY_CAP: u8 = 11;
const LAZY_FAILED_FILTER: u8 = 12;
const LAZY_UNION: u8 = 13;
const LAZY_ANY: u8 = 14;
const LAZY_PERMS: u8 = 15;

const ORIG_FILTER: u8 = 0;
const ORIG_CAP: u8 = 1;
const ORIG_DIFF: u8 = 2;
const ORIG_ENUM: u8 = 3;
const ORIG_LISTED_ENUM: u8 = 4;

#[inline]
fn dom_to_u8(d: Dom) -> u8 {
    match d {
        Dom::Interval => 0,
        Dom::Tuple => 3,
        Dom::Listed => 1,
        Dom::Unbuilt => 2,
    }
}

#[inline]
fn u8_to_dom(b: u8) -> Dom {
    match b {
        0 => Dom::Interval,
        3 => Dom::Tuple,
        1 => Dom::Listed,
        _ => Dom::Unbuilt,
    }
}

#[inline]
fn write_u32(buf: &mut Vec<u8>, n: u32) {
    buf.extend_from_slice(&n.to_le_bytes());
}

#[inline]
fn write_i64(buf: &mut Vec<u8>, n: i64) {
    buf.extend_from_slice(&n.to_le_bytes());
}

#[inline]
fn write_atom(buf: &mut Vec<u8>, a: &Atom, base_ranked: usize, fresh: &mut bool) {
    let r = a.rank();
    if r < base_ranked {
        buf.push(0);
        write_u32(buf, r as u32);
    } else {
        *fresh = true;
        buf.push(1);
        let bytes = a.as_str().as_bytes();
        write_u32(buf, bytes.len() as u32);
        buf.extend_from_slice(bytes);
    }
}

pub(crate) fn encode_value(buf: &mut Vec<u8>, v: &Value, base_ranked: usize, fresh: &mut bool) {
    match v {
        Value::Bool(false) => buf.push(TAG_FALSE),
        Value::Bool(true) => buf.push(TAG_TRUE),
        Value::Int(i) => {
            if let Ok(sm) = i8::try_from(*i) {
                buf.push(TAG_INT_SMALL);
                buf.push(sm as u8);
            } else {
                buf.push(TAG_INT64);
                write_i64(buf, *i);
            }
        }
        Value::Str(a) => {
            let r = a.rank();
            if r < base_ranked {
                buf.push(TAG_STR_RANK);
                write_u32(buf, r as u32);
            } else {
                *fresh = true;
                buf.push(TAG_STR_FRESH);
                let bytes = a.as_str().as_bytes();
                write_u32(buf, bytes.len() as u32);
                buf.extend_from_slice(bytes);
            }
        }
        Value::Model(a) => {
            let r = a.rank();
            if r < base_ranked {
                buf.push(TAG_MODEL_RANK);
                write_u32(buf, r as u32);
            } else {
                *fresh = true;
                buf.push(TAG_MODEL_FRESH);
                let bytes = a.as_str().as_bytes();
                write_u32(buf, bytes.len() as u32);
                buf.extend_from_slice(bytes);
            }
        }
        Value::Set(xs) => {
            buf.push(TAG_SET);
            write_u32(buf, xs.len() as u32);
            for x in xs.iter() {
                encode_value(buf, x, base_ranked, fresh);
            }
        }
        Value::Seq(xs, dom) => {
            buf.push(TAG_SEQ);
            buf.push(dom_to_u8(*dom));
            write_compound(buf, xs);
            for x in xs.iter() {
                encode_value(buf, x, base_ranked, fresh);
            }
        }
        Value::Rec(fs, form) => {
            buf.push(TAG_REC);
            buf.push(form_to_u8(*form));
            write_compound(buf, fs);
            // the machine that decodes the record holds no other one that shares its names
            *fresh |= fs.order().shares_names();
            for (k, x) in fs.stored() {
                write_atom(buf, k, base_ranked, fresh);
                encode_value(buf, x, base_ranked, fresh);
            }
        }
        Value::Fun(kv, dom) => {
            buf.push(TAG_FUN);
            buf.push(dom_to_u8(*dom));
            write_compound(buf, kv);
            for (k, x) in kv.iter() {
                encode_value(buf, k, base_ranked, fresh);
                encode_value(buf, x, base_ranked, fresh);
            }
        }
        // Opaque lazy function handles are local to one Machine; mark fresh to fall back
        // to sequential evaluation on the coordinator.
        Value::LazyFun(_) => {
            *fresh = true;
            buf.push(TAG_FALSE);
        }
        Value::Lazy(l) => match &**l {
            Lazy::Interval(a, b) => {
                buf.push(TAG_INTERVAL);
                write_i64(buf, *a);
                write_i64(buf, *b);
            }
            Lazy::Held(xs, held) => {
                buf.push(TAG_HELD);
                write_u32(buf, xs.len() as u32);
                for x in xs.iter() {
                    encode_value(buf, x, base_ranked, fresh);
                }
                encode_value(buf, held, base_ranked, fresh);
            }
            other => {
                if l.converted() {
                    buf.push(TAG_CONVERTED);
                }
                buf.push(TAG_LAZY_OTHER);
                match other {
                    Lazy::Any => buf.push(LAZY_ANY),
                    Lazy::Perms(s) => {
                        buf.push(LAZY_PERMS);
                        buf.push(u8::from(l.permutation_listing().is_some_and(Listed::known)));
                        encode_value(buf, s, base_ranked, fresh);
                    }
                    Lazy::Nat => buf.push(LAZY_NAT),
                    Lazy::Int => buf.push(LAZY_INT),
                    Lazy::Strings => buf.push(LAZY_STRINGS),
                    Lazy::Subset(s) => {
                        buf.push(LAZY_SUBSET);
                        encode_value(buf, s, base_ranked, fresh);
                    }
                    Lazy::FunSet(d, r) => {
                        buf.push(LAZY_FUNSET);
                        encode_value(buf, d, base_ranked, fresh);
                        encode_value(buf, r, base_ranked, fresh);
                    }
                    Lazy::RecSet(fs) => {
                        buf.push(LAZY_RECSET);
                        write_u32(buf, fs.len() as u32);
                        for (a, s) in fs {
                            write_atom(buf, a, base_ranked, fresh);
                            encode_value(buf, s, base_ranked, fresh);
                        }
                    }
                    Lazy::Product(ss) => {
                        buf.push(LAZY_PRODUCT);
                        write_u32(buf, ss.len() as u32);
                        for s in ss {
                            encode_value(buf, s, base_ranked, fresh);
                        }
                    }
                    Lazy::Seq(s) => {
                        buf.push(LAZY_SEQ);
                        encode_value(buf, s, base_ranked, fresh);
                    }
                    Lazy::Union(s) => {
                        buf.push(LAZY_UNION);
                        encode_value(buf, s, base_ranked, fresh);
                    }
                    Lazy::Cup(a, b, _) => {
                        buf.push(LAZY_CUP);
                        encode_value(buf, a, base_ranked, fresh);
                        encode_value(buf, b, base_ranked, fresh);
                    }
                    Lazy::Cap(a, b) => {
                        buf.push(LAZY_CAP);
                        encode_value(buf, a, base_ranked, fresh);
                        encode_value(buf, b, base_ranked, fresh);
                    }
                    Lazy::Diff(a, b) => {
                        buf.push(LAZY_DIFF);
                        encode_value(buf, a, base_ranked, fresh);
                        encode_value(buf, b, base_ranked, fresh);
                    }
                    Lazy::Filter(_) => {
                        *fresh = true;
                        buf.push(LAZY_NAT);
                    }
                    Lazy::Unreduced(xs, walk, origin) => {
                        buf.push(LAZY_UNREDUCED);
                        buf.push(u8::from(*walk == Walk::Elements));
                        write_u32(buf, xs.len() as u32);
                        for x in xs.iter() {
                            encode_value(buf, x, base_ranked, fresh);
                        }
                        match origin {
                            Origin::Filter(s, _) => {
                                buf.push(ORIG_FILTER);
                                encode_value(buf, s, base_ranked, fresh);
                            }
                            Origin::Cap(a, b) => {
                                buf.push(ORIG_CAP);
                                encode_value(buf, a, base_ranked, fresh);
                                encode_value(buf, b, base_ranked, fresh);
                            }
                            Origin::Diff(a, b) => {
                                buf.push(ORIG_DIFF);
                                encode_value(buf, a, base_ranked, fresh);
                                encode_value(buf, b, base_ranked, fresh);
                            }
                            Origin::Enum => match l.sorted_literal() {
                                None => buf.push(ORIG_ENUM),
                                Some(sorted) => {
                                    buf.push(ORIG_LISTED_ENUM);
                                    encode_value(
                                        buf,
                                        &Value::Set(sorted.clone()),
                                        base_ranked,
                                        fresh,
                                    );
                                }
                            },
                        }
                    }
                    Lazy::FailedFilter(base, passed, err) => {
                        buf.push(LAZY_FAILED_FILTER);
                        encode_value(buf, base, base_ranked, fresh);
                        write_u32(buf, passed.len() as u32);
                        for x in passed.iter() {
                            encode_value(buf, x, base_ranked, fresh);
                        }
                        order::encode_tlc_error(err.error(), buf);
                    }
                    Lazy::Interval(..) | Lazy::Held(..) => unreachable!(),
                }
            }
        },
    }
}

pub(crate) fn encode_state(
    buf: &mut Vec<u8>,
    s: &[Value],
    base_ranked: usize,
    fresh: &mut bool,
) -> Range<usize> {
    let start = buf.len();
    for v in s {
        encode_value(buf, v, base_ranked, fresh);
    }
    start..buf.len()
}

/// Encodes kept state `s`, a variable built alike in its `parent` as that one's
pub(crate) fn encode_kept(
    buf: &mut Vec<u8>,
    parent: Option<&[Value]>,
    s: &[Value],
    base_ranked: usize,
    fresh: &mut bool,
) {
    for (at, v) in s.iter().enumerate() {
        match parent.and_then(|p| p.get(at)) {
            Some(p) if v.identical(p) => buf.push(TAG_SAME_AS_PARENT),
            Some(_) | None => encode_value(buf, v, base_ranked, fresh),
        }
    }
}

pub(super) fn encode_key_with_refs(
    buf: &mut Vec<u8>,
    k: &Value,
    succ: Succ<'_>,
    base_ranked: usize,
    fresh: &mut bool,
) -> Range<usize> {
    let start = buf.len();
    // Fast path for VIEWs that select variables directly (e.g. `View == <<v2, v3>>` or `v2`):
    // emit a 2-byte `TAG_VAR_REF` instead of re-encoding the full variable tree!
    if let Some(idx) = find_var_ref(k, succ) {
        buf.push(TAG_VAR_REF);
        buf.push(idx);
        return start..buf.len();
    }
    if let Value::Seq(xs, dom) = k
        && xs.iter().any(|x| find_var_ref(x, succ).is_some())
    {
        buf.push(TAG_SEQ);
        buf.push(dom_to_u8(*dom));
        write_compound(buf, xs);
        for x in xs.iter() {
            if let Some(idx) = find_var_ref(x, succ) {
                buf.push(TAG_VAR_REF);
                buf.push(idx);
            } else {
                encode_value(buf, x, base_ranked, fresh);
            }
        }
        return start..buf.len();
    }
    if let Value::Rec(fs, form) = k
        && fs.iter().any(|(_, x)| find_var_ref(x, succ).is_some())
    {
        buf.push(TAG_REC);
        buf.push(form_to_u8(*form));
        write_compound(buf, fs);
        for (a, x) in fs.iter() {
            write_atom(buf, a, base_ranked, fresh);
            if let Some(idx) = find_var_ref(x, succ) {
                buf.push(TAG_VAR_REF);
                buf.push(idx);
            } else {
                encode_value(buf, x, base_ranked, fresh);
            }
        }
        return start..buf.len();
    }
    encode_value(buf, k, base_ranked, fresh);
    start..buf.len()
}

#[inline]
fn find_var_ref(v: &Value, succ: Succ<'_>) -> Option<u8> {
    if matches!(
        v,
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
    ) {
        return None;
    }
    for (idx, sv) in succ.iter().enumerate() {
        if idx <= u8::MAX as usize && v.identical(sv) {
            return Some(idx as u8);
        }
    }
    None
}

pub(super) fn encode_succ_state(
    buf: &mut Vec<u8>,
    parent: &[Value],
    t: Succ<'_>,
    base_ranked: usize,
    fresh: &mut bool,
) -> Range<usize> {
    let start = buf.len();
    for (p, v) in parent.iter().zip(t.iter()) {
        if v.identical(p) {
            buf.push(TAG_SAME_AS_PARENT);
        } else {
            encode_value(buf, v, base_ranked, fresh);
        }
    }
    start..buf.len()
}

// pools a decoded compound unless TLC may still normalize it: a list held as written is one
// Java object whose normalization only its own holders see, so it is never shared with
// another state's equal value
fn pooled(v: Value, intern: &mut dyn FnMut(Value) -> R<Value>) -> R<Value> {
    if v.order().is_some_and(Order::is_pending) {
        Ok(v)
    } else {
        intern(v)
    }
}

struct WireReader<'a> {
    data: &'a [u8],
    pos: usize,
    literals: Literals,
}

/// How a reader holds a set enumeration its worker sorted
#[derive(Clone, Copy, PartialEq, Eq)]
enum Literals {
    /// In its written order beside its sorted listing, as the step built it
    AsBuilt,
    /// As the sorted set, the form of a kept state ([`order::kept_form`])
    Sorted,
}

impl<'a> WireReader<'a> {
    #[inline]
    fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            pos: 0,
            literals: Literals::AsBuilt,
        }
    }

    #[inline]
    fn u8(&mut self) -> u8 {
        let b = self.data[self.pos];
        self.pos += 1;
        b
    }

    #[inline]
    fn u32(&mut self) -> u32 {
        let b = &self.data[self.pos..self.pos + 4];
        self.pos += 4;
        u32::from_le_bytes([b[0], b[1], b[2], b[3]])
    }

    #[inline]
    fn i64(&mut self) -> i64 {
        let b = &self.data[self.pos..self.pos + 8];
        self.pos += 8;
        i64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
    }

    #[inline]
    fn str_bytes(&mut self) -> &'a str {
        let len = self.u32() as usize;
        let s = std::str::from_utf8(&self.data[self.pos..self.pos + len])
            .expect("valid utf8 in wire buffer");
        self.pos += len;
        s
    }

    // reads with a decoder that advances a byte slice, such as the order codec's
    fn cursor<T>(&mut self, read: impl FnOnce(&mut &'a [u8]) -> R<T>) -> R<T> {
        let mut rest = &self.data[self.pos..];
        let out = read(&mut rest)?;
        self.pos = self.data.len() - rest.len();
        Ok(out)
    }

    fn order(&mut self, len: usize, budget: Budget<'_>) -> R<Order> {
        self.cursor(|rest| order::decode_order(rest, len, budget))
    }

    // skips a compound's order, telling whether it is sorted
    fn skip_order(&mut self, len: usize) -> bool {
        self.cursor(|rest| order::skip_order(rest, len))
            .expect("the encoder wrote a valid order")
    }

    #[inline]
    fn atom(&mut self, atoms: &[Atom], interner: &Interner) -> Atom {
        if self.u8() == 0 {
            atoms[self.u32() as usize].clone()
        } else {
            interner.atom(self.str_bytes())
        }
    }

    fn value_with_refs(
        &mut self,
        atoms: &[Atom],
        interner: &Interner,
        budget: Budget<'_>,
        succ_vars: Option<&[Value]>,
        intern: &mut dyn FnMut(Value) -> R<Value>,
    ) -> R<Value> {
        Ok(match self.u8() {
            TAG_FALSE => Value::FALSE,
            TAG_TRUE => Value::TRUE,
            TAG_INT_SMALL => Value::Int(i64::from(self.u8() as i8)),
            TAG_INT64 => Value::Int(self.i64()),
            TAG_STR_RANK => Value::Str(atoms[self.u32() as usize].clone()),
            TAG_STR_FRESH => Value::Str(interner.atom(self.str_bytes())),
            TAG_MODEL_RANK => Value::Model(atoms[self.u32() as usize].clone()),
            TAG_MODEL_FRESH => Value::Model(interner.atom(self.str_bytes())),
            TAG_VAR_REF => {
                let idx = self.u8() as usize;
                succ_vars.expect("succ_vars for TAG_VAR_REF")[idx].clone()
            }
            TAG_SET => {
                let len = self.u32() as usize;
                let mut out = budget.vec(len)?;
                for _ in 0..len {
                    out.push(self.value_with_refs(atoms, interner, budget, succ_vars, intern)?);
                }
                intern(Value::set_sorted(budget.items(out)?))?
            }
            TAG_SEQ => pooled(
                self.seq(atoms, interner, budget, succ_vars, intern)?,
                intern,
            )?,
            TAG_REC => {
                let form = u8_to_form(self.u8());
                let len = self.u32() as usize;
                let order = self.order(len, budget)?;
                let mut out = budget.vec(len)?;
                for _ in 0..len {
                    let k = self.atom(atoms, interner);
                    let v = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                    out.push((k, v));
                }
                pooled(Value::Rec(budget.entries(out, order)?, form), intern)?
            }
            TAG_FUN => {
                let dom = u8_to_dom(self.u8());
                let len = self.u32() as usize;
                let order = self.order(len, budget)?;
                let mut out = budget.vec(len)?;
                for _ in 0..len {
                    let k = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                    let v = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                    out.push((k, v));
                }
                pooled(Value::Fun(budget.entries(out, order)?, dom), intern)?
            }
            TAG_INTERVAL => {
                let lo = self.i64();
                let hi = self.i64();
                Value::Lazy(LazySet::new(Lazy::Interval(lo, hi)))
            }
            TAG_HELD => {
                let len = self.u32() as usize;
                let mut out = budget.vec(len)?;
                for _ in 0..len {
                    out.push(self.value_with_refs(atoms, interner, budget, succ_vars, intern)?);
                }
                let held = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                intern(Value::Lazy(LazySet::new(Lazy::Held(
                    budget.items(out)?,
                    held,
                ))))?
            }
            TAG_CONVERTED => {
                let set = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                let Value::Lazy(l) = &set else {
                    unreachable!("only a lazy set is converted in place")
                };
                l.mark_converted();
                set
            }
            TAG_LAZY_OTHER => {
                let lazy = match self.u8() {
                    LAZY_ANY => Lazy::Any,
                    LAZY_PERMS => {
                        let known = self.u8() != 0;
                        let base =
                            self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        let p = LazySet::new(Lazy::Perms(base));
                        if known {
                            p.permutation_listing().expect("permutation listing").set();
                        }
                        return Ok(Value::Lazy(p));
                    }
                    LAZY_NAT => Lazy::Nat,
                    LAZY_INT => Lazy::Int,
                    LAZY_STRINGS => Lazy::Strings,
                    LAZY_SUBSET => Lazy::Subset(
                        self.value_with_refs(atoms, interner, budget, succ_vars, intern)?,
                    ),
                    LAZY_FUNSET => {
                        let d = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        let r = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        Lazy::FunSet(d, r)
                    }
                    LAZY_RECSET => {
                        let len = self.u32() as usize;
                        let mut fs = Vec::with_capacity(len);
                        for _ in 0..len {
                            let a = self.atom(atoms, interner);
                            let s =
                                self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                            fs.push((a, s));
                        }
                        Lazy::RecSet(fs)
                    }
                    LAZY_PRODUCT => {
                        let len = self.u32() as usize;
                        let mut ss = Vec::with_capacity(len);
                        for _ in 0..len {
                            ss.push(
                                self.value_with_refs(atoms, interner, budget, succ_vars, intern)?,
                            );
                        }
                        Lazy::Product(ss)
                    }
                    LAZY_SEQ => {
                        Lazy::Seq(self.value_with_refs(atoms, interner, budget, succ_vars, intern)?)
                    }
                    // unions have object identity: pooling a fresh handle would retain every
                    // decoded copy without ever finding an identical entry
                    LAZY_UNION => Lazy::Union(
                        self.value_with_refs(atoms, interner, budget, succ_vars, intern)?,
                    ),
                    LAZY_CUP => {
                        let a = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        let b = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        Lazy::cup(a, b)
                    }
                    LAZY_CAP => {
                        let a = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        let b = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        Lazy::Cap(a, b)
                    }
                    LAZY_DIFF => {
                        let a = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        let b = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        Lazy::Diff(a, b)
                    }
                    LAZY_UNREDUCED => {
                        let walk = if self.u8() == 0 {
                            Walk::Sorted
                        } else {
                            Walk::Elements
                        };
                        let len = self.u32() as usize;
                        let mut xs = budget.vec(len)?;
                        for _ in 0..len {
                            xs.push(
                                self.value_with_refs(atoms, interner, budget, succ_vars, intern)?,
                            );
                        }
                        let origin = match self.u8() {
                            ORIG_FILTER => Origin::Filter(
                                self.value_with_refs(atoms, interner, budget, succ_vars, intern)?,
                                Listed::default(),
                            ),
                            ORIG_CAP => {
                                let a = self
                                    .value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                                let b = self
                                    .value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                                Origin::Cap(a, b)
                            }
                            ORIG_DIFF => {
                                let a = self
                                    .value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                                let b = self
                                    .value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                                Origin::Diff(a, b)
                            }
                            ORIG_ENUM => Origin::Enum,
                            ORIG_LISTED_ENUM => {
                                let set = self
                                    .value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                                if self.literals == Literals::Sorted {
                                    return Ok(set);
                                }
                                let Value::Set(sorted) = set else {
                                    unreachable!("literal listing must be a set")
                                };
                                return Ok(Value::Lazy(LazySet::listed_literal(
                                    budget.items(xs)?,
                                    sorted,
                                )));
                            }
                            other => unreachable!("invalid origin tag {other}"),
                        };
                        Lazy::Unreduced(budget.items(xs)?, walk, origin)
                    }
                    LAZY_FAILED_FILTER => {
                        let base =
                            self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        let plen = self.u32() as usize;
                        let mut passed = budget.vec(plen)?;
                        for _ in 0..plen {
                            passed.push(
                                self.value_with_refs(atoms, interner, budget, succ_vars, intern)?,
                            );
                        }
                        let err = self.cursor(order::decode_tlc_error)?;
                        Lazy::FailedFilter(
                            base,
                            budget.items(passed)?,
                            value::FilterFailure::new(err),
                        )
                    }
                    other => unreachable!("invalid lazy subtag {other}"),
                };
                Value::Lazy(LazySet::new(lazy))
            }
            other => unreachable!("invalid wire tag {other}"),
        })
    }

    /// The sequence after its tag, each part the one `intern` holds
    fn seq(
        &mut self,
        atoms: &[Atom],
        interner: &Interner,
        budget: Budget<'_>,
        succ_vars: Option<&[Value]>,
        intern: &mut dyn FnMut(Value) -> R<Value>,
    ) -> R<Value> {
        let dom = u8_to_dom(self.u8());
        let len = self.u32() as usize;
        let order = self.order(len, budget)?;
        let mut out = budget.vec(len)?;
        for _ in 0..len {
            out.push(self.value_with_refs(atoms, interner, budget, succ_vars, intern)?);
        }
        Ok(Value::Seq(budget.entries(out, order)?, dom))
    }

    /// A state of `vars` variables, those unchanged taken from `parent`
    fn state(
        &mut self,
        parent: Option<&[Value]>,
        vars: usize,
        atoms: &[Atom],
        interner: &Interner,
        budget: Budget<'_>,
        intern: &mut dyn FnMut(Value) -> R<Value>,
    ) -> R<List<Value>> {
        let mut out = Vec::with_capacity(vars);
        for k in 0..vars {
            if self.data[self.pos] == TAG_SAME_AS_PARENT {
                self.pos += 1;
                out.push(parent.expect("parent slice for TAG_SAME_AS_PARENT")[k].clone());
            } else {
                out.push(self.value_with_refs(atoms, interner, budget, None, intern)?);
            }
        }
        Ok(out.into_iter().collect())
    }

    fn value(&mut self, atoms: &[Atom], interner: &Interner, budget: Budget<'_>) -> R<Value> {
        let mut id = |v: Value| Ok(v);
        self.value_with_refs(atoms, interner, budget, None, &mut id)
    }

    /// Zero-allocation structural equality check between a wire-encoded value and a `Value`.
    /// When `succ_wire` + `parent` are provided, resolves `TAG_VAR_REF` against the successor's
    /// wire slice with zero allocations.
    fn eq_value_with_refs(
        &mut self,
        v: &Value,
        succ_wire: Option<(&[u8], &[Value])>,
    ) -> Option<bool> {
        let tag = self.u8();
        match (tag, v) {
            (TAG_FALSE, Value::Bool(b)) => Some(!*b),
            (TAG_TRUE, Value::Bool(b)) => Some(*b),
            (TAG_INT_SMALL, Value::Int(i)) => Some(*i == i64::from(self.u8() as i8)),
            (TAG_INT64, Value::Int(i)) => Some(*i == self.i64()),
            (TAG_STR_RANK, Value::Str(a)) => Some(a.rank() == self.u32() as usize),
            (TAG_STR_FRESH, Value::Str(a)) => Some(a.as_str() == self.str_bytes()),
            (TAG_MODEL_RANK, Value::Model(a)) => Some(a.rank() == self.u32() as usize),
            (TAG_MODEL_FRESH, Value::Model(a)) => Some(a.as_str() == self.str_bytes()),
            (TAG_VAR_REF, _) => {
                let idx = self.u8() as usize;
                let (sw, parent) = succ_wire?;
                let mut sr = WireReader::new(sw);
                for _ in 0..idx {
                    skip_value(&mut sr);
                }
                if sr.data[sr.pos] == TAG_SAME_AS_PARENT {
                    Some(parent[idx] == *v)
                } else {
                    sr.eq_value_with_refs(v, None)
                }
            }
            (TAG_SET, Value::Set(xs)) => {
                let len = self.u32() as usize;
                if len != xs.len() {
                    return Some(false);
                }
                for x in xs.iter() {
                    if !self.eq_value_with_refs(x, succ_wire)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            // empty records and sequences share a state key, but have distinct runtime classes
            (TAG_SEQ, Value::Rec(..)) | (TAG_REC, Value::Seq(..))
                if match v {
                    Value::Rec(fs, _) => fs.is_empty(),
                    Value::Seq(xs, _) => xs.is_empty(),
                    _ => false,
                } =>
            {
                self.u8();
                let len = self.u32() as usize;
                self.skip_order(len);
                Some(len == 0)
            }
            // an order other than the sorted one takes the decoder to restore
            (TAG_SEQ, Value::Seq(xs, _)) => {
                self.u8();
                let len = self.u32() as usize;
                if !self.skip_order(len) {
                    return None;
                }
                if len != xs.len() {
                    return Some(false);
                }
                for x in xs.iter() {
                    if !self.eq_value_with_refs(x, succ_wire)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (TAG_REC, Value::Rec(fs, _)) => {
                self.u8();
                let len = self.u32() as usize;
                if !self.skip_order(len) {
                    return None;
                }
                if len != fs.len() {
                    return Some(false);
                }
                for (k, x) in fs.iter() {
                    let eq_k = if self.u8() == 0 {
                        k.rank() == self.u32() as usize
                    } else {
                        k.as_str() == self.str_bytes()
                    };
                    if !eq_k || !self.eq_value_with_refs(x, succ_wire)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (TAG_FUN, Value::Fun(kv, _)) => {
                self.u8();
                let len = self.u32() as usize;
                if !self.skip_order(len) {
                    return None;
                }
                if len != kv.len() {
                    return Some(false);
                }
                for (k, x) in kv.iter() {
                    if !self.eq_value_with_refs(k, succ_wire)?
                        || !self.eq_value_with_refs(x, succ_wire)?
                    {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (TAG_INTERVAL, Value::Lazy(l)) => match &**l {
                Lazy::Interval(lo, hi) => {
                    let wlo = self.i64();
                    let whi = self.i64();
                    // All empty intervals (lo > hi) are equal in TLC and share the same hash.
                    Some((wlo > whi && *lo > *hi) || (wlo == *lo && whi == *hi))
                }
                _ => None,
            },
            // the same graph can be encoded as a record or a string-keyed function
            (TAG_REC, Value::Fun(..)) | (TAG_FUN, Value::Rec(..)) => None,
            // lazy literals need the decoder to restore both written and listed order
            (TAG_HELD, _)
            | (TAG_CONVERTED | TAG_LAZY_OTHER, _)
            | (TAG_INTERVAL, Value::Set(_))
            | (_, Value::Lazy(_)) => None,
            _ => Some(false),
        }
    }
}

pub(crate) fn decode_value(
    wire: &[u8],
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
) -> R<Value> {
    WireReader::new(wire).value(atoms, interner, budget)
}

/// The encoded key of a state whose variables are `succ_vars`, each part the one `intern`
/// holds. No two kept states have one key, so a tuple is not interned whole
pub(crate) fn decode_key_pooled(
    wire: &[u8],
    succ_vars: &[Value],
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
    intern: &mut dyn FnMut(Value) -> R<Value>,
) -> R<Value> {
    let mut r = WireReader::new(wire);
    if r.data[r.pos] == TAG_SEQ {
        r.pos += 1;
        return r.seq(atoms, interner, budget, Some(succ_vars), intern);
    }
    r.value_with_refs(atoms, interner, budget, Some(succ_vars), intern)
}

pub(crate) fn decode_state(
    wire: &[u8],
    parent: Option<&[Value]>,
    vars: usize,
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
) -> R<List<Value>> {
    let mut id = |v: Value| Ok(v);
    WireReader::new(wire).state(parent, vars, atoms, interner, budget, &mut id)
}

/// The encoded state as the search keeps it ([`order::kept_form`]), each part the one `intern`
/// holds
pub(crate) fn decode_state_pooled(
    wire: &[u8],
    parent: Option<&[Value]>,
    vars: usize,
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
    intern: &mut dyn FnMut(Value) -> R<Value>,
) -> R<List<Value>> {
    let mut r = WireReader::new(wire);
    r.literals = Literals::Sorted;
    r.state(parent, vars, atoms, interner, budget, intern)
}

/// Zero-allocation comparison of a wire-encoded derived key against `cand` (`Value`).
pub(crate) fn wire_eq_key(
    key_wire: &[u8],
    succ_wire: &[u8],
    parent: &[Value],
    cand: &Value,
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
) -> R<bool> {
    if let Some(eq) = WireReader::new(key_wire).eq_value_with_refs(cand, Some((succ_wire, parent)))
    {
        return Ok(eq);
    }
    let st = decode_state(
        succ_wire,
        Some(parent),
        parent.len(),
        atoms,
        interner,
        budget,
    )?;
    let mut id = |v: Value| Ok(v);
    let decoded = decode_key_pooled(key_wire, &st, atoms, interner, budget, &mut id)?;
    Ok(decoded == *cand)
}

/// The encoded successor state as its step built it, unless it is `kept`, a state equal to it,
/// in the same representation too
pub(crate) fn decode_unlike(
    wire: &[u8],
    parent: &[Value],
    kept: &[Value],
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
) -> R<Option<List<Value>>> {
    let mut r = WireReader::new(wire);
    let mut bytes = Vec::new();
    let mut alike = true;
    for (from, to) in parent.iter().zip(kept) {
        alike = if r.data[r.pos] == TAG_SAME_AS_PARENT {
            r.pos += 1;
            from.identical(to)
        } else {
            let start = r.pos;
            skip_value(&mut r);
            bytes.clear();
            encode_value(&mut bytes, to, atoms.len(), &mut false);
            bytes == r.data[start..r.pos]
        };
        if !alike {
            break;
        }
    }
    if alike {
        return Ok(None);
    }
    // equal values can still encode one representation two ways
    let state = decode_state(wire, Some(parent), kept.len(), atoms, interner, budget)?;
    let same = state.iter().zip(kept).all(|(a, b)| a.identical(b));
    Ok((!same).then_some(state))
}

/// Zero-allocation comparison of a wire-encoded successor state (possibly containing
/// `TAG_SAME_AS_PARENT` slots) against a kept state `cand`.
pub(crate) fn wire_eq_state(
    wire: &[u8],
    parent: &[Value],
    cand: &[Value],
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
) -> R<bool> {
    let mut r = WireReader::new(wire);
    for k in 0..cand.len() {
        if r.data[r.pos] == TAG_SAME_AS_PARENT {
            r.pos += 1;
            if parent[k] != cand[k] {
                return Ok(false);
            }
        } else {
            let start = r.pos;
            match r.eq_value_with_refs(&cand[k], None) {
                Some(true) => {}
                Some(false) => return Ok(false),
                None => {
                    r.pos = start;
                    let v = r.value(atoms, interner, budget)?;
                    if v != cand[k] {
                        return Ok(false);
                    }
                }
            }
        }
    }
    Ok(true)
}

/// Expands a wire-encoded successor state (resolving `TAG_SAME_AS_PARENT` against `parent_wire`)
/// into a standalone wire-encoded state (no `TAG_SAME_AS_PARENT`) for forwarding to `CheckInvs`
pub(crate) fn materialize_wire_state(
    wire: &[u8],
    parent: &[Value],
    vars: usize,
    base_ranked: usize,
    fresh: &mut bool,
    out: &mut Vec<u8>,
) -> Range<usize> {
    let start = out.len();
    let mut r = WireReader::new(wire);
    for p_val in parent.iter().take(vars) {
        if r.data[r.pos] == TAG_SAME_AS_PARENT {
            r.pos += 1;
            encode_value(out, p_val, base_ranked, fresh);
        } else {
            let v_start = r.pos;
            skip_value(&mut r);
            out.extend_from_slice(&r.data[v_start..r.pos]);
        }
    }
    start..out.len()
}

fn skip_atom(r: &mut WireReader<'_>) {
    if r.u8() == 0 {
        r.pos += 4;
    } else {
        let len = r.u32() as usize;
        r.pos += len;
    }
}

fn skip_value(r: &mut WireReader<'_>) {
    match r.u8() {
        TAG_FALSE | TAG_TRUE | TAG_SAME_AS_PARENT => {}
        TAG_INT_SMALL | TAG_VAR_REF => r.pos += 1,
        TAG_INT64 => r.pos += 8,
        TAG_STR_RANK | TAG_MODEL_RANK => r.pos += 4,
        TAG_STR_FRESH | TAG_MODEL_FRESH => {
            let len = r.u32() as usize;
            r.pos += len;
        }
        TAG_SET => {
            let len = r.u32() as usize;
            for _ in 0..len {
                skip_value(r);
            }
        }
        TAG_SEQ => {
            r.pos += 1;
            let len = r.u32() as usize;
            r.skip_order(len);
            for _ in 0..len {
                skip_value(r);
            }
        }
        TAG_REC => {
            r.pos += 1;
            let len = r.u32() as usize;
            r.skip_order(len);
            for _ in 0..len {
                skip_atom(r);
                skip_value(r);
            }
        }
        TAG_FUN => {
            r.pos += 1;
            let len = r.u32() as usize;
            r.skip_order(len);
            for _ in 0..len {
                skip_value(r);
                skip_value(r);
            }
        }
        TAG_INTERVAL => r.pos += 16,
        TAG_HELD => {
            let len = r.u32() as usize;
            for _ in 0..len {
                skip_value(r);
            }
            skip_value(r);
        }
        TAG_CONVERTED => skip_value(r),
        TAG_LAZY_OTHER => match r.u8() {
            LAZY_ANY | LAZY_NAT | LAZY_INT | LAZY_STRINGS => {}
            LAZY_SUBSET | LAZY_SEQ | LAZY_UNION => skip_value(r),
            LAZY_PERMS => {
                r.u8();
                skip_value(r);
            }
            LAZY_CUP | LAZY_FUNSET | LAZY_CAP | LAZY_DIFF => {
                skip_value(r);
                skip_value(r);
            }
            LAZY_RECSET => {
                let len = r.u32() as usize;
                for _ in 0..len {
                    skip_atom(r);
                    skip_value(r);
                }
            }
            LAZY_PRODUCT => {
                let len = r.u32() as usize;
                for _ in 0..len {
                    skip_value(r);
                }
            }
            LAZY_UNREDUCED => {
                r.pos += 1;
                let len = r.u32() as usize;
                for _ in 0..len {
                    skip_value(r);
                }
                match r.u8() {
                    ORIG_FILTER | ORIG_LISTED_ENUM => skip_value(r),
                    ORIG_CAP | ORIG_DIFF => {
                        skip_value(r);
                        skip_value(r);
                    }
                    _ => {}
                }
            }
            LAZY_FAILED_FILTER => {
                skip_value(r);
                let plen = r.u32() as usize;
                for _ in 0..plen {
                    skip_value(r);
                }
                r.cursor(order::decode_tlc_error)
                    .expect("the encoder wrote a valid error");
            }
            other => unreachable!("invalid lazy subtag {other}"),
        },
        other => unreachable!("invalid wire tag {other}"),
    }
}

/// Whether `v` contains an `Origin::Filter` (directly or inside `Lazy::Held` / compounds),
/// whose `Listed` flag under `VIEW` depends on whether `VIEW` fingerprinted that exact filter.
pub(crate) fn value_holds_filter(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            false
        }
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(value_holds_filter),
        Value::Rec(fs, _) => fs.stored().iter().any(|(_, x)| value_holds_filter(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .any(|(k, x)| value_holds_filter(k) || value_holds_filter(x)),
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(xs, _, origin) => match origin {
                Origin::Filter(..) => true,
                Origin::Cap(a, b) | Origin::Diff(a, b) => {
                    value_holds_filter(a)
                        || value_holds_filter(b)
                        || xs.iter().any(value_holds_filter)
                }
                Origin::Enum => xs.iter().any(value_holds_filter),
            },
            Lazy::Held(xs, held) => value_holds_filter(held) || xs.iter().any(value_holds_filter),
            Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => {
                value_holds_filter(s)
            }
            Lazy::FailedFilter(s, passed, _) => {
                value_holds_filter(s) || passed.iter().any(value_holds_filter)
            }
            Lazy::FunSet(a, b) | Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                value_holds_filter(a) || value_holds_filter(b)
            }
            Lazy::RecSet(fs) => fs.iter().any(|(_, s)| value_holds_filter(s)),
            Lazy::Product(ss) => ss.iter().any(value_holds_filter),
            Lazy::Any
            | Lazy::Interval(..)
            | Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Filter(_) => false,
        },
    }
}

/// Whether a worker can hold `v` exactly as this thread does: it has no filter fingerprinting
/// marks, no handle bound to one machine, and nothing fingerprinting normalizes
pub(crate) fn encodable(v: &Value) -> bool {
    !value_holds_filter(v) && !v.has_opaque_lazy() && !v.needs_fingerprint_norm()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::TlcError;
    use crate::value::visit_lazy_values;
    use warpspec_value::ArithmeticFault;

    fn interval(lo: i64, hi: i64) -> Value {
        Value::Lazy(LazySet::new(Lazy::Interval(lo, hi)))
    }

    fn int_set(xs: &[i64]) -> Value {
        Value::set(
            xs.iter().copied().map(Value::Int).collect(),
            Budget::TLC32_TEST,
            false,
        )
        .expect("sorted int set")
    }

    fn encode_state_with_parent(
        parent: &[Value],
        succ: &[Value],
        base_ranked: usize,
    ) -> (Vec<u8>, bool) {
        let mut buf = Vec::new();
        let mut fresh = false;
        for (p, v) in parent.iter().zip(succ.iter()) {
            if v.identical(p) {
                buf.push(TAG_SAME_AS_PARENT);
            } else {
                encode_value(&mut buf, v, base_ranked, &mut fresh);
            }
        }
        (buf, fresh)
    }

    #[test]
    fn wire_eq_state_equates_interval_with_listed_set_and_preserves_domain_on_decode() {
        let interner = Interner::default();
        let a = interner.atom("a");
        let b = interner.atom("b");
        let atoms = vec![a.clone(), b.clone()];
        let base_ranked = atoms.len();
        let budget = Budget::TLC32_TEST;

        let check_pair = |wire_val: Value, cand_val: Value, expect_eq: bool, expect_ident: bool| {
            // Place a changed integer and an unchanged variable after slot 0 so fallback
            // decoding must reset and advance the reader cleanly to subsequent slots.
            let parent = vec![Value::Int(0), Value::Int(1), Value::Int(99)];
            let succ = vec![wire_val, Value::Int(7), Value::Int(99)];
            let cand = vec![cand_val, Value::Int(7), Value::Int(99)];
            let (wire, fresh) = encode_state_with_parent(&parent, &succ, base_ranked);
            assert!(!fresh, "test values only use pre-ranked atoms");
            assert_eq!(
                wire_eq_state(&wire, &parent, &cand, &atoms, &interner, budget).unwrap(),
                expect_eq
            );
            let decoded =
                decode_state(&wire, Some(&parent), cand.len(), &atoms, &interner, budget).unwrap();
            assert_eq!(decoded[0].identical(&cand[0]), expect_ident);
            // equal states come back only where the step built another representation
            let unlike = decode_unlike(&wire, &parent, &cand, &atoms, &interner, budget).unwrap();
            assert_eq!(unlike.is_none(), expect_ident);
            if let Some(state) = unlike {
                assert!(
                    state
                        .iter()
                        .zip(decoded.iter())
                        .all(|(a, b)| a.identical(b))
                );
            }
        };

        let record = Value::rec(vec![(a.clone(), Value::Int(1))], budget).unwrap();
        let function = Value::fun(
            vec![(Value::Str(a.clone()), Value::Int(1))],
            Dom::Listed,
            budget,
        )
        .unwrap();
        check_pair(function.clone(), record.clone(), true, false);
        check_pair(record, function.clone(), true, false);
        check_pair(function.clone(), function, true, true);

        // Top-level intervals against listed sets (non-empty, empty, and mismatches).
        check_pair(interval(1, 3), int_set(&[1, 2, 3]), true, false);
        check_pair(interval(1, 3), int_set(&[1, 2, 4]), false, false);
        check_pair(interval(1, 3), int_set(&[1, 2]), false, false);
        check_pair(interval(1, 0), Value::empty_set(), true, false);
        check_pair(interval(2, 1), Value::empty_set(), true, false);
        check_pair(interval(1, 0), int_set(&[1]), false, false);

        // Reverse direction and interval-vs-interval sanity checks.
        check_pair(int_set(&[1, 2, 3]), interval(1, 3), true, false);
        check_pair(Value::empty_set(), interval(1, 0), true, false);
        check_pair(interval(1, 3), interval(1, 3), true, true);
        check_pair(interval(1, 0), interval(2, 1), true, false);

        // Nested in Rec.
        let rec_wire = Value::rec(
            vec![(a.clone(), interval(1, 3)), (b.clone(), interval(1, 0))],
            budget,
        )
        .unwrap();
        let rec_cand = Value::rec(
            vec![
                (a.clone(), int_set(&[1, 2, 3])),
                (b.clone(), Value::empty_set()),
            ],
            budget,
        )
        .unwrap();
        let rec_diff = Value::rec(
            vec![(a, int_set(&[1, 2, 4])), (b, Value::empty_set())],
            budget,
        )
        .unwrap();
        check_pair(rec_wire.clone(), rec_cand, true, false);
        check_pair(rec_wire, rec_diff, false, false);

        // Nested in Seq.
        let seq_wire = Value::seq(vec![interval(1, 3), interval(1, 0)], budget).unwrap();
        let seq_cand = Value::seq(vec![int_set(&[1, 2, 3]), Value::empty_set()], budget).unwrap();
        let seq_diff = Value::seq(vec![int_set(&[1, 2, 3]), int_set(&[0])], budget).unwrap();
        check_pair(seq_wire.clone(), seq_cand, true, false);
        check_pair(seq_wire, seq_diff, false, false);

        // Nested in Set.
        let set_wire = Value::set(vec![interval(1, 3), int_set(&[4])], budget, false).unwrap();
        let set_cand = Value::set(vec![int_set(&[1, 2, 3]), int_set(&[4])], budget, false).unwrap();
        let set_empty_wire =
            Value::set(vec![interval(1, 0), int_set(&[1])], budget, false).unwrap();
        let set_empty_cand =
            Value::set(vec![Value::empty_set(), int_set(&[1])], budget, false).unwrap();
        check_pair(set_wire, set_cand, true, false);
        check_pair(set_empty_wire, set_empty_cand, true, false);

        // Nested in Fun (both key and mapped value).
        let fun_wire =
            Value::fun(vec![(interval(1, 3), interval(1, 0))], Dom::Listed, budget).unwrap();
        let fun_cand = Value::fun(
            vec![(int_set(&[1, 2, 3]), Value::empty_set())],
            Dom::Listed,
            budget,
        )
        .unwrap();
        let fun_diff = Value::fun(
            vec![(int_set(&[1, 2, 3]), int_set(&[1]))],
            Dom::Listed,
            budget,
        )
        .unwrap();
        check_pair(fun_wire.clone(), fun_cand, true, false);
        check_pair(fun_wire, fun_diff, false, false);
    }

    #[test]
    fn wire_eq_key_equates_interval_with_listed_set_directly_and_via_var_ref() {
        let interner = Interner::default();
        let id_field = interner.atom("id");
        let s_field = interner.atom("s");
        let atoms = vec![id_field.clone(), s_field.clone()];
        let base_ranked = atoms.len();
        let budget = Budget::TLC32_TEST;

        for (iv, set_eq, set_ne) in [
            (interval(1, 3), int_set(&[1, 2, 3]), int_set(&[1, 2, 4])),
            (interval(1, 0), Value::empty_set(), int_set(&[1])),
        ] {
            let parent = vec![Value::Int(5), Value::Int(0)];
            let succ = vec![Value::Int(5), iv.clone()];
            let (succ_wire, fresh) = encode_state_with_parent(&parent, &succ, base_ranked);
            assert!(!fresh);

            // 1. Direct TAG_INTERVAL key (no TAG_VAR_REF).
            let mut direct_key = Vec::new();
            let mut key_fresh = false;
            encode_value(&mut direct_key, &iv, base_ranked, &mut key_fresh);
            assert!(!key_fresh);
            assert_eq!(direct_key[0], TAG_INTERVAL);
            assert!(
                wire_eq_key(
                    &direct_key,
                    &succ_wire,
                    &parent,
                    &set_eq,
                    &atoms,
                    &interner,
                    budget
                )
                .unwrap()
            );
            assert!(
                !wire_eq_key(
                    &direct_key,
                    &succ_wire,
                    &parent,
                    &set_ne,
                    &atoms,
                    &interner,
                    budget
                )
                .unwrap()
            );

            // 2. Top-level TAG_VAR_REF pointing to TAG_INTERVAL in succ_wire.
            let var_ref_key = vec![TAG_VAR_REF, 1];
            assert!(
                wire_eq_key(
                    &var_ref_key,
                    &succ_wire,
                    &parent,
                    &set_eq,
                    &atoms,
                    &interner,
                    budget
                )
                .unwrap()
            );
            assert!(
                !wire_eq_key(
                    &var_ref_key,
                    &succ_wire,
                    &parent,
                    &set_ne,
                    &atoms,
                    &interner,
                    budget
                )
                .unwrap()
            );

            // 3. Tuple VIEW `<<id, s>>` with TAG_VAR_REF inside TAG_SEQ.
            let mut seq_key = vec![TAG_SEQ, dom_to_u8(Dom::Tuple)];
            write_u32(&mut seq_key, 2);
            order::encode_order(&Order::Sorted, &mut seq_key);
            encode_value(&mut seq_key, &Value::Int(5), base_ranked, &mut key_fresh);
            seq_key.push(TAG_VAR_REF);
            seq_key.push(1);
            let seq_cand_eq = Value::seq(vec![Value::Int(5), set_eq.clone()], budget).unwrap();
            let seq_cand_ne = Value::seq(vec![Value::Int(5), set_ne.clone()], budget).unwrap();
            assert!(
                wire_eq_key(
                    &seq_key,
                    &succ_wire,
                    &parent,
                    &seq_cand_eq,
                    &atoms,
                    &interner,
                    budget
                )
                .unwrap()
            );
            assert!(
                !wire_eq_key(
                    &seq_key,
                    &succ_wire,
                    &parent,
                    &seq_cand_ne,
                    &atoms,
                    &interner,
                    budget
                )
                .unwrap()
            );

            // 4. Record VIEW `[id |-> id, s |-> s]` with TAG_VAR_REF inside TAG_REC.
            let mut rec_key = vec![TAG_REC, form_to_u8(RecordForm::Record)];
            write_u32(&mut rec_key, 2);
            order::encode_order(&Order::Sorted, &mut rec_key);
            write_atom(&mut rec_key, &id_field, base_ranked, &mut key_fresh);
            encode_value(&mut rec_key, &Value::Int(5), base_ranked, &mut key_fresh);
            write_atom(&mut rec_key, &s_field, base_ranked, &mut key_fresh);
            rec_key.push(TAG_VAR_REF);
            rec_key.push(1);
            let rec_cand_eq = Value::rec(
                vec![(id_field.clone(), Value::Int(5)), (s_field.clone(), set_eq)],
                budget,
            )
            .unwrap();
            let rec_cand_ne = Value::rec(
                vec![(id_field.clone(), Value::Int(5)), (s_field.clone(), set_ne)],
                budget,
            )
            .unwrap();
            assert!(
                wire_eq_key(
                    &rec_key,
                    &succ_wire,
                    &parent,
                    &rec_cand_eq,
                    &atoms,
                    &interner,
                    budget
                )
                .unwrap()
            );
            assert!(
                !wire_eq_key(
                    &rec_key,
                    &succ_wire,
                    &parent,
                    &rec_cand_ne,
                    &atoms,
                    &interner,
                    budget
                )
                .unwrap()
            );
        }
    }

    /// A worker that panics as it starts fails the pool, which joins every peer first
    #[test]
    fn deferred_arithmetic_keeps_its_operation_across_workers() {
        let budget = Budget::TLC32_TEST;
        for op in [
            ArithmeticFault::DivisionByZero,
            ArithmeticFault::InvalidModulo,
            ArithmeticFault::NegativeExponent,
            ArithmeticFault::ZeroPower,
        ] {
            let err = TlcError::Arithmetic(op, "failure".into());
            let value = Value::Lazy(LazySet::new(Lazy::FailedFilter(
                int_set(&[1]),
                budget.items(vec![]).unwrap(),
                value::FilterFailure::new(err.clone()),
            )));
            let mut buf = Vec::new();
            let mut fresh = false;
            encode_value(&mut buf, &value, 0, &mut fresh);
            let Value::Lazy(lazy) = decode_value(&buf, &[], &Interner::default(), budget).unwrap()
            else {
                panic!("expected a lazy filter")
            };
            assert!(
                matches!(lazy.as_ref(), Lazy::FailedFilter(_, _, decoded) if decoded.error() == &err)
            );
        }
    }

    #[test]
    fn wire_equates_empty_records_and_sequences_without_losing_identity() {
        let b = Budget::TLC32_TEST;
        let i = Interner::default();
        let record = Value::insertion_record(vec![], b).unwrap();
        record.normalize_order_in(Budget::TLC32_TEST).unwrap();
        for dom in [Dom::Tuple, Dom::Interval, Dom::Listed, Dom::Unbuilt] {
            let seq = Value::Seq(value::Items::empty(), dom);
            for (a, c) in [(&record, &seq), (&seq, &record)] {
                let mut buf = Vec::new();
                encode_value(&mut buf, a, 0, &mut false);
                buf.push(TAG_TRUE);
                let cand = [c.clone(), Value::Bool(true)];
                assert_eq!(a.hash64(), c.hash64());
                assert!(wire_eq_state(&buf, &[], &cand, &[], &i, b).unwrap());
                assert!(!decode_value(&buf, &[], &i, b).unwrap().identical(c));
            }
        }
    }

    #[test]
    fn wire_recognizes_the_same_graph_in_both_string_key_layouts() {
        let b = Budget::TLC32_TEST;
        let i = Interner::default();
        let name = i.atom("a b");
        let record = Value::rec(vec![(name.clone(), Value::Int(7))], b).unwrap();
        let fun = Value::Fun(
            value::Items::small(vec![(Value::Str(name.clone()), Value::Int(7))]),
            Dom::Listed,
        );
        let atoms = [name];
        for (stored, candidate) in [(&record, &fun), (&fun, &record)] {
            let mut buf = Vec::new();
            encode_value(&mut buf, stored, atoms.len(), &mut false);
            let state = std::slice::from_ref(candidate);
            assert!(wire_eq_state(&buf, &[], state, &atoms, &i, b).unwrap());
            assert!(
                !decode_value(&buf, &atoms, &i, b)
                    .unwrap()
                    .identical(candidate)
            );
        }
    }

    #[test]
    fn wire_round_trips_domain_and_iteration_order() {
        let b = Budget::TLC32_TEST;
        let i = Interner::default();
        let atoms = [i.atom("a"), i.atom("b")];
        let keys = |j: usize| Value::Str(atoms[j].clone());
        let pairs = vec![(keys(0), Value::Int(1)), (keys(1), Value::Int(2))];
        let listed = value::fun_sorted(pairs.clone(), Dom::Listed, b).unwrap();
        let unbuilt = value::fun_sorted(pairs, Dom::Unbuilt, b).unwrap();
        let record = Value::insertion_record(
            vec![
                (atoms[1].clone(), Value::Int(2)),
                (atoms[0].clone(), Value::Int(1)),
            ],
            b,
        )
        .unwrap();
        let strings =
            Value::insertion_function(vec![(keys(1), Value::Int(2)), (keys(0), Value::Int(1))], b)
                .unwrap();
        let ints = |n| {
            Value::insertion_function(
                vec![
                    (Value::Int(n), Value::Int(2)),
                    (Value::Int(1), Value::Int(1)),
                ],
                b,
            )
            .unwrap()
        };
        for f in [unbuilt, strings, record, ints(2), ints(4), listed.clone()] {
            let mut buf = Vec::new();
            let mut fresh = false;
            encode_value(&mut buf, &f, atoms.len(), &mut fresh);
            assert!(!fresh);
            let d = decode_value(&buf, &atoms, &i, b).unwrap();
            assert_eq!(d.domain_form(), f.domain_form());
            assert_eq!(d.snapshot(b).unwrap(), f.snapshot(b).unwrap());
            assert!(d.identical(&f));
            let cand = std::slice::from_ref(&listed);
            assert_eq!(
                wire_eq_state(&buf, &[], cand, &atoms, &i, b).unwrap(),
                f == listed
            );
            buf.push(TAG_TRUE);
            let mut r = WireReader::new(&buf);
            skip_value(&mut r);
            assert_eq!(r.u8(), TAG_TRUE);
        }
    }

    #[test]
    fn wire_preserves_the_literal_listing_and_structural_key() {
        let b = Budget::TLC32_TEST;
        let i = Interner::with_order(["m1", "m2"].map(String::from));
        let atoms = [i.atom("m1"), i.atom("m2")];
        let m = Value::Model(atoms[1].clone());
        let s = Value::enumeration(
            vec![
                Value::Lazy(Lazy::Subset(Value::Lazy(Lazy::Nat.into())).into()),
                Value::Model(atoms[0].clone()),
                m.clone(),
                m.clone(),
            ],
            b,
        )
        .unwrap();
        for listed in [false, true] {
            if listed {
                assert_eq!(s.members(b).unwrap().len(), 3);
            }
            let mut buf = Vec::new();
            let mut fresh = false;
            encode_value(&mut buf, &s, atoms.len(), &mut fresh);
            assert!(!fresh);
            let copy = decode_value(&buf, &atoms, &i, b).unwrap();
            assert_eq!(copy.normalization(), s.normalization());
            assert_eq!(copy.hash64(), s.hash64());
            assert!(wire_eq_state(&buf, &[], std::slice::from_ref(&s), &atoms, &i, b).unwrap());
            if listed {
                assert!(value::member(&m, &copy, b).unwrap());
            } else {
                assert!(value::member(&m, &copy, b).is_err());
            }
            buf.push(TAG_TRUE);
            let mut reader = WireReader::new(&buf);
            skip_value(&mut reader);
            assert_eq!(reader.u8(), TAG_TRUE);
        }
    }

    #[test]
    fn wire_preserves_symbolic_sets_and_their_listings() {
        for known in [false, true] {
            let permutations = LazySet::new(Lazy::Perms(Value::Lazy(Lazy::Any.into())));
            if known {
                permutations.permutation_listing().unwrap().set();
            }
            let union = LazySet::new(Lazy::Union(Value::Lazy(permutations)));
            if known {
                union.mark_converted();
            }
            let v = Value::Lazy(union);
            let mut buf = Vec::new();
            let mut fresh = false;
            encode_value(&mut buf, &v, 0, &mut fresh);
            assert!(!fresh);
            let decoded =
                decode_value(&buf, &[], &Interner::default(), Budget::TLC32_TEST).unwrap();
            assert_eq!(decoded, v);
            let Value::Lazy(l) = decoded else { panic!() };
            assert_eq!(l.converted(), known);
            let Lazy::Union(Value::Lazy(p)) = &*l else {
                panic!()
            };
            assert_eq!(p.permutation_listing().unwrap().known(), known);
            buf.push(TAG_TRUE);
            let mut reader = WireReader::new(&buf);
            skip_value(&mut reader);
            assert_eq!(reader.u8(), TAG_TRUE);
        }
    }

    #[test]
    fn visit_lazy_values_round_trips_nested_shared_cups() {
        let interner = Interner::default();
        let c_field = interner.atom("c");
        let p_field = interner.atom("p");
        let atoms = vec![c_field.clone(), p_field.clone()];
        let base_ranked = atoms.len();
        let budget = Budget::TLC32_TEST;

        let sub = Value::Lazy(LazySet::new(Lazy::Subset(
            Value::set(vec![Value::Int(1)], budget, true).unwrap(),
        )));
        let cup = LazySet::new(Lazy::cup(sub.clone(), sub));
        let cup_val = Value::Lazy(cup.clone());
        let prod = Value::Lazy(LazySet::new(Lazy::Product(vec![
            cup_val.clone(),
            Value::set(vec![Value::Int(0)], budget, true).unwrap(),
        ])));
        let rec = Value::Rec(
            budget
                .items(vec![
                    (c_field, cup_val.clone()),
                    (
                        p_field,
                        Value::Seq(budget.items(vec![prod]).unwrap(), Dom::Interval),
                    ),
                ])
                .unwrap(),
            RecordForm::Record,
        );

        let mut hits = Vec::new();
        let mut idx = 0usize;
        visit_lazy_values(&rec, &mut |l| {
            if LazySet::ptr_eq(l, &cup) {
                hits.push(idx);
            }
            idx += 1;
        });
        assert_eq!(
            hits.len(),
            2,
            "expected both nested cup handles to be found"
        );

        let mut buf = Vec::new();
        let mut fresh = false;
        encode_value(&mut buf, &rec, base_ranked, &mut fresh);
        let decoded = decode_value(&buf, &atoms, &interner, budget).unwrap();

        let mut decoded_cups = Vec::new();
        let mut dec_idx = 0usize;
        let mut next = 0usize;
        visit_lazy_values(&decoded, &mut |l| {
            if hits.get(next) == Some(&dec_idx) {
                decoded_cups.push(l.clone());
                next += 1;
            }
            dec_idx += 1;
        });
        assert_eq!(next, hits.len());
        assert_eq!(dec_idx, idx);
        for l in &decoded_cups {
            assert!(matches!(**l, Lazy::Cup(..)));
        }
    }
}
