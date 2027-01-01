//! Multi-threaded level-synchronous parallel BFS workers for `warpspec-interp`.
//!
//! Because `warpspec-value` (`List`, `Value`, `Lazy`, `Gate`) and `warpspec-sema` (`Interner`,
//! `Atom`) use single-threaded `Rc`/`Cell`/`RefCell`, each worker thread owns an isolated
//! `Program`, `Machine`, `Interner` (seeded with the coordinator's exact post-startup atom
//! rank order) and symmetry permutations
//!
//! States and derived keys cross thread boundaries in flat contiguous byte buffers (`WireBuf`)
//! with a 1-byte `TAG_SAME_AS_PARENT` shortcut for unchanged variables and zero-allocation
//! direct comparison (`wire_eq_state` / `wire_eq_value`) against coordinator `Value`s during
//! deduplication. Unchanged variables preserve coordinator `Pool` `Rc` sharing, seen duplicates
//! are never deserialized, and work is dispatched in bounded windows (`WINDOW`) so peak RSS
//! stays near single-thread levels while scaling cleanly across CPU cores.

use std::cell::{Cell, RefCell};
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};
use warpspec_tlc_value::RecordForm;

use crate::action::{Act, FannedState, Sink, Succ, Window, WindowEnd, enumerate_counting};
use crate::check::{Breach, CheckError, Checks, InModel, Limits, NextCause, Permutations};
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::{ClosureRoots, CompletedBatch, Machine, OpenBatch, St, Stage, TemporalRoots};
use crate::fingerprint::{self, State};
use crate::list::List;
use crate::live::{ReadAhead, ReadPlan, Reader, Recorder, StepRow};
use crate::load::{FrozenProgram, Program, PropPart};
use crate::reach::{Reached, roots_reach, searched_exprs};
use crate::snapshot::{FrozenSemanticStore, Holding};
use crate::startup::{
    ActionPart, Installed, Invariant, Ordinal, ResolvedChecks, TransportRefusal, WorkerPlan,
};
use crate::value::{
    self, Atom, Budget, Cutoff, Dom, Interner, Items, Lazy, LazySet, Listed, Origin, Value, Walk,
    holds_unsorted,
};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, IdSpace};
use warpspec_tlc_value::order::{self, Order};

/// Minimum number of parents on a BFS level before spawning the parallel worker pool.
pub(crate) const PAR_THRESHOLD: usize = 32;

/// Number of parent states dispatched per parallel window (flat wire buffers keep 1024
/// states to a few hundred KiB while amortizing barrier synchronization across workers).
pub(crate) const WINDOW: usize = 1024;

/// Stack size per worker thread (32 MiB; virtual pages cost no RSS until touched).
const WORKER_STACK: usize = 32 << 20;

/// Whether the check on `m` and `limits` are eligible for multi-threaded parallel BFS.
pub(crate) fn can_parallelize(
    m: &Machine<'_>,
    limits: &Limits,
    live: Option<&Recorder<'_>>,
) -> bool {
    let prog = m.prog;
    if prog.workers <= 1 || prog.possible || prog.uses_trace || prog.uses_pick_successor {
        return false;
    }
    // TLC sorts such a constant in place where the search first reads its order, and every
    // later state meets it sorted
    if prog.consts.iter().any(holds_unsorted) {
        return false;
    }
    // the coordinator runs TLC's liveness step on each parent as it commits it, so a step sees
    // what the steps before it did, but the workers' copies do not. A graph of views keeps the
    // state each step reached, and a constant TLC may still normalize would change under both
    if live.is_some_and(|g| g.view || !Reached::by_search(m).settled(prog)) {
        return false;
    }
    if limits
        .max_elapsed
        .is_some_and(|d| d < Duration::from_millis(100))
    {
        return false;
    }
    if limits.memory.address_space.is_some() {
        return false;
    }
    !search_uses_impure(m)
}

/// Whether any invariant expression reaches `TLCGet("level")`.
pub(crate) fn inv_uses_level(prog: &Program) -> bool {
    let roots = prog.plan.invariants.iter().map(|(_, e)| e).chain(
        prog.prop_parts
            .iter()
            .filter(|p| matches!(p, PropPart::Always { .. } | PropPart::Opaque { .. }))
            .map(PropPart::expr),
    );
    roots_reach(prog.hir.ops.defs(), roots, |e| {
        matches!(e.kind, ExprKind::Builtin(BuiltinId::TlcGet, _))
    })
}

fn is_impure_expr(prog: &Program, e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Builtin(BuiltinId::TlcGet, args) => !matches!(
            args.as_slice(),
            [arg] if matches!(prog.literal_value(arg), Some(Value::Str(s)) if matches!(s.as_str(), "level" | "config"))
        ),
        ExprKind::Builtin(bi, _) => bi.impure(),
        _ => false,
    }
}

pub(crate) fn search_uses_impure(m: &Machine<'_>) -> bool {
    roots_reach(m.prog.hir.ops.defs(), searched_exprs(m), |e| {
        is_impure_expr(m.prog, e)
    })
}

/// Whether the search reaches an IOUtils operator, whose first call initializes IOUtils
fn search_initializes_io_utils(m: &Machine<'_>) -> bool {
    roots_reach(m.prog.hir.ops.defs(), searched_exprs(m), |e| {
        matches!(&e.kind, ExprKind::Builtin(bi, _)
            if bi.effect_source().is_some_and(|id| id.environment_init().is_some()))
    })
}

// ---------------------------------------------------------------------------
// Flat zero-fragmentation wire codec (`WireBuf`) + direct zero-alloc comparison
// ---------------------------------------------------------------------------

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
            for (k, x) in fs.iter() {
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
                        buf.push(u8::from(l.union_listing().is_some_and(Listed::known)));
                        encode_value(buf, s, base_ranked, fresh);
                    }
                    Lazy::Cup(a, b, listed) => {
                        buf.push(LAZY_CUP);
                        buf.push(u8::from(listed.known()));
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

fn encode_key_with_refs(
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

fn encode_succ_state(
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
}

impl<'a> WireReader<'a> {
    #[inline]
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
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
            TAG_SEQ => {
                let dom = u8_to_dom(self.u8());
                let len = self.u32() as usize;
                let order = self.order(len, budget)?;
                let mut out = budget.vec(len)?;
                for _ in 0..len {
                    out.push(self.value_with_refs(atoms, interner, budget, succ_vars, intern)?);
                }
                pooled(Value::Seq(budget.entries(out, order)?, dom), intern)?
            }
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
                    LAZY_UNION => {
                        let known = self.u8() != 0;
                        let s = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        // unions have object identity: pooling a fresh handle would retain
                        // every decoded copy without ever finding an identical entry
                        return Ok(Value::Lazy(LazySet::union(s, Listed::of(known))));
                    }
                    LAZY_CUP => {
                        let listed = Listed::of(self.u8() != 0);
                        let a = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        let b = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                        Lazy::Cup(a, b, listed)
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
                                let Value::Set(sorted) = self
                                    .value_with_refs(atoms, interner, budget, succ_vars, intern)?
                                else {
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
            | (TAG_LAZY_OTHER, _)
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

pub(crate) fn decode_key_pooled(
    wire: &[u8],
    succ_vars: &[Value],
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
    intern: &mut dyn FnMut(Value) -> R<Value>,
) -> R<Value> {
    WireReader::new(wire).value_with_refs(atoms, interner, budget, Some(succ_vars), intern)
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
    decode_state_pooled(wire, parent, vars, atoms, interner, budget, &mut id)
}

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
    let mut out = Vec::with_capacity(vars);
    for k in 0..vars {
        if r.data[r.pos] == TAG_SAME_AS_PARENT {
            r.pos += 1;
            out.push(parent.expect("parent slice for TAG_SAME_AS_PARENT")[k].clone());
        } else {
            out.push(r.value_with_refs(atoms, interner, budget, None, intern)?);
        }
    }
    Ok(out.into_iter().collect())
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
        TAG_LAZY_OTHER => match r.u8() {
            LAZY_ANY | LAZY_NAT | LAZY_INT | LAZY_STRINGS => {}
            LAZY_SUBSET | LAZY_SEQ => skip_value(r),
            LAZY_UNION | LAZY_PERMS => {
                r.u8();
                skip_value(r);
            }
            LAZY_CUP => {
                let _ = r.u8();
                skip_value(r);
                skip_value(r);
            }
            LAZY_FUNSET | LAZY_CAP | LAZY_DIFF => {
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

// ---------------------------------------------------------------------------
// Compact per-parent result structs
// ---------------------------------------------------------------------------

/// One of TLC's actions, by its place among those startup split Next into. Every machine of the
/// run splits it alike, so the coordinator finds the action's name and arguments in its own
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ActionId(u32);

impl ActionId {
    fn of(split: u64) -> Self {
        ActionId(u32::try_from(split).expect("the actions of one Next fit in memory"))
    }

    /// The action, as the coordinator `m` split it
    pub(crate) fn act<'a>(self, m: &'a Machine<'_>) -> R<&'a Act> {
        let action = m.actions.get().and_then(|all| all.get(self.0 as usize));
        action
            .map(|planned| &planned.act)
            .ok_or_else(|| Fault::Internal("a worker's action is not one startup split".into()))
    }
}

#[derive(Clone, Debug)]
pub(crate) struct SendBroken {
    pub in_compose: bool,
    pub action: Option<ActionId>,
    pub message: CheckError,
    pub cause: NextCause,
    /// The successor left incomplete, by variable, and its action
    pub partial: Option<(Vec<Option<Range<usize>>>, ActionId)>,
}

#[derive(Clone, Debug)]
pub(crate) enum SendFault {
    Unsupported(String),
    MaybeEval(String),
    Memory(String),
    Limit,
}

#[derive(Clone, Debug)]
pub(crate) enum SuccEntry {
    Kept {
        state: Range<usize>,
        derived_key: Option<Range<usize>>,
        hash: u64,
        action: ActionId,
        inv_breach: Option<(Ordinal<Invariant>, Breach)>,
        /// Result of action-property evaluation; stored as `Result` so an action-property
        /// error never preempts an invariant breach on the same newly discovered successor.
        act_prop: Result<Option<(Ordinal<ActionPart>, Breach)>, SendFault>,
        ahead: StepRow,
    },
    Pruned {
        state: Range<usize>,
        action: ActionId,
        inv_breach: Option<(Ordinal<Invariant>, Breach)>,
        act_prop: Result<Option<(Ordinal<ActionPart>, Breach)>, SendFault>,
    },
    ConstraintBroken {
        action: ActionId,
        message: CheckError,
        cause: NextCause,
        vars: Vec<Option<Range<usize>>>,
    },
}

/// What a worker writes of one parent's successors
#[derive(Clone, Debug, Default)]
pub(crate) struct Successors {
    /// The bytes every range in `entries` and in the parent's error is of
    pub buf: Vec<u8>,
    pub entries: Vec<SuccEntry>,
    pub composed: Composed,
    pub ahead: ReadAhead,
}

/// The intermediate states of top-level `\cdot` a parent's walk had counted at each successor,
/// kept where that count grows: a worker can walk past the successor the search stops at, into
/// compositions TLC never starts
#[derive(Clone, Debug, Default)]
pub(crate) struct Composed(Vec<ComposedFrom>);

/// The intermediate states counted at successor `entry` and those after it, up to the next growth
#[derive(Clone, Copy, Debug)]
struct ComposedFrom {
    entry: usize,
    count: u64,
}

impl Composed {
    /// Notes the `count` at successor `entry`, the next one the walk reached
    fn note(&mut self, entry: usize, count: u64) {
        if count > self.0.last().map_or(0, |from| from.count) {
            self.0.push(ComposedFrom { entry, count });
        }
    }

    /// The intermediate states TLC has counted once it generates successor `entry`
    pub(crate) fn at(&self, entry: usize) -> u64 {
        let reached = self.0.partition_point(|from| from.entry <= entry);
        reached.checked_sub(1).map_or(0, |i| self.0[i].count)
    }
}

impl Successors {
    fn capacity(&self) -> usize {
        self.buf.capacity()
            + self.entries.capacity() * size_of::<SuccEntry>()
            + self.composed.0.capacity() * size_of::<ComposedFrom>()
            + self.ahead.capacity()
    }
}

#[derive(Clone, Debug)]
pub(crate) struct ParentResult {
    pub out: Successors,
    pub count: u64,
    pub next_error: Option<SendBroken>,
    pub fault: Option<SendFault>,
    /// The coordinator expands this parent itself: the worker interned a string it lacks, or
    /// reached a state one evaluation can change for the next ([`Carried`])
    pub hand_back: bool,
}

impl ParentResult {
    /// A parent `fault` stopped before its first successor
    fn stopped(out: Successors, fault: SendFault) -> Self {
        ParentResult {
            out,
            count: 0,
            next_error: None,
            fault: Some(fault),
            hand_back: false,
        }
    }

    /// Whether the search stops at this parent, so it reaches no later one
    pub(crate) fn stops(&self, prog: &Program, checks: Checks) -> bool {
        let deadlock = self.count == 0 && prog.check_deadlock && checks == Checks::All;
        deadlock
            || self.next_error.is_some()
            || self.fault.is_some()
            || self.out.entries.iter().any(|e| match e {
                SuccEntry::Kept { act_prop, .. } => !matches!(act_prop, Ok(None)),
                SuccEntry::Pruned {
                    inv_breach,
                    act_prop,
                    ..
                } => inv_breach.is_some() || !matches!(act_prop, Ok(None)),
                SuccEntry::ConstraintBroken { .. } => true,
            })
    }
}

/// States as the workers read them: the bytes, and where each state is in them
#[derive(Default)]
pub(crate) struct Encoded {
    pub buf: Vec<u8>,
    pub ranges: Vec<Range<usize>>,
}

/// The most bytes of buffers a window leaves the next one, so a few states with many successors
/// do not hold what they needed for the rest of the search
const SPARE_BYTES: usize = 8 << 20;

/// The buffers of windows already committed, which later ones write to again
#[derive(Default)]
struct Spare {
    states: Encoded,
    successors: Vec<Successors>,
    /// The capacity of `successors`
    bytes: usize,
}

#[derive(Clone, Debug)]
pub(crate) enum InvResult {
    Ok(Option<(Ordinal<Invariant>, Breach)>),
    Fault(SendFault),
    InternedFresh,
}

// ---------------------------------------------------------------------------
// Persistent Worker Pool (panic-safe, flat wire buffers)
// ---------------------------------------------------------------------------

/// The states a worker may hand the coordinator, or hold a copy of
#[derive(Clone, Debug)]
pub(crate) enum Carried {
    Any,
    /// Only [`live::settled`] ones, as TLC's liveness step evaluates predicates on each state
    /// between two expansions and a worker's copy would not show what they normalized.
    /// The workers read the atoms of its plan ahead, where one evaluation answers for another
    Settled(Option<Arc<ReadPlan>>),
}

impl Carried {
    fn takes<'v>(&self, state: impl IntoIterator<Item = &'v Value>) -> bool {
        match self {
            Self::Any => true,
            Self::Settled(_) => crate::live::settled(state),
        }
    }
}

/// Everything a pool's workers start from besides what startup's evaluation left
pub(crate) struct Handoff {
    /// What startup resolved, which no worker resolves again
    plan: WorkerPlan,
    carried: Carried,
}

impl Handoff {
    /// What the workers of a search of `checks` take over, whose graph, if it records one, is
    /// `live`, or why they cannot, which leaves the search to one thread
    pub(crate) fn of(
        m: &Machine<'_>,
        checks: &ResolvedChecks<'_>,
        perms: &Permutations,
        live: Option<&Recorder<'_>>,
    ) -> Result<Self, TransportRefusal> {
        let reads = live.and_then(Recorder::reads);
        let plan = WorkerPlan::freeze(m, checks, perms, reads.as_ref().map(|(_, atoms)| *atoms))?;
        let carried = match live {
            Some(_) => Carried::Settled(reads.map(|(plan, _)| Arc::new(plan))),
            None => Carried::Any,
        };
        Ok(Self { plan, carried })
    }
}

struct WorkerInit {
    /// The program every worker reads, which none reloads
    program: Arc<FrozenProgram>,
    /// What the coordinator's startup left, which each worker starts from: its strings, the
    /// values it kept, its model values and whether IOUtils read its environment, which each
    /// worker then holds through the interned names it starts from rather than reads again
    store: FrozenSemanticStore,
    handoff: Handoff,
    limits: Limits,
    deadline: Option<Instant>,
    /// Where each worker reports an effect it refuses: the coordinator's own probe, if any
    denials: crate::capability::Denials,
}

enum Job {
    Expand(ExpandJob),
    CheckInvs(InvJob),
    Init(InitJob),
}

/// Members of Init's first choice ([`crate::action::Fork`]), each walked by one worker
struct InitJob {
    /// The members the coordinator listed, so no worker evaluates the choice's set
    members: Encoded,
    /// Whether a worker evaluates the invariants on each state it finds, which it may only
    /// where they read no `TLCGet("level")`, no VIEW is fingerprinted and no SYMMETRY applies
    check_invs: bool,
    cursor: AtomicUsize,
    /// The last member worth walking: the first a worker gave up on, as the coordinator walks
    /// it and every later one itself, which includes one with a state an invariant may fail
    /// on, as the worker stops at that state; or the first a worker deferred. Workers claim members in order and stop past it, so the
    /// members the coordinator takes are always the window's first ones
    last: AtomicUsize,
    /// The bytes of encoded states the workers hold, charged as each state is encoded, so
    /// the window holds at most [`INIT_WINDOW_BYTES`] past its first member
    bytes: AtomicUsize,
    results: Vec<Mutex<Option<InitMember>>>,
}

/// What a worker made of one member of Init's first choice
pub(crate) enum InitMember {
    /// Its initial states, in Init's order, in one flat buffer, each with whether every
    /// invariant holds on it
    States {
        buf: Vec<u8>,
        states: Vec<(Range<usize>, bool)>,
    },
    /// Not walked to the end exactly as the coordinator would walk it: it met an error, a
    /// limit, a string or model value the coordinator has not interned, a set whose filter
    /// fingerprinting marks, more states than a worker holds for one member, or a state an
    /// invariant may fail on, after which the check may need none of its states
    GiveUp,
    /// Left for a later window, as the window's states filled its budget while it was walked;
    /// never the window's first member, so every window takes at least one
    Deferred,
}

/// The most bytes of encoded states a worker holds for one member before it leaves the
/// member to the coordinator, so a window's states stay within a bounded footprint
const INIT_MEMBER_BYTES: usize = 32 << 20;

/// The most bytes of encoded states a window's members after its first hold before the
/// workers defer the rest, so a window holds little more than the coordinator takes from it
const INIT_WINDOW_BYTES: usize = 64 << 20;

/// A parent of an [`ExpandJob`]
enum Parent {
    /// No worker expanded it, and the one that does writes here
    Waiting(Successors),
    Expanded(ParentResult),
}

/// What the workers check of each successor
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Judging {
    /// Everything the cfg asks
    All,
    /// Everything but the invariants of a successor the CONSTRAINT keeps, which are checked
    /// once the coordinator knows it is new
    KeptInvariantsLater,
    /// The CONSTRAINTs alone, for a search of the temporal PROPERTIES
    Temporal,
}

impl Judging {
    pub(crate) fn checks(self) -> Checks {
        match self {
            Self::All | Self::KeptInvariantsLater => Checks::All,
            Self::Temporal => Checks::Temporal,
        }
    }
}

struct ExpandJob {
    parents: Encoded,
    depth: u64,
    judging: Judging,
    cursor: AtomicUsize,
    earliest_stop: AtomicUsize,
    results: Vec<Mutex<Parent>>,
}

impl ExpandJob {
    /// The room the last window left for the successors of parent `idx`
    fn take_room(&self, idx: usize) -> Successors {
        match &mut *self.results[idx].lock().expect("result slot") {
            Parent::Waiting(out) => std::mem::take(out),
            Parent::Expanded(_) => unreachable!("one worker expands a parent"),
        }
    }

    fn finish(&self, idx: usize, result: ParentResult) {
        *self.results[idx].lock().expect("result slot") = Parent::Expanded(result);
    }

    /// Records a result no worker looks past
    fn stop_at(&self, idx: usize, result: ParentResult) {
        self.earliest_stop.fetch_min(idx, Ordering::Relaxed);
        self.finish(idx, result);
    }
}

struct InvJob {
    states: Encoded,
    depth: u64,
    cursor: AtomicUsize,
    earliest_fail: AtomicUsize,
    results: Vec<Mutex<Option<InvResult>>>,
}

impl InvJob {
    fn finish(&self, idx: usize, result: InvResult) {
        *self.results[idx].lock().expect("inv result slot") = Some(result);
    }

    /// Records a result no worker looks past
    fn fail_at(&self, idx: usize, result: InvResult) {
        self.earliest_fail.fetch_min(idx, Ordering::Relaxed);
        self.finish(idx, result);
    }
}

struct PoolState {
    epoch: u64,
    shutdown: bool,
    worker_panicked: bool,
    job: Option<Arc<Job>>,
    remaining: usize,
    participants: usize,
    init_failed: bool,
    init_remaining: usize,
}

struct Shared {
    mu: Mutex<PoolState>,
    cv_workers: Condvar,
    cv_done: Condvar,
}

/// Ensures any unexpected panic on a worker thread wakes the coordinator cleanly instead of
/// deadlocking on `cv_done`.
struct PanicGuard<'a> {
    shared: &'a Shared,
    armed: bool,
}

impl Drop for PanicGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            let mut st = self.shared.mu.lock().unwrap_or_else(|e| e.into_inner());
            st.worker_panicked = true;
            st.shutdown = true;
            st.remaining = 0;
            st.init_failed = true;
            st.init_remaining = 0;
            self.shared.cv_workers.notify_all();
            self.shared.cv_done.notify_all();
        }
    }
}

pub(crate) struct ParPool {
    shared: Arc<Shared>,
    handles: Vec<JoinHandle<()>>,
    pub(crate) base_atoms: Vec<Atom>,
    pub(crate) base_ranked: usize,
    spare: RefCell<Spare>,
    dispatch: std::rc::Rc<Cell<warpspec_abi::wire::claim::Dispatch>>,
}

impl ParPool {
    pub(crate) fn new(
        m: &Machine<'_>,
        prog: &Program,
        handoff: Handoff,
        limits: &Limits,
        deadline: Option<Instant>,
    ) -> Option<Self> {
        let workers = (prog.workers as usize).max(1);
        if workers <= 1 || !prog.interner.can_snapshot_order() {
            return None;
        }
        // a run its caller gave up starts no workers; its next limit check stops it
        if limits.cancel.as_ref().is_some_and(crate::Cancel::cancelled) {
            return None;
        }
        // a worker may not read the host, so one would refuse to initialize IOUtils where the
        // coordinator's startup left that to the search
        let environment_loaded = m.io_utils_initialized();
        if !environment_loaded && search_initializes_io_utils(m) {
            return None;
        }
        // values holding a lazy closure live in the coordinator's arena and cannot move to a
        // worker
        let store =
            FrozenSemanticStore::freeze(m, Holding::Reached(&Reached::by_search(m))).ok()?;
        let base_atoms: Vec<Atom> = store
            .names()
            .iter()
            .map(|n| prog.interner.atom(n))
            .collect();
        let base_ranked = base_atoms.len();

        let init = Arc::new(WorkerInit {
            program: Arc::clone(prog.frozen()),
            store,
            handoff,
            limits: limits.clone(),
            deadline,
            denials: m.authority.worker_denials(),
        });
        let shared = Arc::new(Shared {
            mu: Mutex::new(PoolState {
                epoch: 0,
                shutdown: false,
                worker_panicked: false,
                job: None,
                remaining: 0,
                participants: 0,
                init_failed: false,
                init_remaining: workers,
            }),
            cv_workers: Condvar::new(),
            cv_done: Condvar::new(),
        });

        let mut handles = Vec::with_capacity(workers);
        // a worker numbers any node it builds as the search that started it does
        let space = IdSpace::current();
        for w in 0..workers {
            let shared_w = Arc::clone(&shared);
            let init_w = Arc::clone(&init);
            let builder = std::thread::Builder::new()
                .name(format!("warpspec-interp-w{w}"))
                .stack_size(WORKER_STACK);
            match builder.spawn(move || space.enter(|| worker_main(shared_w, init_w))) {
                Ok(h) => handles.push(h),
                Err(_) => {
                    let mut st = shared.mu.lock().expect("pool mutex");
                    st.shutdown = true;
                    st.init_failed = true;
                    shared.cv_workers.notify_all();
                    drop(st);
                    for h in handles {
                        let _ = h.join();
                    }
                    return None;
                }
            }
        }

        let handles = finish_init(&shared, handles)?;

        Some(Self {
            shared,
            handles,
            base_atoms,
            base_ranked,
            spare: RefCell::default(),
            dispatch: m.search.dispatch.clone(),
        })
    }

    fn dispatch(&self, job: Arc<Job>) -> R<()> {
        let mut st = self.shared.mu.lock().expect("pool mutex");
        if st.worker_panicked {
            return Err(Fault::unsupported(
                "a parallel interpreter worker panicked, which is a bug in it",
            ));
        }
        st.job = Some(job);
        st.remaining = self.handles.len();
        st.participants = 0;
        st.epoch += 1;
        self.shared.cv_workers.notify_all();
        while st.remaining > 0 && !st.shutdown {
            st = self.shared.cv_done.wait(st).expect("pool mutex");
        }
        st.job = None;
        self.dispatch.update(|mut tally| {
            tally.record(st.participants);
            tally
        });
        if st.worker_panicked {
            return Err(Fault::unsupported(
                "a parallel interpreter worker panicked, which is a bug in it",
            ));
        }
        Ok(())
    }

    /// Room for a window's states
    pub(crate) fn encoded(&self) -> Encoded {
        std::mem::take(&mut self.spare.borrow_mut().states)
    }

    fn reuse_states(&self, mut states: Encoded) {
        if states.buf.capacity() <= SPARE_BYTES {
            states.buf.clear();
            states.ranges.clear();
            self.spare.borrow_mut().states = states;
        }
    }

    /// Takes back what a worker wrote, now that the search has read it
    pub(crate) fn reuse(&self, mut out: Successors) {
        let mut spare = self.spare.borrow_mut();
        let bytes = spare.bytes + out.capacity();
        if bytes <= SPARE_BYTES {
            out.buf.clear();
            out.entries.clear();
            out.composed.0.clear();
            out.ahead.clear();
            spare.bytes = bytes;
            spare.successors.push(out);
        }
    }

    fn successors(&self) -> Successors {
        let mut spare = self.spare.borrow_mut();
        let out = spare.successors.pop().unwrap_or_default();
        spare.bytes -= out.capacity();
        out
    }

    /// Runs `job` on every worker, which leave it once they finish
    fn finish(&self, job: Job) -> R<Job> {
        let job = Arc::new(job);
        self.dispatch(Arc::clone(&job))?;
        Arc::into_inner(job).ok_or_else(|| Fault::Internal("a worker kept its job".into()))
    }

    pub(crate) fn expand_window(
        &self,
        parents: Encoded,
        depth: u64,
        judging: Judging,
    ) -> R<Vec<Option<ParentResult>>> {
        let waiting = || Mutex::new(Parent::Waiting(self.successors()));
        let results = parents.ranges.iter().map(|_| waiting()).collect();
        let Job::Expand(job) = self.finish(Job::Expand(ExpandJob {
            parents,
            depth,
            judging,
            cursor: AtomicUsize::new(0),
            earliest_stop: AtomicUsize::new(usize::MAX),
            results,
        }))?
        else {
            unreachable!();
        };
        self.reuse_states(job.parents);
        let result = |slot: Mutex<Parent>| match slot.into_inner().expect("result mutex") {
            Parent::Expanded(result) => Some(result),
            Parent::Waiting(out) => {
                self.reuse(out);
                None
            }
        };
        Ok(job.results.into_iter().map(result).collect())
    }

    pub(crate) fn check_invs(&self, states: Encoded, depth: u64) -> R<Vec<Option<InvResult>>> {
        let results = states.ranges.iter().map(|_| Mutex::new(None)).collect();
        let Job::CheckInvs(job) = self.finish(Job::CheckInvs(InvJob {
            states,
            depth,
            cursor: AtomicUsize::new(0),
            earliest_fail: AtomicUsize::new(usize::MAX),
            results,
        }))?
        else {
            unreachable!();
        };
        self.reuse_states(job.states);
        let result = |slot: Mutex<_>| slot.into_inner().expect("result mutex");
        Ok(job.results.into_iter().map(result).collect())
    }
}

impl ParPool {
    /// Walks `members` of Init's first choice on the workers: the states of each member they
    /// finished, from the first, decoded in Init's order, and what follows them
    pub(crate) fn init_window(
        &self,
        m: &Machine<'_>,
        prog: &Program,
        members: &[Value],
        check_invs: bool,
    ) -> R<Window> {
        let mut encoded = self.encoded();
        let mut unshared = false;
        for x in members {
            // a value a worker cannot hold as this thread does leaves its member to this one
            if !encodable(x) {
                unshared = true;
            } else {
                let range = encode_state(
                    &mut encoded.buf,
                    std::slice::from_ref(x),
                    self.base_atoms.len(),
                    &mut unshared,
                );
                encoded.ranges.push(range);
            }
            if unshared {
                self.reuse_states(encoded);
                return Ok(Window {
                    done: Vec::new(),
                    then: WindowEnd::HandBack,
                });
            }
            // the members left out wait for the next window
            if encoded.buf.len() > INIT_WINDOW_BYTES {
                break;
            }
        }
        let results = encoded.ranges.iter().map(|_| Mutex::new(None)).collect();
        let Job::Init(job) = self.finish(Job::Init(InitJob {
            members: encoded,
            check_invs,
            cursor: AtomicUsize::new(0),
            last: AtomicUsize::new(usize::MAX),
            bytes: AtomicUsize::new(0),
            results,
        }))?
        else {
            unreachable!();
        };
        self.reuse_states(job.members);
        let mut done = Vec::new();
        for slot in job.results {
            let (buf, states) = match slot.into_inner().expect("init result slot") {
                Some(InitMember::States { buf, states }) => (buf, states),
                Some(InitMember::GiveUp) => {
                    return Ok(Window {
                        done,
                        then: WindowEnd::HandBack,
                    });
                }
                // deferred or claimed by no worker, so it and every later member wait for the
                // next window
                Some(InitMember::Deferred) | None => break,
            };
            let mut decoded = Vec::with_capacity(states.len());
            for (range, invariants_hold) in states {
                let vars = decode_state(
                    &buf[range],
                    None,
                    prog.hir.vars.len(),
                    &self.base_atoms,
                    &prog.interner,
                    m.budget(),
                )?;
                decoded.push(FannedState {
                    vars: vars.iter().cloned().collect(),
                    invariants_hold,
                });
            }
            done.push(decoded);
        }
        Ok(Window {
            done,
            then: WindowEnd::Continue,
        })
    }
}

impl Drop for ParPool {
    fn drop(&mut self) {
        {
            let mut st = self.shared.mu.lock().unwrap_or_else(|e| e.into_inner());
            st.shutdown = true;
            self.shared.cv_workers.notify_all();
        }
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

// ---------------------------------------------------------------------------
// Worker main loop & job runners
// ---------------------------------------------------------------------------

fn worker_main(shared: Arc<Shared>, init: Arc<WorkerInit>) {
    let mut guard = PanicGuard {
        shared: &shared,
        armed: true,
    };
    // the worker's program shares the coordinator's frozen one, with an interner that starts
    // where the coordinator's stood and the coordinator's cfg constants
    let instance = Program::instance(Arc::clone(&init.program), &init.store);
    let prog = match instance {
        Ok(p) => p,
        Err(_) => {
            mark_init(&shared, true);
            guard.armed = false;
            return;
        }
    };
    let cutoff = Cutoff {
        deadline: Cell::new(init.deadline),
        cancel: init.limits.cancel.clone(),
    };
    let m = Machine::with_limits(
        &prog,
        // a worker reaches no host: the search it runs has no effect, and what IOUtils read
        // at startup comes to it with the coordinator's names
        init.denials.clone().worker_authority(),
        cutoff,
        init.limits.memory,
        WORKER_STACK,
    );
    let atoms: Vec<Atom> = init
        .store
        .names()
        .iter()
        .map(|n| prog.interner.atom(n))
        .collect();
    let base_ranked = atoms.len();

    if init.store.thaw(&m).is_err() {
        mark_init(&shared, true);
        guard.armed = false;
        return;
    }
    let Ok(Installed {
        checks: props,
        perms,
        reads,
    }) = init.handoff.plan.install(&m)
    else {
        mark_init(&shared, true);
        guard.armed = false;
        return;
    };
    m.scope_predicate_closures(&props);
    let carried = &init.handoff.carried;
    let reader = match (carried, reads) {
        (Carried::Settled(Some(plan)), Some((state, step))) => {
            Some(Reader::new(Arc::clone(plan), state, step))
        }
        (Carried::Settled(_) | Carried::Any, _) => None,
    };
    m.enter_stage(Stage::Search);
    let w = Worker {
        m: &m,
        prog: &prog,
        props: &props,
        perms: &perms,
        atoms: &atoms,
        base_ranked,
        carried,
        reader: reader.as_ref(),
    };
    mark_init(&shared, false);

    let mut local_epoch = 0u64;
    let mut idle = CompletedBatch::before_any();
    let mut buf = vec![None; prog.hir.vars.len()];

    loop {
        let job = {
            let mut st = shared.mu.lock().expect("pool mutex");
            while st.epoch == local_epoch && !st.shutdown {
                st = shared.cv_workers.wait(st).expect("pool mutex");
            }
            if st.shutdown {
                guard.armed = false;
                return;
            }
            local_epoch = st.epoch;
            st.job.clone()
        };

        if let Some(job) = job {
            let (took, done) = match job.as_ref() {
                Job::Expand(ej) => run_expand_job(w, &mut buf, ej, idle),
                Job::CheckInvs(ij) => run_inv_job(w, ij, idle),
                Job::Init(ij) => run_init_job(w, ij, idle),
            };
            idle = done;
            drop(job);
            let mut st = shared.mu.lock().expect("pool mutex");
            st.participants += usize::from(took);
            st.remaining = st.remaining.saturating_sub(1);
            if st.remaining == 0 {
                shared.cv_done.notify_one();
            }
        }
    }
}

fn mark_init(shared: &Shared, failed: bool) {
    let mut st = shared.mu.lock().expect("pool mutex");
    if failed {
        st.init_failed = true;
    }
    st.init_remaining = st.init_remaining.saturating_sub(1);
    if st.init_remaining == 0 {
        shared.cv_done.notify_one();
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
        Value::Rec(fs, _) => fs.iter().any(|(_, x)| value_holds_filter(x)),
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

fn fault_to_send(m: &Machine<'_>, f: Fault) -> SendFault {
    if let Some(why) = m.limits.memory.stopped() {
        return SendFault::Memory(why);
    }
    if m.expired() || m.past_deadline() {
        return SendFault::Limit;
    }
    match f {
        Fault::EffectRequired => SendFault::Unsupported(f.to_string()),
        Fault::Unsupported(w) => SendFault::Unsupported(w),
        Fault::MaybeEval(w) => SendFault::MaybeEval(w),
        other => SendFault::MaybeEval(format!("an evaluation error outside a state: {other}")),
    }
}

fn eval_invariants<'a>(
    m: &Machine<'a>,
    props: &ResolvedChecks<'a>,
    t: St<'_>,
    level: u64,
) -> R<Option<(Ordinal<Invariant>, Breach)>> {
    let _level = m.at_level(level);
    crate::check::first_invariant(m, props, t)
}

/// What one worker runs every job with
#[derive(Clone, Copy)]
struct Worker<'w, 'p> {
    m: &'w Machine<'p>,
    prog: &'p Program,
    props: &'w ResolvedChecks<'p>,
    perms: &'w Permutations,
    atoms: &'w [Atom],
    base_ranked: usize,
    carried: &'w Carried,
    reader: Option<&'w Reader<'p>>,
}

impl<'p> Worker<'_, 'p> {
    /// Opens the next batch, over what this worker keeps closures in between batches
    fn open(&self, done: CompletedBatch) -> (OpenBatch, R<()>) {
        let roots = ClosureRoots {
            states: &[],
            checks: self.props,
            temporal: self
                .reader
                .map_or(TemporalRoots::Unread, TemporalRoots::Reader),
        };
        self.m.open_batch(done, roots)
    }
}

/// Expands the parents of `job` this worker claims, a batch at a time. Whether it took any,
/// and the boundary its last batch left it at
fn run_expand_job(
    w: Worker<'_, '_>,
    buf: &mut Vec<Option<Value>>,
    job: &ExpandJob,
    mut done: CompletedBatch,
) -> (bool, CompletedBatch) {
    let mut took = false;
    let n = job.parents.ranges.len();
    let chunk = if n < 64 { 4 } else { 8 };
    loop {
        let start = job.cursor.fetch_add(chunk, Ordering::Relaxed);
        if start >= n {
            return (took, done);
        }
        let (batch, collected) = w.open(done);
        let ended = match collected {
            Ok(()) => expand_batch(w, buf, job, start..(start + chunk).min(n), &mut took),
            Err(f) => {
                took = true;
                let out = job.take_room(start);
                job.stop_at(start, ParentResult::stopped(out, fault_to_send(w.m, f)));
                true
            }
        };
        done = batch.complete();
        if ended {
            return (took, done);
        }
    }
}

/// Expands the parents `claimed`, and says whether the job ends there for this worker
fn expand_batch(
    w: Worker<'_, '_>,
    buf: &mut Vec<Option<Value>>,
    job: &ExpandJob,
    claimed: Range<usize>,
    took: &mut bool,
) -> bool {
    let Worker { m, prog, .. } = w;
    for idx in claimed {
        if idx > job.earliest_stop.load(Ordering::Relaxed) {
            return true;
        }
        if m.past_deadline() || m.limits.memory.stopped().is_some() {
            let fault = match m.limits.memory.stopped() {
                Some(why) => SendFault::Memory(why),
                None => SendFault::Limit,
            };
            job.stop_at(idx, ParentResult::stopped(job.take_room(idx), fault));
            return true;
        }
        *took = true;
        let pr = expand_one_parent(
            w,
            buf,
            &job.parents.buf[job.parents.ranges[idx].clone()],
            job.depth,
            job.judging,
            job.take_room(idx),
        );
        // Only update `earliest_stop` on unskippable stops (not on an un-deduplicated
        // `Kept` invariant failure, which may turn out to be a `Seen` duplicate whose
        // domain-form difference does not fail on the kept state).
        if pr.hand_back || pr.stops(prog, job.judging.checks()) {
            job.stop_at(idx, pr);
        } else {
            job.finish(idx, pr);
        }
    }
    false
}

fn expand_one_parent(
    w: Worker<'_, '_>,
    buf: &mut Vec<Option<Value>>,
    parent_wire: &[u8],
    depth: u64,
    judging: Judging,
    out: Successors,
) -> ParentResult {
    let Worker {
        m,
        prog,
        props,
        perms,
        atoms,
        base_ranked,
        carried,
        reader,
    } = w;
    let s = match decode_state(
        parent_wire,
        None,
        prog.hir.vars.len(),
        atoms,
        &prog.interner,
        m.budget(),
    ) {
        Ok(s) => s,
        Err(f) => {
            return ParentResult::stopped(out, fault_to_send(m, f));
        }
    };
    // Restore TLC's `Listed` marker on filters kept inside a state only when no VIEW is in
    // use. Under VIEW, if any state variable holds an unreduced `Origin::Filter`, fall back to
    // sequential execution so the per-filter `Listed` flag set by VIEW fingerprinting is exact.
    if prog.plan.view.is_some() && s.iter().any(value_holds_filter) {
        return ParentResult {
            out,
            count: 0,
            next_error: None,
            fault: None,
            hand_back: true,
        };
    }
    if prog.plan.view.is_none() {
        s.iter().for_each(value::fingerprinted);
    }

    let Successors {
        buf: mut wbuf,
        mut entries,
        mut composed,
        ahead,
    } = out;
    let (mut reading, unread) = match reader {
        Some(reader) => (Some(reader.read(m, &s, depth, ahead)), ReadAhead::default()),
        None => (None, ahead),
    };
    let mut count = 0u64;
    let composed_so_far = Cell::new(0);
    let mut fresh = false;
    let mut next_admit_bytes = 1usize << 20;
    let mut next_admit_entries = 4096usize;
    let _level = m.at_level(depth);

    let res = {
        let mut emit = |t: Succ<'_>, act: &crate::action::Act, known: &Known| -> R<bool> {
            count += 1;
            composed.note(entries.len(), composed_so_far.get());
            // Enforce memory gate and deadline on high-fanout parents before buffering grows.
            if wbuf.len() >= next_admit_bytes {
                m.limits.memory.admit(wbuf.len() as u64, || {
                    format!("buffering {} successors of a state", entries.len())
                })?;
                next_admit_bytes = wbuf.len().saturating_add(1 << 20);
            }
            if entries.len() >= next_admit_entries {
                m.limits.memory.admit(
                    (entries.len().saturating_mul(size_of::<SuccEntry>())) as u64,
                    || format!("buffering {} successors of a state", entries.len()),
                )?;
                if m.past_deadline() {
                    return Err(Fault::unsupported("evaluation passed the time limit"));
                }
                next_admit_entries = entries.len().saturating_add(4096);
            }
            let action = ActionId::of(act.split());
            let kept = match m.judge(Some(&s), t.st(), depth + 1, known, judging.checks()) {
                Ok(InModel::Kept) => true,
                Ok(InModel::Pruned) => false,
                Ok(InModel::NotBoolean(by, why)) => {
                    let vars = t
                        .iter()
                        .map(|v| {
                            let st = wbuf.len();
                            encode_value(&mut wbuf, v, base_ranked, &mut fresh);
                            Some(st..wbuf.len())
                        })
                        .collect();
                    entries.push(SuccEntry::ConstraintBroken {
                        action,
                        message: why,
                        cause: NextCause::ConstraintNotBoolean(by),
                        vars,
                    });
                    return Ok(false);
                }
                Err((by, f)) => {
                    let (message, cause) = CheckError::constraint(f, by)?;
                    let vars = t
                        .iter()
                        .map(|v| {
                            let st = wbuf.len();
                            encode_value(&mut wbuf, v, base_ranked, &mut fresh);
                            Some(st..wbuf.len())
                        })
                        .collect();
                    entries.push(SuccEntry::ConstraintBroken {
                        action,
                        message,
                        cause,
                        vars,
                    });
                    return Ok(false);
                }
            };

            let mut stop_now = false;
            if kept {
                let derived = fingerprint::state_key(m, prog, perms, State::Held(t), depth + 1)?;
                let hash = derived.hash(State::Held(t));
                let eff_st = match &derived.state {
                    Some(v) => St::Full(v),
                    None => t.st(),
                };
                let settled = match &derived.state {
                    Some(v) => carried.takes(v.iter()),
                    None => carried.takes(t.iter()),
                };
                if !settled {
                    fresh = true;
                    return Ok(false);
                }
                let inv_breach = match judging {
                    Judging::All => eval_invariants(m, props, eff_st, depth + 1)?,
                    Judging::KeptInvariantsLater | Judging::Temporal => None,
                };
                // Action properties run on every generated step (Seen or New), but an error
                // evaluating an action property must not discard an earlier `inv_breach` on a
                // newly discovered state, so store the `Result` and resolve order at commit.
                let act_prop = match judging.checks() {
                    Checks::All => m
                        .action_properties(props, &s, eff_st, depth)
                        .map_err(|f| fault_to_send(m, f)),
                    Checks::Temporal => Ok(None),
                };
                if !matches!(act_prop, Ok(None)) {
                    stop_now = true;
                }
                let state = match &derived.state {
                    Some(v) => encode_state(&mut wbuf, v, base_ranked, &mut fresh),
                    None => encode_succ_state(&mut wbuf, &s, t, base_ranked, &mut fresh),
                };
                if prog.plan.view.is_some() && t.iter().any(value_holds_filter) {
                    fresh = true;
                    return Ok(false);
                }
                let derived_key = derived
                    .key
                    .as_ref()
                    .map(|k| encode_key_with_refs(&mut wbuf, k, t, base_ranked, &mut fresh));
                let ahead = match &mut reading {
                    Some(reading) if !stop_now && inv_breach.is_none() => {
                        reading.step(hash, || match &derived.state {
                            Some(v) => v.clone(),
                            None => t.to_list(),
                        })
                    }
                    Some(_) | None => StepRow::default(),
                };
                entries.push(SuccEntry::Kept {
                    state,
                    derived_key,
                    hash,
                    action,
                    inv_breach,
                    act_prop,
                    ahead,
                });
            } else {
                let inv_breach = match judging.checks() {
                    Checks::All => eval_invariants(m, props, t.st(), depth + 1)?,
                    Checks::Temporal => None,
                };
                let act_prop = match judging.checks() {
                    Checks::All if inv_breach.is_none() => m
                        .action_properties(props, &s, t.st(), depth)
                        .map_err(|f| fault_to_send(m, f)),
                    Checks::All | Checks::Temporal => Ok(None),
                };
                if inv_breach.is_some() || !matches!(act_prop, Ok(None)) {
                    stop_now = true;
                }
                let state = if stop_now {
                    encode_succ_state(&mut wbuf, &s, t, base_ranked, &mut fresh)
                } else {
                    0..0
                };
                entries.push(SuccEntry::Pruned {
                    state,
                    action,
                    inv_breach,
                    act_prop,
                });
            }
            if prog.interner.ranked() > base_ranked {
                fresh = true;
                return Ok(false);
            }
            Ok(!stop_now)
        };
        let mut sink = Sink::new(&mut emit);
        enumerate_counting(m, &s, buf, &mut sink, &composed_so_far)
    };
    buf.iter_mut().for_each(|x| *x = None);

    fresh |= prog.interner.ranked() > base_ranked;
    let ahead = match reading {
        Some(reading) if res.is_ok() && !fresh => reading.finish(),
        Some(reading) => reading.abandon(),
        None => unread,
    };
    fresh |= prog.interner.ranked() > base_ranked;

    match res {
        Ok(extra) => {
            count += extra;
            ParentResult {
                out: Successors {
                    buf: wbuf,
                    entries,
                    composed,
                    ahead,
                },
                count,
                next_error: None,
                fault: None,
                hand_back: fresh,
            }
        }
        Err(f) => {
            count += f.extra_generated;
            if f.partial.is_some() {
                count += 1;
            }
            if f.fault.is_refusal() {
                return ParentResult {
                    out: Successors {
                        buf: wbuf,
                        entries,
                        composed,
                        ahead,
                    },
                    count,
                    next_error: None,
                    fault: Some(fault_to_send(m, f.fault)),
                    hand_back: fresh,
                };
            }
            let (message, cause) =
                CheckError::generation(f.fault, f.partial.is_some(), f.in_compose)
                    .expect("refusals returned above");
            let partial = f.partial.map(|p| {
                let vars = p.vars.iter().map(|v| {
                    v.as_ref().map(|v| {
                        let st = wbuf.len();
                        encode_value(&mut wbuf, v, base_ranked, &mut fresh);
                        st..wbuf.len()
                    })
                });
                (vars.collect(), ActionId::of(p.label.split))
            });
            ParentResult {
                out: Successors {
                    buf: wbuf,
                    entries,
                    composed,
                    ahead,
                },
                count,
                next_error: Some(SendBroken {
                    in_compose: f.in_compose,
                    action: f.split.map(ActionId::of),
                    message,
                    cause,
                    partial,
                }),
                fault: None,
                hand_back: fresh,
            }
        }
    }
}

/// The states one worker finds of the member of Init's first choice it is walking
#[derive(Default)]
struct MemberWalk {
    /// The member's place in the window
    at: usize,
    buf: Vec<u8>,
    states: Vec<(Range<usize>, bool)>,
    /// The bytes this member charged the window
    charged: usize,
    /// Why the walk stopped before the member's end, if it did
    left: Option<Left>,
}

/// Why a worker leaves a member of Init's first choice
#[derive(Clone, Copy)]
enum Left {
    GiveUp,
    Deferred,
}

/// The members of a window one worker claims, in order, as its one walk of Init asks for them
struct Claims<'j, 'm, 'p> {
    m: &'m Machine<'p>,
    prog: &'p Program,
    atoms: &'j [Atom],
    job: &'j InitJob,
    walk: &'j RefCell<MemberWalk>,
    took: bool,
    /// The member being walked
    at: Option<usize>,
}

impl Claims<'_, '_, '_> {
    /// Claims the next member, unless the window ends before it
    fn claim(&mut self) -> Option<usize> {
        let idx = self.job.cursor.fetch_add(1, Ordering::Relaxed);
        let within = idx < self.job.results.len() && idx <= self.job.last.load(Ordering::Relaxed);
        self.took |= within;
        self.at = within.then_some(idx);
        self.walk.borrow_mut().at = idx;
        self.at
    }

    /// Records what the member being walked came to, `whole` when its walk met no error
    fn settle(&mut self, whole: bool) {
        let Some(idx) = self.at.take() else {
            return;
        };
        let walk = self.walk.take();
        let fresh = self.prog.interner.ranked() > self.atoms.len();
        let left = if !whole || fresh {
            Some(Left::GiveUp)
        } else {
            walk.left
        };
        let result = match left {
            None => InitMember::States {
                buf: walk.buf,
                states: walk.states,
            },
            Some(left) => {
                // the states this worker drops leave the window's budget to the others
                self.job.bytes.fetch_sub(walk.charged, Ordering::Relaxed);
                self.job.last.fetch_min(idx, Ordering::Relaxed);
                match left {
                    Left::GiveUp => InitMember::GiveUp,
                    Left::Deferred => InitMember::Deferred,
                }
            }
        };
        *self.job.results[idx].lock().expect("init result slot") = Some(result);
    }
}

impl crate::action::MemberFeed for Claims<'_, '_, '_> {
    fn next(&mut self) -> R<Option<Value>> {
        self.settle(true);
        let Some(idx) = self.claim() else {
            return Ok(None);
        };
        let wire = &self.job.members.buf[self.job.members.ranges[idx].clone()];
        let member = decode_state(
            wire,
            None,
            1,
            self.atoms,
            &self.prog.interner,
            self.m.budget(),
        )?;
        Ok(member.first().cloned())
    }
}

/// Walks Init once as the coordinator's walk would, giving its first choice each member of
/// the window this worker claims and keeping the initial states each one gives
fn run_init_job(w: Worker<'_, '_>, job: &InitJob, done: CompletedBatch) -> (bool, CompletedBatch) {
    let Worker { m, prog, atoms, .. } = w;
    // the walk holds the members it claims on its stack, so the whole job is one batch
    let (batch, collected) = w.open(done);
    let walk = RefCell::new(MemberWalk::default());
    let mut claims = Claims {
        m,
        prog,
        atoms,
        job,
        walk: &walk,
        took: false,
        at: None,
    };
    let init = prog.plan.init.as_ref().filter(|_| collected.is_ok());
    let walked = init.is_some_and(|init| {
        let mut next = vec![None; prog.hir.vars.len()];
        let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
            let mut walk = walk.borrow_mut();
            let left = keep_init_state(w, job, &mut walk, t);
            walk.left = left;
            Ok(left.is_none())
        };
        let mut sink = Sink::new(&mut emit);
        let fork = Some(crate::action::Fork::Take(&mut claims));
        crate::action::enumerate_init(m, init, &mut next, &mut sink, fork).is_ok()
    });
    // a walk that failed before the choice found none of the states of the member it would
    // have taken first
    if !walked && claims.at.is_none() {
        claims.claim();
    }
    claims.settle(walked);
    (claims.took, batch.complete())
}

/// Keeps `t`, an initial state of the member `walk` is at, or says why the walk leaves the
/// member there
fn keep_init_state(
    w: Worker<'_, '_>,
    job: &InitJob,
    walk: &mut MemberWalk,
    t: Succ<'_>,
) -> Option<Left> {
    let Worker {
        m,
        prog,
        props,
        base_ranked,
        carried,
        ..
    } = w;
    // an earlier member's failure or deferral leaves this one to a later window, if any
    if walk.at > job.last.load(Ordering::Relaxed) {
        return Some(Left::Deferred);
    }
    let vals: Vec<Value> = t.iter().cloned().collect();
    // fingerprinting a state marks the filters it lists, and lazy/opaque state values
    // are normalized at fingerprint time on the coordinator
    if !vals.iter().all(encodable) || !carried.takes(&vals) {
        return Some(Left::GiveUp);
    }
    let mut fresh = false;
    let range = encode_state(&mut walk.buf, &vals, base_ranked, &mut fresh);
    let invariants_hold =
        job.check_invs && matches!(eval_invariants(m, props, St::Full(&vals), 1), Ok(None));
    // a value the coordinator has not interned has no rank it shares with this worker;
    // a state an invariant may fail on ends the walk here, and the coordinator walks
    // the member again itself, meeting the failure in the one-worker walk's order with
    // whatever the check then does, while the members after it stop at once
    if fresh
        || prog.interner.ranked() > base_ranked
        || walk.buf.len() > INIT_MEMBER_BYTES
        || (job.check_invs && !invariants_hold)
    {
        return Some(Left::GiveUp);
    }
    let len = range.len();
    walk.charged += len;
    let held = job.bytes.fetch_add(len, Ordering::Relaxed) + len;
    if walk.at > 0 && held > INIT_WINDOW_BYTES {
        return Some(Left::Deferred);
    }
    walk.states.push((range, invariants_hold));
    None
}

/// Whether a worker can hold `v` exactly as this thread does: it has no filter fingerprinting
/// marks, no handle bound to one machine, and nothing fingerprinting normalizes
fn encodable(v: &Value) -> bool {
    !value_holds_filter(v) && !v.has_opaque_lazy() && !v.needs_fingerprint_norm()
}

/// Checks the invariants on the states of `job` this worker claims, a batch at a time
fn run_inv_job(
    w: Worker<'_, '_>,
    job: &InvJob,
    mut done: CompletedBatch,
) -> (bool, CompletedBatch) {
    let mut took = false;
    let n = job.states.ranges.len();
    let chunk = if n < 64 { 8 } else { 16 };
    loop {
        let start = job.cursor.fetch_add(chunk, Ordering::Relaxed);
        if start >= n {
            return (took, done);
        }
        let (batch, collected) = w.open(done);
        let ended = match collected {
            Ok(()) => judge_batch(w, job, start..(start + chunk).min(n), &mut took),
            Err(f) => {
                took = true;
                job.fail_at(start, InvResult::Fault(fault_to_send(w.m, f)));
                true
            }
        };
        done = batch.complete();
        if ended {
            return (took, done);
        }
    }
}

/// Checks the invariants on the states `claimed`, and says whether the job ends there for this
/// worker
fn judge_batch(w: Worker<'_, '_>, job: &InvJob, claimed: Range<usize>, took: &mut bool) -> bool {
    for idx in claimed {
        if idx > job.earliest_fail.load(Ordering::Relaxed) {
            return true;
        }
        *took = true;
        match judge_state(
            w,
            &job.states.buf[job.states.ranges[idx].clone()],
            job.depth,
        ) {
            passed @ InvResult::Ok(None) => job.finish(idx, passed),
            failed @ (InvResult::Ok(Some(_)) | InvResult::InternedFresh | InvResult::Fault(_)) => {
                job.fail_at(idx, failed);
            }
        }
    }
    false
}

/// The invariants on the state `wire` holds, at depth `depth`
fn judge_state(w: Worker<'_, '_>, wire: &[u8], depth: u64) -> InvResult {
    let Worker { m, prog, .. } = w;
    let vars = prog.hir.vars.len();
    let s = match decode_state(wire, None, vars, w.atoms, &prog.interner, m.budget()) {
        Ok(s) => s,
        Err(f) => return InvResult::Fault(fault_to_send(m, f)),
    };
    if prog.plan.view.is_none() {
        s.iter().for_each(value::fingerprinted);
    }
    let judged = eval_invariants(m, w.props, St::Full(&s), depth);
    if prog.interner.ranked() > w.base_ranked {
        return InvResult::InternedFresh;
    }
    match judged {
        Ok(breach) => InvResult::Ok(breach),
        Err(f) => InvResult::Fault(fault_to_send(m, f)),
    }
}

fn finish_init(shared: &Shared, handles: Vec<JoinHandle<()>>) -> Option<Vec<JoinHandle<()>>> {
    let mut st = shared.mu.lock().expect("pool mutex");
    while st.init_remaining > 0 {
        st = shared.cv_done.wait(st).expect("pool mutex");
    }
    let failed = st.init_failed;
    if failed {
        st.shutdown = true;
        shared.cv_workers.notify_all();
    }
    drop(st);
    if failed {
        for h in handles {
            let _ = h.join();
        }
        return None;
    }
    Some(handles)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::TlcError;
    use crate::value::visit_lazy_values;
    use std::sync::atomic::AtomicBool;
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

    #[test]
    fn workers_keep_the_coordinators_invariant_indices() {
        use crate::load::{LoadMode, Options, load};
        use crate::startup::{Begun, StartupMode, run_startup};

        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("M.tla");
        let cfg = spec.with_extension("cfg");
        std::fs::write(
            &spec,
            r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Positive == \A n \in 1..5 : n > 0
Bound == x < 2
Ordered == 1 < 2
Zero == x = 0
====",
        )
        .unwrap();
        std::fs::write(
            &cfg,
            "INIT Init NEXT Next INVARIANT Positive Bound Ordered Zero",
        )
        .unwrap();
        let opts = Options {
            workers: 4,
            ..Options::default()
        };
        let prog = load(&spec, &cfg, &opts, LoadMode::Bfs).unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Cutoff::default(),
            Default::default(),
            crate::eval::stack_for(None),
        );
        let Begun::Searching(started) =
            run_startup(&m, StartupMode::Search, &mut Vec::new()).unwrap()
        else {
            panic!("expected a search");
        };
        assert!(!matches!(
            prog.plan.invariants[0].1.kind,
            warpspec_sema::hir::ExprKind::Call(..)
        ));
        assert_eq!(
            started
                .props
                .invariants
                .iter()
                .map(|inv| inv.name.as_str())
                .collect::<Vec<_>>(),
            ["Bound", "Zero"]
        );
        let pool = ParPool::new(
            &m,
            &prog,
            Handoff::of(&m, &started.props, &started.perms, None).unwrap(),
            &Limits::default(),
            None,
        )
        .unwrap();
        assert_eq!(pool.handles.len(), 4);
        let mut states = pool.encoded();
        for i in [0, 1] {
            states.ranges.push(encode_state(
                &mut states.buf,
                &[Value::Int(i)],
                pool.base_ranked,
                &mut false,
            ));
        }
        let results = pool.check_invs(states, 2).unwrap();
        let [
            Some(InvResult::Ok(None)),
            Some(InvResult::Ok(Some((failed, Breach::False)))),
        ] = results.as_slice()
        else {
            panic!("{results:?}");
        };
        assert_eq!(started.props.invariants[*failed].name, "Zero");
        assert_eq!(failed.number(), 1);
    }

    #[test]
    fn init_workers_keep_the_initial_state_level_for_enabled() {
        use crate::load::{LoadMode, Options, load};
        use crate::startup::{Begun, StartupMode, run_startup};

        let dir = std::env::temp_dir().join(format!("warpspec_init_level_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (spec, cfg) = (dir.join("M.tla"), dir.join("M.cfg"));
        std::fs::write(
            &spec,
            r#"---- MODULE M ----
EXTENDS TLC, Integers
VARIABLE x
Init == x \in 0..2 /\ ENABLED (TLCGet("level") = 1 /\ x' = x)
Next == UNCHANGED x
===="#,
        )
        .unwrap();
        std::fs::write(&cfg, "INIT Init NEXT Next").unwrap();
        let opts = Options {
            workers: 4,
            ..Options::default()
        };
        let prog = load(&spec, &cfg, &opts, LoadMode::Bfs).unwrap();
        std::fs::remove_dir_all(dir).unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Cutoff::default(),
            Default::default(),
            crate::eval::stack_for(None),
        );
        let Begun::Searching(started) =
            run_startup(&m, StartupMode::Search, &mut Vec::new()).unwrap()
        else {
            panic!("expected a search");
        };
        let pool = ParPool::new(
            &m,
            &prog,
            Handoff::of(&m, &started.props, &started.perms, None).unwrap(),
            &Limits::default(),
            None,
        )
        .unwrap();
        assert_eq!(pool.handles.len(), 4);
        // send the choice directly to Claims::next so the serial prefix cannot finish it
        let members = [0, 1, 2].map(Value::Int);
        let window = pool.init_window(&m, &prog, &members, false).unwrap();
        assert_eq!(window.then, WindowEnd::Continue);
        assert_eq!(window.done.len(), members.len());
        for (states, member) in window.done.iter().zip(members) {
            assert_eq!(states.len(), 1);
            assert!(matches!(states[0].vars.as_slice(), [x] if x.identical(&member)));
        }
    }

    #[test]
    fn the_pool_starts_under_every_symmetry_startup_accepts() {
        use crate::load::{LoadMode, Options, load};
        use crate::startup::{Begun, StartupMode, run_startup};

        let dir =
            std::env::temp_dir().join(format!("warpspec_pool_symmetry_{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a spec directory");
        let (spec, cfg) = (dir.join("M.tla"), dir.join("M.cfg"));
        for (sy, extra, group) in [
            ("Permutations({a})", "", 0),
            (r"{[i \in {a} |-> 1]}", "", 0),
            (r"{f \in Permutations({1}) : FALSE}", "", 0),
            ("Permutations({a, b})", "", 1),
            ("Permutations({a})", "Sy <- Pair", 1),
        ] {
            std::fs::write(
                &spec,
                format!(
                    "---- MODULE M ----\nEXTENDS TLC\nCONSTANTS a, b\nVARIABLE x\n\
                     Pair == Permutations({{a, b}})\nSy == {sy}\nInit == x = a\n\
                     Next == UNCHANGED x\n====\n"
                ),
            )
            .expect("write the spec");
            std::fs::write(
                &cfg,
                format!("INIT Init NEXT Next SYMMETRY Sy CONSTANTS a = a b = b {extra}"),
            )
            .expect("write the cfg");
            let opts = Options {
                workers: 2,
                ..Options::default()
            };
            let prog = load(&spec, &cfg, &opts, LoadMode::Bfs).expect("load the spec");
            let m = Machine::with_limits(
                &prog,
                crate::capability::grant(crate::capability::Recorded::default()),
                Cutoff::default(),
                Default::default(),
                crate::eval::stack_for(None),
            );
            let Begun::Searching(started) =
                run_startup(&m, StartupMode::Search, &mut Vec::new()).expect("startup")
            else {
                panic!("{sy} {extra}: expected a search");
            };
            assert_eq!(started.perms.moves().count(), group, "{sy} {extra}");
            let pool = ParPool::new(
                &m,
                &prog,
                Handoff::of(&m, &started.props, &started.perms, None).unwrap(),
                &Limits::default(),
                None,
            );
            assert_eq!(pool.map(|p| p.handles.len()), Some(2), "{sy} {extra}");
        }
        std::fs::remove_dir_all(&dir).expect("remove the spec directory");
    }

    /// A worker that panics as it starts fails the pool, which joins every peer first
    #[test]
    fn finish_init_joins_peers_when_a_worker_panics() {
        let shared = Arc::new(Shared {
            mu: Mutex::new(PoolState {
                epoch: 0,
                shutdown: false,
                worker_panicked: false,
                job: None,
                remaining: 0,
                participants: 0,
                init_failed: false,
                init_remaining: 2,
            }),
            cv_workers: Condvar::new(),
            cv_done: Condvar::new(),
        });

        let peer_done = Arc::new(AtomicBool::new(false));
        let peer_started = Arc::new(std::sync::Barrier::new(2));

        let shared_panic = Arc::clone(&shared);
        let barrier_panic = Arc::clone(&peer_started);
        let h_panic = std::thread::spawn(move || {
            let _guard = PanicGuard {
                shared: &shared_panic,
                armed: true,
            };
            barrier_panic.wait();
            panic!("simulated worker init panic");
        });

        let shared_peer = Arc::clone(&shared);
        let barrier_peer = Arc::clone(&peer_started);
        let done = Arc::clone(&peer_done);
        let h_peer = std::thread::spawn(move || {
            barrier_peer.wait();
            // Wait until the panicking worker's PanicGuard has woken finish_init.
            {
                let mut st = shared_peer.mu.lock().expect("pool mutex");
                while !st.init_failed {
                    st = shared_peer.cv_workers.wait(st).expect("pool mutex");
                }
            }
            // a pool that returned before joining would miss this
            std::thread::sleep(Duration::from_millis(30));
            done.store(true, Ordering::SeqCst);
            mark_init(&shared_peer, false);
        });

        let out = finish_init(&shared, vec![h_panic, h_peer]);
        assert!(out.is_none(), "init must fail when a worker panics");
        assert!(
            peer_done.load(Ordering::SeqCst),
            "the pool returned before its peer worker finished"
        );
    }

    #[test]
    fn deferred_arithmetic_keeps_its_operation_across_workers() {
        let budget = Budget::TLC32_TEST;
        for op in [
            ArithmeticFault::DivisionByZero,
            ArithmeticFault::InvalidModulo,
            ArithmeticFault::InvalidPower,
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
    fn wire_preserves_symbolic_sets_and_union_listing() {
        for known in [false, true] {
            let permutations = LazySet::new(Lazy::Perms(Value::Lazy(Lazy::Any.into())));
            if known {
                permutations.permutation_listing().unwrap().set();
            }
            let v = Value::Lazy(LazySet::union(Value::Lazy(permutations), Listed::of(known)));
            let mut buf = Vec::new();
            let mut fresh = false;
            encode_value(&mut buf, &v, 0, &mut fresh);
            assert!(!fresh);
            let decoded =
                decode_value(&buf, &[], &Interner::default(), Budget::TLC32_TEST).unwrap();
            assert_eq!(decoded, v);
            let Value::Lazy(l) = decoded else { panic!() };
            assert_eq!(l.union_listing().unwrap().known(), known);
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
