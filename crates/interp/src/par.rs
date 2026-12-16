//! Multi-threaded level-synchronous parallel BFS workers for `warpspec-interp`.
//!
//! Because `warpspec-value` (`List`, `Value`, `Lazy`, `Gate`) and `warpspec-sema` (`Interner`,
//! `Atom`) use single-threaded `Rc`/`Cell`/`RefCell`, each worker thread owns an isolated
//! `Program`, `Machine`, `Interner` (seeded with the coordinator's exact post-startup atom
//! rank order), symmetry permutations, and liveness `Plan`.
//!
//! States and derived keys cross thread boundaries in flat contiguous byte buffers (`WireBuf`)
//! with a 1-byte `TAG_SAME_AS_PARENT` shortcut for unchanged variables and zero-allocation
//! direct comparison (`wire_eq_state` / `wire_eq_value`) against coordinator `Value`s during
//! deduplication. Unchanged variables preserve coordinator `Pool` `Rc` sharing, seen duplicates
//! are never deserialized, and work is dispatched in bounded windows (`WINDOW`) so peak RSS
//! stays near single-thread levels while scaling cleanly across CPU cores.

use std::cell::Cell;
use std::collections::HashMap;
use std::ops::Range;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};
use warpspec_value::{ArithmeticFault, RecordForm};

use crate::action::{
    FannedState, Label, LabelArgs, Sink, Succ, Window, WindowEnd, enumerate_named,
};
use crate::check::{
    Limits, NextCause, Pruner, Raised, check_view_symmetry_order, min_orbit, permutations_of,
};
use crate::early::{self, Decided, Known};
use crate::error::{DeferredFault, Fault, R};
use crate::eval::{Ctx, Machine, St, Stage};
use crate::list::List;
use crate::live::{Plan, Recorder};
use crate::load::{Program, WorkerSnapshot, load_for_worker};
use crate::value::{
    self, Atom, Budget, Cutoff, Dom, Interner, Items, Lazy, LazySet, Listed, Origin, Value, Walk,
    visit_lazy_values,
};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind};

/// Minimum number of parents on a BFS level before spawning the parallel worker pool.
pub(crate) const PAR_THRESHOLD: usize = 32;

/// Number of parent states dispatched per parallel window (flat wire buffers keep 1024
/// states to a few hundred KiB while amortizing barrier synchronization across workers).
pub(crate) const WINDOW: usize = 1024;

/// Stack size per worker thread (32 MiB; virtual pages cost no RSS until touched).
const WORKER_STACK: usize = 32 << 20;

/// Whether `prog` and `limits` are eligible for multi-threaded parallel BFS.
pub(crate) fn can_parallelize(prog: &Program, limits: &Limits, has_live: bool) -> bool {
    if prog.workers <= 1
        || prog.possible
        || prog.worker_snapshot.is_none()
        || prog.uses_trace
        || prog.uses_pick_successor
    {
        return false;
    }
    if has_live && (prog.plan.view.is_some() || prog.live_runtime) {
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
    !search_uses_impure(prog)
}

/// Whether any invariant expression reaches `TLCGet("level")`.
pub(crate) fn inv_uses_level(prog: &Program) -> bool {
    let op_hit = ops_reaching_pred(prog.hir.ops.defs(), &|e| {
        matches!(&e.kind, ExprKind::Builtin(BuiltinId::TlcGet, _))
    });
    prog.plan
        .invariants
        .iter()
        .map(|(_, e)| e)
        .chain(
            prog.prop_parts
                .iter()
                .filter(|p| {
                    matches!(
                        p,
                        crate::load::PropPart::Always { .. } | crate::load::PropPart::Opaque { .. }
                    )
                })
                .map(crate::load::PropPart::expr),
        )
        .any(|e| {
            expr_reaches_pred(e, &op_hit, &|e| {
                matches!(&e.kind, ExprKind::Builtin(BuiltinId::TlcGet, _))
            })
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

fn search_uses_impure(prog: &Program) -> bool {
    let pred = |e: &Expr| is_impure_expr(prog, e);
    let op_hit = ops_reaching_pred(prog.hir.ops.defs(), &pred);
    let check_expr = |e: &Expr| expr_reaches_pred(e, &op_hit, &pred);
    prog.plan.init.iter().any(check_expr)
        || check_expr(&prog.plan.next)
        || prog.plan.invariants.iter().any(|(_, e)| check_expr(e))
        || prog.prop_parts.iter().any(|p| check_expr(p.expr()))
        || prog.plan.constraints.iter().any(check_expr)
        || prog.plan.action_constraints.iter().any(check_expr)
        || prog.plan.view.iter().any(check_expr)
        || prog.plan.symmetry.iter().any(check_expr)
        || prog.plan.fairness.iter().any(check_expr)
}

fn ops_reaching_pred(
    ops: &[warpspec_sema::hir::OpDef],
    pred: &impl Fn(&Expr) -> bool,
) -> Vec<bool> {
    let mut hit = vec![false; ops.len()];
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            if !hit[i] && expr_reaches_pred(&op.body, &hit, pred) {
                hit[i] = true;
                changed = true;
            }
        }
        if !changed {
            return hit;
        }
    }
}

fn expr_reaches_pred(e: &Expr, op_hit: &[bool], pred: &impl Fn(&Expr) -> bool) -> bool {
    if pred(e) {
        return true;
    }
    match &e.kind {
        ExprKind::Call(id, _) | ExprKind::OpRef(id) if op_hit[id.index()] => return true,
        _ => {}
    }
    let mut found = false;
    e.each_child(&mut |c| {
        if !found && expr_reaches_pred(c, op_hit, pred) {
            found = true;
        }
    });
    found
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
const TAG_SEQ: u8 = 9; // u8 dom + u32 len + values
const TAG_REC: u8 = 10; // u32 len + (atom_tag + rank/str, value)
const TAG_FUN: u8 = 11; // u8 dom + u32 len + (k, v)
const TAG_INTERVAL: u8 = 12; // i64 lo + i64 hi
const TAG_HELD: u8 = 13; // u32 len + values + held value
const TAG_LAZY_OTHER: u8 = 14; // subtag + payload
const TAG_SAME_AS_PARENT: u8 = 15; // top-level variable slot identical to parent
const TAG_VAR_REF: u8 = 16; // u8 var index referencing the successor state's own variable (e.g. VIEW)
const TAG_STRING_FUNCTION: u8 = 17;
const TAG_UNBUILT_STRING_FUNCTION: u8 = 18;
const TAG_ORDERED_RECORD: u8 = 19;
const TAG_ORDERED_FUNCTION: u8 = 20;

fn record_tag(v: &Value, form: RecordForm) -> u8 {
    match form {
        RecordForm::Record if v.insertion_order().is_some() => TAG_ORDERED_RECORD,
        RecordForm::Function if v.unbuilt() => TAG_UNBUILT_STRING_FUNCTION,
        RecordForm::Record => TAG_REC,
        RecordForm::Function => TAG_STRING_FUNCTION,
    }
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

const DEFERRED_EVAL: u8 = 0;
const DEFERRED_SOURCED: u8 = 1;
const DEFERRED_MODULE: u8 = 2;
const DEFERRED_OVERFLOW: u8 = 3;
const DEFERRED_ASSERT: u8 = 4;
const DEFERRED_UNDEFINED: u8 = 5;
const DEFERRED_DIVISION_BY_ZERO: u8 = 6;
const DEFERRED_POWER: u8 = 7;
const DEFERRED_MODULO: u8 = 8;
const DEFERRED_METHOD: u8 = 9;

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
        Value::Seq(xs, _) if let Some(slots) = v.insertion_order() => {
            buf.push(TAG_ORDERED_FUNCTION);
            write_u32(buf, u32::try_from(xs.len()).expect("bounded function"));
            for &i in slots {
                encode_value(buf, &Value::Int(i as i64 + 1), base_ranked, fresh);
                encode_value(buf, &xs[i], base_ranked, fresh);
            }
        }
        Value::Seq(xs, dom) => {
            buf.push(TAG_SEQ);
            buf.push(dom_to_u8(*dom));
            write_u32(buf, xs.len() as u32);
            for x in xs.iter() {
                encode_value(buf, x, base_ranked, fresh);
            }
        }
        Value::Rec(fs, RecordForm::Function) if let Some(slots) = v.insertion_order() => {
            buf.push(TAG_ORDERED_FUNCTION);
            write_u32(buf, u32::try_from(fs.len()).expect("bounded function"));
            for &i in slots {
                encode_value(buf, &Value::Str(fs[i].0.clone()), base_ranked, fresh);
                encode_value(buf, &fs[i].1, base_ranked, fresh);
            }
        }
        Value::Rec(fs, form) => {
            buf.push(record_tag(v, *form));
            write_u32(buf, fs.len() as u32);
            for (k, x) in fs.snapshot_iter() {
                write_atom(buf, k, base_ranked, fresh);
                encode_value(buf, x, base_ranked, fresh);
            }
        }
        Value::Fun(kv, _) if v.normalization() == warpspec_value::Normalization::Insertion => {
            buf.push(TAG_ORDERED_FUNCTION);
            write_u32(buf, u32::try_from(kv.len()).expect("bounded function"));
            for (k, x) in kv.snapshot_iter() {
                encode_value(buf, k, base_ranked, fresh);
                encode_value(buf, x, base_ranked, fresh);
            }
        }
        Value::Fun(kv, dom) => {
            buf.push(TAG_FUN);
            buf.push(dom_to_u8(*dom));
            write_u32(buf, kv.len() as u32);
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
                        let (tag, msg) = match err {
                            DeferredFault::Eval(m) => (DEFERRED_EVAL, m.as_str()),
                            DeferredFault::Method(m) => (DEFERRED_METHOD, m.as_str()),
                            DeferredFault::Sourced(m) => (DEFERRED_SOURCED, m.as_str()),
                            DeferredFault::Undefined(m) => (DEFERRED_UNDEFINED, m.as_str()),
                            DeferredFault::Module(m) => (DEFERRED_MODULE, m.as_str()),
                            DeferredFault::Arithmetic(op, m) => (
                                match op {
                                    ArithmeticFault::DivisionByZero => DEFERRED_DIVISION_BY_ZERO,
                                    ArithmeticFault::InvalidPower => DEFERRED_POWER,
                                    ArithmeticFault::InvalidModulo => DEFERRED_MODULO,
                                },
                                m.as_str(),
                            ),
                            DeferredFault::Overflow(m) => (DEFERRED_OVERFLOW, m.as_str()),
                            DeferredFault::Assert(m) => (DEFERRED_ASSERT, m.as_str()),
                        };
                        buf.push(tag);
                        write_u32(buf, msg.len() as u32);
                        buf.extend_from_slice(msg.as_bytes());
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
    if k.insertion_order().is_some() {
        encode_value(buf, k, base_ranked, fresh);
        return start..buf.len();
    }
    if let Value::Seq(xs, dom) = k
        && xs.iter().any(|x| find_var_ref(x, succ).is_some())
    {
        buf.push(TAG_SEQ);
        buf.push(dom_to_u8(*dom));
        write_u32(buf, xs.len() as u32);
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
        buf.push(record_tag(k, *form));
        write_u32(buf, fs.len() as u32);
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
                let mut out = budget.vec(len)?;
                for _ in 0..len {
                    out.push(self.value_with_refs(atoms, interner, budget, succ_vars, intern)?);
                }
                intern(Value::Seq(budget.items(out)?, dom))?
            }
            tag @ (TAG_REC
            | TAG_STRING_FUNCTION
            | TAG_UNBUILT_STRING_FUNCTION
            | TAG_ORDERED_RECORD) => {
                let len = self.u32() as usize;
                let mut out = budget.vec(len)?;
                for _ in 0..len {
                    let k = self.atom(atoms, interner);
                    let v = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                    out.push((k, v));
                }
                match tag {
                    TAG_ORDERED_RECORD => Value::insertion_record(out, budget)?,
                    TAG_UNBUILT_STRING_FUNCTION => intern(value::fun_sorted(
                        budget.collect(out.into_iter().map(|(k, v)| (Value::Str(k), v)))?,
                        Dom::Unbuilt,
                        budget,
                    )?)?,
                    TAG_REC => intern(Value::Rec(budget.items(out)?, RecordForm::Record))?,
                    _ => intern(Value::Rec(budget.items(out)?, RecordForm::Function))?,
                }
            }
            tag @ (TAG_FUN | TAG_ORDERED_FUNCTION) => {
                let dom = (tag == TAG_FUN).then(|| u8_to_dom(self.u8()));
                let len = self.u32() as usize;
                let mut out = budget.vec(len)?;
                for _ in 0..len {
                    let k = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                    let v = self.value_with_refs(atoms, interner, budget, succ_vars, intern)?;
                    out.push((k, v));
                }
                match dom {
                    Some(dom) => intern(value::fun_sorted(out, dom, budget)?)?,
                    None => Value::insertion_function(out, budget)?,
                }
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
                        let tag = self.u8();
                        let msg = self.str_bytes().to_string();
                        let err = match tag {
                            DEFERRED_EVAL => DeferredFault::Eval(msg),
                            DEFERRED_METHOD => DeferredFault::Method(msg),
                            DEFERRED_SOURCED => DeferredFault::Sourced(msg),
                            DEFERRED_UNDEFINED => DeferredFault::Undefined(msg),
                            DEFERRED_MODULE => DeferredFault::Module(msg),
                            DEFERRED_DIVISION_BY_ZERO => {
                                DeferredFault::Arithmetic(ArithmeticFault::DivisionByZero, msg)
                            }
                            DEFERRED_POWER => {
                                DeferredFault::Arithmetic(ArithmeticFault::InvalidPower, msg)
                            }
                            DEFERRED_MODULO => {
                                DeferredFault::Arithmetic(ArithmeticFault::InvalidModulo, msg)
                            }
                            DEFERRED_OVERFLOW => DeferredFault::Overflow(msg),
                            _ => DeferredFault::Assert(msg),
                        };
                        Lazy::FailedFilter(base, budget.items(passed)?, err)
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
        exact_dom: bool,
    ) -> Option<bool> {
        let tag = self.u8();
        if matches!(tag, TAG_ORDERED_FUNCTION | TAG_ORDERED_RECORD)
            || (exact_dom && v.normalization() == warpspec_value::Normalization::Insertion)
        {
            return None;
        }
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
                    Some(if exact_dom {
                        parent[idx].identical(v)
                    } else {
                        parent[idx] == *v
                    })
                } else {
                    sr.eq_value_with_refs(v, None, exact_dom)
                }
            }
            (TAG_SET, Value::Set(xs)) => {
                let len = self.u32() as usize;
                if len != xs.len() {
                    return Some(false);
                }
                for x in xs.iter() {
                    if !self.eq_value_with_refs(x, succ_wire, exact_dom)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            // empty records and sequences share a state key, but have distinct runtime classes
            (TAG_SEQ, Value::Rec(fs, _)) if !exact_dom && fs.is_empty() => {
                self.u8();
                Some(self.u32() == 0)
            }
            (TAG_REC | TAG_STRING_FUNCTION | TAG_UNBUILT_STRING_FUNCTION, Value::Seq(xs, _))
                if !exact_dom && xs.is_empty() =>
            {
                Some(self.u32() == 0)
            }
            (TAG_SEQ, Value::Seq(xs, dom)) => {
                let wdom = u8_to_dom(self.u8());
                let len = self.u32() as usize;
                if len != xs.len() || (exact_dom && wdom != *dom) {
                    return Some(false);
                }
                for x in xs.iter() {
                    if !self.eq_value_with_refs(x, succ_wire, exact_dom)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (TAG_REC | TAG_STRING_FUNCTION | TAG_UNBUILT_STRING_FUNCTION, Value::Rec(fs, form)) => {
                if exact_dom && tag != record_tag(v, *form) {
                    return Some(false);
                }
                let len = self.u32() as usize;
                if len != fs.len() {
                    return Some(false);
                }
                for (k, x) in fs.iter() {
                    let eq_k = if self.u8() == 0 {
                        k.rank() == self.u32() as usize
                    } else {
                        k.as_str() == self.str_bytes()
                    };
                    if !eq_k || !self.eq_value_with_refs(x, succ_wire, exact_dom)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (TAG_FUN, Value::Fun(kv, dom)) => {
                let wdom = u8_to_dom(self.u8());
                let len = self.u32() as usize;
                if len != kv.len() || (exact_dom && wdom != *dom) {
                    return Some(false);
                }
                for (k, x) in kv.iter() {
                    if !self.eq_value_with_refs(k, succ_wire, exact_dom)?
                        || !self.eq_value_with_refs(x, succ_wire, exact_dom)?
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
                    if exact_dom {
                        Some(wlo == *lo && whi == *hi)
                    } else {
                        // All empty intervals (lo > hi) are equal in TLC and share the same hash.
                        Some((wlo > whi && *lo > *hi) || (wlo == *lo && whi == *hi))
                    }
                }
                _ => None,
            },
            // the same graph can be encoded as a record or a string-keyed function
            (TAG_REC | TAG_STRING_FUNCTION | TAG_UNBUILT_STRING_FUNCTION, Value::Fun(..))
            | (TAG_FUN, Value::Rec(..))
                if !exact_dom =>
            {
                None
            }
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
    if let Some(eq) =
        WireReader::new(key_wire).eq_value_with_refs(cand, Some((succ_wire, parent)), false)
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
    wire_eq_state_inner(wire, parent, cand, atoms, interner, budget, false)
}

/// Zero-allocation identity check (including domain form `Dom` and interval bounds) so
/// parallel liveness only reuses precomputed step-atom bits on a `Seen` duplicate when the
/// generated successor is observationally identical to the retained state.
pub(crate) fn wire_identical_state(
    wire: &[u8],
    parent: &[Value],
    cand: &[Value],
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
) -> R<bool> {
    wire_eq_state_inner(wire, parent, cand, atoms, interner, budget, true)
}

fn wire_eq_state_inner(
    wire: &[u8],
    parent: &[Value],
    cand: &[Value],
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
    exact_dom: bool,
) -> R<bool> {
    let mut r = WireReader::new(wire);
    for k in 0..cand.len() {
        if r.data[r.pos] == TAG_SAME_AS_PARENT {
            r.pos += 1;
            let same = if exact_dom {
                parent[k].identical(&cand[k])
            } else {
                parent[k] == cand[k]
            };
            if !same {
                return Ok(false);
            }
        } else {
            let start = r.pos;
            match r.eq_value_with_refs(&cand[k], None, exact_dom) {
                Some(true) => {}
                Some(false) => return Ok(false),
                None => {
                    r.pos = start;
                    let v = r.value(atoms, interner, budget)?;
                    let same = if exact_dom {
                        v.identical(&cand[k])
                    } else {
                        v == cand[k]
                    };
                    if !same {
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
/// or `EvalLiveStates`.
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
            for _ in 0..len {
                skip_value(r);
            }
        }
        TAG_REC | TAG_STRING_FUNCTION | TAG_UNBUILT_STRING_FUNCTION | TAG_ORDERED_RECORD => {
            let len = r.u32() as usize;
            for _ in 0..len {
                skip_atom(r);
                skip_value(r);
            }
        }
        tag @ (TAG_FUN | TAG_ORDERED_FUNCTION) => {
            r.pos += usize::from(tag == TAG_FUN);
            let len = r.u32() as usize;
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
                r.pos += 1;
                let mlen = r.u32() as usize;
                r.pos += mlen;
            }
            other => unreachable!("invalid lazy subtag {other}"),
        },
        other => unreachable!("invalid wire tag {other}"),
    }
}

// ---------------------------------------------------------------------------
// Compact per-parent result structs
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub(crate) struct WireLabel {
    pub name: String,
    pub args: Option<LabelArgs<(Range<usize>, usize), String>>,
}

#[derive(Clone, Debug)]
pub(crate) enum SendBreach {
    False,
    Error { message: String, raised: Raised },
}

#[derive(Clone, Debug)]
pub(crate) struct SendBroken {
    pub action: Option<String>,
    pub message: String,
    pub cause: NextCause,
    pub partial_vars: Option<Vec<Option<Range<usize>>>>,
    pub partial_label: Option<WireLabel>,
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
        action: WireLabel,
        inv_breach: Option<(usize, SendBreach)>,
        /// Result of action-property evaluation; stored as `Result` so an action-property
        /// error never preempts an invariant breach on the same newly discovered successor.
        act_prop: Result<Option<(usize, SendBreach)>, SendFault>,
        /// Precomputed liveness step-atom bits for `(parent, succ)` when `has_live && !has_view`,
        /// evaluated after parent enumeration completes so step-atom errors never preempt safety.
        ebits: Option<Result<Vec<u64>, SendFault>>,
    },
    Pruned {
        state: Range<usize>,
        action: WireLabel,
        inv_breach: Option<(usize, SendBreach)>,
        act_prop: Result<Option<(usize, SendBreach)>, SendFault>,
    },
    ConstraintBroken {
        action: String,
        message: String,
        cause: NextCause,
        vars: Vec<Option<Range<usize>>>,
        label: WireLabel,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct ParentResult {
    /// Single flat byte buffer backing every `Range<usize>` in `entries` and `next_error`.
    pub buf: Vec<u8>,
    pub count: u64,
    pub entries: Vec<SuccEntry>,
    /// Precomputed liveness step-atom bits for the stuttering edge `(parent, parent)`.
    pub stutter_ebits: Option<Result<Vec<u64>, SendFault>>,
    pub next_error: Option<SendBroken>,
    pub fault: Option<SendFault>,
    pub interned_fresh: bool,
}

#[derive(Clone, Debug)]
pub(crate) enum InvResult {
    Ok(Option<(usize, SendBreach)>),
    Fault(SendFault),
    InternedFresh,
}

pub(crate) struct LiveStateResult {
    pub state_bits: Vec<Result<Vec<u64>, SendFault>>,
    pub interned_fresh: bool,
}

fn encode_label(buf: &mut Vec<u8>, l: &Label, base_ranked: usize, fresh: &mut bool) -> WireLabel {
    let args = l.args.as_ref().map(|a| match a {
        LabelArgs::Values(a) => {
            LabelArgs::Values((encode_state(buf, a, base_ranked, fresh), a.len()))
        }
        LabelArgs::WithOperator(s) => LabelArgs::WithOperator(s.to_string()),
    });
    WireLabel {
        name: l.name.to_string(),
        args,
    }
}

pub(crate) fn decode_label(
    buf: &[u8],
    l: &WireLabel,
    atoms: &[Atom],
    interner: &Interner,
    budget: Budget<'_>,
) -> R<Label> {
    let args = match &l.args {
        Some(LabelArgs::WithOperator(s)) => Some(LabelArgs::WithOperator(Rc::from(s.as_str()))),
        Some(LabelArgs::Values((range, n))) => Some(LabelArgs::Values(decode_state(
            &buf[range.clone()],
            None,
            *n,
            atoms,
            interner,
            budget,
        )?)),
        None => None,
    };
    Ok(Label {
        name: Rc::from(l.name.as_str()),
        args,
    })
}

// ---------------------------------------------------------------------------
// Persistent Worker Pool (panic-safe, flat wire buffers)
// ---------------------------------------------------------------------------

static SNAPSHOT_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

/// Creates an exclusive, owner-only (`0700` on Unix) temporary directory with a random nonce
/// and writes `snapshot.root_text` exclusively (`create_new(true)`).
fn create_private_snapshot_dir(
    snapshot: &WorkerSnapshot,
) -> Option<(std::path::PathBuf, std::path::PathBuf)> {
    use std::hash::{BuildHasher, Hasher};
    use std::io::Write as _;

    let base = std::env::temp_dir();
    let pid = std::process::id();
    for _ in 0..32 {
        let seq = SNAPSHOT_SEQ.fetch_add(1, Ordering::Relaxed);
        let nonce = std::collections::hash_map::RandomState::new()
            .build_hasher()
            .finish();
        let dir = base.join(format!("warpspec_interp_snap_{pid}_{seq}_{nonce:016x}"));
        let builder = {
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt as _;
                let mut b = std::fs::DirBuilder::new();
                b.mode(0o700);
                b
            }
            #[cfg(not(unix))]
            {
                std::fs::DirBuilder::new()
            }
        };
        match builder.create(&dir) {
            Ok(()) => {
                let root_path = dir.join(&snapshot.root_file);
                let mut open = std::fs::OpenOptions::new();
                open.write(true).create_new(true);
                #[cfg(unix)]
                {
                    use std::os::unix::fs::OpenOptionsExt as _;
                    open.mode(0o600);
                }
                match open
                    .open(&root_path)
                    .and_then(|mut f| f.write_all(snapshot.root_text.as_bytes()))
                {
                    Ok(()) => return Some((dir, root_path)),
                    Err(_) => {
                        let _ = std::fs::remove_dir_all(&dir);
                        return None;
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(_) => return None,
        }
    }
    None
}

struct SharedCupRecDom {
    op_idx: usize,
    bound_idx: usize,
    hits: Vec<(usize, String)>,
}

struct WorkerInit {
    root_spec_path: std::path::PathBuf,
    snapshot: WorkerSnapshot,
    interner_names: Vec<String>,
    startup_memos_buf: Vec<u8>,
    startup_memos: Vec<Option<Range<usize>>>,
    startup_rec_doms: Vec<Option<Vec<Range<usize>>>>,
    /// For each startup memo (`op_idx`) containing any `Value::Lazy` handle registered in
    /// `Machine::shared_cups`, records `(lazy_idx, name)` pairs in `visit_lazy_values`
    /// traversal order so workers re-register the corresponding decoded `LazySet` handles.
    shared_cup_memos: Vec<(usize, Vec<(usize, String)>)>,
    /// Same as `shared_cup_memos`, for each cached recursive-function domain set decoded from
    /// `startup_rec_doms`
    shared_cup_rec_doms: Vec<SharedCupRecDom>,
    made_models: Vec<String>,
    limits: Limits,
    deadline: Option<Instant>,
    has_live: bool,
}

enum Job {
    Expand(ExpandJob),
    CheckInvs(InvJob),
    EvalLiveStates(LiveStatesJob),
    Init(InitJob),
}

/// Members `members` of Init's first choice ([`crate::action::Fork`]), each walked by one
/// worker
struct InitJob {
    members: Range<u128>,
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

struct ExpandJob {
    parents_buf: Vec<u8>,
    parent_ranges: Vec<Range<usize>>,
    depth: u64,
    check_invs_on_kept: bool,
    eval_ebits: bool,
    cursor: AtomicUsize,
    earliest_stop: AtomicUsize,
    results: Vec<Mutex<Option<ParentResult>>>,
}

struct InvJob {
    states_buf: Vec<u8>,
    state_ranges: Vec<Range<usize>>,
    depth: u64,
    cursor: AtomicUsize,
    earliest_fail: AtomicUsize,
    results: Vec<Mutex<Option<InvResult>>>,
}

type LiveStateSlot = Mutex<Option<Result<Vec<u64>, SendFault>>>;

/// Which subset of state atoms a parallel `eval_live_states` batch evaluates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LiveAtomSet {
    /// `Plan::tableau_atoms` (`TableauLiveChecker`), evaluated on newly discovered successors.
    Tableau,
}

struct LiveStatesJob {
    states_buf: Vec<u8>,
    state_ranges: Vec<Range<usize>>,
    atoms: LiveAtomSet,
    cursor: AtomicUsize,
    results: Vec<LiveStateSlot>,
    interned_fresh: AtomicBool,
}

struct PoolState {
    epoch: u64,
    shutdown: bool,
    worker_panicked: bool,
    job: Option<Arc<Job>>,
    remaining: usize,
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
}

impl ParPool {
    pub(crate) fn new(
        m: &Machine<'_>,
        prog: &Program,
        limits: &Limits,
        deadline: Option<Instant>,
        has_live: bool,
    ) -> Option<Self> {
        let snapshot = prog.worker_snapshot.as_ref()?.clone();
        let workers = (prog.workers as usize).max(1);
        if workers <= 1 || !prog.interner.can_snapshot_order() {
            return None;
        }
        // Constant memos containing opaque lazy closures (`LazyFun` / `Lazy::Filter`) are
        // bound to the coordinator's arena and cannot be transferred to worker threads.
        if prog.caches.iter().any(|op| {
            op.memo.borrow().as_ref().is_some_and(value_holds_opaque)
                || op
                    .rec_dom
                    .borrow()
                    .as_ref()
                    .is_some_and(|sets| sets.iter().any(value_holds_opaque))
        }) {
            return None;
        }
        // Create an exclusive, owner-only temporary directory with a random nonce so no
        // pre-existing path can be reused, disclosed, or overwritten on shared temp volumes.
        let (snap_dir, root_spec_path) = create_private_snapshot_dir(&snapshot)?;

        let interner_names = prog.interner.names();
        let base_ranked = interner_names.len();
        let base_atoms: Vec<Atom> = interner_names
            .iter()
            .map(|n| prog.interner.atom(n))
            .collect();
        let mut dummy_fresh = false;
        let mut startup_memos_buf = Vec::new();
        let mut shared_cup_memos = Vec::new();
        let has_shared_cups = m.has_shared_cups();
        let startup_memos: Vec<Option<Range<usize>>> = prog
            .caches
            .iter()
            .enumerate()
            .map(|(idx, op)| {
                op.memo.borrow().as_ref().map(|v| {
                    if has_shared_cups {
                        let mut hits = Vec::new();
                        let mut lazy_idx = 0usize;
                        visit_lazy_values(v, &mut |l| {
                            if let Some(name) = m.shared_cup_direct(l) {
                                hits.push((lazy_idx, name));
                            }
                            lazy_idx += 1;
                        });
                        if !hits.is_empty() {
                            shared_cup_memos.push((idx, hits));
                        }
                    }
                    let s = startup_memos_buf.len();
                    encode_value(&mut startup_memos_buf, v, base_ranked, &mut dummy_fresh);
                    s..startup_memos_buf.len()
                })
            })
            .collect();
        let mut shared_cup_rec_doms = Vec::new();
        let startup_rec_doms: Vec<Option<Vec<Range<usize>>>> = prog
            .caches
            .iter()
            .enumerate()
            .map(|(idx, op)| {
                op.rec_dom.borrow().as_ref().map(|sets| {
                    sets.iter()
                        .enumerate()
                        .map(|(bidx, v)| {
                            if has_shared_cups {
                                let mut hits = Vec::new();
                                let mut lazy_idx = 0usize;
                                visit_lazy_values(v, &mut |l| {
                                    if let Some(name) = m.shared_cup_direct(l) {
                                        hits.push((lazy_idx, name));
                                    }
                                    lazy_idx += 1;
                                });
                                if !hits.is_empty() {
                                    shared_cup_rec_doms.push(SharedCupRecDom {
                                        op_idx: idx,
                                        bound_idx: bidx,
                                        hits,
                                    });
                                }
                            }
                            let s = startup_memos_buf.len();
                            encode_value(&mut startup_memos_buf, v, base_ranked, &mut dummy_fresh);
                            s..startup_memos_buf.len()
                        })
                        .collect()
                })
            })
            .collect();
        let made_models = m.made_models_order.borrow().clone();

        let init = Arc::new(WorkerInit {
            root_spec_path,
            snapshot,
            interner_names,
            startup_memos_buf,
            startup_memos,
            startup_rec_doms,
            shared_cup_memos,
            shared_cup_rec_doms,
            made_models,
            limits: limits.clone(),
            deadline,
            has_live,
        });
        let shared = Arc::new(Shared {
            mu: Mutex::new(PoolState {
                epoch: 0,
                shutdown: false,
                worker_panicked: false,
                job: None,
                remaining: 0,
                init_failed: false,
                init_remaining: workers,
            }),
            cv_workers: Condvar::new(),
            cv_done: Condvar::new(),
        });

        let mut handles = Vec::with_capacity(workers);
        for w in 0..workers {
            let shared_w = Arc::clone(&shared);
            let init_w = Arc::clone(&init);
            let builder = std::thread::Builder::new()
                .name(format!("warpspec-interp-w{w}"))
                .stack_size(WORKER_STACK);
            match builder.spawn(move || worker_main(shared_w, init_w)) {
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
                    let _ = std::fs::remove_dir_all(&snap_dir);
                    return None;
                }
            }
        }

        let handles = finish_init(&shared, handles, &snap_dir)?;

        Some(Self {
            shared,
            handles,
            base_atoms,
            base_ranked,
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
        st.epoch += 1;
        self.shared.cv_workers.notify_all();
        while st.remaining > 0 && !st.shutdown {
            st = self.shared.cv_done.wait(st).expect("pool mutex");
        }
        st.job = None;
        if st.worker_panicked {
            return Err(Fault::unsupported(
                "a parallel interpreter worker panicked, which is a bug in it",
            ));
        }
        Ok(())
    }

    pub(crate) fn expand_window(
        &self,
        parents_buf: Vec<u8>,
        parent_ranges: Vec<Range<usize>>,
        depth: u64,
        check_invs_on_kept: bool,
        eval_ebits: bool,
    ) -> R<Vec<Option<ParentResult>>> {
        let n = parent_ranges.len();
        let results: Vec<Mutex<Option<ParentResult>>> = (0..n).map(|_| Mutex::new(None)).collect();
        let job = Arc::new(Job::Expand(ExpandJob {
            parents_buf,
            parent_ranges,
            depth,
            check_invs_on_kept,
            eval_ebits,
            cursor: AtomicUsize::new(0),
            earliest_stop: AtomicUsize::new(usize::MAX),
            results,
        }));
        self.dispatch(Arc::clone(&job))?;
        let Job::Expand(ej) = job.as_ref() else {
            unreachable!();
        };
        Ok(ej
            .results
            .iter()
            .map(|m| m.lock().expect("result mutex").take())
            .collect())
    }

    pub(crate) fn check_invs(
        &self,
        states_buf: Vec<u8>,
        state_ranges: Vec<Range<usize>>,
        depth: u64,
    ) -> R<Vec<Option<InvResult>>> {
        let n = state_ranges.len();
        let results: Vec<Mutex<Option<InvResult>>> = (0..n).map(|_| Mutex::new(None)).collect();
        let job = Arc::new(Job::CheckInvs(InvJob {
            states_buf,
            state_ranges,
            depth,
            cursor: AtomicUsize::new(0),
            earliest_fail: AtomicUsize::new(usize::MAX),
            results,
        }));
        self.dispatch(Arc::clone(&job))?;
        let Job::CheckInvs(ij) = job.as_ref() else {
            unreachable!();
        };
        Ok(ij
            .results
            .iter()
            .map(|m| m.lock().expect("result mutex").take())
            .collect())
    }

    pub(crate) fn eval_live_states(
        &self,
        states_buf: Vec<u8>,
        state_ranges: Vec<Range<usize>>,
        atoms: LiveAtomSet,
    ) -> R<LiveStateResult> {
        let n = state_ranges.len();
        let results = (0..n).map(|_| Mutex::new(None)).collect();
        let job = Arc::new(Job::EvalLiveStates(LiveStatesJob {
            states_buf,
            state_ranges,
            atoms,
            cursor: AtomicUsize::new(0),
            results,
            interned_fresh: AtomicBool::new(false),
        }));
        self.dispatch(Arc::clone(&job))?;
        let Job::EvalLiveStates(lj) = job.as_ref() else {
            unreachable!();
        };
        Ok(LiveStateResult {
            state_bits: lj
                .results
                .iter()
                .map(|m| {
                    m.lock()
                        .expect("result mutex")
                        .take()
                        .expect("every live state evaluated")
                })
                .collect(),
            interned_fresh: lj.interned_fresh.load(Ordering::Relaxed),
        })
    }
}

impl ParPool {
    /// Walks members `members` of Init's first choice on the workers: the states of each
    /// member they finished, from the first, decoded in Init's order, and what follows them
    pub(crate) fn init_window(
        &self,
        m: &Machine<'_>,
        prog: &Program,
        members: Range<u128>,
        check_invs: bool,
    ) -> R<Window> {
        let n = usize::try_from(members.end - members.start).expect("a window fits in memory");
        let results = (0..n).map(|_| Mutex::new(None)).collect();
        let job = Arc::new(Job::Init(InitJob {
            members,
            check_invs,
            cursor: AtomicUsize::new(0),
            last: AtomicUsize::new(usize::MAX),
            bytes: AtomicUsize::new(0),
            results,
        }));
        self.dispatch(Arc::clone(&job))?;
        let Job::Init(ij) = job.as_ref() else {
            unreachable!();
        };
        let mut done = Vec::new();
        for slot in &ij.results {
            let (buf, states) = match slot.lock().expect("init result slot").take() {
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
    let loaded = load_for_worker(&init.root_spec_path, &init.snapshot, &init.interner_names);
    let prog = match loaded {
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
    let m = Machine::with_limits(&prog, cutoff, init.limits.memory, WORKER_STACK);
    let atoms: Vec<Atom> = init
        .interner_names
        .iter()
        .map(|n| prog.interner.atom(n))
        .collect();
    let base_ranked = atoms.len();

    for (op, range_opt) in prog.caches.iter().zip(&init.startup_memos) {
        if let Some(range) = range_opt {
            let Ok(v) = decode_value(
                &init.startup_memos_buf[range.clone()],
                &atoms,
                &prog.interner,
                m.budget(),
            ) else {
                mark_init(&shared, true);
                guard.armed = false;
                return;
            };
            value::clear_inline_sources(&v);
            *op.memo.borrow_mut() = Some(v);
        }
    }
    for (op, ranges) in prog.caches.iter().zip(&init.startup_rec_doms) {
        if let Some(ranges) = ranges {
            let mut sets = Vec::with_capacity(ranges.len());
            for range in ranges {
                let Ok(v) = decode_value(
                    &init.startup_memos_buf[range.clone()],
                    &atoms,
                    &prog.interner,
                    m.budget(),
                ) else {
                    mark_init(&shared, true);
                    guard.armed = false;
                    return;
                };
                value::clear_inline_sources(&v);
                sets.push(v);
            }
            *op.rec_dom.borrow_mut() = Some(sets);
        }
    }
    for (op_idx, hits) in &init.shared_cup_memos {
        if let Some(op) = prog.caches.get(*op_idx)
            && let Some(v) = op.memo.borrow().as_ref()
        {
            let mut lazy_idx = 0usize;
            let mut next = 0usize;
            visit_lazy_values(v, &mut |l| {
                if let Some((target_idx, name)) = hits.get(next)
                    && *target_idx == lazy_idx
                {
                    m.push_shared_cup(l.clone(), name.clone());
                    next += 1;
                }
                lazy_idx += 1;
            });
            debug_assert_eq!(next, hits.len());
        }
    }
    for SharedCupRecDom {
        op_idx,
        bound_idx,
        hits,
    } in &init.shared_cup_rec_doms
    {
        if let Some(op) = prog.caches.get(*op_idx)
            && let Some(sets) = op.rec_dom.borrow().as_ref()
            && let Some(v) = sets.get(*bound_idx)
        {
            let mut lazy_idx = 0usize;
            let mut next = 0usize;
            visit_lazy_values(v, &mut |l| {
                if let Some((target_idx, name)) = hits.get(next)
                    && *target_idx == lazy_idx
                {
                    m.push_shared_cup(l.clone(), name.clone());
                    next += 1;
                }
                lazy_idx += 1;
            });
            debug_assert_eq!(next, hits.len());
        }
    }
    for mv in &init.made_models {
        if m.made_models.borrow_mut().insert(mv.clone()) {
            m.made_models_order.borrow_mut().push(mv.clone());
        }
    }
    let perms = match &prog.plan.symmetry {
        Some(e) => match permutations_of(&m, e) {
            Ok(p) => p,
            Err(_) => {
                mark_init(&shared, true);
                guard.armed = false;
                return;
            }
        },
        None => Vec::new(),
    };
    let props = match crate::live::resolve_props(&m) {
        Ok(p) => p,
        Err(_) => {
            mark_init(&shared, true);
            guard.armed = false;
            return;
        }
    };
    let plan = if init.has_live {
        match Plan::new(&m, &props.temporal) {
            Ok(p) => p,
            Err(_) => {
                mark_init(&shared, true);
                guard.armed = false;
                return;
            }
        }
    } else {
        None
    };
    m.enter_stage(Stage::Search);
    mark_init(&shared, false);

    let mut local_epoch = 0u64;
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
            match job.as_ref() {
                Job::Expand(ej) => run_expand_job(
                    &m,
                    &prog,
                    &props,
                    &perms,
                    plan.as_ref(),
                    &atoms,
                    base_ranked,
                    &mut buf,
                    ej,
                ),
                Job::CheckInvs(ij) => run_inv_job(&m, &prog, &props, &atoms, base_ranked, ij),
                Job::EvalLiveStates(lj) => {
                    if let Some(plan) = &plan {
                        run_live_states_job(&m, &prog, plan, &atoms, base_ranked, lj);
                    }
                }
                Job::Init(ij) => run_init_job(&m, &prog, &props, base_ranked, ij),
            }
            drop(job);
            let mut st = shared.mu.lock().expect("pool mutex");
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

/// Whether `v` contains an opaque lazy function or lazy filter handle bound to a single
/// `Machine` arena (cannot be serialized across worker threads).
pub(crate) fn value_holds_opaque(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
        Value::LazyFun(_) => true,
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(value_holds_opaque),
        Value::Rec(fs, _) => fs.iter().any(|(_, x)| value_holds_opaque(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .any(|(k, x)| value_holds_opaque(k) || value_holds_opaque(x)),
        Value::Lazy(l) => match &**l {
            Lazy::Filter(_) => true,
            Lazy::Unreduced(xs, _, origin) => {
                xs.iter().any(value_holds_opaque)
                    || match origin {
                        Origin::Filter(s, _) => value_holds_opaque(s),
                        Origin::Cap(a, b) | Origin::Diff(a, b) => {
                            value_holds_opaque(a) || value_holds_opaque(b)
                        }
                        Origin::Enum => false,
                    }
            }
            Lazy::Held(xs, held) => value_holds_opaque(held) || xs.iter().any(value_holds_opaque),
            Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => {
                value_holds_opaque(s)
            }
            Lazy::FunSet(a, b) | Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                value_holds_opaque(a) || value_holds_opaque(b)
            }
            Lazy::RecSet(fs) => fs.iter().any(|(_, s)| value_holds_opaque(s)),
            Lazy::Product(ss) => ss.iter().any(value_holds_opaque),
            Lazy::FailedFilter(s, passed, _) => {
                value_holds_opaque(s) || passed.iter().any(value_holds_opaque)
            }
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => false,
        },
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
    if let Some(why) = m.memory.stopped() {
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
    props: &crate::live::ResolvedProps<'a>,
    t: St<'_>,
    level: u64,
) -> R<Option<(usize, SendBreach)>> {
    m.level.set(level);
    let cx = Ctx::succ(None, t);
    for (k, inv) in props.invariants.iter().enumerate() {
        let breach = match m.eval(inv.expr, &inv.env, &cx) {
            Ok(Value::Bool(true)) => continue,
            Ok(Value::Bool(false)) => SendBreach::False,
            Ok(v) => SendBreach::Error {
                message: format!(
                    "The invariant {} is not a Boolean: it is a {}",
                    inv.name,
                    v.describe()
                ),
                raised: Raised::NotBoolean,
            },
            Err(f) => match Raised::of(&f) {
                Some(raised) => SendBreach::Error {
                    message: f.to_string(),
                    raised,
                },
                None => return Err(f),
            },
        };
        return Ok(Some((k, breach)));
    }
    Ok(None)
}

fn eval_action_props<'a>(
    m: &Machine<'a>,
    props: &crate::live::ResolvedProps<'a>,
    s: &[Value],
    t: St<'_>,
    level: u64,
) -> R<Option<(usize, SendBreach)>> {
    if props.action_props.is_empty() {
        return Ok(None);
    }
    m.level.set(level);
    let cx = Ctx::succ(Some(s), t);
    for (k, prop) in props.action_props.iter().enumerate() {
        let breach = match m.eval(prop.expr, &prop.env, &cx) {
            Ok(Value::Bool(true)) => continue,
            Ok(Value::Bool(false)) => SendBreach::False,
            Ok(_) => {
                return Err(Fault::unsupported(format!(
                    "an action property {} that is not a Boolean, which TLC words its own way",
                    prop.name
                )));
            }
            Err(f) => match Raised::of(&f) {
                Some(raised) => SendBreach::Error {
                    message: f.to_string(),
                    raised,
                },
                None => return Err(f),
            },
        };
        return Ok(Some((k, breach)));
    }
    Ok(None)
}

enum WorkerInModel {
    Kept,
    Pruned,
    NotBoolean(Pruner, String),
}

fn worker_judge<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    s: &[Value],
    t: St<'_>,
    level: u64,
    known: &Known,
) -> Result<WorkerInModel, (Pruner, Fault)> {
    match &known.decided {
        Some(Decided::False) => return Ok(WorkerInModel::Pruned),
        Some(Decided::NotBoolean(why)) => {
            return Ok(WorkerInModel::NotBoolean(Pruner::Constraint, why.clone()));
        }
        Some(Decided::Failed(f)) => return Err((Pruner::Constraint, f.clone())),
        None => {}
    }
    m.level.set(level);
    let cx = Ctx::succ(None, t);
    for c in &prog.conjuncts[known.held..] {
        match early::holds(m, c.at, &cx).map_err(|f| (Pruner::Constraint, f))? {
            Ok(true) => {}
            Ok(false) => return Ok(WorkerInModel::Pruned),
            Err(why) => return Ok(WorkerInModel::NotBoolean(Pruner::Constraint, why)),
        }
    }
    if !prog.plan.action_constraints.is_empty() {
        m.level.set(level.saturating_sub(1));
        let cx = Ctx::succ(Some(s), t);
        for c in &prog.plan.action_constraints {
            match m
                .eval(c, &None, &cx)
                .map_err(|f| (Pruner::ActionConstraint, f))?
            {
                Value::Bool(true) => {}
                Value::Bool(false) => return Ok(WorkerInModel::Pruned),
                v => {
                    return Ok(WorkerInModel::NotBoolean(
                        Pruner::ActionConstraint,
                        format!(
                            "A non-boolean expression ({}) was used as a formula",
                            v.describe()
                        ),
                    ));
                }
            }
        }
    }
    Ok(WorkerInModel::Kept)
}

fn worker_derived_key<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    perms: &[HashMap<Atom, Value>],
    t: Succ<'_>,
    level: u64,
) -> R<(Option<Value>, Option<Vec<Value>>, u64)> {
    let budget = m.budget();
    let check_unsorted = |v: &Value| -> R<()> {
        if let Some(err) = value::unsorted_error(v, budget) {
            return Err(err);
        }
        Ok(())
    };
    let check_fp = |v: &Value| -> R<()> {
        check_unsorted(v)?;
        if let Some(err) = value::failed_filter_error(v) {
            return Err(err);
        }
        Ok(())
    };
    // TLC's `TLCStateMut.fingerPrint()` calls `deepNormalize()` on every state variable even
    // under VIEW, which normalizes (sorts) any unsorted `SetEnumValue`
    t.iter().try_for_each(check_unsorted)?;
    if let Some(v) = &prog.plan.view
        && perms.is_empty()
    {
        m.level.set(level);
        let key = m
            .eval(v, &None, &Ctx::succ(None, t.st()))?
            .normalized_for_fingerprint(budget)?;
        check_fp(&key)?;
        value::fingerprinted(&key);
        let h = key.hash64();
        return Ok((Some(key), None, h));
    }
    t.iter().try_for_each(check_fp)?;
    if perms.is_empty() {
        if t.iter().any(Value::needs_fingerprint_norm) {
            let mut norm = Vec::with_capacity(prog.hir.vars.len());
            for v in t.iter() {
                let nv = v.clone().normalized_for_fingerprint(budget)?;
                check_fp(&nv)?;
                value::fingerprinted(&nv);
                norm.push(nv);
            }
            let h = Value::seq_hash(norm.iter());
            return Ok((None, Some(norm), h));
        }
        t.iter().for_each(value::fingerprinted);
        return Ok((None, None, t.hash64()));
    }
    let built = if t.iter().any(Value::needs_fingerprint_norm) {
        let mut norm = Vec::with_capacity(prog.hir.vars.len());
        for v in t.iter() {
            let nv = v.clone().normalized_for_fingerprint(budget)?;
            check_fp(&nv)?;
            norm.push(nv);
        }
        List::from(norm)
    } else {
        t.to_list()
    };
    let orbit = min_orbit(&built, perms, budget)?;
    if let Some(v) = &prog.plan.view {
        check_view_symmetry_order(prog, &built, &orbit)?;
        m.level.set(if orbit.changed { 1 } else { level });
        let key_res = m
            .eval(v, &None, &Ctx::succ(None, St::Full(&orbit.state)))
            .and_then(|val| val.normalized_for_fingerprint(budget));
        m.level.set(level);
        let key = key_res?;
        check_fp(&key)?;
        value::fingerprinted(&key);
        let h = key.hash64();
        return Ok((Some(key), Some(built.to_vec()), h));
    }
    built.iter().for_each(value::fingerprinted);
    let best = Value::tuple(Items::small_shared(orbit.state));
    let h = best.hash64();
    Ok((Some(best), Some(built.to_vec()), h))
}

#[allow(clippy::too_many_arguments)]
fn run_expand_job<'p>(
    m: &Machine<'p>,
    prog: &'p Program,
    props: &crate::live::ResolvedProps<'p>,
    perms: &[HashMap<Atom, Value>],
    plan: Option<&Plan<'p>>,
    atoms: &[Atom],
    base_ranked: usize,
    buf: &mut Vec<Option<Value>>,
    job: &ExpandJob,
) {
    let n = job.parent_ranges.len();
    let chunk = if n < 64 { 4 } else { 8 };
    loop {
        let start = job.cursor.fetch_add(chunk, Ordering::Relaxed);
        if start >= n {
            break;
        }
        let end = (start + chunk).min(n);
        for idx in start..end {
            if idx > job.earliest_stop.load(Ordering::Relaxed) {
                return;
            }
            if m.past_deadline() || m.memory.stopped().is_some() {
                job.earliest_stop.fetch_min(idx, Ordering::Relaxed);
                let fault = if let Some(why) = m.memory.stopped() {
                    SendFault::Memory(why)
                } else {
                    SendFault::Limit
                };
                *job.results[idx].lock().expect("result slot") = Some(ParentResult {
                    buf: Vec::new(),
                    count: 0,
                    entries: Vec::new(),
                    stutter_ebits: None,
                    next_error: None,
                    fault: Some(fault),
                    interned_fresh: false,
                });
                return;
            }
            let pr = expand_one_parent(
                m,
                prog,
                props,
                perms,
                plan.filter(|_| job.eval_ebits),
                atoms,
                base_ranked,
                buf,
                &job.parents_buf[job.parent_ranges[idx].clone()],
                job.depth,
                job.check_invs_on_kept,
            );
            // Only update `earliest_stop` on unskippable stops (not on an un-deduplicated
            // `Kept` invariant failure, which may turn out to be a `Seen` duplicate whose
            // domain-form difference does not fail on the kept state).
            let stopped = pr.next_error.is_some()
                || pr.fault.is_some()
                || pr.interned_fresh
                || (pr.count == 0 && prog.check_deadlock)
                || pr.entries.iter().any(|e| match e {
                    SuccEntry::Kept { act_prop, .. } => !matches!(act_prop, Ok(None)),
                    SuccEntry::Pruned {
                        inv_breach,
                        act_prop,
                        ..
                    } => inv_breach.is_some() || !matches!(act_prop, Ok(None)),
                    SuccEntry::ConstraintBroken { .. } => true,
                });
            if stopped {
                job.earliest_stop.fetch_min(idx, Ordering::Relaxed);
            }
            *job.results[idx].lock().expect("result slot") = Some(pr);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expand_one_parent<'p>(
    m: &Machine<'p>,
    prog: &'p Program,
    props: &crate::live::ResolvedProps<'p>,
    perms: &[HashMap<Atom, Value>],
    plan: Option<&Plan<'p>>,
    atoms: &[Atom],
    base_ranked: usize,
    buf: &mut Vec<Option<Value>>,
    parent_wire: &[u8],
    depth: u64,
    check_invs_on_kept: bool,
) -> ParentResult {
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
            return ParentResult {
                buf: Vec::new(),
                count: 0,
                entries: Vec::new(),
                stutter_ebits: None,
                next_error: None,
                fault: Some(fault_to_send(m, f)),
                interned_fresh: false,
            };
        }
    };
    // Restore TLC's `Listed` marker on filters kept inside a state only when no VIEW is in
    // use. Under VIEW, if any state variable holds an unreduced `Origin::Filter`, fall back to
    // sequential execution so the per-filter `Listed` flag set by VIEW fingerprinting is exact.
    if prog.plan.view.is_some() && s.iter().any(value_holds_filter) {
        return ParentResult {
            buf: Vec::new(),
            count: 0,
            entries: Vec::new(),
            stutter_ebits: None,
            next_error: None,
            fault: None,
            interned_fresh: true,
        };
    }
    if prog.plan.view.is_none() {
        s.iter().for_each(value::fingerprinted);
    }

    let mut wbuf = Vec::with_capacity(256);
    let mut count = 0u64;
    let mut entries = Vec::new();
    let mut fresh = false;
    let mut stopped_early = false;
    let mut next_admit_bytes = 1usize << 20;
    let mut next_admit_entries = 4096usize;
    m.level.set(depth);

    let res = {
        let mut emit = |t: Succ<'_>, act: &crate::action::Act, known: &Known| -> R<bool> {
            count += 1;
            // Enforce memory gate and deadline on high-fanout parents before buffering grows.
            if wbuf.len() >= next_admit_bytes {
                m.memory.admit(wbuf.len() as u64, || {
                    format!("buffering {} successors of a state", entries.len())
                })?;
                next_admit_bytes = wbuf.len().saturating_add(1 << 20);
            }
            if entries.len() >= next_admit_entries {
                m.memory.admit(
                    (entries.len().saturating_mul(size_of::<SuccEntry>())) as u64,
                    || format!("buffering {} successors of a state", entries.len()),
                )?;
                if m.past_deadline() {
                    return Err(Fault::unsupported("evaluation passed the time limit"));
                }
                next_admit_entries = entries.len().saturating_add(4096);
            }
            let kept = match worker_judge(m, prog, &s, t.st(), depth + 1, known) {
                Ok(WorkerInModel::Kept) => true,
                Ok(WorkerInModel::Pruned) => false,
                Ok(WorkerInModel::NotBoolean(by, why)) => {
                    let vars = t
                        .iter()
                        .map(|v| {
                            let st = wbuf.len();
                            encode_value(&mut wbuf, v, base_ranked, &mut fresh);
                            Some(st..wbuf.len())
                        })
                        .collect();
                    let label = encode_label(&mut wbuf, &act.label(), base_ranked, &mut fresh);
                    entries.push(SuccEntry::ConstraintBroken {
                        action: act.name.to_string(),
                        message: why,
                        cause: NextCause::ConstraintNotBoolean(by),
                        vars,
                        label,
                    });
                    stopped_early = true;
                    return Ok(false);
                }
                Err((by, f)) => {
                    let cause = match &f {
                        Fault::Assert(_) => Some(NextCause::ConstraintAssert(by)),
                        Fault::Eval(_)
                        | Fault::Method(_)
                        | Fault::Sourced(_)
                        | Fault::Undefined(_) => Some(NextCause::ConstraintEval(by)),
                        Fault::Module(_) | Fault::Arithmetic(_, _) => {
                            Some(NextCause::ConstraintModule(by))
                        }
                        Fault::Overflow(_) => Some(NextCause::ConstraintOverflow(by)),
                        Fault::EffectRequired | Fault::Unsupported(_) | Fault::MaybeEval(_) => None,
                    };
                    if let Some(cause) = cause {
                        let vars = t
                            .iter()
                            .map(|v| {
                                let st = wbuf.len();
                                encode_value(&mut wbuf, v, base_ranked, &mut fresh);
                                Some(st..wbuf.len())
                            })
                            .collect();
                        let label = encode_label(&mut wbuf, &act.label(), base_ranked, &mut fresh);
                        entries.push(SuccEntry::ConstraintBroken {
                            action: act.name.to_string(),
                            message: f.message().to_string(),
                            cause,
                            vars,
                            label,
                        });
                        stopped_early = true;
                        return Ok(false);
                    }
                    return Err(f);
                }
            };

            let action_lbl = encode_label(&mut wbuf, &act.label(), base_ranked, &mut fresh);
            let mut stop_now = false;
            if kept {
                let (derived, norm_t, hash) = worker_derived_key(m, prog, perms, t, depth + 1)?;
                let eff_st = match &norm_t {
                    Some(v) => St::Full(v),
                    None => t.st(),
                };
                let inv_breach = if check_invs_on_kept {
                    eval_invariants(m, props, eff_st, depth + 1)?
                } else {
                    None
                };
                // Action properties run on every generated step (Seen or New), but an error
                // evaluating an action property must not discard an earlier `inv_breach` on a
                // newly discovered state, so store the `Result` and resolve order at commit.
                let act_prop =
                    eval_action_props(m, props, &s, eff_st, depth).map_err(|f| fault_to_send(m, f));
                if !matches!(act_prop, Ok(None)) {
                    stop_now = true;
                    stopped_early = true;
                }
                let state = match &norm_t {
                    Some(v) => encode_state(&mut wbuf, v, base_ranked, &mut fresh),
                    None => encode_succ_state(&mut wbuf, &s, t, base_ranked, &mut fresh),
                };
                if prog.plan.view.is_some() && t.iter().any(value_holds_filter) {
                    fresh = true;
                    return Ok(false);
                }
                let derived_key = derived
                    .as_ref()
                    .map(|k| encode_key_with_refs(&mut wbuf, k, t, base_ranked, &mut fresh));
                entries.push(SuccEntry::Kept {
                    state,
                    derived_key,
                    hash,
                    action: action_lbl,
                    inv_breach,
                    act_prop,
                    ebits: None,
                });
            } else {
                let inv_breach = eval_invariants(m, props, t.st(), depth + 1)?;
                let act_prop = if inv_breach.is_none() {
                    eval_action_props(m, props, &s, t.st(), depth).map_err(|f| fault_to_send(m, f))
                } else {
                    Ok(None)
                };
                if inv_breach.is_some() || !matches!(act_prop, Ok(None)) {
                    stop_now = true;
                    stopped_early = true;
                }
                let state = if stop_now {
                    encode_succ_state(&mut wbuf, &s, t, base_ranked, &mut fresh)
                } else {
                    0..0
                };
                entries.push(SuccEntry::Pruned {
                    state,
                    action: action_lbl,
                    inv_breach,
                    act_prop,
                });
            }
            m.level.set(depth);
            if prog.interner.ranked() > base_ranked {
                fresh = true;
                return Ok(false);
            }
            Ok(!stop_now)
        };
        let mut sink = Sink::new(&mut emit);
        enumerate_named(m, &s, buf, &mut sink)
    };
    buf.iter_mut().for_each(|x| *x = None);

    if prog.interner.ranked() > base_ranked {
        fresh = true;
    }

    match res {
        Ok(extra) => {
            count += extra;
            // Evaluate liveness step atoms AFTER enumeration finishes, decoding each successor
            // on demand from `wbuf` (zero retained `List<Value>` buffering), and skipping
            // decoding altogether when `plan.used_step` is empty.
            let stutter_ebits = if let Some(p) = plan
                && !stopped_early
                && !fresh
                && !(count == 0 && prog.check_deadlock)
            {
                let ew = p.step.len().div_ceil(64).max(1);
                if p.used_step.is_empty() {
                    for entry in &mut entries {
                        if let SuccEntry::Kept { ebits, .. } = entry {
                            *ebits = Some(Ok(vec![0u64; ew]));
                        }
                    }
                    Some(Ok(vec![0u64; ew]))
                } else {
                    for entry in &mut entries {
                        if let SuccEntry::Kept { state, ebits, .. } = entry {
                            let bits = decode_state(
                                &wbuf[state.clone()],
                                Some(&s),
                                prog.hir.vars.len(),
                                atoms,
                                &prog.interner,
                                m.budget(),
                            )
                            .and_then(|tv| {
                                tv.iter().for_each(value::fingerprinted);
                                Recorder::eval_step_bits(m, p, &s, &tv)
                            })
                            .map_err(|f| fault_to_send(m, f));
                            *ebits = Some(bits);
                        }
                    }
                    let stutter =
                        Recorder::eval_step_bits(m, p, &s, &s).map_err(|f| fault_to_send(m, f));
                    if prog.interner.ranked() > base_ranked {
                        fresh = true;
                    }
                    Some(stutter)
                }
            } else {
                None
            };
            ParentResult {
                buf: wbuf,
                count,
                entries,
                stutter_ebits,
                next_error: None,
                fault: None,
                interned_fresh: fresh,
            }
        }
        Err(f) => {
            count += f.extra_generated;
            if f.partial.is_some() {
                count += 1;
            }
            if f.fault.is_refusal() {
                return ParentResult {
                    buf: wbuf,
                    count,
                    entries,
                    stutter_ebits: None,
                    next_error: None,
                    fault: Some(fault_to_send(m, f.fault)),
                    interned_fresh: fresh,
                };
            }
            let (message, cause) = match (f.fault, &f.partial) {
                (
                    Fault::Eval(why)
                    | Fault::Method(why)
                    | Fault::Sourced(why)
                    | Fault::Undefined(why),
                    Some(_),
                ) => (why, NextCause::Incomplete),
                (
                    Fault::Eval(why)
                    | Fault::Method(why)
                    | Fault::Sourced(why)
                    | Fault::Undefined(why),
                    None,
                ) => (why, NextCause::Eval),
                (Fault::Module(why) | Fault::Arithmetic(_, why), _) if f.in_compose => {
                    (why, NextCause::Composed)
                }
                (Fault::Module(why) | Fault::Arithmetic(_, why), _) => (why, NextCause::Module),
                (Fault::Overflow(why), _) => (why, NextCause::Overflow),
                (Fault::Assert(why), _) => (why, NextCause::Assert),
                _ => unreachable!("filtered above"),
            };
            let (partial_vars, partial_label) = match f.partial {
                Some(p) => (
                    Some(
                        p.vars
                            .iter()
                            .map(|opt| {
                                opt.as_ref().map(|v| {
                                    let st = wbuf.len();
                                    encode_value(&mut wbuf, v, base_ranked, &mut fresh);
                                    st..wbuf.len()
                                })
                            })
                            .collect(),
                    ),
                    Some(encode_label(&mut wbuf, &p.label, base_ranked, &mut fresh)),
                ),
                None => (None, None),
            };
            ParentResult {
                buf: wbuf,
                count,
                entries,
                stutter_ebits: None,
                next_error: Some(SendBroken {
                    action: f.action.map(|a| a.to_string()),
                    message,
                    cause,
                    partial_vars,
                    partial_label,
                }),
                fault: None,
                interned_fresh: fresh,
            }
        }
    }
}

fn run_init_job<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    props: &crate::live::ResolvedProps<'a>,
    base_ranked: usize,
    job: &InitJob,
) {
    let n = job.results.len();
    loop {
        let idx = job.cursor.fetch_add(1, Ordering::Relaxed);
        if idx >= n || idx > job.last.load(Ordering::Relaxed) {
            return;
        }
        let res = init_member(m, prog, props, base_ranked, job, idx);
        if matches!(res, InitMember::GiveUp | InitMember::Deferred) {
            job.last.fetch_min(idx, Ordering::Relaxed);
        }
        *job.results[idx].lock().expect("init result slot") = Some(res);
    }
}

/// Walks member `idx` of the window `job` as the coordinator's walk would, keeping each
/// initial state it emits
fn init_member<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    props: &crate::live::ResolvedProps<'a>,
    base_ranked: usize,
    job: &InitJob,
    idx: usize,
) -> InitMember {
    let member = job.members.start + idx as u128;
    let check_invs = job.check_invs;
    let Some(init) = &prog.plan.init else {
        return InitMember::GiveUp;
    };
    let mut buf = Vec::new();
    let mut states = Vec::new();
    let mut gave_up = false;
    let mut deferred = false;
    let mut charged = 0usize;
    let mut next = vec![None; prog.hir.vars.len()];
    let reached = Cell::new(false);
    // TLCGet("level") is 0 while Init is computed
    m.level.set(0);
    let walked = {
        let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
            // an earlier member's failure or deferral leaves this one to a later window, if any
            if idx > job.last.load(Ordering::Relaxed) {
                deferred = true;
                return Ok(false);
            }
            let vals: Vec<Value> = t.iter().cloned().collect();
            // fingerprinting a state marks the filters it lists, and lazy/opaque state values
            // are normalized at fingerprint time on the coordinator
            if vals.iter().any(|v| {
                value_holds_filter(v) || value_holds_opaque(v) || v.needs_fingerprint_norm()
            }) {
                gave_up = true;
                return Ok(false);
            }
            let mut fresh = false;
            let range = encode_state(&mut buf, &vals, base_ranked, &mut fresh);
            let invariants_hold = check_invs && {
                let held = matches!(eval_invariants(m, props, St::Full(&vals), 1), Ok(None));
                m.level.set(0);
                held
            };
            // a value the coordinator has not interned has no rank it shares with this worker;
            // a state an invariant may fail on ends the walk here, and the coordinator walks
            // the member again itself, meeting the failure in the one-worker walk's order with
            // whatever the check then does, while the members after it stop at once
            if fresh
                || prog.interner.ranked() > base_ranked
                || buf.len() > INIT_MEMBER_BYTES
                || (check_invs && !invariants_hold)
            {
                gave_up = true;
                return Ok(false);
            }
            let len = range.len();
            charged += len;
            let held = job.bytes.fetch_add(len, Ordering::Relaxed) + len;
            if idx > 0 && held > INIT_WINDOW_BYTES {
                deferred = true;
                return Ok(false);
            }
            states.push((range, invariants_hold));
            Ok(true)
        };
        let mut sink = Sink::new(&mut emit);
        crate::action::enumerate_init(
            m,
            init,
            &mut next,
            &mut sink,
            Some(crate::action::Fork::Take {
                member,
                reached: &reached,
            }),
        )
    };
    // a walk that never reached the choice found none of the member's states
    let kept =
        if gave_up || walked.is_err() || !reached.get() || prog.interner.ranked() > base_ranked {
            InitMember::GiveUp
        } else if deferred {
            InitMember::Deferred
        } else {
            return InitMember::States { buf, states };
        };
    // the states this worker drops leave the window's budget to the others
    job.bytes.fetch_sub(charged, Ordering::Relaxed);
    kept
}

fn run_inv_job<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    props: &crate::live::ResolvedProps<'a>,
    atoms: &[Atom],
    base_ranked: usize,
    job: &InvJob,
) {
    let n = job.state_ranges.len();
    let chunk = if n < 64 { 8 } else { 16 };
    loop {
        let start = job.cursor.fetch_add(chunk, Ordering::Relaxed);
        if start >= n {
            break;
        }
        let end = (start + chunk).min(n);
        for idx in start..end {
            if idx > job.earliest_fail.load(Ordering::Relaxed) {
                return;
            }
            let wire = &job.states_buf[job.state_ranges[idx].clone()];
            let res = match decode_state(
                wire,
                None,
                prog.hir.vars.len(),
                atoms,
                &prog.interner,
                m.budget(),
            ) {
                Ok(s) => {
                    if prog.plan.view.is_none() {
                        s.iter().for_each(value::fingerprinted);
                    }
                    match eval_invariants(m, props, St::Full(&s), job.depth) {
                        Ok(breach) => {
                            if prog.interner.ranked() > base_ranked {
                                job.earliest_fail.fetch_min(idx, Ordering::Relaxed);
                                InvResult::InternedFresh
                            } else {
                                if breach.is_some() {
                                    job.earliest_fail.fetch_min(idx, Ordering::Relaxed);
                                }
                                InvResult::Ok(breach)
                            }
                        }
                        Err(f) => {
                            job.earliest_fail.fetch_min(idx, Ordering::Relaxed);
                            if prog.interner.ranked() > base_ranked {
                                InvResult::InternedFresh
                            } else {
                                InvResult::Fault(fault_to_send(m, f))
                            }
                        }
                    }
                }
                Err(f) => {
                    job.earliest_fail.fetch_min(idx, Ordering::Relaxed);
                    InvResult::Fault(fault_to_send(m, f))
                }
            };
            *job.results[idx].lock().expect("inv result slot") = Some(res);
        }
    }
}

fn run_live_states_job<'p>(
    m: &Machine<'p>,
    prog: &'p Program,
    plan: &Plan<'p>,
    atoms: &[Atom],
    base_ranked: usize,
    job: &LiveStatesJob,
) {
    let n = job.state_ranges.len();
    let chunk = if n < 64 { 8 } else { 16 };
    loop {
        let start = job.cursor.fetch_add(chunk, Ordering::Relaxed);
        if start >= n {
            break;
        }
        let end = (start + chunk).min(n);
        for idx in start..end {
            let wire = &job.states_buf[job.state_ranges[idx].clone()];
            let r = decode_state(
                wire,
                None,
                prog.hir.vars.len(),
                atoms,
                &prog.interner,
                m.budget(),
            )
            .and_then(|s| {
                if prog.plan.view.is_none() {
                    s.iter().for_each(value::fingerprinted);
                }
                let subset = match job.atoms {
                    LiveAtomSet::Tableau => &plan.tableau_atoms,
                };
                Recorder::eval_state_atoms(m, plan, subset, &s)
            })
            .map_err(|f| fault_to_send(m, f));
            if prog.interner.ranked() > base_ranked {
                job.interned_fresh.store(true, Ordering::Relaxed);
            }
            *job.results[idx].lock().expect("live state slot") = Some(r);
        }
    }
}
fn finish_init(
    shared: &Shared,
    handles: Vec<JoinHandle<()>>,
    snap_dir: &std::path::Path,
) -> Option<Vec<JoinHandle<()>>> {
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
        let _ = std::fs::remove_dir_all(snap_dir);
        return None;
    }
    let _ = std::fs::remove_dir_all(snap_dir);
    Some(handles)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn interval(lo: i64, hi: i64) -> Value {
        Value::Lazy(LazySet::new(Lazy::Interval(lo, hi)))
    }

    fn int_set(xs: &[i64]) -> Value {
        Value::set(
            xs.iter().copied().map(Value::Int).collect(),
            Budget::OUTSIDE_EVAL,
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
    fn wire_eq_state_equates_interval_with_listed_set_and_respects_exact_dom() {
        let interner = Interner::default();
        let a = interner.atom("a");
        let b = interner.atom("b");
        let atoms = vec![a.clone(), b.clone()];
        let base_ranked = atoms.len();
        let budget = Budget::OUTSIDE_EVAL;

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
            assert_eq!(
                wire_identical_state(&wire, &parent, &cand, &atoms, &interner, budget).unwrap(),
                expect_ident
            );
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
        let budget = Budget::OUTSIDE_EVAL;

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
            let mut rec_key = vec![TAG_REC];
            write_u32(&mut rec_key, 2);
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
    fn finish_init_joins_peers_before_removing_snapshot_dir() {
        let snap_dir = std::env::temp_dir().join(format!(
            "warpspec_par_init_cleanup_{}_{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&snap_dir);
        std::fs::create_dir_all(&snap_dir).expect("create temp snap_dir");
        let root_file = snap_dir.join("Spec.tla");
        std::fs::write(&root_file, "---- MODULE Spec ----\n====\n").expect("write root file");

        let shared = Arc::new(Shared {
            mu: Mutex::new(PoolState {
                epoch: 0,
                shutdown: false,
                worker_panicked: false,
                job: None,
                remaining: 0,
                init_failed: false,
                init_remaining: 2,
            }),
            cv_workers: Condvar::new(),
            cv_done: Condvar::new(),
        });

        let peer_saw_snap = Arc::new(AtomicBool::new(false));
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
        let saw = Arc::clone(&peer_saw_snap);
        let root_for_peer = root_file.clone();
        let h_peer = std::thread::spawn(move || {
            barrier_peer.wait();
            // Wait until the panicking worker's PanicGuard has woken finish_init.
            {
                let mut st = shared_peer.mu.lock().expect("pool mutex");
                while !st.init_failed {
                    st = shared_peer.cv_workers.wait(st).expect("pool mutex");
                }
            }
            // Give finish_init a chance to delete snap_dir early if it does not join first.
            std::thread::sleep(Duration::from_millis(30));
            if std::fs::read_to_string(&root_for_peer).is_ok() {
                saw.store(true, Ordering::SeqCst);
            }
            mark_init(&shared_peer, false);
        });

        let out = finish_init(&shared, vec![h_panic, h_peer], &snap_dir);
        assert!(out.is_none(), "init must fail when a worker panics");
        assert!(
            peer_saw_snap.load(Ordering::SeqCst),
            "snap_dir was removed before peer worker finished reading it"
        );
        assert!(
            !snap_dir.exists(),
            "snap_dir must still be removed after peer workers are joined"
        );
    }

    #[test]
    fn deferred_arithmetic_keeps_its_operation_across_workers() {
        let budget = Budget::OUTSIDE_EVAL;
        for op in [
            ArithmeticFault::DivisionByZero,
            ArithmeticFault::InvalidModulo,
            ArithmeticFault::InvalidPower,
        ] {
            let err = DeferredFault::Arithmetic(op, "failure".into());
            let value = Value::Lazy(LazySet::new(Lazy::FailedFilter(
                int_set(&[1]),
                budget.items(vec![]).unwrap(),
                err.clone(),
            )));
            let mut buf = Vec::new();
            let mut fresh = false;
            encode_value(&mut buf, &value, 0, &mut fresh);
            let Value::Lazy(lazy) = decode_value(&buf, &[], &Interner::default(), budget).unwrap()
            else {
                panic!("expected a lazy filter")
            };
            assert!(matches!(lazy.as_ref(), Lazy::FailedFilter(_, _, decoded) if decoded == &err));
        }
    }

    #[test]
    fn wire_equates_empty_records_and_sequences_without_losing_identity() {
        let b = Budget::OUTSIDE_EVAL;
        let i = Interner::default();
        let record = Value::insertion_record(vec![], b).unwrap();
        record.normalize_order().unwrap();
        for dom in [Dom::Tuple, Dom::Interval, Dom::Listed, Dom::Unbuilt] {
            let seq = Value::Seq(value::Items::empty(), dom);
            for (a, c) in [(&record, &seq), (&seq, &record)] {
                let mut buf = Vec::new();
                encode_value(&mut buf, a, 0, &mut false);
                buf.push(TAG_TRUE);
                let cand = [c.clone(), Value::Bool(true)];
                assert_eq!(a.hash64(), c.hash64());
                assert!(wire_eq_state(&buf, &[], &cand, &[], &i, b).unwrap());
                assert!(!wire_identical_state(&buf, &[], &cand, &[], &i, b).unwrap());
            }
        }
    }

    #[test]
    fn wire_recognizes_the_same_graph_in_both_string_key_layouts() {
        let b = Budget::OUTSIDE_EVAL;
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
            assert!(!wire_identical_state(&buf, &[], state, &atoms, &i, b).unwrap());
        }
    }

    #[test]
    fn wire_round_trips_domain_and_iteration_order() {
        let b = Budget::OUTSIDE_EVAL;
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
            assert_eq!(
                wire_identical_state(&buf, &[], cand, &atoms, &i, b).unwrap(),
                f.identical(&listed)
            );
            buf.push(TAG_TRUE);
            let mut r = WireReader::new(&buf);
            skip_value(&mut r);
            assert_eq!(r.u8(), TAG_TRUE);
        }
    }

    #[test]
    fn wire_preserves_the_literal_listing_and_structural_key() {
        let b = Budget::OUTSIDE_EVAL;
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
                decode_value(&buf, &[], &Interner::default(), Budget::OUTSIDE_EVAL).unwrap();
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
        let budget = Budget::OUTSIDE_EVAL;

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
