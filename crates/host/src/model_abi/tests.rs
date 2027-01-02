//! Generated models bridged through tables of each version answer as they do compiled in, and a
//! table or callback that breaks the ABI is refused or stops the run

use std::cell::Cell;
use std::ffi::c_void;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, Ordering};

use color_eyre::eyre::Result;
use serde_json::{Value, json};
use warpspec_abi::{
    ABI_VERSION, KIND_FUN, KIND_REC, KIND_SEQ, KIND_SET, MAX_WORDS, SUCC_CONSTRAINED, SUCC_KEPT, SUCC_OVERFLOW, SUCC_PRUNED, StopReason,
};

use super::advised;
use super::code::items;
use super::decode::model;
use super::table::*;
use crate::bfs::test_support::breadth_first;
use crate::compiled::{InitOrder, Model, ModelFacts, Properties, PrunedFacts, run_alone, run_alone_wide};
use crate::generated::{self, GenArgs, GenSink, InitReplay, InitStop, ModelCode, NextOverflow, OverflowAction, Spec, Stopped, WithModel};
use crate::trace;
use crate::{CHECK_THE_SPEC, HostStop};

/// The model ABI's view of a compiled-in model `P`, so a run through `DynamicSpec` can be
/// held against the run of `P` itself
struct Bridge<P>(std::marker::PhantomData<P>);

fn strs(xs: &[&'static str]) -> *const StrRef {
    Vec::leak(xs.iter().map(|s| StrRef { ptr: s.as_ptr(), len: s.len() }).collect()).as_ptr()
}

fn str_ref(s: &'static str) -> StrRef {
    StrRef { ptr: s.as_ptr(), len: s.len() }
}

fn u32s(xs: &'static [u32]) -> U32Slice {
    U32Slice { ptr: xs.as_ptr(), len: xs.len() }
}

thread_local! {
    /// Set while a bridge `successors` or `traced_successors` call runs on this thread
    static EMITTING: Cell<bool> = const { Cell::new(false) };
}

/// Whether the runner ever called into a bridge model from inside its emit callback,
/// which a model holding a lock across `successors` would deadlock on
static REENTERED: AtomicBool = AtomicBool::new(false);

/// Whether a generated model returned a successor count other than its sink's events
static MISCOUNTED: AtomicBool = AtomicBool::new(false);

/// Notes a call into the model; one made while it is emitting is a reentry
fn enter() {
    if EMITTING.get() {
        REENTERED.store(true, Ordering::Relaxed);
    }
}

/// Runs `f` as the body of an emitting callback
fn emitting<T>(f: impl FnOnce() -> T) -> T {
    enter();
    EMITTING.set(true);
    let out = f();
    EMITTING.set(false);
    out
}

thread_local! {
    /// The bridge's batch buffers: kept states and events
    static BATCH: std::cell::RefCell<(Vec<u64>, Vec<u64>)> = const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
}

/// Records a `successors` event as a batch event, a kept state's words after it
unsafe extern "C" fn record(user: *mut c_void, kind: u32, state: *const u64) {
    let events = unsafe { &mut *user.cast::<Vec<u64>>() };
    match kind {
        SUCC_PRUNED => events.push(u64::from(kind) | (unsafe { state.read() } << 32)),
        _ => events.push(u64::from(kind)),
    }
    if kind == SUCC_KEPT {
        // the bridge's states are W words, as the batch's are
        let words = unsafe { std::slice::from_raw_parts(state, BRIDGE_WORDS.get()) };
        events.extend_from_slice(words);
    }
}

thread_local! {
    /// The width of the states the bridge on this thread emits
    static BRIDGE_WORDS: Cell<usize> = const { Cell::new(0) };
}

/// Forwards a generated model's sink calls as ABI successor events
struct Fwd {
    emit: EmitSuccessor,
    user: *mut c_void,
    pending: bool,
    events: usize,
}

impl Fwd {
    fn flush(&mut self) {
        if std::mem::take(&mut self.pending) {
            unsafe { (self.emit)(self.user, SUCC_CONSTRAINED, std::ptr::null()) };
        }
    }
}

impl<St: AsRef<[u64]>> GenSink<St> for Fwd {

    fn generated(&mut self) {
        self.flush();
        self.pending = true;
        self.events += 1;
    }

    fn emit(&mut self, s: &St) {
        self.pending = false;
        unsafe { (self.emit)(self.user, SUCC_KEPT, s.as_ref().as_ptr()) };
    }

    fn overflow(&mut self) {
        self.pending = false;
        unsafe { (self.emit)(self.user, SUCC_OVERFLOW, std::ptr::null()) };
    }

    fn pruned(&mut self, code: u32) {
        self.flush();
        let word = u64::from(code);
        unsafe { (self.emit)(self.user, SUCC_PRUNED, &word) };
    }
}

/// Visits `v` depth first, as a model's `decode_var` does
fn put(v: &trace::Val, vis: &ValueVisitor, user: *mut c_void) {
    unsafe {
        match v {
            trace::Val::Int(i) => (vis.int)(user, *i),
            trace::Val::Bool(b) => (vis.boolean)(user, *b),
            trace::Val::Str(s) => (vis.string)(user, str_ref(s)),
            trace::Val::Model(s) => (vis.model_value)(user, str_ref(s)),
            trace::Val::Set(xs) | trace::Val::Seq(xs) => {
                (vis.open)(user, if matches!(v, trace::Val::Set(_)) { KIND_SET } else { KIND_SEQ });
                xs.iter().for_each(|x| put(x, vis, user));
                (vis.close)(user);
            }
            trace::Val::Rec(fs) => {
                (vis.open)(user, KIND_REC);
                for (n, x) in fs {
                    (vis.field)(user, str_ref(n));
                    put(x, vis, user);
                }
                (vis.close)(user);
            }
            trace::Val::Fun(kv) => {
                (vis.open)(user, KIND_FUN);
                for (k, x) in kv {
                    put(k, vis, user);
                    put(x, vis, user);
                }
                (vis.close)(user);
            }
        }
    }
}

impl<P: Spec> Bridge<P> {
    fn state(s: *const u64) -> P::St {
        P::load(unsafe { std::slice::from_raw_parts(s, P::W) })
    }

    unsafe extern "C" fn init(_: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
        for s in P::init() {
            unsafe { emit(user, s.as_ref().as_ptr()) };
        }
        0
    }

    unsafe extern "C" fn successors(_: *mut c_void, s: *const u64, emit: EmitSuccessor, user: *mut c_void) -> u32 {
        emitting(|| {
            let mut f = Fwd { emit, user, pending: false, events: 0 };
            let n = P::successors(&Self::state(s), false, &mut f);
            f.flush();
            // the ABI counts a state's events in place of this count
            if n as usize != f.events {
                MISCOUNTED.store(true, Ordering::Relaxed);
            }
            0
        })
    }

    /// `successors`' events handed over as one batch, the events left out when every one
    /// keeps a successor
    unsafe extern "C" fn successors_batch(ctx: *mut c_void, s: *const u64, out: *mut SuccessorBatch) -> u32 {
        BATCH.with_borrow_mut(|(kept, events)| {
            kept.clear();
            events.clear();
            BRIDGE_WORDS.set(P::W);
            let status = unsafe { Self::successors(ctx, s, record, (&raw mut *events).cast()) };
            // `record` keeps a kept state's words after its event, so split them out
            let mut tags = Vec::with_capacity(events.len());
            let mut at = 0;
            while at < events.len() {
                let ev = events[at];
                tags.push(ev);
                at += 1;
                if ev as u32 == SUCC_KEPT {
                    kept.extend_from_slice(&events[at..at + P::W]);
                    at += P::W;
                }
            }
            let n_kept = kept.len() / P::W;
            *events = tags;
            let plain = events.iter().all(|&e| e as u32 == SUCC_KEPT);
            unsafe {
                out.write(SuccessorBatch {
                    kept: kept.as_ptr(),
                    n_kept,
                    events: if plain { std::ptr::null() } else { events.as_ptr() },
                    n_events: if plain { 0 } else { events.len() },
                })
            };
            status
        })
    }

    unsafe extern "C" fn traced(_: *mut c_void, s: *const u64, emit: EmitTraced, user: *mut c_void) -> u32 {
        emitting(|| P::traced_successors(&Self::state(s), &mut |k, t| unsafe { emit(user, k, t.as_ref().as_ptr()) }));
        0
    }

    // the runner checks each build inside emit, as the ABI lets it, so this is no reentry
    unsafe extern "C" fn traced_ordered(_: *mut c_void, s: *const u64, emit: EmitBuild, user: *mut c_void) -> u32 {
        enter();
        let mut count = 0u32;
        let walk = P::ordered_builds(&Self::state(s), &mut |b| {
            count = count.saturating_add(b.copies);
            let (outcome, code, site) = b.outcome.operands();
            // SAFETY: the ABI's emit contract
            unsafe { emit(user, b.slot, b.copies, outcome, code, site, b.cursor.as_ptr(), b.cursor.len(), b.state.as_ref().as_ptr()) != 0 }
        });
        match walk {
            crate::generated::OrderedWalk::Walked(_) => count,
            // a generated model without the walk reports none, which the runner refuses
            crate::generated::OrderedWalk::Missing | crate::generated::OrderedWalk::Malformed => u32::MAX,
        }
    }

    unsafe extern "C" fn overflow_slot(_: *mut c_void, s: *const u64) -> u32 {
        enter();
        match P::overflow_action(&Self::state(s), crate::trace::PrunedChecks::Checked) {
            Some(OverflowAction::Slot { slot, .. }) => slot + 1,
            Some(OverflowAction::Unnamed) | None => 0,
        }
    }

    unsafe extern "C" fn overflow_fault(_: *mut c_void, s: *const u64) -> u32 {
        enter();
        match P::overflow_action(&Self::state(s), crate::trace::PrunedChecks::Checked) {
            Some(OverflowAction::Slot { fault, stage, .. }) => fault.code() | stage.flag(),
            Some(OverflowAction::Unnamed) | None => 0,
        }
    }

    unsafe extern "C" fn overflow_next(_: *mut c_void, s: *const u64, slot_out: *mut u32) -> u32 {
        enter();
        match P::next_overflow_action(&Self::state(s), crate::trace::PrunedChecks::Checked) {
            crate::generated::NextOverflow::Action(OverflowAction::Slot { slot, fault, site, .. }) => {
                // SAFETY: the ABI's overflow_next contract passes a writable slot_out
                unsafe { *slot_out = slot };
                warpspec_abi::fault::NextFault::from_build(fault.code(), site).code()
            }
            _ => 0,
        }
    }

    unsafe extern "C" fn overflow_site(_: *mut c_void, s: *const u64) -> u64 {
        enter();
        match P::overflow_action(&Self::state(s), crate::trace::PrunedChecks::Checked) {
            Some(OverflowAction::Slot { site: Some(site), .. }) => site + 1,
            _ => 0,
        }
    }

    /// The model's invariant code, whose flags are the ABI's
    unsafe extern "C" fn invariants(_: *mut c_void, s: *const u64) -> u32 {
        enter();
        P::invariants_hold(&Self::state(s))
    }

    /// The code `invariant_failures` gives invariant `k`
    unsafe extern "C" fn invariant_failed(_: *mut c_void, s: *const u64, k: u32) -> u32 {
        enter();
        let mut out = 0;
        P::invariant_failures(&Self::state(s), &mut |c| {
            if warpspec_abi::decode_inv_code(c).is_some_and(|d| d.index + 1 == k as usize) {
                out = c;
            }
        });
        out
    }

    unsafe extern "C" fn decode(_: *mut c_void, s: *const u64, i: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
        enter();
        match P::decode_var(&Self::state(s), i) {
            Ok(val) => {
                put(&val, unsafe { &*v }, user);
                0
            }
            Err(_) => 1,
        }
    }

    unsafe extern "C" fn live_state(_: *mut c_void, s: *const u64, init: bool, out: *mut u64) -> u32 {
        enter();
        let n = P::meta().live.state_atoms.div_ceil(64).max(1);
        P::live_state(&Self::state(s), init, unsafe { std::slice::from_raw_parts_mut(out, n) })
    }

    unsafe extern "C" fn live_step(_: *mut c_void, s: *const u64, t: *const u64, real: bool, out: *mut u64) -> u32 {
        enter();
        let n = P::meta().live.step_atoms.div_ceil(64).max(1);
        P::live_step(&Self::state(s), &Self::state(t), real, unsafe { std::slice::from_raw_parts_mut(out, n) })
    }

    unsafe extern "C" fn live_tableau(_: *mut c_void, s: *const u64, out: *mut u64) -> u32 {
        enter();
        let n = P::meta().live.state_atoms.div_ceil(64).max(1);
        P::live_tableau(&Self::state(s), unsafe { std::slice::from_raw_parts_mut(out, n) })
    }

    unsafe extern "C" fn action_fault(_: *mut c_void, s: *const u64, t: *const u64) -> u32 {
        enter();
        P::step_fault(&Self::state(s), &Self::state(t))
    }

    unsafe extern "C" fn fingerprint(_: *mut c_void, s: *const u64) -> u64 {
        enter();
        P::fingerprint(&Self::state(s))
    }

    unsafe extern "C" fn fingerprint_hi(_: *mut c_void, s: *const u64) -> u64 {
        enter();
        P::fingerprint_hi(&Self::state(s))
    }

    unsafe extern "C" fn traced_pruned(_: *mut c_void, s: *const u64, emit: EmitPruned, user: *mut c_void) -> u32 {
        emitting(|| P::traced_pruned(&Self::state(s), &mut |k, c, it| unsafe { emit(user, k, c, it.as_ptr(), it.len()) }));
        0
    }

    fn visit(r: Result<trace::Val>, v: *const ValueVisitor, user: *mut c_void) -> u32 {
        match r {
            Ok(val) => {
                put(&val, unsafe { &*v }, user);
                0
            }
            Err(_) => 1,
        }
    }

    unsafe extern "C" fn decode_pruned(_: *mut c_void, s: *const u64, k: u32, it: *const u64, it_len: usize, i: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
        enter();
        let it = unsafe { items(it, it_len, "it") }.expect("a cursor");
        Self::visit(P::decode_pruned_var(&Self::state(s), k, it, i), v, user)
    }

    unsafe extern "C" fn decode_init_pruned(_: *mut c_void, j: usize, i: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
        enter();
        Self::visit(P::decode_init_pruned_var(j, i), v, user)
    }

    unsafe extern "C" fn decode_overflow(_: *mut c_void, s: *const u64, i: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
        enter();
        Self::visit(P::decode_overflow_var(&Self::state(s), crate::trace::PrunedChecks::Checked, i), v, user)
    }

    /// The table, fingerprinting through the model's own hash when `own_fp` is set and
    /// through the runner's default otherwise
    fn vtable(own_fp: bool) -> *mut ModelVTable {
        let m = P::meta();
        let l = &m.live;
        let liveness = if l.on {
            let checks = l.checks.iter().map(|&(property, nodes, accepting)| LivenessCheck {
                property: str_ref(property),
                nodes: Vec::leak(nodes.iter().map(|&(initial, lits, succ)| TableauNode { initial, literals: u32s(lits), successors: u32s(succ) }).collect()).as_ptr(),
                n_nodes: nodes.len(),
                accepting: Vec::leak(accepting.iter().map(|a| u32s(a)).collect()).as_ptr(),
                n_accepting: accepting.len(),
            });
            let props = |ps: &'static [(&'static str, u32)]| Vec::leak(ps.iter().map(|&(p, atom)| PropertyAtom { property: str_ref(p), atom }).collect()).as_ptr();
            Box::leak(Box::new(LivenessTables {
                n_state_atoms: l.state_atoms,
                n_step_atoms: l.step_atoms,
                atom_names: strs(l.atom_names),
                fairness: Vec::leak(l.fair.iter().map(|&(strong, enabled_atom, step_atom)| Fairness { strong, enabled_atom, step_atom }).collect()).as_ptr(),
                n_fairness: l.fair.len(),
                init: props(l.init),
                n_init: l.init.len(),
                action: props(l.action),
                n_action: l.action.len(),
                checks: Vec::leak(checks.collect()).as_ptr(),
                n_checks: l.checks.len(),
                tableau_atoms: l.tableau.unwrap_or(&[]).as_ptr(),
                n_tableau_atoms: l.tableau.unwrap_or(&[]).len(),
            })) as *const LivenessTables
        } else {
            std::ptr::null()
        };
        let meta = Box::into_raw(Box::new(ModelAbiMeta {
            words: P::W,
            name: str_ref(m.name),
            check_deadlock: m.check_deadlock,
            has_symmetry: false,
            has_view: m.view,
            init_generated: m.init_generated,
            var_names: strs(m.var_names),
            n_vars: m.var_names.len(),
            slot_names: strs(m.slot_names),
            n_slots: m.slot_names.len(),
            invariant_names: strs(m.invariant_names),
            n_invariants: m.invariant_names.len(),
            liveness,
        }));
        Box::into_raw(Box::new(ModelVTable {
            abi_version: ABI_VERSION,
            meta,
            ctx: std::ptr::null_mut(),
            init: Some(Self::init),
            successors: Some(Self::successors),
            traced_successors: Some(Self::traced),
            invariants_hold: Some(Self::invariants),
            decode_var: Some(Self::decode),
            fingerprint: own_fp.then_some(Self::fingerprint as _),
            fingerprint_hi: own_fp.then_some(Self::fingerprint_hi as _),
            tlc_action_ids: u32s(m.tlc_action_ids),
            canonicalize: None,
            live_state: l.on.then_some(Self::live_state as _),
            live_step: l.on.then_some(Self::live_step as _),
            overflow_slot: Some(Self::overflow_slot),
            overflow_fault: Some(Self::overflow_fault),
            action_fault: Some(Self::action_fault),
            init_error: str_ref(match P::meta().init_error {
                Some(InitStop::Generation { message: m, .. } | InitStop::Eval(m)) => m,
                Some(InitStop::View | InitStop::Constraint(_)) | None => "",
            }),
            runtime: std::ptr::null(),
            pruned: if m.pruned_checks {
                Box::leak(Box::new(ModelPruned {
                    init_codes: u32s(m.init_pruned),
                    traced: Some(Self::traced_pruned),
                    decode_var: Some(Self::decode_pruned),
                    decode_init_var: Some(Self::decode_init_pruned),
                }))
            } else {
                std::ptr::null()
            },
            invariant_failed: Some(Self::invariant_failed),
            intern: std::ptr::null(),
            successors_batch: None,
            overflow_site: Some(Self::overflow_site),
            live_tableau: l.on.then_some(Self::live_tableau as _),
            init_at: u32s(match m.init_replay {
                InitReplay::Indexed(at) => at,
                InitReplay::AllBeforeFirstCheck => &[],
            }),
            live_solutions: if l.on {
                let sols: Vec<LiveSolutionAbi> = l
                    .solutions
                    .iter()
                    .map(|&(action, state, init_nodes, nodes)| {
                        let nodes: Vec<U32Slice> = nodes.iter().map(|n| u32s(n)).collect();
                        let n_nodes = nodes.len();
                        LiveSolutionAbi {
                            action: u32s(action),
                            state: u32s(state),
                            init_nodes,
                            nodes: Vec::leak(nodes).as_ptr(),
                            n_nodes,
                        }
                    })
                    .collect();
                let n_solutions = sols.len();
                Box::leak(Box::new(LiveSolutions {
                    solutions: Vec::leak(sols).as_ptr(),
                    n_solutions,
                }))
            } else {
                std::ptr::null()
            },
            decode_overflow_var: Some(Self::decode_overflow),
            overflow_next: Some(Self::overflow_next),
            init_constraint_error: str_ref(match P::meta().init_error {
                Some(InitStop::Constraint(m)) => m,
                Some(InitStop::View | InitStop::Eval(_) | InitStop::Generation { .. }) | None => "",
            }),
            live_safety_sinks: if l.on { u32s(l.safety_sinks) } else { u32s(&[]) },
            traced_ordered: Some(Self::traced_ordered),
        }))
    }
}

/// The model behind `table`, which no library file backs
fn opened(table: *const ModelVTable) -> Result<Model> {
    // SAFETY: the tests' tables and everything they point at live for the whole process
    unsafe { model(table, None, ModelCode::Library(7)) }
}

/// `P`'s table with `edit` made to it
fn edited<P: Spec>(edit: impl FnOnce(&mut ModelVTable, &mut ModelAbiMeta)) -> *const ModelVTable {
    let table = Bridge::<P>::vtable(true);
    // SAFETY: `vtable` leaks the table and its metadata, both allocated to be written, which
    // nothing else reads yet
    unsafe {
        let meta = (*table).meta.cast_mut();
        edit(&mut *table, &mut *meta);
    }
    table
}

fn facts<P: Spec>(edit: impl FnOnce(&mut ModelVTable, &mut ModelAbiMeta)) -> ModelFacts {
    let model = opened(edited::<P>(edit)).expect("a table");
    ModelFacts::clone(&model.facts)
}

fn args() -> GenArgs {
    crate::bfs::test_support::args("")
}

/// A run's result with its timings left out, or the way it stopped
fn outcome(r: Result<Value>) -> String {
    fn strip(v: &mut Value) {
        match v {
            Value::Object(m) => {
                // the liveness arrays' bytes depend, past a violation, on how many checks
                // the parallel workers had started before it stopped them, and the index on
                // what only a compiled-in model says of its key
                m.retain(|k, _| !(k == "seconds" || k.ends_with("_s") || k.ends_with("per_s") || k == "peak_rss" || k == "array_bytes" || k == "index"));
                m.values_mut().for_each(strip);
            }
            Value::Array(xs) => xs.iter_mut().for_each(strip),
            _ => {}
        }
    }
    match r {
        Ok(mut v) => {
            strip(&mut v);
            v.to_string()
        }
        Err(e) => match e.downcast::<Stopped>() {
            Ok(s) => format!(
                "stopped cause={:?} other={}\n{}\n{}",
                s.cause,
                s.other,
                s.rendered().map_or("", |t| t.text.as_str()),
                s.rendered().map_or(Value::Null, |t| t.json.clone())
            ),
            Err(e) => format!("error: {e:#}"),
        },
    }
}

fn run<F: WithModel<Out = Result<Value>>>(table: *const ModelVTable, run: F) -> Result<Value> {
    advised(run_alone(|| opened(table), Properties::Checked, generated::Settled(run)))?
}

/// A breadth-first search of the model behind `table` on four workers
fn search(table: *const ModelVTable) -> Result<Value> {
    run(table, breadth_first(&args(), 4))
}

/// Why a run gave no answer
fn refused(r: Result<Value>) -> String {
    let stop = r.expect_err("no answer").downcast::<HostStop>().unwrap_or_else(|e| panic!("{e:#}"));
    assert_eq!(stop.reason, StopReason::Unsupported, "{}", stop.message);
    stop.message.strip_suffix(CHECK_THE_SPEC).unwrap_or_else(|| panic!("no advice: {}", stop.message)).to_owned()
}

struct Dfid;

impl WithModel for Dfid {
    type Out = Result<Value>;

    fn run<P: Spec>(self) -> Result<Value> {
        crate::dfid::run::<P>(false, 6, true, P::meta().check_deadlock)
    }
}

struct Walks;

impl WithModel for Walks {
    type Out = Result<Value>;

    fn run<P: Spec>(self) -> Result<Value> {
        // a fixed seed walks the same behaviors on one worker, so both runs see the same states
        let sim = crate::simulate::SimArgs { num_traces: 200, depth: 20, seed: Some(11), replay: None, refuse_draws: false };
        crate::simulate::run::<P>(&GenArgs { skip_liveness: true, ..args() }, 1, &sim)
    }
}

/// `P` answers the same compiled in and through a table of each of `versions`, with and without
/// its own fingerprint and its successors in one call, on every kind of search
fn same<P: Spec>(versions: &[u32]) {
    let _runtime = crate::rt::test_support::runtime_alone();
    let name = P::meta().name;
    let args = args();
    let bfs = outcome(breadth_first(&args, 4).run::<P>());
    assert!(!bfs.starts_with("error"), "{name}: {bfs}");
    let walks = outcome(Walks.run::<P>());
    let limited = (!P::meta().live.checks_temporal()).then(|| outcome(Dfid.run::<P>()));
    for &version in versions {
        for (own_fp, batch) in [(true, false), (false, false), (true, version >= 9)] {
            let table = Bridge::<P>::vtable(own_fp);
            // SAFETY: `vtable` leaks the table, which nothing else reads yet
            unsafe {
                (*table).abi_version = version;
                if batch {
                    (*table).successors_batch = Some(Bridge::<P>::successors_batch);
                }
            }
            let at = format!("{name} in version {version} (own fingerprint: {own_fp}, batch: {batch})");
            assert_eq!(outcome(search(table)), bfs, "{at}");
            assert_eq!(outcome(run(table, Walks)), walks, "{at} --simulate");
            if let Some(want) = &limited {
                assert_eq!(&outcome(run(table, Dfid)), want, "{at} --dfid");
            }
            if !own_fp || version >= 17 {
                let wide = GenArgs { fp128: true, ..crate::bfs::test_support::args("") };
                let got = run_alone_wide(|| opened(table), Properties::Checked, breadth_first(&wide, 4)).and_then(|r| r);
                assert_eq!(outcome(got), bfs, "{at} --fp128");
            }
        }
    }
    assert!(!REENTERED.load(Ordering::Relaxed), "{name}: the runner called the model from inside its emit callback");
    assert!(!MISCOUNTED.load(Ordering::Relaxed), "{name}: a successor count differed from the events");
}

/// The versions that place everything a search of a model without PROPERTIES reports
const SAFETY: [u32; 6] = [ABI_VERSION, 17, 15, 9, 6, 3];
/// The versions that list TLC's liveness solutions
const TEMPORAL: [u32; 4] = [ABI_VERSION, 17, 15, 13];

#[test]
fn violations_deadlocks_and_values_match_in_every_version() {
    same::<generated::trace_diehard::Params>(&SAFETY);
    same::<generated::trace_rich::Params>(&SAFETY);
    same::<generated::trace_deadlock::Params>(&SAFETY);
    same::<generated::trace_twoinv::Params>(&SAFETY);
    same::<generated::trace_hanoi::Params>(&[17]);
}

#[test]
fn pruned_checks_match_in_every_version_that_has_them() {
    use crate::search::test_support::{family, pruned};
    same::<pruned::Params>(&[ABI_VERSION, 17, 15, 6, 5]);
    same::<family::Params>(&[17, 5]);
    // the one pruned failure comes after every kept state passes, wherever Init has it
    same::<generated::trace_pruned_init::Params>(&[17, 12, 11, 5]);
    same::<generated::spill_all_pruned::Params>(&[17, 5]);
}

#[test]
fn liveness_matches_in_every_version_that_lists_its_solutions() {
    same::<generated::live_weak::Params>(&TEMPORAL);
    same::<generated::live_unfair::Params>(&TEMPORAL);
    same::<generated::live_stayslow::Params>(&[17]);
    same::<generated::live_eachdone::Params>(&[17]);
    same::<generated::live_loop::Params>(&[17]);
    same::<generated::live_anglestutter::Params>(&[17]);
}

/// What the run reports of the error that stops it is what the table's version can say
#[test]
fn an_error_is_told_as_far_as_the_version_tells_it() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = crate::search::test_support::div::Params;
    let stopped = |table| {
        let stop = search(table).expect_err("the run stops").downcast::<Stopped>().expect("a counterexample");
        let shown = stop.rendered().expect("a trace");
        (shown.json["violation"].clone(), shown.json["trace"].clone(), shown.text.clone())
    };
    let args = args();
    let stop = breadth_first(&args, 4).run::<P>().expect_err("the run stops").downcast::<Stopped>().expect("a counterexample");
    let own = stop.rendered().expect("a trace");
    let module = json!({"kind": "evaluation error", "name": "Up", "raised": "module", "site": 0, "stage": "next"});
    assert_eq!(own.json["violation"], module);
    for version in [ABI_VERSION, 17, 15] {
        let told = stopped(edited::<P>(|v, _| v.abi_version = version));
        assert_eq!(told, (module.clone(), own.json["trace"].clone(), own.text.clone()), "version {version}");
    }
    // version 9 ends before `overflow_site`, and its codes flag no standard module's error
    let (violation, states, _) = stopped(edited::<P>(|v, _| {
        v.abi_version = 9;
        v.overflow_site = Some(unread_site);
    }));
    assert_eq!(violation, json!({"kind": "evaluation error", "name": "Up", "raised": "error", "stage": "next"}));
    assert_eq!(states, own.json["trace"]);
    let (violation, states, text) = stopped(edited::<P>(|v, _| v.overflow_slot = None));
    assert_eq!(violation, json!({"kind": "encoding overflow", "name": null}));
    assert_eq!(states, own.json["trace"]);
    assert!(text.starts_with("Error: Encoding overflow computing a successor of state 2.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n"), "{text}");
}

/// Versions 1 and 2 do not say where among the successors a build failed, so a run answers
/// until one does
#[test]
fn a_failed_build_no_version_places_gives_no_verdict() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type Fails = generated::trace_overflow::Params;
    type Builds = generated::trace_diehard::Params;
    let args = args();
    let want = outcome(breadth_first(&args, 4).run::<Builds>());
    for version in [1, 2] {
        let old = |v: &mut ModelVTable| {
            v.abi_version = version;
            if version == 1 {
                v.overflow_slot = Some(unread_slot);
            }
        };
        let why = refused(search(edited::<Fails>(|v, _| old(v))));
        assert!(why.contains("a model ABI version before 3"), "version {version}: {why}");
        assert_eq!(outcome(search(edited::<Builds>(|v, _| old(v)))), want, "version {version}");
    }
}

unsafe extern "C" fn unread_site(_: *mut c_void, _: *const u64) -> u64 {
    panic!("a table before version 10 has no overflow_site")
}

unsafe extern "C" fn unread_slot(_: *mut c_void, _: *const u64) -> u32 {
    panic!("a version 1 table has no overflow_slot")
}

/// A library that prunes states and gives no `pruned` table does not say whether it checks
/// them, so only a run that had nothing to check on them answers
#[test]
fn skipped_checks_give_no_verdict() {
    use crate::search::test_support::pruned;
    let _runtime = crate::rt::test_support::runtime_alone();
    for version in [ABI_VERSION, 17, 5, 4] {
        let skipped = |v: &mut ModelVTable| {
            v.abi_version = version;
            v.pruned = std::ptr::null();
            v.successors = Some(unchecked::<pruned::Params>);
            v.traced_ordered = None;
        };
        let why = refused(search(edited::<pruned::Params>(|v, _| skipped(v))));
        assert!(why.contains("does not say that it checks them"), "version {version}: {why}");
        // with no invariant there is no check to skip
        let answer = search(edited::<pruned::Params>(|v, m| {
            skipped(v);
            m.n_invariants = 0;
            v.invariants_hold = Some(holds);
        }));
        assert!(answer.expect("an answer")["distinct"].as_u64() > Some(0), "version {version}");
    }
}

/// `P`'s successors with its pruned states' failures left out
unsafe extern "C" fn unchecked<P: Spec>(ctx: *mut c_void, s: *const u64, emit: EmitSuccessor, user: *mut c_void) -> u32 {
    struct To(EmitSuccessor, *mut c_void);
    unsafe extern "C" fn forward(user: *mut c_void, kind: u32, state: *const u64) {
        if kind != SUCC_PRUNED {
            // SAFETY: `user` is the `To` below
            let to = unsafe { &*user.cast::<To>() };
            // SAFETY: the runner's own emit contract
            unsafe { (to.0)(to.1, kind, state) };
        }
    }
    let mut to = To(emit, user);
    // SAFETY: `to` outlives the call
    unsafe { Bridge::<P>::successors(ctx, s, forward, (&raw mut to).cast()) }
}

/// `P`'s successors with its pruned states ahead of the kept ones and their failures after all
unsafe extern "C" fn late<P: Spec>(ctx: *mut c_void, s: *const u64, emit: EmitSuccessor, user: *mut c_void) -> u32 {
    struct To(EmitSuccessor, *mut c_void, Vec<Vec<u64>>, Vec<u64>);
    unsafe extern "C" fn forward<P: Spec>(user: *mut c_void, kind: u32, state: *const u64) {
        // SAFETY: `user` is the `To` below
        let to = unsafe { &mut *user.cast::<To>() };
        match kind {
            // SAFETY: a kept event points at a state
            SUCC_KEPT => to.2.push(unsafe { std::slice::from_raw_parts(state, P::words()) }.to_vec()),
            // SAFETY: a pruned event points at its code
            SUCC_PRUNED => to.3.push(unsafe { state.read() }),
            // SAFETY: the runner's own emit contract
            _ => unsafe { (to.0)(to.1, kind, state) },
        }
    }
    let mut to = To(emit, user, Vec::new(), Vec::new());
    // SAFETY: `to` outlives the call
    let status = unsafe { Bridge::<P>::successors(ctx, s, forward::<P>, (&raw mut to).cast()) };
    for state in &to.2 {
        // SAFETY: the runner's own emit contract
        unsafe { emit(user, SUCC_KEPT, state.as_ptr()) };
    }
    for code in &to.3 {
        // SAFETY: the runner's own emit contract
        unsafe { emit(user, SUCC_PRUNED, code) };
    }
    status
}

/// A pruned successor's failure apart from it tells no order of the checks, unless the ordered
/// walk does
#[test]
fn a_failure_apart_from_its_successor_gives_no_verdict() {
    use crate::search::test_support::pruned;
    let _runtime = crate::rt::test_support::runtime_alone();
    let args = args();
    let want = outcome(breadth_first(&args, 4).run::<pruned::Params>());
    for version in [5, 17] {
        let why = refused(search(edited::<pruned::Params>(|v, _| {
            v.abi_version = version;
            v.successors = Some(late::<pruned::Params>);
        })));
        assert!(why.contains("failure away from the successor"), "version {version}: {why}");
    }
    assert_eq!(outcome(search(edited::<pruned::Params>(|v, _| v.successors = Some(late::<pruned::Params>)))), want);
}

/// Before version 12 no initial state has a place in Init's order, which decides the first
/// failure once the constraints discard one that fails too
#[test]
fn an_initial_failure_no_version_places_gives_no_verdict() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = generated::trace_pruned_init::Params;
    unsafe extern "C" fn second_fails(_: *mut c_void, s: *const u64) -> u32 {
        // SAFETY: the runner passes a state of one word
        u32::from(unsafe { s.read() } == 1)
    }
    let kept_fails = |version| {
        edited::<P>(|v, _| {
            v.abi_version = version;
            v.invariants_hold = Some(second_fails);
        })
    };
    for version in [5, 11] {
        let why = refused(search(kept_fails(version)));
        assert!(why.contains("a model ABI version before 12"), "version {version}: {why}");
    }
    let stop = search(kept_fails(12)).expect_err("a violation").downcast::<Stopped>().expect("a counterexample");
    assert_eq!(stop.rendered().expect("a trace").json["violation"], json!({"kind": "invariant", "name": "Low"}));
}

unsafe extern "C" fn holds(_: *mut c_void, _: *const u64) -> u32 {
    0
}

/// Before version 11 a table does not say which atoms its tableaux read, which decides its
/// PROPERTIES under a VIEW
#[test]
fn a_views_liveness_needs_the_atoms_its_tableaux_read() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = generated::live_loop::Params;
    let viewed = |version| {
        edited::<P>(|v, m| {
            v.abi_version = version;
            m.has_view = true;
        })
    };
    // the fingerprint is the state's own, so the graph of views is the graph of states
    let args = args();
    let summary = |r: Result<Value>| {
        let v = r.expect("an answer");
        (v["status"].clone(), v["distinct"].clone(), v["lasso"].clone())
    };
    let want = summary(breadth_first(&args, 4).run::<P>());
    assert_eq!(want.2, json!({"stem": 1, "cycle": 2}));
    for version in [ABI_VERSION, 17, 13] {
        assert_eq!(summary(search(viewed(version))), want, "version {version}");
    }
    let both = edited::<P>(|_, m| {
        m.has_view = true;
        m.has_symmetry = true;
    });
    for (table, why) in [(viewed(10), "ABI version 11"), (both, "liveness PROPERTIES under both the cfg's VIEW and SYMMETRY are not supported")] {
        let stop = search(table).expect_err("no answer").downcast::<HostStop>().expect("a refusal");
        assert_eq!(stop.reason, StopReason::NeedSkipLiveness, "{}", stop.message);
        assert!(stop.message.contains(why), "{}", stop.message);
    }
}

/// A table that names no actions answers on the walk of its successors, as does one without
/// the ordered walk
#[test]
fn a_table_without_named_builds_answers() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = generated::trace_diehard::Params;
    let args = args();
    let want = outcome(breadth_first(&args, 4).run::<P>());
    assert_eq!(outcome(search(edited::<P>(|v, _| v.tlc_action_ids = u32s(&[])))), want);
    assert_eq!(outcome(search(edited::<P>(|v, _| v.traced_ordered = None))), want);
}

/// The claim `warpspec check` reads is admitted for a library that names no action too
#[test]
fn a_library_of_each_version_answers_a_claim() {
    use crate::generated::ClaimSearch;
    use warpspec_abi::wire::claim::{BfsExit, Search, SearchExit};
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = generated::trace_diehard::Params;
    let request = crate::search::test_support::request::<P>(Search::Bfs);
    let storage = crate::Storage::default();
    for version in [ABI_VERSION, 17, 11, 1] {
        let table = edited::<P>(|v, _| {
            v.abi_version = version;
            v.invariants_hold = Some(holds);
        });
        let search = ClaimSearch { model: P::meta().name, request: &request, storage: &storage };
        let exit = run_alone(|| opened(table), Properties::Checked, search).and_then(|r| r).expect("a claim");
        let SearchExit::Bfs(BfsExit::Finished { totals, .. }) = exit.claim().outcome() else { panic!("version {version}: {:?}", exit.claim().outcome()) };
        assert_eq!((totals.distinct, totals.generated, totals.diameter), (16, 97, 8), "version {version}");
    }
}

/// The first failing build in Next decides whether TLC rebuilds a trace's last step
#[test]
fn a_version_without_overflow_next_leaves_a_rebuild_unknown() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = generated::trace_overflow::Params;
    unsafe extern "C" fn in_constraint(_: *mut c_void, _: *const u64) -> u32 {
        generated::FAULT_CONSTRAINT | 3
    }
    unsafe extern "C" fn unread(_: *mut c_void, _: *const u64, _: *mut u32) -> u32 {
        panic!("a table before version 14 has no overflow_next")
    }
    let next = |edit: fn(&mut ModelVTable)| {
        let model = opened(edited::<P>(|v, _| edit(v))).unwrap();
        // state 2 is the one whose division fails
        model.code.first_next_failure(&[2]).unwrap()
    };
    assert!(matches!(next(|_| ()), NextOverflow::Action(OverflowAction::Slot { .. })));
    assert!(matches!(
        next(|v| {
            v.abi_version = 13;
            v.overflow_next = Some(unread);
        }),
        NextOverflow::Action(OverflowAction::Slot { .. })
    ));
    assert!(matches!(
        next(|v| {
            v.abi_version = 14;
            v.overflow_next = None;
            v.overflow_fault = Some(in_constraint);
        }),
        NextOverflow::Unknown { slot: 0 }
    ));
}

/// Through version 17 only the generated site tells a failed VIEW from an error of Next, which
/// `overflow_next` reports too
#[test]
fn a_released_library_names_a_failed_view_by_its_site() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = generated::trace_overflow::Params;
    unsafe extern "C" fn at_generated_site(_: *mut c_void, _: *const u64) -> u64 {
        warpspec_abi::GENERATED_SITE + 1
    }
    let failures = |version| {
        let model = opened(edited::<P>(|v, _| {
            v.abi_version = version;
            v.overflow_site = Some(at_generated_site);
        }))
        .unwrap();
        // state 2 is the one whose division fails
        (model.code.first_failure(&[2], true).unwrap(), model.code.first_next_failure(&[2]).unwrap())
    };
    for version in [14, 17] {
        let (first, next) = failures(version);
        let OverflowAction::Slot { slot, site, stage, .. } = first else { panic!("version {version}: {first:?}") };
        assert_eq!((slot, site, stage), (0, Some(warpspec_abi::GENERATED_SITE), generated::Stage::Fingerprint), "version {version}");
        assert_eq!(next, NextOverflow::Unknown { slot: 0 }, "version {version}");
    }
    let (first, next) = failures(ABI_VERSION);
    assert!(matches!(first, OverflowAction::Slot { slot: 0, stage: generated::Stage::Next, .. }), "{first:?}");
    assert!(matches!(next, NextOverflow::Action(OverflowAction::Slot { slot: 0, stage: generated::Stage::Next, .. })), "{next:?}");
}

#[test]
fn bad_tables_are_refused() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = generated::trace_diehard::Params;
    let refuse = |edit: &dyn Fn(&mut ModelVTable, &mut ModelAbiMeta), want: &str| {
        // the facts are parsed as the run starts
        let err = search(edited::<P>(|v, m| edit(v, m))).expect_err(want);
        assert!(format!("{err:#}").contains(want), "want {want:?}, got {err:#}");
    };
    for unknown in [0, 18, 19, 20, ABI_VERSION + 1, u32::MAX] {
        // a table of another version may be shorter than this one; only its version is read
        let short: &'static u64 = Box::leak(Box::new(u64::from(unknown)));
        let stop = opened(std::ptr::from_ref(short).cast()).err().expect("refused").downcast::<HostStop>().expect("a typed refusal");
        assert_eq!(stop.reason, StopReason::Unsupported);
        assert_eq!(stop.message, format!("built for model ABI version {unknown}, this runner reads versions 1 to 17 and {ABI_VERSION}"));
    }
    refuse(&|v, _| v.tlc_action_ids = u32s(&[0]), "TLC action count differs");
    refuse(&|v, _| v.tlc_action_ids = u32s(&[5, 4, 3, 2, 1, 0]), "TLC actions are out of order");
    refuse(&|_, m| m.words = 0, "a state of 0 words");
    refuse(&|_, m| m.words = MAX_WORDS + 1, &format!("a state of {} words", MAX_WORDS + 1));
    refuse(&|v, _| v.successors = None, "no successors callback");
    refuse(&|v, _| v.init = Some(null_init), "init emitted a null state");
    refuse(&|v, _| v.init = Some(misaligned_init), "init emitted a misaligned state");
    refuse(&|_, m| m.var_names = std::ptr::null(), "var_names: null pointer");
    refuse(&|_, m| m.n_vars = usize::MAX, "entries exceed the largest slice");
    refuse(&|_, m| m.name = StrRef { ptr: b"\xff".as_ptr(), len: 1 }, "name is not UTF-8");
    refuse(&|v, _| v.init_constraint_error = StrRef { ptr: b"\xff".as_ptr(), len: 1 }, "init_constraint_error is not UTF-8");
    let many: &'static [u32] = Vec::leak(vec![0; 99]);
    refuse(&|v, _| v.init_at = u32s(many), "init_at holds 99 places");
    refuse(&|v, _| v.intern = arena(None, Some(all_answered)), "the table has no intern.export callback");
    refuse(&|v, _| v.intern = arena(Some(export), None), "the table has no intern.unanswered callback");
    assert!(opened(std::ptr::null()).is_err());
    // a pruned initial state's code is 1 and up, with an invariant's index beside any flag
    for bad in [0, warpspec_abi::INV_EVAL_ERROR, warpspec_abi::PRUNED_PROPERTY, 1 << 31 | 1] {
        let codes: &'static [u32] = Vec::leak(vec![bad]);
        let table: &'static ModelPruned = Box::leak(Box::new(ModelPruned {
            init_codes: u32s(codes),
            traced: Some(Bridge::<P>::traced_pruned),
            decode_var: Some(Bridge::<P>::decode_pruned),
            decode_init_var: Some(Bridge::<P>::decode_init_pruned),
        }));
        refuse(&|v, _| v.pruned = table, "code");
    }
}

/// Bytes past the end of an older table are another object's, and are never read
#[test]
fn a_version_reads_only_its_own_fields() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = generated::trace_diehard::Params;
    let stray = U32Slice { ptr: std::ptr::dangling(), len: 99 };
    let old = facts::<P>(|v, _| {
        v.abi_version = 11;
        v.init_at = stray;
        v.live_solutions = std::ptr::dangling();
    });
    assert!(matches!(old.init_order, InitOrder::EffectsFirst));
    assert!(matches!(facts::<P>(|_, _| ()).init_order, InitOrder::Placed(_)));
    let arena_read = |version| opened(edited::<P>(|v, _| { v.abi_version = version; v.intern = arena(Some(export), Some(all_answered)); })).unwrap().code.arena().is_some();
    assert!(!arena_read(6));
    assert!(arena_read(7) && arena_read(17) && arena_read(ABI_VERSION));
    let constraint = |version| {
        facts::<P>(|v, _| {
            v.abi_version = version;
            v.init_constraint_error = str_ref("Error: the CONSTRAINT raised");
        })
        .init_stop
    };
    assert_eq!(constraint(14), None);
    assert_eq!(constraint(15), Some(InitStop::Constraint("Error: the CONSTRAINT raised")));

    // version 11's runtime table ends before `prints`, so a search that writes no register may
    // print
    unsafe extern "C" fn install(_: *mut c_void, _: *const crate::rt::Hooks) {}
    unsafe extern "C" fn start(_: *mut c_void) {}
    let prints = |version, one_worker, prints| {
        let runtime: &'static ModelRuntime = Box::leak(Box::new(ModelRuntime {
            install: Some(install),
            start: Some(start),
            one_worker,
            prints,
            recovery_known: true,
            init_reads: true,
            seeds: 3,
            recovery_through: U32Slice { ptr: std::ptr::null(), len: 0 },
        }));
        let r = facts::<P>(|v, _| {
            v.abi_version = version;
            v.runtime = runtime;
        })
        .runtime
        .expect("a runtime");
        (r.one_worker, r.prints, r.recovery.is_some())
    };
    assert_eq!(prints(11, false, false), (false, true, false));
    assert_eq!(prints(11, true, true), (true, false, false));
    assert_eq!(prints(17, false, false), (false, false, false));
    assert_eq!(prints(17, false, true), (false, true, false));
    assert_eq!(prints(ABI_VERSION, false, true), (false, true, true));

    // no table before 13 lists the liveness solutions, and none before 11 the tableau's atoms
    for old in [10, 11, 12] {
        let live = facts::<generated::live_weak::Params>(|v, _| {
            v.abi_version = old;
            v.live_solutions = std::ptr::dangling();
        })
        .liveness
        .expect("liveness tables");
        assert_eq!(live.solutions.len(), 1);
        assert_eq!(live.tableau_atoms.is_some(), old >= 11);
    }
    assert!(matches!(facts::<P>(|v, _| v.pruned = std::ptr::null()).pruned, PrunedFacts::Skipped));
}

type Unanswered = unsafe extern "C" fn(*mut c_void, WriteBytes, *mut c_void) -> u32;
type Export = unsafe extern "C" fn(*mut c_void, WriteBytes, *mut c_void) -> u32;

fn arena(export: Option<Export>, unanswered: Option<Unanswered>) -> *const ModelIntern {
    unsafe extern "C" fn install(_: *mut c_void, _: *const u8, _: usize) -> u32 {
        0
    }
    Box::leak(Box::new(ModelIntern { export, install: Some(install), unanswered }))
}

unsafe extern "C" fn export(_: *mut c_void, _: WriteBytes, _: *mut c_void) -> u32 {
    0
}

unsafe extern "C" fn all_answered(_: *mut c_void, _: WriteBytes, _: *mut c_void) -> u32 {
    0
}

unsafe extern "C" fn one_declined(_: *mut c_void, write: WriteBytes, user: *mut c_void) -> u32 {
    let why = b"declined: x < y";
    // SAFETY: the ABI's write contract: `why` is readable for the call
    unsafe { write(user, why.as_ptr(), why.len()) };
    1
}

unsafe extern "C" fn one_invalid_handle(_: *mut c_void, write: WriteBytes, user: *mut c_void) -> u32 {
    let why = b"no value for arena handle 0";
    // SAFETY: the ABI's write contract: `why` is readable for the call
    unsafe { write(user, why.as_ptr(), why.len()) };
    2
}

/// A model that left an operation unanswered, or cannot say whether it did, gives no verdict
#[test]
fn an_arena_that_left_an_operation_unanswered_gives_no_answer() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type Holds = generated::trace_diehard::Params;
    type Raises = generated::trace_overflow::Params;
    let told = |unanswered| search(edited::<Holds>(|v, _| v.intern = arena(Some(export), Some(unanswered))));
    let answered = outcome(search(edited::<Holds>(|_, _| ())));
    assert_eq!(outcome(told(all_answered)), answered);
    let why = format!("{:#}", told(one_declined).expect_err("no answer"));
    assert!(why.contains("declined: x < y"), "{why}");
    let why = format!("{:#}", told(one_invalid_handle).expect_err("no answer"));
    assert!(why.contains("no value for arena handle 0"), "{why}");
    for version in [7, 17] {
        let untold = |v: &mut ModelVTable| {
            v.abi_version = version;
            v.intern = arena(Some(export), None);
        };
        assert_eq!(outcome(search(edited::<Holds>(|v, _| untold(v)))), answered, "version {version}");
        let why = format!("{:#}", search(edited::<Raises>(|v, _| untold(v))).expect_err("no answer"));
        assert!(why.contains("arena"), "version {version}: {why}");
    }
}

/// The panic `f` stops with
fn panic_of(f: impl FnOnce()) -> String {
    let p = catch_unwind(AssertUnwindSafe(f)).expect_err("the call must stop the runner");
    p.downcast::<String>().map(|s| *s).unwrap_or_default()
}

/// A model that breaks the contract stops the runner with a message naming the fault, rather
/// than checking a different state space or aborting inside the model's frames
#[test]
fn contract_breaks_stop_the_runner() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = generated::trace_diehard::Params;
    let stops = |edit: &dyn Fn(&mut ModelVTable), want: &str| {
        let msg = panic_of(|| drop(search(edited::<P>(|v, _| edit(v)))));
        assert!(msg.contains(want), "want {want:?}, got {msg:?}");
    };
    // rather than merging every state into one key
    stops(&|v| v.fingerprint = Some(zero_fingerprint), "fingerprint returned 0");
    stops(
        &|v| {
            v.fingerprint = None;
            v.canonicalize = Some(failing_canonicalize);
        },
        "fingerprint returned 0",
    );
    let unwalked = |v: &mut ModelVTable| v.traced_ordered = None;
    stops(&|v| { unwalked(v); v.successors = Some(undefined_event) }, "successor event 7");
    stops(&|v| { unwalked(v); v.successors = Some(failing_successors) }, "successors failed with status 3");
    // a batch that disagrees with itself, or names an event the ABI lacks
    let event = |batch: BatchFn| {
        let model = opened(edited::<P>(|v, _| v.successors_batch = Some(batch))).unwrap();
        panic_of(|| model.code.successors(&[0], &mut |_| ()))
    };
    let msg = event(short_batch);
    assert!(msg.contains("a batch of 1 kept successors whose events name 2"), "{msg}");
    let msg = event(undefined_batch_event);
    assert!(msg.contains("successor event 7"), "{msg}");

    // the ordered walk's state is read nowhere it cannot be a state
    let model = opened(edited::<P>(|v, _| v.traced_ordered = Some(misaligned_build))).unwrap();
    let walked = model.code.ordered_builds(&[0], &mut |_| panic!("a misaligned state reached the visitor"));
    assert_eq!(walked, generated::OrderedWalk::Malformed);
}

type BatchFn = unsafe extern "C" fn(*mut c_void, *const u64, *mut SuccessorBatch) -> u32;

unsafe extern "C" fn misaligned_build(_: *mut c_void, _: *const u64, emit: EmitBuild, user: *mut c_void) -> u32 {
    let words = [0u64; 2];
    let bad = words.as_ptr().cast::<u8>().wrapping_add(1).cast::<u64>();
    let kept = warpspec_abi::trace_recovery::TracedBuild::Kept.as_wire();
    // SAFETY: the runner checks the pointer before it reads it
    unsafe { emit(user, 0, 1, kept, 0, warpspec_abi::NO_SITE, std::ptr::null(), 0, bad) };
    1
}

unsafe extern "C" fn null_init(_: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
    // SAFETY: the runner checks the pointer before it reads it
    unsafe { emit(user, std::ptr::null()) };
    0
}

unsafe extern "C" fn misaligned_init(_: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
    // SAFETY: the runner checks the pointer before it reads it
    unsafe { emit(user, std::ptr::without_provenance(1)) };
    0
}

unsafe extern "C" fn zero_fingerprint(_: *mut c_void, _: *const u64) -> u64 {
    0
}

unsafe extern "C" fn failing_canonicalize(_: *mut c_void, _: *const u64, _: *mut u64) -> u32 {
    42
}

unsafe extern "C" fn undefined_event(_: *mut c_void, _: *const u64, emit: EmitSuccessor, user: *mut c_void) -> u32 {
    // SAFETY: the runner refuses the event before it reads the state
    unsafe { emit(user, 7, std::ptr::null()) };
    0
}

unsafe extern "C" fn failing_successors(_: *mut c_void, _: *const u64, _: EmitSuccessor, _: *mut c_void) -> u32 {
    3
}

/// A batch whose events name one kept successor more than it holds
unsafe extern "C" fn short_batch(_: *mut c_void, s: *const u64, out: *mut SuccessorBatch) -> u32 {
    static EVENTS: [u64; 2] = [SUCC_KEPT as u64, SUCC_KEPT as u64];
    // SAFETY: the runner passes a writable `out`
    unsafe { out.write(SuccessorBatch { kept: s, n_kept: 1, events: EVENTS.as_ptr(), n_events: 2 }) };
    0
}

unsafe extern "C" fn undefined_batch_event(_: *mut c_void, s: *const u64, out: *mut SuccessorBatch) -> u32 {
    static EVENTS: [u64; 2] = [SUCC_KEPT as u64, 7];
    // SAFETY: the runner passes a writable `out`
    unsafe { out.write(SuccessorBatch { kept: s, n_kept: 1, events: EVENTS.as_ptr(), n_events: 2 }) };
    0
}
