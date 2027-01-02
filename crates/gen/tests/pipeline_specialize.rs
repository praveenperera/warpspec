//! The clean pipeline end to end: a spec's `CompilerInput` specialized into region-based Core,
//! verified, lowered once into a verified LIR module, and searched on the LIR interpreter and
//! on Cranelift, each against the interpreter's own run of the spec
//!
//! The layouts are built here from each variable's sort, as the layout pass will give them

use std::collections::{BTreeMap, HashSet};
use std::path::PathBuf;

use warpspec_abi::{FaultCause, FaultKind};
use warpspec_cranelift::bfs::{self, ProbeEnd, Stop as CStop};
use warpspec_cranelift::{CompiledModel, CompiledProbe};
use warpspec_gen::pipeline::core_ir::{
    Action, CoreProgram, VerifiedCore, verify_core, verify_program,
};
use warpspec_gen::pipeline::lower::{LowerError, check_fixture_layout};
use warpspec_gen::pipeline::passes::{lower, specialize};
use warpspec_gen::pipeline::schema::Layout;
use warpspec_gen::pipeline::{
    Bounds, CompileOptions, CompileRequest, CompileTarget, CompiledArtifact, DeclineReason,
    DeclineRule, EffectGrant, LayoutDecision, LayoutPlan, ModelPurpose, ProbePlatform, Sort,
    StateSchema, VarRepr, Width,
};
use warpspec_interp::{
    FinalReport, Limits, Options, Recorded, RunConfig, StartupOutcome, Stop, Verdict, startup,
};
use warpspec_lir::interp::{Error as LirError, Interp, Sink, Value};
use warpspec_lir::ir::{HostFn, Int, Module, VisitOp};
use warpspec_lir::meta::ModelMeta;
use warpspec_lir::pruned::Decoder;
use warpspec_sema::hir::VarId;
use warpspec_value::canon::{CanonValue, Tree};
use warpspec_value::error::ResourceStop;

/// A variable's sort and packed form, given the startup store its values live in
type Vars = fn(&Tree) -> Vec<(Sort, VarRepr)>;

/// A change to a layout plan
type Adjust = fn(&mut LayoutPlan);

/// The extra parts of a case's layout: the VIEW key's values' sorts and forms, and a change
/// to the plan the layout helper places
#[derive(Clone, Copy, Default)]
struct Extra {
    integers: warpspec_sema::IntegerPolicy,
    view: Option<Vars>,
    adjust: Option<Adjust>,
    /// Damage a copy for the layout contract check
    lower_adjust: Option<Adjust>,
    /// A text whose presence in the startup name table the case reads before and after
    /// lowering
    probe_name: Option<&'static str>,
}

/// Which kind of decline a stage answered, as the test tells them apart
#[derive(Clone, Debug, PartialEq, Eq)]
enum Declined {
    Identity,
    Layout,
    Effect,
    Feature,
    /// A limit of the engine, with its typed cause
    Resource(ResourceStop),
    /// A temporal PROPERTY the compiled search does not check
    Uncompiled(String),
    Other(String),
    /// A defect the compiler reports, which no case expects
    Internal(String),
}

impl From<&DeclineReason> for Declined {
    fn from(d: &DeclineReason) -> Self {
        match d {
            DeclineReason::IdentitySensitive { .. } => Declined::Identity,
            DeclineReason::LayoutLimit { .. }
            | DeclineReason::StateWidth { .. }
            | DeclineReason::InternedHandle { .. } => Declined::Layout,
            DeclineReason::UnsupportedEffect { .. } => Declined::Effect,
            DeclineReason::UnsupportedFeature { .. } => Declined::Feature,
            DeclineReason::ResourceLimit { stop, .. } => Declined::Resource(stop.clone()),
            DeclineReason::UncompiledTemporal { name } => Declined::Uncompiled(name.clone()),
            other => Declined::Other(format!("{other:?}")),
        }
    }
}

impl From<&LowerError> for Declined {
    fn from(e: &LowerError) -> Self {
        match e {
            LowerError::Declined(d) => Declined::from(d),
            LowerError::Internal(why) => Declined::Internal(why.clone()),
        }
    }
}

/// What one case produced: the interpreter's report, the specialized model's shape, and the
/// lowered module
struct Ran {
    /// The interpreter's report, or how it stopped short of one
    reference: Result<FinalReport, String>,
    core: Result<Shape, Declined>,
    compiled: Option<Result<CompiledArtifact, Declined>>,
    /// Whether the startup name table held [`Extra::probe_name`] before and after lowering
    probe_held: Option<(bool, bool)>,
}

/// The parts of a specialized model a case asserts
#[derive(Debug, PartialEq, Eq)]
struct Shape {
    /// The alternatives of Init
    init_alternatives: usize,
    /// Each TLC action's index, name and number of alternatives
    slots: Vec<(u32, String, usize)>,
    /// The label of each fault site, in site order
    fault_labels: Vec<String>,
}

fn shape(core: &CoreProgram) -> Shape {
    fn alternatives(a: &Action) -> usize {
        match a {
            Action::Do(_, rest) => alternatives(rest),
            Action::Choose(xs) => xs.iter().map(alternatives).sum(),
            Action::Disabled
            | Action::Raise(_)
            | Action::Generate(_)
            | Action::If { .. }
            | Action::ForEach { .. }
            | Action::Found => 1,
        }
    }
    Shape {
        init_alternatives: alternatives(&core.init),
        slots: core
            .next
            .iter()
            .map(|s| (s.tlc_action_id, s.name.clone(), alternatives(&s.body)))
            .collect(),
        fault_labels: core.sites.iter().map(|s| s.label.clone()).collect(),
    }
}

/// A directory of its own for the spec, removed when the test ends
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Places each variable after the last as analysis does, in a state of at least one word
fn schema(names: &[String], vars: Vec<(Sort, VarRepr)>) -> StateSchema {
    let mut at = Width::ZERO;
    let mut out = Vec::new();
    for (i, ((sort, repr), name)) in vars.into_iter().zip(names).enumerate() {
        let var = LayoutDecision::placed(
            VarId::from_index(i),
            name.clone(),
            sort,
            Bounds::None,
            repr,
            at,
        )
        .expect("fixture layout fits");
        at = Width::new(at.bits() + var.bit_width().bits());
        out.push(var);
    }
    StateSchema::of(out)
}

fn layout(names: &[String], vars: Vec<(Sort, VarRepr)>, view: Option<StateSchema>) -> LayoutPlan {
    LayoutPlan {
        schema: schema(names, vars),
        view,
        has_symmetry: false,
        has_constraints: false,
        has_action_constraints: false,
        has_pruned_checks: false,
        has_liveness: false,
    }
}

/// A CPU compile for `purpose`: a verdict model granted the runtime's effects, or a probe,
/// which is granted none
fn request(purpose: ModelPurpose) -> CompileRequest {
    match purpose {
        ModelPurpose::Probe => CompileRequest::probe(ProbePlatform::Cpu),
        ModelPurpose::VerdictReady => {
            CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime))
        }
    }
}

/// Runs `spec` under `cfg` on the interpreter and through the pipeline for `purpose`
fn run(name: &str, spec: &str, cfg: &str, vars: Vars, purpose: ModelPurpose) -> Ran {
    run_with(name, spec, cfg, vars, Extra::default(), purpose)
}

/// [`run`] with the layout's extra parts
fn run_with(
    name: &str,
    spec: &str,
    cfg: &str,
    vars: Vars,
    extra: Extra,
    purpose: ModelPurpose,
) -> Ran {
    let dir =
        Dir(std::env::temp_dir().join(format!("warpspec_pipeline_{}_{name}", std::process::id())));
    std::fs::create_dir_all(&dir.0).expect("a spec directory");
    let module = spec
        .lines()
        .find_map(|l| l.strip_prefix("---- MODULE "))
        .and_then(|l| l.split_whitespace().next())
        .expect("a module header");
    let (tla, conf) = (
        dir.0.join(format!("{module}.tla")),
        dir.0.join(format!("{module}.cfg")),
    );
    std::fs::write(&tla, spec).expect("write the spec");
    std::fs::write(&conf, cfg).expect("write the cfg");
    startup(
        &tla,
        &conf,
        RunConfig {
            grant: Recorded::default(),
            limits: Limits::default(),
            options: Options {
                integers: extra.integers,
                ..Options::default()
            },
        },
        |outcome| -> Result<Ran, Stop> {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("{name}: startup settled the check");
            };
            let (core, compiled, probe_held) = {
                let snap = ready.snapshot().expect("a snapshot");
                let input = (snap.compiler_input(request(purpose))).expect("a compiler input");
                let names: Vec<String> = (0..input.program.vars.len())
                    .map(|i| input.program.var_name(VarId::from_index(i)).to_owned())
                    .collect();
                let view = extra.view.map(|v| {
                    let vs = v(&input.startup.tree);
                    let names = (0..vs.len())
                        .map(|i| format!("view{i}"))
                        .collect::<Vec<_>>();
                    schema(&names, vs)
                });
                let mut plan = layout(&names, vars(&input.startup.tree), view);
                if let Some(adjust) = extra.adjust {
                    adjust(&mut plan);
                }
                let core: Result<VerifiedCore, Declined> =
                    Layout::from_parts(&input, CompileOptions::default(), plan)
                        .map_err(LowerError::from)
                        .and_then(specialize)
                        .map_err(|d| Declined::from(&d))
                        .and_then(|p| {
                            verify_core(p).map_err(|e| {
                                Declined::Internal(format!("Core does not verify: {e:?}"))
                            })
                        });
                let held = || {
                    extra
                        .probe_name
                        .map(|n| input.startup.tree.names().get(n).is_some())
                };
                let before = held();
                let shaped = core
                    .as_ref()
                    .map(|c| shape(c.program()))
                    .map_err(Clone::clone);
                let compiled = core.ok().map(|core| {
                    if let Some(adjust) = extra.lower_adjust {
                        check_fixture_layout(&core, adjust).map_err(|d| Declined::from(&d))?;
                    }
                    let package = lower(core).map_err(|d| Declined::from(&d))?;
                    assert_eq!(package.request(), request(purpose));
                    Ok(package.artifact().clone())
                });
                let probe_held = before.zip(held());
                (shaped, compiled, probe_held)
            };
            let reference = ready
                .search()
                .and_then(|(searched, exit)| searched.finish(exit))
                .map_err(|e| format!("{e:?}"));
            Ok(Ran {
                reference,
                core,
                compiled,
                probe_held,
            })
        },
    )
    .unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

fn int(min: i64, bits: u32) -> VarRepr {
    let max = if bits < 63 {
        min.saturating_add((1i64 << bits) - 1)
    } else {
        i64::MAX
    };
    VarRepr::Int {
        min,
        max,
        bits: Width::new(bits),
    }
}

fn s(tree: &Tree, text: &str) -> CanonValue {
    tree.str(tree.names().get(text).expect("a startup string"))
        .expect("a string")
}

fn ints(tree: &Tree, xs: impl IntoIterator<Item = i32>) -> Vec<CanonValue> {
    xs.into_iter().map(|i| tree.int(i)).collect()
}

/// What a search found: distinct and generated states, and how it stopped
#[derive(Debug, PartialEq, Eq)]
struct Found {
    distinct: u64,
    generated: u64,
    stop: Option<String>,
}

#[derive(Default)]
struct Collect {
    generated: u64,
    /// What the expansion handed the sink, in order: TLC checks each as it is generated
    events: Vec<Event>,
}

/// One thing an expansion hands the sink
enum Event {
    /// A successor generated, which TLC counts whatever follows
    Generated,
    State(Vec<u64>),
    Overflow,
    Pruned(u32),
}

impl Sink for Collect {
    fn generated(&mut self) {
        self.generated += 1;
        self.events.push(Event::Generated);
    }
    fn runtime(&mut self, f: HostFn, args: &[Value]) -> Result<Value, LirError> {
        Ok(RT.with_borrow_mut(|rt| rt.call(f, args)))
    }
    fn overflow(&mut self) {
        self.events.push(Event::Overflow);
    }
    fn emit(&mut self, state: Value) {
        self.events.push(Event::State(words(&state)));
    }
    fn pruned(&mut self, code: u32) {
        self.events.push(Event::Pruned(code));
    }
}

/// The checker's runtime as the host keeps it while a search runs (`host/src/rt.rs`): a
/// numbered print or register write is done once per state expanded and a numbered read is
/// read once, while `rt_start` keeps every one of Init's effects
#[derive(Default)]
struct TestRt {
    starting: bool,
    regs: BTreeMap<i64, i64>,
    done: Vec<(u64, u64)>,
    reads: Vec<((u64, u64), Option<i64>)>,
    on: bool,
    parts: Vec<String>,
    cur: Vec<u8>,
    prints: Vec<Vec<String>>,
}

impl TestRt {
    fn fresh(&mut self, fx: u64, at: u64) -> bool {
        if self.starting || fx == 0 {
            return true;
        }
        if self.done.contains(&(fx, at)) {
            return false;
        }
        self.done.push((fx, at));
        true
    }

    fn read(&mut self, fx: u64, at: u64, i: i64) -> Option<i64> {
        let now = self.regs.get(&i).copied();
        if fx == 0 {
            return now;
        }
        if let Some(&(_, v)) = self.reads.iter().find(|(f, _)| *f == (fx, at)) {
            return v;
        }
        self.reads.push(((fx, at), now));
        now
    }

    fn call(&mut self, f: HostFn, args: &[Value]) -> Value {
        let a = |i: usize| args[i].bits().expect("a scalar argument") as u64;
        match f {
            HostFn::Level => return Value::int(Int::I64, 0),
            HostFn::RegHas => return Value::Bool(self.read(a(0), a(1), a(2) as i64).is_some()),
            HostFn::RegGet => {
                let v = self.read(a(0), a(1), a(2) as i64).unwrap_or(0);
                return Value::int(Int::I64, v.into());
            }
            HostFn::RegSet => {
                if a(0) != 0 && self.fresh(a(1), a(2)) {
                    self.regs.insert(a(3) as i64, a(4) as i64);
                }
            }
            HostFn::PrBegin => {
                self.on = a(0) != 0 && self.fresh(a(1), a(2));
                self.parts.clear();
                self.cur.clear();
            }
            HostFn::PrText => {
                if self.on && a(1) != 0 {
                    let n = (a(3) as usize).min(8);
                    self.cur.extend_from_slice(&a(2).to_le_bytes()[..n]);
                }
            }
            HostFn::PrInt => {
                if self.on && a(1) != 0 {
                    self.cur
                        .extend_from_slice((a(2) as i64).to_string().as_bytes());
                }
            }
            HostFn::PrNext | HostFn::PrEnd => {
                let cur = std::mem::take(&mut self.cur);
                self.parts
                    .push(String::from_utf8(cur).expect("a print in UTF-8"));
                if f == HostFn::PrEnd && std::mem::take(&mut self.on) {
                    let parts = std::mem::take(&mut self.parts);
                    self.prints.push(parts);
                }
            }
            HostFn::ExpandBegin => {
                self.done.clear();
                self.reads.clear();
            }
            other => panic!("rt::{} is no runtime call", other.name()),
        }
        Value::int(Int::U64, 0)
    }
}

thread_local! {
    static RT: std::cell::RefCell<TestRt> = std::cell::RefCell::default();
}

/// The test runtime behind the C ABI Cranelift's code calls, Booleans passed as bytes
fn jit_runtime() -> warpspec_cranelift::Runtime {
    macro_rules! entry {
        ($name:ident, $op:ident, $ret:ty, $($x:ident: $ty:ty),*) => {
            extern "C" fn $name($($x: $ty),*) -> $ret {
                let op = HostFn::$op;
                let args = op
                    .sig()
                    .0
                    .into_iter()
                    .zip([$($x as i128),*] as [i128; _])
                    .map(|(ty, n)| match ty {
                        warpspec_lir::ir::Ty::Bool => Value::Bool(n != 0),
                        warpspec_lir::ir::Ty::Int(i) => Value::int(i, n),
                        other => panic!("a scalar argument, not {other:?}"),
                    })
                    .collect::<Vec<_>>();
                RT.with_borrow_mut(|rt| rt.call(op, &args).bits().expect("a scalar") as $ret)
            }
        };
    }
    entry!(level, Level, i64,);
    entry!(has, RegHas, u8, x: u64, at: u64, i: i64);
    entry!(get, RegGet, i64, x: u64, at: u64, i: i64);
    entry!(set, RegSet, u64, on: u8, x: u64, at: u64, i: i64, v: i64);
    entry!(begin, PrBegin, u64, on: u8, x: u64, at: u64);
    entry!(text, PrText, u64, t: u64, on: u8, w: u64, n: u32);
    entry!(int, PrInt, u64, t: u64, on: u8, v: i64);
    entry!(next, PrNext, u64, t: u64, on: u8);
    entry!(end, PrEnd, u64, t: u64, on: u8);
    entry!(expand, ExpandBegin, u64,);
    entry!(draw, Draw, u32, x: u64, bound: u32);
    // SAFETY: each function above has the C ABI HostFn::sig gives its HostFn, in
    // HostFn::ALL's order, and lives for the whole test binary
    unsafe {
        warpspec_cranelift::Runtime::new(
            [
                level as *const (),
                has as *const (),
                get as *const (),
                set as *const (),
                begin as *const (),
                text as *const (),
                int as *const (),
                next as *const (),
                end as *const (),
                expand as *const (),
                draw as *const (),
            ]
            .map(|p| p as usize),
        )
    }
}

/// Readies the test runtime for a search of a model that calls it, doing Init's effects
/// with `start`, and gives the prints of the search `search` then runs
fn with_runtime<T>(
    runtime: bool,
    start: impl FnOnce(),
    search: impl FnOnce() -> T,
) -> (T, Vec<Vec<String>>) {
    RT.with_borrow_mut(|rt| *rt = TestRt::default());
    if runtime {
        RT.with_borrow_mut(|rt| rt.starting = true);
        start();
        RT.with_borrow_mut(|rt| rt.starting = false);
    }
    let found = search();
    (
        found,
        RT.with_borrow_mut(|rt| std::mem::take(&mut rt.prints)),
    )
}

fn words(v: &Value) -> Vec<u64> {
    match v {
        Value::Array(xs) => xs
            .iter()
            .map(|x| x.bits().expect("a word") as u64)
            .collect(),
        other => panic!("a state, not {other:?}"),
    }
}

fn state(ws: &[u64]) -> Value {
    Value::Array(
        ws.iter()
            .map(|w| Value::int(Int::U64, i128::from(*w)))
            .collect(),
    )
}

/// A breadth-first search over the module on the LIR interpreter, keyed by the module's two
/// fingerprints as the checker keys it, so a VIEW keys states as it does there
fn interp_search(m: &Module) -> Found {
    let it = Interp::new(m).expect("an interpretable module");
    let w = m.meta.words as usize;
    // an invariant may read a register, through the runtime the sink reaches
    let inv = |s: &[u64]| -> u32 {
        it.call(
            "invariants_hold",
            &mut [state(s)],
            Some(&mut Collect::default()),
        )
        .expect("invariants_hold")
        .bits()
        .expect("a code") as u32
    };
    let key = |s: &[u64]| -> (u64, u64) {
        let fp = |name| {
            it.call(name, &mut [state(s)], None)
                .expect("a fingerprint")
                .bits()
                .expect("a hash") as u64
        };
        (fp("fingerprint"), fp("fingerprint_hi"))
    };
    let mut seen: HashSet<(u64, u64)> = HashSet::new();
    let mut cur: Vec<Vec<u64>> = Vec::new();
    let mut generated = m.meta.init_generated;
    let found = |seen: &HashSet<(u64, u64)>, generated, stop| Found {
        distinct: seen.len() as u64,
        generated,
        stop,
    };
    // Init's kept states and the pruned ones that fail a check, in Init's order
    let kept: Vec<&[u64]> = m.meta.init.chunks_exact(w).collect();
    let place = |k: usize| m.meta.init_at.get(k).copied().unwrap_or(k as u32);
    let mut items: Vec<(u32, Result<&[u64], u32>)> = kept
        .iter()
        .enumerate()
        .map(|(i, s)| (place(i), Ok(*s)))
        .chain(
            (m.meta.checks.pruned_codes())
                .map_or(&[][..], |codes| &codes.init)
                .iter()
                .enumerate()
                .map(|(j, &code)| (place(kept.len() + j), Err(code))),
        )
        .collect();
    items.sort_by_key(|&(at, _)| at);
    for (_, item) in items {
        match item {
            Ok(s) => {
                if seen.insert(key(s)) {
                    let code = inv(s);
                    if code != 0 {
                        return found(&seen, generated, Some(format!("invariant {code}")));
                    }
                    cur.push(s.to_vec());
                }
            }
            Err(code) => return found(&seen, generated, Some(format!("pruned {code}"))),
        }
    }
    if m.meta.init_stop.is_some() {
        return found(&seen, generated, Some("init error".into()));
    }
    while !cur.is_empty() {
        let mut next = Vec::new();
        for s in &cur {
            let mut sink = Collect::default();
            it.call("successors", &mut [state(s)], Some(&mut sink))
                .expect("successors");
            for ev in sink.events {
                match ev {
                    Event::Generated => generated += 1,
                    Event::Overflow => return found(&seen, generated, Some("fault".into())),
                    Event::Pruned(code) => {
                        return found(&seen, generated, Some(format!("pruned {code}")));
                    }
                    Event::State(t) => {
                        if seen.insert(key(&t)) {
                            let code = inv(&t);
                            if code != 0 {
                                return found(&seen, generated, Some(format!("invariant {code}")));
                            }
                            next.push(t);
                        }
                    }
                }
            }
            if m.meta.check_deadlock && sink.generated == 0 {
                return found(&seen, generated, Some("deadlock".into()));
            }
        }
        cur = next;
    }
    found(&seen, generated, None)
}

fn cranelift_stop(stop: Option<CStop>) -> Option<String> {
    stop.map(|s| match s {
        CStop::Invariant(c) => format!("invariant {c}"),
        CStop::Init => "init error".into(),
        CStop::Encoding => "fault".into(),
        CStop::Deadlock => "deadlock".into(),
        CStop::Pruned(c) => format!("pruned {c}"),
    })
}

/// The search of a verdict module on the LIR interpreter and on Cranelift, which must agree
fn both(ran: &Ran) -> Found {
    both_printing(ran).0
}

/// [`both`] with what the search printed, Init's prints first, which both backends must
/// print alike
fn both_printing(ran: &Ran) -> (Found, Vec<Vec<String>>) {
    let (_, jit, prints) = searched(ran);
    (jit, prints)
}

/// The searches of a verdict module on the LIR interpreter, which counts each successor the
/// model hands its sink, and on Cranelift's standalone search, then what both printed
fn searched(ran: &Ran) -> (Found, Found, Vec<Vec<String>>) {
    let compiled = ran
        .compiled
        .as_ref()
        .unwrap_or_else(|| panic!("a specialized model: {:?}", ran.core));
    let CompiledArtifact::Verdict(m) = compiled
        .as_ref()
        .unwrap_or_else(|d| panic!("a lowered model: {d:?}"))
    else {
        panic!("a verdict module");
    };
    let runtime = m.meta.runtime;
    let it = Interp::new(m).expect("an interpretable module");
    let (lir, lir_prints) = with_runtime(
        runtime,
        || {
            it.call("rt_start", &mut [], Some(&mut Collect::default()))
                .expect("rt_start");
        },
        || interp_search(m),
    );
    let cm = CompiledModel::compile_with(m, runtime.then(jit_runtime))
        .expect("Cranelift compiles the module");
    let (jit, jit_prints) = with_runtime(
        runtime,
        || {
            let start = cm.entry_points().rt_start.expect("rt_start");
            // SAFETY: the compiled model owns the entry point, compiled against the runtime
            assert_eq!(unsafe { start() }, 0);
        },
        || {
            let c = bfs::search(&cm);
            Found {
                distinct: c.distinct,
                generated: c.generated,
                stop: cranelift_stop(c.stop),
            }
        },
    );
    assert_eq!(
        lir_prints, jit_prints,
        "the LIR interpreter and Cranelift print alike"
    );
    assert_eq!(
        lir.stop, jit.stop,
        "the LIR interpreter and Cranelift stop alike"
    );
    if lir.stop.is_none() {
        assert_eq!(lir, jit, "the LIR interpreter and Cranelift count alike");
    }
    (lir, jit, jit_prints)
}

/// The verdict module a case lowered
fn verdict(ran: &Ran) -> &warpspec_lir::VerifiedModule {
    match ran.compiled.as_ref() {
        Some(Ok(CompiledArtifact::Verdict(m))) => m,
        other => panic!(
            "a verdict module, not {:?} (core: {:?})",
            other.map(|r| r.as_ref().err()),
            ran.core
        ),
    }
}

/// The functions `name` calls in `m`, in any statement or expression of its body
fn callees(m: &Module, name: &str) -> Vec<String> {
    use warpspec_lir::ir::{Arg, Block, Expr, ExprKind, Place, Stmt};
    fn place(p: &Place, out: &mut Vec<String>) {
        match p {
            Place::Local(_) => {}
            Place::Index(b, i) => {
                place(b, out);
                expr(i, out);
            }
            Place::Field(b, _) => place(b, out),
        }
    }
    fn expr(e: &Expr, out: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => {}
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => expr(x, out),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                expr(a, out);
                expr(b, out);
            }
            ExprKind::Select(c, a, b) => {
                expr(c, out);
                expr(a, out);
                expr(b, out);
            }
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter().for_each(|x| expr(x, out)),
            ExprKind::Sink(s) => s.operands().into_iter().for_each(|x| expr(x, out)),
            ExprKind::Call { func, args, .. } => {
                out.push(func.clone());
                for a in args {
                    match a {
                        Arg::Value(x) => expr(x, out),
                        Arg::Place(p) => place(p, out),
                    }
                }
            }
            ExprKind::Block { body, .. } => block(body, out),
        }
    }
    fn block(b: &Block, out: &mut Vec<String>) {
        for s in &b.stmts {
            match s {
                Stmt::Let { init, .. } => expr(init, out),
                Stmt::LetRef { place: p, .. } => place(p, out),
                Stmt::Assign { place: p, value } => {
                    place(p, out);
                    expr(value, out);
                }
                Stmt::Expr(e) | Stmt::Return(Some(e)) => expr(e, out),
                Stmt::Exit { value, .. } => value.iter().for_each(|e| expr(e, out)),
                Stmt::If { cond, then, els } => {
                    expr(cond, out);
                    block(then, out);
                    els.iter().for_each(|b| block(b, out));
                }
                Stmt::While { cond, body } => {
                    expr(cond, out);
                    block(body, out);
                }
                Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                    block(body, out)
                }
                Stmt::Switch { scrutinee, arms } => {
                    expr(scrutinee, out);
                    arms.iter().for_each(|a| block(&a.body, out));
                }
                Stmt::Break | Stmt::Continue | Stmt::Return(None) => {}
            }
        }
    }
    let f = m
        .func(name)
        .unwrap_or_else(|| panic!("the module has {name}"));
    let mut out = Vec::new();
    block(&f.body, &mut out);
    out
}

fn reference(ran: &Ran) -> &FinalReport {
    ran.reference.as_ref().expect("the interpreter's report")
}

fn passed(ran: &Ran) -> (u64, u64) {
    let r = reference(ran);
    assert_eq!(r.report.verdict, Verdict::Passed);
    (r.report.stats.distinct, r.report.stats.generated)
}

const HOUR_CLOCK: &str = r#"---- MODULE HourClock ----
EXTENDS Naturals
VARIABLE hr
HCini == hr \in (1 .. 12)
HCnxt == hr' = IF hr # 12 THEN hr + 1 ELSE 1
TypeOK == hr \in 1 .. 12
====
"#;

#[test]
fn hour_clock_counts_as_tlc() {
    let ran = run(
        "hour_clock",
        HOUR_CLOCK,
        "INIT HCini\nNEXT HCnxt\nINVARIANT TypeOK\n",
        |_| vec![(Sort::Int, int(0, 4))],
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (12, 24));
    assert_eq!(
        both(&ran),
        Found {
            distinct: 12,
            generated: 24,
            stop: None
        }
    );
}

#[test]
fn java_bit_operations_agree_on_lir_and_cranelift() {
    let ran = run(
        "bitwise",
        r"---- MODULE Bits ----
EXTENDS Integers, Bitwise
VARIABLE x
Init == x = -1
Next == x < 7 /\ x' = x + 1
Inv == /\ ((-1) & x) = x /\ ((-1) | x) = -1 /\ ((-1) ^^ x) = -x - 1
       /\ shiftR(x, 32) = x /\ shiftR(x, -1) = IF x < 0 THEN 1 ELSE 0
       /\ shiftR(-1, x) = <<1, -1, 2147483647, 1073741823, 536870911,
                             268435455, 134217727, 67108863, 33554431>>[x+2]
       /\ Not(x) = <<0,0,0,1,0,3,2,1,0>>[x+2]
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        |_| vec![(Sort::Int, int(-1, 4))],
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (9, 9));
    assert_eq!(
        both(&ran),
        Found {
            distinct: 9,
            generated: 9,
            stop: None
        }
    );
}

#[test]
fn shift_evaluates_each_argument_once_in_order() {
    let ran = run(
        "bitwise_print",
        r"---- MODULE Shift ----
EXTENDS Integers, Bitwise, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = shiftR(Print(10,x+2), Print(20,1))
Inv == x <= 1
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        |_| vec![(Sort::Int, int(0, 1))],
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (2, 2));
    let (found, prints) = both_printing(&ran);
    assert_eq!(
        found,
        Found {
            distinct: 2,
            generated: 2,
            stop: None
        }
    );
    assert_eq!(prints, [vec!["10", "2"], vec!["20", "1"]]);
}

const DIE_HARD: &str = r#"---- MODULE DieHard ----
EXTENDS Naturals
VARIABLES big, small
TypeOK == small \in 0..3 /\ big \in 0..5
Init == big = 0 /\ small = 0
FillSmall == small' = 3 /\ big' = big
FillBig == big' = 5 /\ small' = small
EmptySmall == small' = 0 /\ big' = big
EmptyBig == big' = 0 /\ small' = small
Min(m, n) == IF m < n THEN m ELSE n
SmallToBig == big' = Min(big + small, 5) /\ small' = small - (big' - big)
BigToSmall == small' = Min(big + small, 3) /\ big' = big - (small' - small)
Next == \/ FillSmall \/ FillBig \/ EmptySmall \/ EmptyBig \/ SmallToBig \/ BigToSmall
NotSolved == big # 4
====
"#;

fn die_hard_vars(_: &Tree) -> Vec<(Sort, VarRepr)> {
    vec![(Sort::Int, int(0, 3)), (Sort::Int, int(0, 2))]
}

#[test]
fn die_hard_counts_and_finds_the_violation() {
    let ran = run(
        "die_hard_ok",
        DIE_HARD,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        die_hard_vars,
        ModelPurpose::VerdictReady,
    );
    let (distinct, generated) = passed(&ran);
    assert_eq!(distinct, 16);
    assert_eq!(
        both(&ran),
        Found {
            distinct,
            generated,
            stop: None
        }
    );

    let ran = run(
        "die_hard_bad",
        DIE_HARD,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT NotSolved\n",
        die_hard_vars,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(
        reference(&ran).report.verdict,
        Verdict::Violated {
            invariant: "NotSolved".into()
        }
    );
    assert_eq!(both(&ran).stop.as_deref(), Some("invariant 2"));
}

const STRUCTURES: &str = r#"---- MODULE Structures ----
EXTENDS Naturals
CONSTANT Procs
VARIABLES f, s, r, t, owner
Init == /\ f = [i \in 1..3 |-> 0]
        /\ s = {}
        /\ r = [a |-> 0, b |-> FALSE]
        /\ t = <<0, "x">>
        /\ owner \in Procs
Next == \E i \in 1..3 :
          /\ f[i] < 2
          /\ f' = [f EXCEPT ![i] = f[i] + 1]
          /\ s' = s \cup {i}
          /\ r' = [r EXCEPT !.a = (r.a + 1) % 3, !.b = ~r.b]
          /\ t' = <<(t[1] + 1) % 2, IF t[2] = "x" THEN "y" ELSE "x">>
          /\ owner' = CHOOSE p \in Procs : p # owner
Inv == /\ s \subseteq 1..3
       /\ Cardinality(s) <= 3
       /\ \A i \in DOMAIN f : f[i] <= 2
       /\ r.b \in BOOLEAN
====
"#;

#[test]
fn functions_records_tuples_sets_and_model_values_count_as_tlc() {
    let spec = STRUCTURES.replace("EXTENDS Naturals", "EXTENDS Naturals, FiniteSets");
    let ran = run(
        "structures",
        &spec,
        "CONSTANT Procs = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        |tree| {
            let procs = vec![
                tree.model(tree.names().get("p1").expect("p1"))
                    .expect("a model value"),
                tree.model(tree.names().get("p2").expect("p2"))
                    .expect("a model value"),
            ];
            vec![
                (
                    Sort::Function {
                        dom: Box::new(Sort::Int),
                        range: Box::new(Sort::Int),
                    },
                    VarRepr::Function {
                        keys: ints(tree, 1..=3),
                        range: Box::new(int(0, 2)),
                    },
                ),
                (
                    Sort::Set(Box::new(Sort::Int)),
                    VarRepr::BitSet {
                        universe: ints(tree, 1..=3),
                        bits: Width::new(3),
                    },
                ),
                (
                    Sort::Record(BTreeMap::from([
                        ("a".to_string(), Sort::Int),
                        ("b".to_string(), Sort::Bool),
                    ])),
                    VarRepr::Record(vec![("a".into(), int(0, 2)), ("b".into(), VarRepr::Bool)]),
                ),
                (
                    Sort::Tuple(vec![Sort::Int, Sort::Str]),
                    VarRepr::Tuple(vec![
                        int(0, 1),
                        VarRepr::Enum {
                            values: vec![s(tree, "x"), s(tree, "y")],
                            bits: Width::new(1),
                        },
                    ]),
                ),
                (
                    Sort::Model,
                    VarRepr::Enum {
                        values: procs,
                        bits: Width::new(1),
                    },
                ),
            ]
        },
        ModelPurpose::VerdictReady,
    );
    let (distinct, generated) = passed(&ran);
    assert!(distinct > 2, "the search went past Init");
    assert_eq!(
        both(&ran),
        Found {
            distinct,
            generated,
            stop: None
        }
    );
}

#[test]
fn layouts_the_lowering_cannot_hold_decline_and_mismatched_ones_are_defects() {
    // an interned layout uses the arena the lowering does not reach yet
    let ran = run(
        "decline_interned",
        HOUR_CLOCK,
        "INIT HCini\nNEXT HCnxt\n",
        |_| vec![(Sort::Int, VarRepr::Interned)],
        ModelPurpose::VerdictReady,
    );
    assert!(ran.core.is_ok(), "the specializer needs no layout form");
    assert_eq!(
        ran.compiled.map(|c| c.map(|_| ())),
        Some(Err(Declined::Feature))
    );
    // a layout whose form disagrees with its sort breaks the layout contract: a sparse set
    // or a Boolean for an integer
    let sparse: Vars = |_| {
        vec![(
            Sort::Int,
            VarRepr::SparseSet {
                cap: 4,
                elem: Box::new(int(0, 4)),
            },
        )]
    };
    let boolean: Vars = |_| vec![(Sort::Int, VarRepr::Bool)];
    for (what, vars) in [("sparse", sparse), ("boolean", boolean)] {
        let ran = run(
            &format!("mismatched_{what}"),
            HOUR_CLOCK,
            "INIT HCini\nNEXT HCnxt\n",
            vars,
            ModelPurpose::VerdictReady,
        );
        assert!(
            ran.core.is_ok(),
            "{what}: the specializer needs no layout form"
        );
        assert!(
            matches!(ran.compiled, Some(Err(Declined::Internal(_)))),
            "{what}: {:?}",
            ran.compiled.as_ref().map(|r| r.as_ref().err())
        );
    }
}

const SINGLETON: &str = r#"---- MODULE Singleton ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 7 /\ y \in 0..2
Next == x' = x /\ y' = (y + 1) % 3
Inv == x = 7
====
"#;

#[test]
fn variables_of_one_value_take_no_bits_in_a_state_of_one_word() {
    let only: Vars = |_| vec![(Sort::Int, int(7, 0))];
    let both_vars: Vars = |_| vec![(Sort::Int, int(7, 0)), (Sort::Int, int(0, 2))];
    for (what, spec, vars) in [
        (
            "only",
            SINGLETON
                .replace("VARIABLES x, y", "VARIABLE x")
                .replace(" /\\ y \\in 0..2", "")
                .replace(" /\\ y' = (y + 1) % 3", ""),
            only,
        ),
        ("beside", SINGLETON.to_string(), both_vars),
    ] {
        let ran = run(
            &format!("singleton_{what}"),
            &spec,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            vars,
            ModelPurpose::VerdictReady,
        );
        let (distinct, generated) = passed(&ran);
        assert_eq!(
            (distinct, generated),
            if what == "only" { (1, 2) } else { (3, 6) },
            "{what}"
        );
        assert_eq!(verdict(&ran).meta.words, 1, "{what}");
        assert_eq!(
            both(&ran),
            Found {
                distinct,
                generated,
                stop: None
            },
            "{what}"
        );
    }
}

const STRADDLE: &str = r#"---- MODULE Straddle ----
EXTENDS Naturals, Sequences
VARIABLES r, q
Init == r = [a |-> FALSE, b |-> 0, c |-> 0] /\ q = <<>>
Next == /\ r.c < 3
        /\ r' = [r EXCEPT !.a = ~@, !.b = @ + 2, !.c = @ + 1]
        /\ q' = Append(q, r.c)
Inv == r.b # 6
====
"#;

#[test]
fn a_part_that_would_span_two_words_starts_the_next() {
    let ran = run(
        "straddle",
        STRADDLE,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        |_| {
            vec![
                (
                    Sort::Record(BTreeMap::from([
                        ("a".to_string(), Sort::Bool),
                        ("b".to_string(), Sort::Int),
                        ("c".to_string(), Sort::Int),
                    ])),
                    // the bit and the first part fill 33 bits, so the second starts at 64
                    VarRepr::Record(vec![
                        ("a".into(), VarRepr::Bool),
                        ("b".into(), int(0, 32)),
                        ("c".into(), int(0, 32)),
                    ]),
                ),
                (
                    Sort::Seq(Box::new(Sort::Int)),
                    // 40-bit elements: one word each, so their stride is no element's width
                    VarRepr::Seq {
                        max_len: 3,
                        elem: Box::new(int(0, 40)),
                        word_bits: Width::new(40),
                    },
                ),
            ]
        },
        ModelPurpose::VerdictReady,
    );
    let reference = reference(&ran);
    assert_eq!(
        reference.report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(verdict(&ran).meta.words, 5);
    let found = both(&ran);
    assert_eq!(found.stop.as_deref(), Some("invariant 1"));
    assert_eq!(found.distinct, reference.report.stats.distinct);
}

const ISSUE_200: &str = r#"---- MODULE LetTuple ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == LET a == <<0>> IN x' = (x + a[1] + 1) % 3
====
"#;

#[test]
fn a_let_bound_tuple_specializes() {
    let ran = run(
        "issue_200",
        ISSUE_200,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(0, 2))],
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (3, 4));
    assert_eq!(
        both(&ran),
        Found {
            distinct: 3,
            generated: 4,
            stop: None
        }
    );
}

#[test]
fn init_disjunction_of_register_writes_forks_only_before_assignment() {
    for (init, alternatives, generated, last) in [
        (r"(TLCSet(1, 3) \/ TLCSet(1, 4)) /\ x = 0", 2, 3, 4),
        (r"x = 0 /\ (TLCSet(1, 3) \/ TLCSet(1, 4))", 1, 2, 3),
    ] {
        // only a search that writes registers serializes the workers: Init's writes finish
        // before they start, and a read or a print leaves the registers as Init left them
        for (next, one_worker, prints, expected_prints) in [
            ("UNCHANGED x", false, false, Vec::<Vec<String>>::new()),
            (r"TLCSet(2, 7) /\ UNCHANGED x", true, false, vec![]),
            (
                r#"PrintT("next") /\ UNCHANGED x"#,
                false,
                true,
                vec![vec!["\"next\"".to_owned()]],
            ),
        ] {
            let spec = format!(
                r"---- MODULE TlcGetKey ----
EXTENDS Naturals, TLC
VARIABLE x
Init == {init}
Next == {next}
====
"
            );
            let ran = run(
                "tlcget_key",
                &spec,
                "INIT Init\nNEXT Next\n",
                |_| vec![(Sort::Int, int(0, 1))],
                ModelPurpose::VerdictReady,
            );
            let m = verdict(&ran);
            assert!(m.meta.runtime);
            assert_eq!(
                (m.meta.one_worker, m.meta.prints),
                (one_worker, prints),
                "{next}"
            );
            assert_eq!(passed(&ran), (1, generated));
            assert_eq!(
                ran.core.as_ref().map(|c| c.init_alternatives),
                Ok(alternatives)
            );
            let (found, prints) = both_printing(&ran);
            assert_eq!(
                found,
                Found {
                    distinct: 1,
                    generated,
                    stop: None
                }
            );
            assert_eq!(RT.with_borrow(|rt| rt.regs.get(&1).copied()), Some(last));
            assert_eq!(prints, expected_prints);
        }
        // TLC prints the register Init wrote last
        let ran = run(
            "tlcget_read",
            &format!(
                "---- MODULE TlcGetRead ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
                 Init == {init}\nNext == PrintT(TLCGet(1)) /\\ UNCHANGED x\n====\n"
            ),
            "INIT Init\nNEXT Next\n",
            |_| vec![(Sort::Int, int(0, 1))],
            ModelPurpose::VerdictReady,
        );
        assert_eq!(passed(&ran), (1, generated));
        let read = vec![vec![last.to_string()]];
        assert_eq!(reference(&ran).report.prints.values(), read);
        let (found, prints) = both_printing(&ran);
        assert_eq!((found.distinct, found.generated), (1, generated));
        assert_eq!((found.stop, prints), (None, read));
    }
}

#[test]
fn prints_declares_only_the_search_prints() {
    // `rt_start` replays Init's prints before the workers start, so only a print the search
    // makes sets `prints`, which the host reads as one it must keep in TLC's order
    for (init, next, prints, expected_prints) in [
        (
            r#"x = 0 /\ PrintT("init")"#,
            "UNCHANGED x",
            false,
            vec![vec!["\"init\"".to_owned()]],
        ),
        (
            "x = 0",
            r#"PrintT("next") /\ UNCHANGED x"#,
            true,
            vec![vec!["\"next\"".to_owned()]],
        ),
    ] {
        let spec = format!(
            r"---- MODULE PrintScope ----
EXTENDS Naturals, TLC
VARIABLE x
Init == {init}
Next == {next}
====
"
        );
        let ran = run(
            "print_scope",
            &spec,
            "INIT Init\nNEXT Next\n",
            |_| vec![(Sort::Int, int(0, 1))],
            ModelPurpose::VerdictReady,
        );
        let m = verdict(&ran);
        assert!(m.meta.runtime, "{init} {next}");
        assert_eq!(
            (m.meta.one_worker, m.meta.prints),
            (false, prints),
            "{init} {next}"
        );
        let (found, printed) = both_printing(&ran);
        assert_eq!(
            found,
            Found {
                distinct: 1,
                generated: 2,
                stop: None
            }
        );
        assert_eq!(printed, expected_prints, "{init} {next}");
    }
}

#[test]
fn except_with_a_model_value_key_preserves_the_constructor() {
    let check = |case: &str, init: &str| {
        let spec = format!(
            "---- MODULE ExceptMv ----\nEXTENDS Naturals\nCONSTANT mv\nVARIABLE x\nInit == x = {init}\nNext == UNCHANGED x\n====\n"
        );
        run(
            &format!("except_mv_{case}"),
            &spec,
            "CONSTANT mv = mv\nINIT Init\nNEXT Next\n",
            |_| vec![(Sort::Dynamic, VarRepr::Interned)],
            ModelPurpose::VerdictReady,
        )
    };
    let tuple = check("tuple", "[<<0>> EXCEPT ![mv] = 2]");
    assert_eq!(tuple.core, Err(Declined::Identity));
    assert!(tuple.compiled.is_none());
    assert!(matches!(
        reference(&tuple).report.verdict,
        Verdict::InitError { .. }
    ));

    // the record constructor proves the key must be a string. Specialization
    // records the fault and lowering leaves an empty Init prefix to the interpreter
    let record = check("record", "[[a |-> 0] EXCEPT ![mv] = 2]");
    let report = &reference(&record).report;
    assert!(matches!(report.verdict, Verdict::InitError { .. }));
    assert_eq!(
        (
            report.stats.generated,
            report.stats.distinct,
            report.stats.depth
        ),
        (0, 0, 0)
    );
    assert_eq!(record.core.as_ref().map(|c| c.fault_labels.len()), Ok(1));
    assert!(matches!(record.compiled, Some(Err(Declined::Feature))));
}

const PRUNED: &str = r#"---- MODULE Pruned ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Small == x < 3
Inv == x # 3
====
"#;

#[test]
fn a_verdict_module_keeps_the_checks_on_pruned_states_and_a_probe_drops_them() {
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Inv\n";
    let vars: Vars = |_| vec![(Sort::Int, int(0, 3))];
    // TLC checks the invariant on x = 3, which the CONSTRAINT prunes
    let verdict = run(
        "pruned_verdict",
        PRUNED,
        cfg,
        vars,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(
        reference(&verdict).report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    let Some(Ok(CompiledArtifact::Verdict(m))) = &verdict.compiled else {
        panic!("a verdict module");
    };
    assert!(m.meta.checks.pruned_codes().is_some());
    assert!(m.func("pruned").is_some());
    assert_eq!(both(&verdict).stop.as_deref(), Some("pruned 1"));

    let probe = run("pruned_probe", PRUNED, cfg, vars, ModelPurpose::Probe);
    let Some(Ok(CompiledArtifact::Probe(p))) = &probe.compiled else {
        panic!("a probe module");
    };
    assert_eq!(
        p.meta.checks,
        warpspec_lir::CheckCoverage::Incomplete(warpspec_lir::MissingChecks::Pruned)
    );
    assert!(p.func("pruned").is_none());
    let cp = CompiledProbe::compile(p).expect("Cranelift compiles the probe");
    let c = bfs::count(&cp);
    assert_eq!(
        (c.distinct, c.end),
        (3, ProbeEnd::Exhausted),
        "the probe sees no pruned state"
    );
}

#[test]
fn pruned_successors_count_as_generated() {
    // x = 3 is generated from x = 2 and pruned: 1 initial state and 3 successors
    let ran = run(
        "pruned_counts",
        PRUNED,
        "INIT Init\nNEXT Next\nCONSTRAINT Small\nCHECK_DEADLOCK FALSE\n",
        |_| vec![(Sort::Int, int(0, 3))],
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (3, 4));
    assert_eq!(
        both(&ran),
        Found {
            distinct: 3,
            generated: 4,
            stop: None
        }
    );
}

#[test]
fn the_pipeline_sources_hold_no_heap_value_or_thread_local() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/pipeline");
    let mut stack = vec![root];
    let mut files = 0;
    while let Some(dir) = stack.pop() {
        for e in std::fs::read_dir(&dir).expect("the pipeline sources") {
            let p = e.expect("an entry").path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "rs") {
                let text = std::fs::read_to_string(&p).expect("a source file");
                for banned in [
                    "use warpspec_tlc_value",
                    "warpspec_tlc_value::",
                    "thread_local!",
                ] {
                    assert!(!text.contains(banned), "{} holds {banned}", p.display());
                }
                files += 1;
            }
        }
    }
    assert!(files >= 10, "the walk found the pipeline's sources");
}

#[test]
fn next_is_one_action() {
    // a conjunction keeps the six choices inside one TLC action
    let single = DIE_HARD
        .replace("Next == ", "Choices == ")
        .replace("====", "Next == TRUE /\\ Choices\n====");
    let ran = run(
        "die_hard_slots",
        &single,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        die_hard_vars,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(ran.core.as_ref().unwrap().slots, [(0, "Next".into(), 6)]);
    let m = verdict(&ran);
    assert_eq!(
        callees(m, "successors"),
        Vec::<String>::new(),
        "successors walks every slot inline, with no build re-walk per successor"
    );
    let (distinct, generated) = passed(&ran);
    let result = both(&ran);
    assert_eq!(
        result,
        Found {
            distinct,
            generated,
            stop: None
        }
    );

    let split = run(
        "die_hard_split",
        DIE_HARD,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        die_hard_vars,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(
        split.core.as_ref().unwrap().slots,
        [
            (0, "FillSmall".into(), 1),
            (1, "FillBig".into(), 1),
            (2, "EmptySmall".into(), 1),
            (3, "EmptyBig".into(), 1),
            (4, "SmallToBig".into(), 1),
            (5, "BigToSmall".into(), 1),
        ]
    );
    assert_eq!((distinct, generated), (16, 97));
    assert_eq!(both(&split), result);

    // a top-level existential splits once per binding, then the last disjunct
    let ran = run(
        "exists_slots",
        r#"---- MODULE ExistsSlots ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ \E i \in 1..3 : x' = (x + i) % 5
        \/ x' = 0
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(0, 3))],
        ModelPurpose::VerdictReady,
    );
    assert_eq!(ran.core.as_ref().unwrap().slots.len(), 4);
    assert_eq!(passed(&ran), (5, 21));
    assert_eq!(
        both(&ran),
        Found {
            distinct: 5,
            generated: 21,
            stop: None
        }
    );
}

#[test]
fn a_set_built_in_an_arm_not_taken_stops_nothing() {
    // `{x + 100}` holds an integer no represented set can: only the arm TLC never takes
    // builds it, so the search must not stop on it
    let ran = run(
        "untaken_arm",
        r#"---- MODULE UntakenArm ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\ s = {}
Next == /\ x' = (x + 1) % 3
        /\ s' = IF x < 5 THEN {x} ELSE {x + 100}
====
"#,
        "INIT Init\nNEXT Next\n",
        |tree| {
            vec![
                (Sort::Int, int(0, 2)),
                (
                    Sort::Set(Box::new(Sort::Int)),
                    VarRepr::BitSet {
                        universe: ints(tree, 0..3),
                        bits: Width::new(3),
                    },
                ),
            ]
        },
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (4, 5));
    assert_eq!(
        both(&ran),
        Found {
            distinct: 4,
            generated: 5,
            stop: None
        }
    );
}

const VIEWED: &str = r#"---- MODULE Viewed ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x' = (x + 1) % 4
        /\ y' = (y + 1) % 3
Vw == x
Bad == 10 \div (2 - x)
Inv == x < 4
====
"#;

fn viewed_vars(_: &Tree) -> Vec<(Sort, VarRepr)> {
    vec![(Sort::Int, int(0, 2)), (Sort::Int, int(0, 2))]
}

fn view_int(_: &Tree) -> Vec<(Sort, VarRepr)> {
    vec![(Sort::Int, int(-16, 6))]
}

#[test]
fn a_view_keys_states_as_tlc() {
    let ran = run_with(
        "viewed",
        VIEWED,
        "INIT Init\nNEXT Next\nVIEW Vw\nINVARIANT Inv\n",
        viewed_vars,
        Extra {
            view: Some(view_int),
            ..Extra::default()
        },
        ModelPurpose::VerdictReady,
    );
    // four views, each state of a new one expanded once
    assert_eq!(passed(&ran), (4, 5));
    assert!(verdict(&ran).meta.view, "the module fingerprints the view");
    assert_eq!(
        both(&ran),
        Found {
            distinct: 4,
            generated: 5,
            stop: None
        }
    );
}

#[test]
fn a_failed_view_stops_before_insertion_on_init_and_next() {
    // TLC evaluates the VIEW of the successor x = 2, whose \div by 0 stops the run
    let ran = run_with(
        "view_fails",
        VIEWED,
        "INIT Init\nNEXT Next\nVIEW Bad\n",
        viewed_vars,
        Extra {
            view: Some(view_int),
            ..Extra::default()
        },
        ModelPurpose::VerdictReady,
    );
    assert!(
        ran.reference
            .as_ref()
            .map_or(true, |r| r.report.verdict != Verdict::Passed),
        "the interpreter stops on the VIEW's error"
    );
    assert_eq!(both(&ran).stop.as_deref(), Some("fault"));

    let ran = run_with(
        "view_fails_init",
        &VIEWED.replace("Init == x = 0", "Init == x = 2"),
        "INIT Init\nNEXT Next\nVIEW Bad\n",
        viewed_vars,
        Extra {
            view: Some(view_int),
            ..Extra::default()
        },
        ModelPurpose::VerdictReady,
    );
    let m = &verdict(&ran).meta;
    assert!(m.view_init_error());
    assert_eq!(m.init_generated, 1);
    assert!(m.init.is_empty());
    let [
        warpspec_abi::wire::claim::UnkeyedInit::View {
            at: 0,
            state,
            fault,
        },
    ] = m.unkeyed_init.as_slice()
    else {
        panic!("missing VIEW failure")
    };
    assert_eq!(state, &[2]);
    assert_eq!(fault.raised, warpspec_abi::RaisedKind::Module);
}

const QUEUE: &str = r#"---- MODULE Queue ----
EXTENDS Naturals, Sequences
VARIABLES q, n
Init == q = <<>> /\ n = 0
Send == /\ Len(q) < 3
        /\ q' = Append(q, n)
        /\ n' = (n + 1) % 3
Recv == /\ q # <<>>
        /\ q' = Tail(q)
        /\ UNCHANGED n
Bump == /\ q # <<>>
        /\ q' = [q EXCEPT ![1] = (q[1] + 1) % 3]
        /\ UNCHANGED n
Twice == /\ Len(q) = 1
         /\ q' = q \o q
         /\ UNCHANGED n
Next == Send \/ Recv \/ Bump \/ Twice
Inv == /\ Len(q) <= 3
       /\ \A i \in DOMAIN q : q[i] \in 0..2
       /\ (q # <<>>) => Head(q) \in 0..2
====
"#;

fn queue_vars(_: &Tree) -> Vec<(Sort, VarRepr)> {
    vec![
        (
            Sort::Seq(Box::new(Sort::Int)),
            VarRepr::Seq {
                max_len: 3,
                elem: Box::new(int(0, 2)),
                word_bits: Width::new(2),
            },
        ),
        (Sort::Int, int(0, 2)),
    ]
}

#[test]
fn bounded_sequences_count_as_tlc() {
    let ran = run(
        "queue",
        QUEUE,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        queue_vars,
        ModelPurpose::VerdictReady,
    );
    let (distinct, generated) = passed(&ran);
    assert_eq!(
        both(&ran),
        Found {
            distinct,
            generated,
            stop: None
        }
    );

    // a sequence longer than the layout holds stops the search, never a wrong count
    let ran = run(
        "queue_long",
        &QUEUE
            .replace("Len(q) < 3", "Len(q) < 4")
            .replace("Len(q) <= 3", "Len(q) <= 4"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        queue_vars,
        ModelPurpose::VerdictReady,
    );
    assert!(passed(&ran).0 > distinct);
    assert_eq!(both(&ran).stop.as_deref(), Some("fault"));
}

const SPARSE: &str = r#"---- MODULE Sparse ----
EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = {}
Next == \/ \E i \in 1..4 : /\ i \notin s
                           /\ Cardinality(s) < 3
                           /\ s' = s \cup {i}
        \/ \E i \in s : s' = s \ {i}
Inv == Cardinality(s) <= 3 /\ s \subseteq 1..4
====
"#;

#[test]
fn sparse_sets_count_as_tlc() {
    let ran = run(
        "sparse",
        SPARSE,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        |_| {
            vec![(
                Sort::Set(Box::new(Sort::Int)),
                VarRepr::SparseSet {
                    cap: 3,
                    elem: Box::new(int(0, 3)),
                },
            )]
        },
        ModelPurpose::VerdictReady,
    );
    // the subsets of 1..4 with at most three members
    let (distinct, generated) = passed(&ran);
    assert_eq!(distinct, 15);
    assert_eq!(
        both(&ran),
        Found {
            distinct,
            generated,
            stop: None
        }
    );
}

const EFFECTS: &str = r#"---- MODULE Effects ----
EXTENDS Naturals, TLC
VARIABLES x, s
Init == /\ TLCSet(1, 0)
        /\ x \in {0, 1}
        /\ PrintT(x)
        /\ s = {}
Inc == /\ x < 3
       /\ TLCSet(1, TLCGet(1) + 1)
       /\ x' = x + 1
       /\ s' = s \cup {x}
       /\ PrintT(x > 1)
Reset == /\ x = 3
         /\ Print(TLCGet(1), TRUE)
         /\ x' = 0
         /\ UNCHANGED s
Next == Inc \/ Reset
====
"#;

fn effects_vars(tree: &Tree) -> Vec<(Sort, VarRepr)> {
    vec![
        (Sort::Int, int(0, 2)),
        (
            Sort::Set(Box::new(Sort::Int)),
            VarRepr::BitSet {
                universe: ints(tree, 0..=2),
                bits: Width::new(3),
            },
        ),
    ]
}

#[test]
fn prints_and_registers_in_init_and_next_do_as_tlc() {
    let (next, init) = ("/\\ x' = x + 1", "/\\ s = {}");
    let members = "/\\ IF \\A i \\in s : PrintT(i) THEN TRUE ELSE TRUE\n       /\\ x' = x + 1";
    for (name, spec) in [
        ("plain", EFFECTS.to_owned()),
        // a print of each member of a set known only at run time
        ("loop", EFFECTS.replace(next, members)),
        (
            "init_read",
            EFFECTS.replace(init, "/\\ s = {} /\\ TLCGet(1) = 0"),
        ),
    ] {
        prints_as_the_reference(name, &spec);
    }
}

fn prints_as_the_reference(name: &str, spec: &str) {
    let ran = run(
        &format!("effects_{name}"),
        spec,
        "INIT Init\nNEXT Next\n",
        effects_vars,
        ModelPurpose::VerdictReady,
    );
    let (distinct, generated) = passed(&ran);
    let m = verdict(&ran);
    assert!(m.meta.runtime && m.meta.one_worker && m.meta.prints);
    let (found, prints) = both_printing(&ran);
    assert_eq!(
        found,
        Found {
            distinct,
            generated,
            stop: None
        }
    );
    // each state expanded prints once, in the order TLC expanded them
    assert_eq!(prints, reference(&ran).report.prints.values());
    assert_eq!(
        prints.first().map(Vec::as_slice),
        Some(&["0".to_owned()][..])
    );
    assert!(
        prints
            .iter()
            .any(|p| matches!(&p[..], [n, t] if n == "5" && t == "TRUE")),
        "a Reset step printed the register: {prints:?}"
    );
}

/// TLC raises on a register nothing set
#[test]
fn a_read_of_an_unset_register_stops_the_search() {
    let ran = run(
        "effects_unset",
        &EFFECTS.replace("TLCGet(1) + 1", "TLCGet(2) + 1"),
        "INIT Init\nNEXT Next\n",
        effects_vars,
        ModelPurpose::VerdictReady,
    );
    assert!(matches!(
        reference(&ran).report.verdict,
        Verdict::NextError { .. }
    ));
    let (found, prints) = both_printing(&ran);
    assert_eq!(found.stop.as_deref(), Some("fault"));
    assert_eq!(prints, [["0"], ["1"]]);
}

#[test]
fn effects_the_runtime_cannot_do_as_tlc_decline() {
    let cases = [
        // no checker runtime call draws at random
        (
            "random",
            EFFECTS.replace("x' = x + 1", "x' = RandomElement({x + 1})"),
        ),
        // a register Next sets to no integer
        (
            "set",
            EFFECTS.replace("TLCSet(1, TLCGet(1) + 1)", "TLCSet(1, s)"),
        ),
    ];
    for (name, spec) in cases {
        let ran = run(
            &format!("effects_{name}"),
            &spec,
            "INIT Init\nNEXT Next\n",
            effects_vars,
            ModelPurpose::VerdictReady,
        );
        let declined = match (&ran.core, &ran.compiled) {
            (Err(d), _) => Some(d),
            (Ok(_), Some(Err(d))) => Some(d),
            _ => None,
        };
        assert_eq!(declined, Some(&Declined::Effect), "{name}");
    }
}

/// Invariants reading registers startup set and Next advances. TLC 2026.11.28 (1 worker,
/// `-fp 0`) stops `Seeded` on Inv at `x = 2` (3 distinct, 3 generated) and `Advanced` on Inv
/// at `x = 3` (4 distinct, 4 generated)
const INVARIANT_READS: [(&str, &str); 2] = [
    (
        "Seeded",
        "---- MODULE Seeded ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(2, 2)\n\
         Init == x = 0\nNext == x < 4 /\\ x' = x + 1\nInv == x < TLCGet(2)\n====\n",
    ),
    (
        "Advanced",
        "---- MODULE Advanced ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
         Init == x = 0 /\\ TLCSet(1, 0)\nNext == x < 3 /\\ TLCSet(1, TLCGet(1) + 1) /\\ x' = x + 1\n\
         Inv == x <= TLCGet(1) /\\ x < 3\n====\n",
    ),
];

#[test]
fn an_invariant_reads_the_registers_afresh_on_each_check() {
    let direct = Extra { ..Extra::default() };
    for (name, spec) in INVARIANT_READS {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let ran = run_with(
            &format!("invariant_reads_{name}"),
            spec,
            cfg,
            |_| vec![(Sort::Int, int(0, 3))],
            direct,
            ModelPurpose::VerdictReady,
        );
        let r = reference(&ran);
        assert_eq!(
            r.report.verdict,
            Verdict::Violated {
                invariant: "Inv".into()
            },
            "{name}"
        );
        let m = verdict(&ran);
        // a read leaves the workers free; only the search's own writes serialize them
        assert!(m.meta.runtime, "{name}");
        assert_eq!(m.meta.one_worker, name == "Advanced", "{name}");
        let (lir, jit, _) = searched(&ran);
        let want = if name == "Seeded" { 3 } else { 4 };
        for found in [lir, jit] {
            assert_eq!(found.stop.as_deref(), Some("invariant 1"), "{name}");
            assert_eq!((found.distinct, found.generated), (want, want), "{name}");
        }
    }
}

const PRUNED_INIT: &str = r#"---- MODULE PrunedInit ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..5
Next == x' = IF x < 2 THEN x + 1 ELSE x
Bound == x < 4
Inv == x # 7
====
"#;

#[test]
fn initial_states_the_constraint_prunes_count_and_are_checked_as_tlc() {
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let ran = run(
        "pruned_init",
        PRUNED_INIT,
        cfg,
        |_| vec![(Sort::Int, int(0, 3))],
        ModelPurpose::VerdictReady,
    );
    let (distinct, generated) = passed(&ran);
    let m = verdict(&ran);
    // two of Init's six states are pruned: generated, never kept, and placed in Init's order
    assert_eq!(m.meta.init_generated, 6);
    assert_eq!(m.meta.init_at, vec![0, 1, 2, 3]);
    assert!(m.meta.checks.pruned_codes().unwrap().init.is_empty());
    assert_eq!(
        both(&ran),
        Found {
            distinct,
            generated,
            stop: None
        }
    );

    // a pruned initial state still fails the invariant TLC checks on it
    let ran = run(
        "pruned_init_fails",
        &PRUNED_INIT.replace("x # 7", "x # 5"),
        cfg,
        |_| vec![(Sort::Int, int(0, 3))],
        ModelPurpose::VerdictReady,
    );
    assert!(matches!(
        &reference(&ran).report.verdict,
        Verdict::Violated { invariant } if invariant == "Inv"
    ));
    let m = verdict(&ran);
    assert_eq!(m.meta.checks.pruned_codes().unwrap().init, [1]);
    assert_eq!(m.meta.init_at, vec![0, 1, 2, 3, 5]);
    assert_eq!(both(&ran).stop.as_deref(), Some("pruned 1"));
    // the counterexample ends at the pruned x = 5, which the decoder gives
    let d = Decoder::new(m).expect("a pruned trace");
    assert_eq!(d.init_var(0, 0), [VisitOp::Int(5)]);
}

const GUARD_FAULT: &str = r#"---- MODULE GuardFault ----
EXTENDS Naturals
VARIABLE x
Init == x = FALSE
Next == \/ x /\ x' = (1 \div 0 = 0)
        \/ x' = TRUE
Inv == ~x
====
"#;

#[test]
fn a_fault_under_a_guard_leaves_later_disjuncts_to_run() {
    let bool_var = |_: &Tree| vec![(Sort::Bool, VarRepr::Bool)];
    let cases = [
        // the guard is false on the initial state: the second disjunct reaches TRUE
        ("guard_false", GUARD_FAULT.to_owned(), "invariant 1"),
        // the guard is true: the division fails before the second disjunct runs
        (
            "guard_true",
            GUARD_FAULT
                .replace("Init == x = FALSE", "Init == x = TRUE")
                .replace("Inv == ~x", "Inv == TRUE"),
            "fault",
        ),
        // the same guarded fault inside each branch of an enumerated existential
        (
            "enumerated",
            GUARD_FAULT.replace(
                "\\/ x /\\ x' = (1 \\div 0 = 0)",
                "\\/ \\E k \\in {1, 2} : x /\\ x' = (k \\div 0 = 0)",
            ),
            "invariant 1",
        ),
    ];
    for (name, spec, stop) in cases {
        let ran = run(
            &format!("guard_fault_{name}"),
            &spec,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            bool_var,
            ModelPurpose::VerdictReady,
        );
        let verdict = &reference(&ran).report.verdict;
        match stop {
            "fault" => assert!(
                matches!(verdict, Verdict::NextError { .. }),
                "{name}: {verdict:?}"
            ),
            _ => assert_eq!(
                verdict,
                &Verdict::Violated {
                    invariant: "Inv".into()
                },
                "{name}"
            ),
        }
        assert_eq!(both(&ran).stop.as_deref(), Some(stop), "{name}");
    }
}

const BOUNDS: &str = r#"---- MODULE Bounds ----
EXTENDS Naturals
VARIABLES x, y, d
Init == x = 0 /\ y = 0 /\ d = {0, 1}
Witness == \E i \in d, j \in d :
             IF i = 0 /\ j = 1 THEN 1 \div 0 = 0 ELSE i = 1 /\ j = 0
Next == /\ Witness = TRUE
        /\ \E i \in d, j \in d : x' = i /\ y' = j /\ d' = d
NotTen == ~(x = 1 /\ y = 0)
NotOne == ~(x = 0 /\ y = 1)
====
"#;

fn bounds_vars(tree: &Tree) -> Vec<(Sort, VarRepr)> {
    vec![
        (Sort::Int, int(0, 1)),
        (Sort::Int, int(0, 1)),
        (
            Sort::Set(Box::new(Sort::Int)),
            VarRepr::BitSet {
                universe: ints(tree, 0..=1),
                bits: Width::new(2),
            },
        ),
    ]
}

#[test]
fn bounds_over_sets_known_at_run_time_vary_the_first_fastest() {
    let ran = run(
        "bounds",
        BOUNDS,
        "INIT Init\nNEXT Next\nINVARIANT NotTen\nINVARIANT NotOne\n",
        bounds_vars,
        ModelPurpose::VerdictReady,
    );
    // the witness, a value rather than an action, is found at (1, 0) before the division at
    // (0, 1), and the successor (1, 0) is generated, so checked, before (0, 1)
    assert_eq!(
        reference(&ran).report.verdict,
        Verdict::Violated {
            invariant: "NotTen".into()
        }
    );
    assert_eq!(both(&ran).stop.as_deref(), Some("invariant 1"));
}

const FORMAL_EFFECT: &str = r#"---- MODULE FormalEffect ----
EXTENDS Naturals, TLC
VARIABLE x
Show(v) == PrintT(v)
Twice(F(_)) == LET once == F(x) IN once /\ once
Init == x = 0
Next == /\ Twice(Show) = TRUE
        /\ x' = 1 \div x
====
"#;

#[test]
fn a_global_operator_passed_through_a_formal_prints_once() {
    // as a value, TLC evaluates the LET definition once, printing once, then fails on the
    // division and prints once more as it runs the step again for its report; a specializer
    // that took the passed operator for pure would print twice each time
    let ran = run(
        "formal_effect",
        FORMAL_EFFECT,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(0, 1))],
        ModelPurpose::VerdictReady,
    );
    assert!(matches!(
        reference(&ran).report.verdict,
        Verdict::NextError { .. }
    ));
    assert_eq!(
        reference(&ran)
            .report
            .prints
            .in_phase(warpspec_interp::PrintPhase::Search),
        vec![vec!["0".to_owned()]]
    );
    let (found, prints) = both_printing(&ran);
    assert_eq!(found.stop.as_deref(), Some("fault"));
    assert_eq!(prints, [["0"]]);
}

const ARITHMETIC: &str = r#"---- MODULE Arithmetic ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = IF x = 1 THEN FAULTING ELSE x + 1
====
"#;

#[test]
fn integer_errors_on_known_operands_carry_tlcs_text() {
    for (name, faulting) in [
        ("negative_power", "2 ^ (0 - 1)"),
        ("zero_power", "0 ^ 0"),
        ("power_overflow", "2 ^ 31"),
        ("negative_divisor", "5 % (0 - 2)"),
        ("zero_divisor", "5 \\div 0"),
        ("quotient_overflow", "(-2147483647 - 1) \\div (0 - 1)"),
    ] {
        let ran = run_with(
            &format!("arithmetic_{name}"),
            &ARITHMETIC.replace("FAULTING", faulting),
            "INIT Init\nNEXT Next\n",
            |_| vec![(Sort::Int, int(0, 2))],
            Extra {
                integers: warpspec_sema::IntegerPolicy::Tlc32,
                ..Extra::default()
            },
            ModelPurpose::VerdictReady,
        );
        let Verdict::NextError { message, .. } = &reference(&ran).report.verdict else {
            panic!("{name}: {:?}", reference(&ran).report.verdict);
        };
        let labels = &ran.core.as_ref().expect("a specialized model").fault_labels;
        // the failing branch is walked first, so its check is the first site
        assert_eq!(
            labels.first().map(String::as_str),
            Some(&**message),
            "{name}"
        );
        assert_eq!(both(&ran).stop.as_deref(), Some("fault"), "{name}");
    }
}

const DYNAMIC_ASSERT: &str = r#"---- MODULE DynamicAssert ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\ Assert(x < 2, <<"x is", x>>)
        /\ x' = x + 1
====
"#;

#[test]
fn an_assert_whose_message_is_known_only_at_run_time_stops_the_search() {
    let ran = run(
        "dynamic_assert",
        DYNAMIC_ASSERT,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(0, 3))],
        ModelPurpose::VerdictReady,
    );
    assert!(matches!(
        reference(&ran).report.verdict,
        Verdict::NextError { .. }
    ));
    assert_eq!(both(&ran).stop.as_deref(), Some("fault"));
}

#[test]
fn a_plan_that_breaks_the_layout_contract_is_a_compiler_defect_not_a_decline() {
    // a storage narrower than the place it was given, and a state of no words
    let narrow: fn(&mut LayoutPlan) = |p| p.schema.vars[0].repr = int(0, 1);
    let empty: fn(&mut LayoutPlan) = |p| p.schema.state_words = 0;
    for (what, adjust) in [("narrow", narrow), ("empty", empty)] {
        let ran = run_with(
            &format!("contract_{what}"),
            HOUR_CLOCK,
            "INIT HCini\nNEXT HCnxt\n",
            |_| vec![(Sort::Int, int(0, 4))],
            Extra {
                adjust: Some(adjust),
                ..Extra::default()
            },
            ModelPurpose::VerdictReady,
        );
        assert!(
            matches!(ran.compiled, Some(Err(Declined::Internal(_)))),
            "{what}: {:?}",
            ran.compiled.map(|c| c.map(|_| ()))
        );
    }
}

const PRUNED_SHAPES: &str = r#"---- MODULE PrunedShapes ----
EXTENDS Naturals, Sequences
VARIABLES n, s, r, q, f, g
Init == /\ n = 0
        /\ s = {}
        /\ r = [b |-> "u", a |-> 0]
        /\ q = <<>>
        /\ f = [i \in {1, 2} |-> FALSE]
        /\ g = [i \in {2, 3} |-> FALSE]
Next == /\ n' = n + 1
        /\ s' = s \cup {n}
        /\ r' = [r EXCEPT !.a = n + 1]
        /\ q' = Append(q, n)
        /\ f' = [f EXCEPT ![1] = TRUE]
        /\ g' = [g EXCEPT ![3] = TRUE]
Small == n < 1
Inv == n # 1
====
"#;

#[test]
fn a_pruned_successor_decodes_as_tlc_prints_it() {
    let ran = run(
        "pruned_shapes",
        PRUNED_SHAPES,
        "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Inv\n",
        |tree| {
            let fun = |keys| {
                (
                    Sort::Function {
                        dom: Box::new(Sort::Int),
                        range: Box::new(Sort::Bool),
                    },
                    VarRepr::Function {
                        keys,
                        range: Box::new(VarRepr::Bool),
                    },
                )
            };
            vec![
                (Sort::Int, int(0, 2)),
                (
                    Sort::Set(Box::new(Sort::Int)),
                    VarRepr::BitSet {
                        universe: ints(tree, 0..=1),
                        bits: Width::new(2),
                    },
                ),
                (
                    Sort::Record(BTreeMap::from([
                        ("a".to_string(), Sort::Int),
                        ("b".to_string(), Sort::Str),
                    ])),
                    VarRepr::Record(vec![
                        ("a".into(), int(0, 2)),
                        (
                            "b".into(),
                            VarRepr::Enum {
                                values: vec![s(tree, "u")],
                                bits: Width::new(0),
                            },
                        ),
                    ]),
                ),
                (
                    Sort::Seq(Box::new(Sort::Int)),
                    VarRepr::Seq {
                        max_len: 2,
                        elem: Box::new(int(0, 1)),
                        word_bits: Width::new(1),
                    },
                ),
                fun(ints(tree, 1..=2)),
                fun(ints(tree, 2..=3)),
            ]
        },
        ModelPurpose::VerdictReady,
    );
    assert_eq!(
        reference(&ran).report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(both(&ran).stop.as_deref(), Some("pruned 1"));
    // the pruned successor of the initial state, built by slot 0 at its first emission
    let m = verdict(&ran);
    let d = Decoder::new(m).expect("a pruned trace");
    let from = &m.meta.init[..m.meta.words as usize];
    let var = |i| d.successor_var(from, 0, &[0], i).expect("the decoder runs");
    use VisitOp::{Bool, Close, Field, Int as I, Open, String as S};
    let (set, seq, rec, fun) = (
        warpspec_abi::KIND_SET,
        warpspec_abi::KIND_SEQ,
        warpspec_abi::KIND_REC,
        warpspec_abi::KIND_FUN,
    );
    assert_eq!(var(0), [I(1)]);
    assert_eq!(var(1), [Open(set), I(0), Close]);
    // TLC orders fields by when it first met each name, and the spec names b first
    assert_eq!(
        var(2),
        [
            Open(rec),
            Field("b".into()),
            S("u".into()),
            Field("a".into()),
            I(1),
            Close
        ]
    );
    assert_eq!(var(3), [Open(seq), I(0), Close]);
    // a function on 1..2 prints as a sequence, one on 2..3 as a function
    assert_eq!(var(4), [Open(seq), Bool(true), Bool(false), Close]);
    assert_eq!(
        var(5),
        [Open(fun), I(2), Bool(false), I(3), Bool(true), Close]
    );
    // a cursor whose rebuild is no pruned successor stops the decoder instead of printing
    // whatever the rebuild left behind
    assert!(
        d.successor_var(from, 0, &[5], 0).is_err(),
        "a cursor past the slot's successors"
    );
    assert!(
        d.successor_var(from, 9, &[0], 0).is_err(),
        "a slot the model has none of"
    );
}

/// Where `build` stops among the successors of `s`: the site it leaves in the successor's
/// first word and the fault `fault` gives at the same cursor, `None` when every successor
/// builds
fn stop_site(m: &Module, s: &[u64], slot: u32) -> Option<(u64, Option<FaultKind>)> {
    let it = Interp::new(m).expect("an interpretable module");
    let args = |want: u64| {
        vec![
            state(s),
            state(&vec![0; s.len()]),
            Value::int(Int::U32, slot.into()),
            state(&[want]),
        ]
    };
    for want in 0..64 {
        let mut a = args(want);
        let built = it
            .call("build", &mut a, Some(&mut Collect::default()))
            .expect("build")
            .bits()
            .expect("an outcome") as u32;
        match built & warpspec_abi::OUTCOME_MASK {
            warpspec_abi::BUILT | warpspec_abi::CONSTRAINED => {}
            warpspec_abi::DISABLED => return None,
            _ => {
                let site = words(&a[1])[0];
                let mut a = args(want);
                let code = it
                    .call("fault", &mut a, Some(&mut Collect::default()))
                    .expect("fault")
                    .bits()
                    .expect("a code") as u32;
                return Some((site, FaultKind::from_code(code)));
            }
        }
    }
    panic!("a stop or the end of the successors within 64 builds");
}

/// A case of TLC's, with what TLC 2026.11.28 (`-workers 1 -fp 0 -seed 1`) answered
struct Pin {
    name: &'static str,
    spec: &'static str,
    cfg: &'static str,
    vars: Vars,
    /// TLC's distinct and generated states, and where the search stops
    found: Found,
    /// Where `build` stops among the initial state's successors
    site: Option<(u64, FaultKind)>,
    /// What TLC printed, when the search itself decides it
    prints: Option<Vec<Vec<String>>>,
}

#[test]
fn searches_stop_where_and_as_tlc_does() {
    let module = |name: &str, body: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\n{body}\n====\n"
        )
    };
    let found = |distinct, generated, stop: Option<&str>| Found {
        distinct,
        generated,
        stop: stop.map(str::to_owned),
    };
    let module_error = FaultKind::ModuleError;
    let int01: Vars = |_| vec![(Sort::Int, int(0, 1))];
    let int0300: Vars = |_| vec![(Sort::Int, int(0, 9))];
    // an operand that is no integer, read before any successor is generated: 301/301. A
    // method that tests its operand raises its module's error (exit 255), one that casts it
    // the evaluator's (exit 75)
    let operand = |name, spec, fault| Pin {
        name,
        spec,
        cfg: "INIT Init\nNEXT Next\n",
        vars: int0300,
        found: found(301, 301, Some("fault")),
        site: Some((0, fault)),
        prints: Some(vec![]),
    };
    let pins = [
        operand(
            "SubSeqSecond",
            "Init == x \\in 0..300\nNext == x' = x /\\ SubSeq(<<x>>, TRUE, 1) = <<x>>",
            module_error,
        ),
        operand(
            "SubSeqThird",
            "Init == x \\in 0..300\nNext == x' = x /\\ SubSeq(<<x>>, 5, x = 0) = <<>>",
            module_error,
        ),
        operand(
            "Compared",
            "Init == x \\in 0..300\nNext == x' = x /\\ x < (x = 0)",
            module_error,
        ),
        operand(
            "Added",
            "Init == x \\in 0..300\nNext == x' = x /\\ x + (x = 0) = 1",
            FaultKind::EvalError,
        ),
        // a failure before any successor is generated: exit 255, 1/1, and the later
        // disjunct's print never runs
        Pin {
            name: "Before",
            spec: "Init == x = 0\nNext == (x' = 1 \\div x) \\/ (PrintT(99) /\\ x' = 0)",
            cfg: "INIT Init\nNEXT Next\n",
            vars: int01,
            found: found(1, 1, Some("fault")),
            site: Some((0, module_error)),
            prints: Some(vec![]),
        },
        // the same after a sibling generated a successor: exit 255, 2/1, still before the
        // failing successor is generated
        Pin {
            name: "DelayedGuard",
            spec: "Init == x = 0\nNext == (x = 0 /\\ x' = 0) \\/ (x' = 1 \\div x) \\/ (PrintT(99) /\\ x' = 1)",
            cfg: "INIT Init\nNEXT Next\n",
            vars: int01,
            found: found(1, 2, Some("fault")),
            site: Some((0, module_error)),
            prints: Some(vec![]),
        },
        // a CONSTRAINT failing on the generated successor x = 1: exit 255, 2/1
        Pin {
            name: "After",
            spec: "C == 1 \\div (1 - x) = 1\nInit == x = 0\nNext == x' = 1",
            cfg: "INIT Init\nNEXT Next\nCONSTRAINT C\n",
            vars: int01,
            found: found(1, 2, Some("fault")),
            site: Some((
                warpspec_abi::GENERATED_SITE,
                FaultKind::ConstraintError(FaultCause::ModuleError),
            )),
            prints: Some(vec![]),
        },
        // a successor that leaves x unassigned: exit 75, 2/1
        Pin {
            name: "Incomplete",
            spec: "Init == x = 0\nNext == x = 0 \\/ x' = 0",
            cfg: "INIT Init\nNEXT Next\n",
            vars: int01,
            found: found(1, 2, Some("fault")),
            site: Some((warpspec_abi::INCOMPLETE_SITE, FaultKind::EncodingLimit)),
            prints: Some(vec![]),
        },
        // an invariant broken by the first successor: exit 12, 2/2, trace 0 -> 1
        Pin {
            name: "Kept",
            spec: "I == x = 0\nInit == x = 0\nNext == (x' = 1) \\/ (PrintT(99) /\\ x' = 0)",
            cfg: "INIT Init\nNEXT Next\nINVARIANT I\n",
            vars: int01,
            found: found(2, 2, Some("invariant 1")),
            site: None,
            prints: None,
        },
        // the same on a successor the CONSTRAINT prunes: exit 12, 2/1, trace 0 -> 1
        Pin {
            name: "Pruned",
            spec: "C == x = 0\nI == x = 0\nInit == x = 0\nNext == (x' = 1) \\/ (PrintT(99) /\\ x' = 0)",
            cfg: "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT I\n",
            vars: int01,
            found: found(1, 2, Some("pruned 1")),
            site: None,
            prints: None,
        },
    ];
    for pin in pins {
        let ran = run(
            &format!("pin_{}", pin.name),
            &module(pin.name, pin.spec),
            pin.cfg,
            pin.vars,
            ModelPurpose::VerdictReady,
        );
        let answer = &reference(&ran).report.verdict;
        match pin.found.stop.as_deref() {
            Some("invariant 1" | "pruned 1") => assert_eq!(
                answer,
                &Verdict::Violated {
                    invariant: "I".into()
                },
                "{}",
                pin.name
            ),
            _ => assert_ne!(answer, &Verdict::Passed, "{}", pin.name),
        }
        // Cranelift's standalone search leaves the successors a stop's stage counts to the
        // host, which reads the stage from `fault` below; the model's own sink events carry
        // TLC's counts
        let (lir, jit, prints) = searched(&ran);
        assert_eq!(lir, pin.found, "{}", pin.name);
        assert_eq!(jit.stop, pin.found.stop, "{}", pin.name);
        if let Some(want) = &pin.prints {
            assert_eq!(&prints, want, "{}: no effect after the stop", pin.name);
        }
        let m = verdict(&ran);
        let init = &m.meta.init[..m.meta.words as usize];
        assert_eq!(
            ran.core
                .as_ref()
                .unwrap()
                .slots
                .iter()
                .find_map(|(slot, _, _)| stop_site(m, init, *slot)),
            pin.site.map(|(site, kind)| (site, Some(kind))),
            "{}",
            pin.name
        );
    }
    // a typed model value tested against Nat: TLC's evaluation error (exit 75), 1/1
    let ran = run(
        "pin_ModelTyped",
        &module(
            "ModelTyped",
            "CONSTANT mv\nInit == x = FALSE\nNext == x' = (mv \\in Nat)",
        ),
        "CONSTANT mv = A_1\nINIT Init\nNEXT Next\n",
        |_| vec![(Sort::Bool, VarRepr::Bool)],
        ModelPurpose::VerdictReady,
    );
    assert!(matches!(
        reference(&ran).report.verdict,
        Verdict::NextError { .. }
    ));
    let found = both(&ran);
    assert_eq!((found.distinct, found.stop.as_deref()), (1, Some("fault")));
}

#[test]
fn effects_and_model_values_run_as_tlc() {
    struct Case {
        name: &'static str,
        spec: &'static str,
        cfg: &'static str,
        vars: Vars,
        /// TLC's distinct and generated states; every case passes
        counts: (u64, u64),
        prints: Vec<Vec<String>>,
    }
    let int01: Vars = |_| vec![(Sort::Int, int(0, 1))];
    let boolean: Vars = |_| vec![(Sort::Bool, VarRepr::Bool)];
    let int03: Vars = |_| vec![(Sort::Int, int(0, 2))];
    let line = |s: &str| vec![s.to_owned()];
    let cases = [
        // a CONSTRAINT that prints, on the initial state and on its successor
        Case {
            name: "InitCheckPrint",
            spec: "C == PrintT(x)\nInit == x = 0\nNext == x' = x",
            cfg: "INIT Init\nNEXT Next\nCONSTRAINT C\n",
            vars: int01,
            counts: (1, 2),
            prints: vec![line("0"), line("0")],
        },
        // a CONSTRAINT that writes a register after one that prunes x = 1
        Case {
            name: "PruneRegs",
            spec: "C1 == x = 0\nC2 == TLCSet(0, x)\nInit == x \\in {0, 1}\nNext == x' = x",
            cfg: "INIT Init\nNEXT Next\nCONSTRAINT C1 C2\n",
            vars: int01,
            counts: (1, 3),
            prints: vec![],
        },
        // an action's universal quantifier runs its body for each member, in TLC's order
        Case {
            name: "ActionAll",
            spec: "Init == x = 0\nNext == (\\A i \\in {1, 2, 3} : PrintT(i)) /\\ x' = 0",
            cfg: "INIT Init\nNEXT Next\n",
            vars: int01,
            counts: (1, 2),
            prints: vec![line("1"), line("3"), line("2")],
        },
        // `\cup` of two sets TLC reduces is one normalized set: 1 then 3, once each
        Case {
            name: "CupNext",
            spec: "Init == x = 0\nNext == x = 0 /\\ x' \\in {3} \\cup {1, 3} /\\ PrintT(x')",
            cfg: "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            vars: int03,
            counts: (3, 3),
            prints: vec![line("1"), line("3")],
        },
        Case {
            name: "CupInit",
            spec: "Init == x \\in {3} \\cup {1, 3} /\\ PrintT(x)\nNext == UNCHANGED x",
            cfg: "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            vars: int03,
            counts: (2, 4),
            prints: vec![line("1"), line("3")],
        },
        // a difference reduces when its left side does, so the union is normalized too
        Case {
            name: "CupDiff",
            spec: "Init == x = 0\nNext == x = 0 /\\ x' \\in (0..1 \\ {5}) \\cup {3, 2} /\\ PrintT(x')",
            cfg: "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            vars: int03,
            counts: (4, 5),
            prints: vec![line("0"), line("1"), line("2"), line("3")],
        },
        // with one lazy side TLC enumerates the side it reduces first, written second here,
        // then the lazy one, a member of both twice; each pair prints as one integer, since
        // a printed tuple's text is TLC's Java class's
        Case {
            name: "CupLazy",
            spec: "Init == x = <<0, 0>>\nNext == x[2] = 0 /\\ x' \\in ({0, 1} \\X {1}) \\cup {<<3, 3>>, <<0, 1>>} /\\ PrintT(10 * x'[1] + x'[2])",
            cfg: "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            vars: |_| {
                vec![(
                    Sort::Tuple(vec![Sort::Int, Sort::Int]),
                    VarRepr::Tuple(vec![int(0, 2), int(0, 2)]),
                )]
            },
            counts: (4, 5),
            prints: vec![line("1"), line("33"), line("1"), line("11")],
        },
        // the bound context that decides the existential comes before the failing one
        Case {
            name: "TwoBounds",
            spec: "Init == x = {0, 1}\nNext == x' = IF (\\E i \\in x, j \\in x : (i = 1 /\\ j = 0) \\/ (IF j = 1 THEN 1 \\div 0 = 0 ELSE FALSE)) THEN x ELSE {}",
            cfg: "INIT Init\nNEXT Next\n",
            vars: |tree| {
                vec![(
                    Sort::Set(Box::new(Sort::Int)),
                    VarRepr::BitSet {
                        universe: ints(tree, 0..=1),
                        bits: Width::new(2),
                    },
                )]
            },
            counts: (1, 2),
            prints: vec![],
        },
    ];
    for c in cases {
        let spec = format!(
            "---- MODULE {} ----\nEXTENDS Integers, TLC\nVARIABLE x\n{}\n====\n",
            c.name, c.spec
        );
        let ran = run(
            &format!("pin_{}", c.name),
            &spec,
            c.cfg,
            c.vars,
            ModelPurpose::VerdictReady,
        );
        assert!(ran.core.is_ok(), "{}: {:?}", c.name, ran.core);
        assert_eq!(passed(&ran), c.counts, "{}", c.name);
        let (found, prints) = both_printing(&ran);
        assert_eq!(
            found,
            Found {
                distinct: c.counts.0,
                generated: c.counts.1,
                stop: None
            },
            "{}",
            c.name
        );
        assert_eq!(prints, c.prints, "{}", c.name);
        assert_eq!(
            reference(&ran).report.prints.values(),
            c.prints,
            "{}",
            c.name
        );
    }
    // an untyped model value is in neither Nat nor Int
    for set in ["Nat", "Int"] {
        let ran = run(
            &format!("pin_Model{set}"),
            &format!(
                "---- MODULE Model{set} ----\nEXTENDS Integers, TLC\nVARIABLE x\nCONSTANT mv\n\
                 Init == x = FALSE\nNext == x' = (mv \\in {set})\n====\n"
            ),
            "CONSTANT mv = mv\nINIT Init\nNEXT Next\n",
            boolean,
            ModelPurpose::VerdictReady,
        );
        assert_eq!(passed(&ran), (1, 2), "{set}");
        let found = both(&ran);
        assert_eq!(
            (found.distinct, found.generated, found.stop),
            (1, 2, None),
            "{set}"
        );
    }
    // the register Init wrote, read in the arm taken: x' = 0, so one distinct state
    let ran = run(
        "pin_CondRead",
        "---- MODULE CondRead ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == TLCSet(0, 0) /\\ x = 0\nNext == x' = IF x = 0 THEN TLCGet(0) ELSE 1\n====\n",
        "INIT Init\nNEXT Next\n",
        int01,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (1, 2));
    let found = both(&ran);
    assert_eq!((found.distinct, found.generated, found.stop), (1, 2, None));
    // TLC reads the register only where the taken arm uses the LET's definition (2/1, the
    // same states as above)
    let ran = run(
        "pin_LocalRead",
        "---- MODULE LocalRead ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == TLCSet(0, 0) /\\ x = 0\nNext == LET Read == TLCGet(0) IN x' = IF x = 0 THEN Read ELSE 1\n====\n",
        "INIT Init\nNEXT Next\n",
        int01,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (1, 2));
    let found = both(&ran);
    assert_eq!((found.distinct, found.generated, found.stop), (1, 2, None));
    // TLC prints `1..2` and then `{1, 2}`, two forms of one canonical value
    let ran = run(
        "pin_PrintSet",
        "---- MODULE PrintSet ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 1\nNext == PrintT(1..2) /\\ PrintT({1, 2}) /\\ x' = x\n====\n",
        "INIT Init\nNEXT Next\n",
        int01,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (1, 2));
    let (found, prints) = both_printing(&ran);
    assert_eq!((found.distinct, found.generated, found.stop), (1, 2, None));
    assert_eq!(prints, [["1..2"], ["{1, 2}"]]);
    // an Init that reads back the register its own CONSTRAINT wrote: TLC passes, 3/1
    let ran = run(
        "pin_InitC",
        "---- MODULE InitC ----\nEXTENDS Integers, TLC\nVARIABLE x\nC1 == x = 0\nC2 == TLCSet(0, 1)\nInit == TLCSet(0, 0) /\\ (x = 1 \\/ x = TLCGet(0))\nNext == x' = x\n====\n",
        "INIT Init\nNEXT Next\nCONSTRAINT C1 C2\n",
        int01,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (1, 3));
    let found = both(&ran);
    assert_eq!((found.distinct, found.generated, found.stop), (1, 3, None));
}

#[test]
fn forms_tlc_answers_by_representation_decline() {
    let cases = [
        // TLC fails (exit 75) applying a function with an integer domain to a model value,
        // an EXCEPT at a key of another kind than the domain
        (
            "ExModel",
            "CONSTANT mv\nVARIABLE x\nInit == x = [i \\in 1..2 |-> 0]\nNext == x' = [x EXCEPT ![mv] = 1]",
            "CONSTANT mv = mv\nINIT Init\nNEXT Next\n",
            Declined::Identity,
        ),
    ];
    for (name, body, cfg, declined) in cases {
        let spec = format!("---- MODULE {name} ----\nEXTENDS Integers, TLC\n{body}\n====\n");
        let ran = run(
            &format!("pin_{name}"),
            &spec,
            cfg,
            |_| vec![(Sort::Int, int(0, 1))],
            ModelPurpose::VerdictReady,
        );
        assert_eq!(ran.core, Err(declined), "{name}");
        assert!(ran.compiled.is_none(), "{name}");
    }
}

#[test]
fn layouts_that_break_their_contract_are_compiler_defects() {
    const REC: &str = r#"---- MODULE Rec ----
EXTENDS Naturals
VARIABLES r, y
Init == r = [a |-> 0] /\ y = "u"
Next == UNCHANGED <<r, y>>
====
"#;
    let vars: Vars = |tree| {
        vec![
            (
                Sort::Record(BTreeMap::from([("a".to_string(), Sort::Int)])),
                VarRepr::Record(vec![("a".into(), int(0, 1))]),
            ),
            (
                Sort::Str,
                VarRepr::Enum {
                    values: vec![s(tree, "u")],
                    bits: Width::new(1),
                },
            ),
        ]
    };
    fn enum_values(p: &mut LayoutPlan, f: fn(&CanonValue) -> Vec<CanonValue>) {
        if let VarRepr::Enum { values, .. } = &mut p.schema.vars[1].repr {
            let v = values[0].clone();
            *values = f(&v);
        }
    }
    let cases: [(&str, Adjust); 4] = [
        ("empty_enum", |p| enum_values(p, |_| vec![])),
        ("duplicate_enum", |p| {
            enum_values(p, |v| vec![v.clone(), v.clone()])
        }),
        // the second variable placed over the first's bits
        ("overlap", |p| {
            let v = &p.schema.vars[1];
            p.schema.vars[1] = LayoutDecision::placed(
                v.var,
                v.name.clone(),
                v.sort.clone(),
                v.bounds.clone(),
                v.repr.clone(),
                Width::ZERO,
            )
            .expect("fixture layout fits");
        }),
        // a record field the startup name table never ranked
        ("unranked_name", |p| {
            if let VarRepr::Record(fs) = &mut p.schema.vars[0].repr {
                fs[0].0 = "zz_unranked".into();
            }
            if let Sort::Record(fs) = &mut p.schema.vars[0].sort {
                let s = fs.remove("a").expect("the field");
                fs.insert("zz_unranked".into(), s);
            }
        }),
    ];
    for (name, adjust) in cases {
        let ran = run_with(
            &format!("contract_{name}"),
            REC,
            "INIT Init\nNEXT Next\n",
            vars,
            Extra {
                lower_adjust: Some(adjust),
                probe_name: Some("zz_unranked"),
                ..Extra::default()
            },
            ModelPurpose::VerdictReady,
        );
        assert!(ran.core.is_ok(), "{name}: the layout specialized is sound");
        assert!(
            matches!(ran.compiled, Some(Err(Declined::Internal(_)))),
            "{name}: {:?}",
            ran.compiled.as_ref().map(|r| r.as_ref().err())
        );
        // lowering only reads the startup's names: it never ranks a new one
        assert_eq!(ran.probe_held, Some((false, false)), "{name}");
    }
}

#[test]
fn core_that_breaks_an_invariant_of_its_form_fails_verification() {
    use warpspec_gen::pipeline::core_ir::{
        AtomEval, AtomSource, Block, CoreBinOp, CoreExpr, CoreVal, CoreVerifyError, Def, Effect,
        EffectPhase, EffectSite, End, FaultSite, FaultSiteId, Generated, Judge, LiveProgram, Loops,
        SiteCause, Slot, StateAtom, StateValue, StepAtom, Stmt, TempId,
    };
    let tree = Tree::new(warpspec_value::canon::NameTable::new(std::iter::empty()));
    let one = CoreVal::Static(tree.int(1));
    let yes = CoreVal::Static(tree.bool(true));
    let no = CoreVal::Static(tree.bool(false));
    let x = CoreVal::Dynamic(TempId(0), Sort::Int);
    let keep = |v: CoreVal| {
        Action::Generate(Generated::Complete {
            state: vec![v],
            judge: Judge::Keep,
        })
    };
    let site = FaultSite {
        id: FaultSiteId(0),
        cause: SiteCause::Fault(FaultKind::ModuleError),
        label: "The second argument of \\div is 0.".into(),
        expr: None,
    };
    // Next binds x from the state, then does `body`, then keeps `x`
    let program = |body: Vec<Stmt>, temps: Vec<Sort>, last: Action| CoreProgram {
        vars: 1,
        init: keep(one.clone()),
        initial: Err(DeclineRule::MissingInit.into_reason()),
        next: vec![Slot {
            tlc_action_id: 0,
            split: 0,
            source: warpspec_sema::hir::Expr::bool(true).id(),
            name: "Next".into(),
            args: warpspec_sema::startup::ActionArgs::None,
            scope: Default::default(),
            body: Action::Do(
                std::iter::once(Stmt::Let {
                    dst: TempId(0),
                    sort: Sort::Int,
                    def: Def::Expr(CoreExpr::ReadVar(VarId::from_index(0))),
                })
                .chain(body)
                .collect(),
                Box::new(last),
            ),
        }],
        invariants: vec![],
        view: None,
        live: None,
        sites: vec![site.clone()],
        temps,
    };
    let int2 = vec![Sort::Int, Sort::Int];
    // x, the Boolean a guard binds, and the quotient
    let guarded = vec![Sort::Int, Sort::Bool, Sort::Int];
    let ne = |dst, k: i32| Stmt::Let {
        dst,
        sort: Sort::Bool,
        def: Def::Expr(CoreExpr::Binary(
            CoreBinOp::Ne,
            x.clone(),
            CoreVal::Static(tree.int(k)),
        )),
    };
    let div = |dst| Stmt::Let {
        dst,
        sort: Sort::Int,
        def: Def::Expr(CoreExpr::Binary(CoreBinOp::Div, one.clone(), x.clone())),
    };
    let successor = |number| EffectSite {
        phase: EffectPhase::Successor,
        number,
        again: false,
        loops: Loops::default(),
    };
    let print = |site| Stmt::Effect {
        effect: Effect::PrintT {
            value: one.clone().into(),
        },
        site,
    };
    // the first effect again, inside one loop
    let repeated = |shared| EffectSite {
        again: true,
        loops: Loops { around: 1, shared },
        ..successor(Some(1))
    };
    let once = program(
        vec![print(successor(Some(1))), print(repeated(1))],
        vec![Sort::Int],
        keep(x.clone()),
    );
    assert_eq!(verify_program(once).err(), None);
    // a search that takes the second action alone never does the first one's print
    let mut across = program(
        vec![print(successor(Some(1)))],
        vec![Sort::Int],
        keep(x.clone()),
    );
    let mut later = across.next[0].clone();
    (later.tlc_action_id, later.split) = (1, 1);
    if let Action::Do(stmts, _) = &mut later.body {
        stmts[0] = Stmt::Let {
            dst: TempId(1),
            sort: Sort::Int,
            def: Def::Expr(CoreExpr::ReadVar(VarId::from_index(0))),
        };
        stmts[1] = print(EffectSite {
            again: true,
            ..successor(Some(1))
        });
    }
    across.temps.push(Sort::Int);
    across.next.push(later);
    assert_eq!(
        verify_program(across).err(),
        Some(CoreVerifyError::RepeatedEffect(1))
    );
    let cases: Vec<(&str, CoreProgram, CoreVerifyError)> = vec![
        // what one arm binds read after the conditional
        (
            "arm_local_escape",
            program(
                vec![Stmt::If {
                    cond: yes.clone(),
                    join: TempId(1),
                    sort: Sort::Int,
                    then: Block {
                        stmts: vec![Stmt::Let {
                            dst: TempId(2),
                            sort: Sort::Int,
                            def: Def::Expr(CoreExpr::Val(one.clone())),
                        }],
                        end: End::Yield(CoreVal::Dynamic(TempId(2), Sort::Int)),
                    },
                    els: Block {
                        stmts: vec![],
                        end: End::Yield(one.clone()),
                    },
                }],
                vec![Sort::Int, Sort::Int, Sort::Int],
                keep(CoreVal::Dynamic(TempId(2), Sort::Int)),
            ),
            CoreVerifyError::NotInScope(TempId(2)),
        ),
        // the successor read back through a primed variable
        (
            "primed_read",
            program(
                vec![Stmt::Let {
                    dst: TempId(1),
                    sort: Sort::Int,
                    def: Def::Expr(CoreExpr::ReadPrime(VarId::from_index(0))),
                }],
                int2.clone(),
                keep(x.clone()),
            ),
            CoreVerifyError::PrimedRead,
        ),
        // a check naming a site the program has none of
        (
            "absent_site",
            program(
                vec![Stmt::Check {
                    cond: yes.clone(),
                    site: FaultSiteId(7),
                }],
                vec![Sort::Int],
                keep(x.clone()),
            ),
            CoreVerifyError::UnknownSite(FaultSiteId(7)),
        ),
        // a statement after a check known to fail, which must end its region as a raise
        (
            "op_after_raise",
            program(
                vec![
                    Stmt::Check {
                        cond: no.clone(),
                        site: FaultSiteId(0),
                    },
                    div(TempId(1)),
                ],
                int2.clone(),
                keep(x.clone()),
            ),
            CoreVerifyError::KnownFailure(FaultSiteId(0)),
        ),
        // a division by a value that may be 0 with no check before it
        (
            "unguarded_partial",
            program(vec![div(TempId(1))], int2.clone(), keep(x.clone())),
            CoreVerifyError::UnguardedPartial(TempId(1)),
        ),
        // a check before the division that proves another condition than its divisor's
        (
            "guard_of_another_condition",
            program(
                vec![
                    ne(TempId(1), 5),
                    Stmt::Check {
                        cond: CoreVal::Dynamic(TempId(1), Sort::Bool),
                        site: FaultSiteId(0),
                    },
                    div(TempId(2)),
                ],
                guarded.clone(),
                keep(x.clone()),
            ),
            CoreVerifyError::UnguardedPartial(TempId(2)),
        ),
        // one temporary generated twice
        (
            "duplicate_generation",
            program(
                vec![
                    Stmt::Let {
                        dst: TempId(1),
                        sort: Sort::Int,
                        def: Def::Expr(CoreExpr::Val(one.clone())),
                    },
                    Stmt::Let {
                        dst: TempId(1),
                        sort: Sort::Int,
                        def: Def::Expr(CoreExpr::Val(one.clone())),
                    },
                ],
                int2.clone(),
                keep(x.clone()),
            ),
            CoreVerifyError::Redefined(TempId(1)),
        ),
        // a candidate of two values for one variable
        (
            "duplicate_assignment",
            program(
                vec![],
                vec![Sort::Int],
                Action::Generate(Generated::Complete {
                    state: vec![x.clone(), x.clone()],
                    judge: Judge::Keep,
                }),
            ),
            CoreVerifyError::Candidate("a candidate of 2 values for 1 variables".into()),
        ),
        // a successor's print carrying Init's phase
        (
            "missing_effect_phase",
            program(
                vec![Stmt::Effect {
                    effect: Effect::PrintT {
                        value: x.clone().into(),
                    },
                    site: EffectSite {
                        phase: EffectPhase::Init,
                        number: None,
                        again: false,
                        loops: Loops::default(),
                    },
                }],
                vec![Sort::Int],
                keep(x.clone()),
            ),
            CoreVerifyError::WrongPhase {
                expected: EffectPhase::Successor,
                found: EffectPhase::Init,
            },
        ),
        // a successor's print with no number in walk order
        (
            "unnumbered_effect",
            program(
                vec![Stmt::Effect {
                    effect: Effect::PrintT {
                        value: x.clone().into(),
                    },
                    site: successor(None),
                }],
                vec![Sort::Int],
                keep(x.clone()),
            ),
            CoreVerifyError::EffectNumber {
                expected: Some(1),
                found: None,
            },
        ),
        // a print said to repeat the number of an earlier effect, which wrote a register
        (
            "repeated_effect",
            program(
                vec![
                    Stmt::Effect {
                        effect: Effect::WriteRegister {
                            key: warpspec_abi::RunRegister::Index(1),
                            value: x.clone(),
                        },
                        site: successor(Some(1)),
                    },
                    Stmt::Effect {
                        effect: Effect::PrintT {
                            value: x.clone().into(),
                        },
                        site: EffectSite {
                            again: true,
                            ..successor(Some(1))
                        },
                    },
                ],
                vec![Sort::Int],
                keep(x.clone()),
            ),
            CoreVerifyError::RepeatedEffect(1),
        ),
        // the iterations of a loop each repeat a print that stood before it
        (
            "repeated_effect_told_apart",
            program(
                vec![print(successor(Some(1))), print(repeated(0))],
                vec![Sort::Int],
                keep(x.clone()),
            ),
            CoreVerifyError::RepeatedEffect(1),
        ),
        // iterations that share a print the runtime does not count
        (
            "shared_effect_without_number",
            program(
                vec![print(EffectSite {
                    number: None,
                    ..repeated(1)
                })],
                vec![Sort::Int],
                keep(x.clone()),
            ),
            CoreVerifyError::SharedEffect,
        ),
    ];
    for (name, p, want) in cases {
        assert_eq!(verify_program(p).err(), Some(want), "{name}");
    }
<<<<<<< HEAD
    // a value TLC cannot list fails the successor that holds it, and no state of Init
    let unlisted = || {
        Action::Generate(Generated::Complete {
            state: vec![one.clone()],
            judge: Judge::Unlisted(site.id),
        })
    };
    let step = program(vec![], vec![Sort::Int], unlisted());
    assert_eq!(verify_program(step).err(), None);
    let mut start = program(vec![], vec![Sort::Int], keep(x.clone()));
    start.init = unlisted();
    assert_eq!(
        verify_program(start).err(),
        Some(CoreVerifyError::Candidate(
            "an unlisted value outside Next".into()
        ))
    );
    // an invariant may read a register afresh on each check, but never print or write one:
    // TLC does those on every check, which no numbered effect or trace recovery replays
||||||| 3e86a7b80
    // an invariant may read a register afresh on each check, but never print or write one:
    // TLC does those on every check, which no numbered effect or trace recovery replays
=======
    // an invariant prints, writes and reads afresh each time the search checks it, which the VIEW
    // and a temporal check cannot, as the search evaluates those as often as it likes
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    let state = EffectSite {
        phase: EffectPhase::State,
        number: None,
        again: false,
        loops: Loops::default(),
    };
    let register = || warpspec_abi::RunRegister::Index(1);
    let invariant = |stmts: Vec<Stmt>| {
        let mut p = program(vec![], vec![Sort::Int, Sort::Int], keep(x.clone()));
        p.invariants
            .push(warpspec_gen::pipeline::core_ir::Invariant {
                index: 0,
                property: "Inv".into(),
                name: "Inv".into(),
                source: warpspec_sema::hir::Expr::bool(true).id(),
                scope: Default::default(),
                body: Block {
                    stmts,
                    end: End::Yield(yes.clone()),
                },
            });
        verify_program(p).err()
    };
    let view = |stmts: Vec<Stmt>| {
        let mut p = program(vec![], vec![Sort::Int, Sort::Int], keep(x.clone()));
        p.view = Some(Block {
            stmts,
            end: End::Yield(one.clone()),
        });
        verify_program(p).err()
    };
    let atom = |stmts: Vec<Stmt>| AtomEval {
        source: AtomSource::Property(warpspec_sema::hir::Expr::bool(true).id()),
        body: Block {
            stmts,
            end: End::Yield(yes.clone()),
        },
    };
    let live = |state: Vec<StateAtom>, step: Vec<StepAtom>| {
        let mut p = program(vec![], vec![Sort::Int, Sort::Int], keep(x.clone()));
        p.live = Some(LiveProgram {
            first_init: state.len(),
            first_action: step.len(),
            state,
            step,
        });
        verify_program(p).err()
    };
    let state_atom = |stmts: Vec<Stmt>| {
        let name = "P".into();
        let value = StateValue::Eval(atom(stmts));
        live(vec![StateAtom { name, value }], vec![])
    };
    let step_atom = |stmts: Vec<Stmt>| {
        let (name, eval) = ("P".into(), atom(stmts));
        let guard = None;
        live(vec![], vec![StepAtom { name, eval, guard }])
    };
    assert_eq!((state_atom(vec![]), step_atom(vec![])), (None, None));
    for effect in [
        Effect::PrintT {
            value: one.clone().into(),
        },
        Effect::WriteRegister {
            key: register(),
            value: one.clone(),
        },
    ] {
        let stmts = vec![Stmt::Effect {
            effect: effect.clone(),
            site: state,
        }];
        assert_eq!(invariant(stmts.clone()), None, "{effect:?}");
        for (place, err) in [
            ("VIEW", view(stmts.clone())),
            ("state atom", state_atom(stmts.clone())),
            ("step atom", step_atom(stmts)),
        ] {
            assert_eq!(
                err,
                Some(CoreVerifyError::StateEffect),
                "{place} {effect:?}"
            );
        }
    }
    assert_eq!(
        invariant(vec![Stmt::Let {
            dst: TempId(1),
            sort: Sort::Int,
            def: Def::ReadRegister {
                key: register(),
                site: state,
            },
        }]),
        None
    );
    // the same frame with a guarded division and a numbered print verifies
    let ok = program(
        vec![
            ne(TempId(1), 0),
            Stmt::Check {
                cond: CoreVal::Dynamic(TempId(1), Sort::Bool),
                site: FaultSiteId(0),
            },
            div(TempId(2)),
            Stmt::Effect {
                effect: Effect::PrintT {
                    value: x.clone().into(),
                },
                site: successor(Some(1)),
            },
        ],
        guarded,
        keep(x),
    );
    let verified = verify_program(ok).expect("a well-formed program verifies");
    assert_eq!(verified.effect_cuts(), &[1]);
}

#[test]
fn an_applied_function_assigns_in_next_but_not_in_init() {
    let module = |init: &str, next: &str| {
        format!(
            "---- MODULE AppAssign ----\nEXTENDS Integers\nVARIABLES x, y\nInit == {init}\nNext == {next}\n====\n"
        )
    };
    let vars: Vars = |_| vec![(Sort::Int, int(0, 1)), (Sort::Int, int(0, 1))];
    // TLC evaluates the application in Init as a value and fails on y (exit 75, 0 states);
    // the reference interpreter still assigns y here, so only the compiled side is pinned
    let ran = run(
        "app_init",
        &module("x = 1 /\\ [i \\in {1} |-> y = i][1]", "UNCHANGED <<x, y>>"),
        "INIT Init\nNEXT Next\n",
        vars,
        ModelPurpose::VerdictReady,
    );
    assert!(
        !matches!(ran.compiled, Some(Ok(_))),
        "no compiled model assigns y in Init: {:?}",
        ran.compiled.as_ref().map(|r| r.as_ref().err())
    );
    // in Next the body is walked as an action and assigns y': 3 generated, 2 distinct
    let ran = run(
        "app_next",
        &module(
            "x = 1 /\\ y = 0",
            "[i \\in {1} |-> y' = i][1] /\\ UNCHANGED x",
        ),
        "INIT Init\nNEXT Next\n",
        vars,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&ran), (2, 3));
    assert_eq!(
        both(&ran),
        Found {
            distinct: 2,
            generated: 3,
            stop: None
        }
    );
}

#[test]
fn a_lazy_left_union_keeps_left_to_right_evaluation() {
    // 1. A lazy left operand that faults evaluates before the reducible right operand's Print,
    // so TLC prints nothing
    let fault_left = run(
        "cup_lazy_left_fault",
        r#"---- MODULE CupLazyLeftFault ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = <<0, 1>>
Next == x' \in ({1 \div 0} \X {1}) \cup {Print(2, <<3, 3>>)}
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| {
            vec![(
                Sort::Tuple(vec![Sort::Int, Sort::Int]),
                VarRepr::Tuple(vec![int(0, 2), int(0, 2)]),
            )]
        },
        ModelPurpose::VerdictReady,
    );
    let r = fault_left.reference.as_ref().expect("reference ran");
    assert!(
        r.report.prints.is_empty(),
        "left fault stops before right prints: {:?}",
        r.report.prints
    );
    assert!(matches!(r.report.verdict, Verdict::NextError { .. }));
    let (found, prints) = both_printing(&fault_left);
    assert_eq!(found.stop.as_deref(), Some("fault"));
    assert!(prints.is_empty(), "{prints:?}");

    // 2. A SetFilter over a state variable unioned with a reducible set compiles with TLC's
    // counts (4 distinct, 13 generated; TLC 2026.11.28)
    let filter_unknown = run(
        "cup_filter_unknown",
        r#"---- MODULE CupFilterUnknown ----
EXTENDS Integers
VARIABLES s, x
Init == s = {1, 2} /\ x = 0
Next == UNCHANGED s /\ x' \in {i \in s : i > 0} \cup {3}
====
"#,
        "INIT Init\nNEXT Next\n",
        |tree| {
            vec![
                (
                    Sort::Set(Box::new(Sort::Int)),
                    VarRepr::BitSet {
                        universe: ints(tree, 1..4),
                        bits: Width::new(3),
                    },
                ),
                (Sort::Int, int(0, 2)),
            ]
        },
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&filter_unknown), (4, 13));
    assert_eq!(
        both(&filter_unknown),
        Found {
            distinct: 4,
            generated: 13,
            stop: None
        }
    );
}

#[test]
fn review_regressions_match_tlc_or_decline() {
    // 1. A SetFilter whose predicate faults on another member raises (exit 75, no initial
    // state) rather than testing only x
    let const_filter = run(
        "filter_unknown_const",
        r#"---- MODULE FilterUnknownConst ----
EXTENDS Integers
CONSTANT S
VARIABLE x
Init == x = (1 \in {y \in S : 1 \div y = 1})
Next == UNCHANGED x
====
"#,
        "CONSTANT S = {0, 1}\nINIT Init\nNEXT Next\n",
        |_| vec![(Sort::Bool, VarRepr::Bool)],
        ModelPurpose::VerdictReady,
    );
    // an Init with no state but its error is left to the interpreter
    assert!(matches!(
        const_filter.compiled,
        Some(Err(Declined::Feature))
    ));

    let var_filter = run(
        "filter_unknown_var",
        r#"---- MODULE FilterUnknownVar ----
EXTENDS Integers
VARIABLES s, x
Init == s = {0, 1} /\ x = FALSE
Next == UNCHANGED s /\ x' = (1 \in {y \in s : 1 \div y = 1})
====
"#,
        "INIT Init\nNEXT Next\n",
        |tree| {
            vec![
                (
                    Sort::Set(Box::new(Sort::Int)),
                    VarRepr::BitSet {
                        universe: ints(tree, 0..2),
                        bits: Width::new(2),
                    },
                ),
                (Sort::Bool, VarRepr::Bool),
            ]
        },
        ModelPurpose::VerdictReady,
    );
    assert_eq!(both(&var_filter).stop.as_deref(), Some("fault"));

    // 2. Print shows its second argument as TLC holds it, an interval and no listed set
    let print_range = run(
        "print_range_second",
        r#"---- MODULE PrintRangeSecond ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = Print("lbl", 1..2)
Next == UNCHANGED x
====
"#,
        "INIT Init\nNEXT Next\n",
        |tree| {
            vec![(
                Sort::Set(Box::new(Sort::Int)),
                VarRepr::BitSet {
                    universe: ints(tree, 1..3),
                    bits: Width::new(2),
                },
            )]
        },
        ModelPurpose::VerdictReady,
    );
    let (found, prints) = both_printing(&print_range);
    assert_eq!((found.distinct, found.generated, found.stop), (1, 2, None));
    assert_eq!(prints, [["\"lbl\"", "1..2"]]);

    // startup evaluated this argument once, so neither compiled search should print
    let captured = run(
        "let_arg_captured",
        r#"---- MODULE LetArgCaptured ----
EXTENDS Integers, TLC
VARIABLE x
Op(p) == p /\ p /\ x' = 1
Init == x = 0
Next == LET a == PrintT("let_arg") IN Op(a)
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(0, 2))],
        ModelPurpose::VerdictReady,
    );
    assert_eq!(
        reference(&captured).report.prints.values(),
        [vec!["\"let_arg\""]]
    );
    assert_eq!(
        both_printing(&captured),
        (
            Found {
                distinct: 2,
                generated: 3,
                stop: None
            },
            vec![]
        )
    );

    // TLC prints at each use of a LET the search evaluates, and once where a value keeps it
    for (name, spec, printed) in [
        (
            "let_arg_effect_action",
            r#"---- MODULE LetArgEffectAction ----
EXTENDS Integers, TLC
VARIABLE x
Op(p) == p /\ p /\ x' = 1
Init == x = 0
Next == TRUE /\ (LET a == PrintT("let_arg") IN Op(a))
====
"#,
            vec![&["\"let_arg\""][..]; 4],
        ),
        (
            "let_local_effect_action",
            r#"---- MODULE LetLocalEffectAction ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == LET a == PrintT("let_local") IN a /\ a /\ x' = 1
====
"#,
            vec![&["\"let_local\""][..]; 4],
        ),
        (
            "let_arg_effect_value",
            r#"---- MODULE LetArgEffectValue ----
EXTENDS Integers, TLC
VARIABLE x
Op(p) == p + p
Init == x = 0
Next == x' = (LET a == Print("v", 1) IN Op(a))
====
"#,
            vec![&["\"v\"", "1"][..]; 2],
        ),
    ] {
        let ran = run(
            name,
            spec,
            "INIT Init\nNEXT Next\n",
            |_| vec![(Sort::Int, int(0, 2))],
            ModelPurpose::VerdictReady,
        );
        let (found, prints) = both_printing(&ran);
        assert_eq!((found.distinct, found.generated), (2, 3), "{name}");
        assert_eq!(prints, printed, "{name}");
        assert_eq!(reference(&ran).report.prints.values(), printed, "{name}");
    }

    // 4. Non-integer membership in an empty interval returns FALSE, never EvalError
    let empty_interval_dyn = run(
        "empty_interval_dyn",
        r#"---- MODULE EmptyIntervalDyn ----
EXTENDS Integers
VARIABLES x, y, z
Init == x = 0 /\ y = "a" /\ z = FALSE
Next == UNCHANGED <<x, y>> /\ z' = (y \in 1..x)
====
"#,
        "INIT Init\nNEXT Next\n",
        |tree| {
            vec![
                (Sort::Int, int(0, 1)),
                (
                    Sort::Str,
                    VarRepr::Enum {
                        values: vec![tree.str(tree.names().get("a").unwrap()).unwrap()],
                        bits: Width::new(0),
                    },
                ),
                (Sort::Bool, VarRepr::Bool),
            ]
        },
        ModelPurpose::VerdictReady,
    );
    let found = both(&empty_interval_dyn);
    assert_eq!(found.stop, None);
    assert_eq!((found.distinct, found.generated), (1, 2));

    let empty_interval_static = run(
        "empty_interval_static",
        r#"---- MODULE EmptyIntervalStatic ----
EXTENDS Integers
VARIABLE x
Init == x = ("a" \in 1..0)
Next == UNCHANGED x
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Bool, VarRepr::Bool)],
        ModelPurpose::VerdictReady,
    );
    let found = both(&empty_interval_static);
    assert_eq!(found.stop, None);
    assert_eq!((found.distinct, found.generated), (1, 2));

    // 5. Non-tuple in empty Cartesian product faults; lazy cup over it declines
    let empty_prod_dyn = run(
        "empty_prod_dyn",
        r#"---- MODULE EmptyProdDyn ----
EXTENDS Integers
VARIABLES n, x
Init == n = 1 /\ x = FALSE
Next == UNCHANGED n /\ x' = (n \in ({1} \X {}))
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(1, 0)), (Sort::Bool, VarRepr::Bool)],
        ModelPurpose::VerdictReady,
    );
    let found = both(&empty_prod_dyn);
    assert_eq!(found.stop.as_deref(), Some("fault"));

    let empty_prod_cup = run(
        "empty_prod_cup",
        r#"---- MODULE EmptyProdCup ----
EXTENDS Integers
VARIABLE x
Init == x = (1 \in (({1} \X {}) \cup {2}))
Next == UNCHANGED x
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Bool, VarRepr::Bool)],
        ModelPurpose::VerdictReady,
    );
    // TLC keeps the union lazily and asks the product first, which fails on the non-tuple
    // (0 states generated; TLC 2026.11.28); the analysis proves the union lazy, so the
    // specialized Init faults there too, and the lowering leaves an Init that stops with an
    // error to the interpreter
    assert!(matches!(
        reference(&empty_prod_cup).report.verdict,
        Verdict::InitError { .. }
    ));
    assert_eq!(
        empty_prod_cup.core.as_ref().map(|c| c.fault_labels.len()),
        Ok(1)
    );
    assert!(matches!(
        empty_prod_cup.compiled,
        Some(Err(Declined::Feature))
    ));

    // 6. Static Seq and Function indexed by dynamic key pass verify_core and match TLC
    let static_seq_idx = run(
        "static_seq_idx",
        r#"---- MODULE StaticSeqIdx ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == x' = <<2, 1>>[x]
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(1, 1))],
        ModelPurpose::VerdictReady,
    );
    let found = both(&static_seq_idx);
    assert_eq!(found.stop, None);
    assert_eq!((found.distinct, found.generated), (2, 3));

    let static_fun_idx = run(
        "static_fun_idx",
        r#"---- MODULE StaticFunIdx ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 10
Next == x' = ((10 :> 20) @@ (20 :> 10))[x]
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(0, 5))],
        ModelPurpose::VerdictReady,
    );
    let found = both(&static_fun_idx);
    assert_eq!(found.stop, None);
    assert_eq!((found.distinct, found.generated), (2, 3));

    // 7. An EXCEPT at an integer key leaves an empty function as it is, and applying one lowers
    // cleanly without indexing a length-0 array
    for (name, next_body) in [
        (
            "empty_fun_apply",
            "UNCHANGED f /\\ x' = IF 0 \\in 1..x THEN f[x] ELSE 0",
        ),
        (
            "empty_fun_except",
            "f' = [f EXCEPT ![x] = 0] /\\ UNCHANGED x",
        ),
    ] {
        let spec = format!(
            "---- MODULE EmptyFun ----\nEXTENDS Integers\nVARIABLES f, x\n\
             Init == f = [k \\in {{}} |-> k] /\\ x = 0\nNext == {next_body}\n====\n"
        );
        let ran = run(
            name,
            &spec,
            "INIT Init\nNEXT Next\n",
            |_| {
                vec![
                    (
                        Sort::Function {
                            dom: Box::new(Sort::Int),
                            range: Box::new(Sort::Int),
                        },
                        VarRepr::Function {
                            keys: vec![],
                            range: Box::new(int(0, 1)),
                        },
                    ),
                    (Sort::Int, int(0, 1)),
                ]
            },
            ModelPurpose::VerdictReady,
        );
        assert_eq!(passed(&ran), (1, 2), "{name}");
        let found = both(&ran);
        assert_eq!(found.stop, None, "{name}");
        assert_eq!((found.distinct, found.generated), (1, 2), "{name}");
    }
    let empty_fun_fault = run(
        "empty_fun_apply_reached",
        "---- MODULE EmptyFunFault ----\nEXTENDS Integers\nVARIABLES f, x\n\
         Init == f = [k \\in {} |-> k] /\\ x = 0\nNext == UNCHANGED f /\\ x' = f[x]\n====\n",
        "INIT Init\nNEXT Next\n",
        |_| {
            vec![
                (
                    Sort::Function {
                        dom: Box::new(Sort::Int),
                        range: Box::new(Sort::Int),
                    },
                    VarRepr::Function {
                        keys: vec![],
                        range: Box::new(int(0, 1)),
                    },
                ),
                (Sort::Int, int(0, 1)),
            ]
        },
        ModelPurpose::VerdictReady,
    );
    let found = both(&empty_fun_fault);
    assert_eq!(
        found.stop.as_deref(),
        Some("fault"),
        "applying an empty-domain function must stop with a fault"
    );

    // 8. SetOfTuplesValue.member on static functions: all-integer domains return FALSE,
    // non-integer keys raise EvalError (TLC jar verified)
    let int_key_product = run(
        "int_key_product_member",
        r#"---- MODULE IntKeyProduct ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = IF ((2 :> 1) \in ({1, 2} \X {1})) \/ ([i \in 2..3 |-> 0] \in ({1} \X {2})) THEN 1 ELSE 0
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(0, 1))],
        ModelPurpose::VerdictReady,
    );
    assert_eq!(passed(&int_key_product), (1, 2));
    let found = both(&int_key_product);
    assert_eq!((found.distinct, found.generated, found.stop), (1, 2, None));

    let str_key_product = run(
        "str_key_product_member",
        r#"---- MODULE StrKeyProduct ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = IF ("a" :> 1) \in ({1} \X {1}) THEN 1 ELSE 0
====
"#,
        "INIT Init\nNEXT Next\n",
        |_| vec![(Sort::Int, int(0, 1))],
        ModelPurpose::VerdictReady,
    );
    assert!(
        matches!(
            reference(&str_key_product).report.verdict,
            Verdict::NextError { .. }
        ),
        "expected EvalError on non-integer function key"
    );
    assert_eq!(both(&str_key_product).stop.as_deref(), Some("fault"));
}

const WATCHED: &str = r#"---- MODULE Watched ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Never == [](x # 2)
Two == <>[](x = 2)
Key == x
Sym == Permutations({a, b})
====
"#;

#[test]
fn a_promoted_property_stays_in_the_compiled_invariants() {
    let cfg = "CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nPROPERTY Never\n";
    let vars: Vars = |_| vec![(Sort::Int, int(0, 2))];
    let probe = run("watched_probe", WATCHED, cfg, vars, ModelPurpose::Probe);
    assert_eq!(
        reference(&probe).report.verdict,
        Verdict::Violated {
            invariant: "Never".into()
        }
    );
    let Some(Ok(CompiledArtifact::Probe(p))) = &probe.compiled else {
        panic!("a probe module");
    };
    assert!(p.meta.checks.verdict().is_ok());
    let ran = run(
        "watched_verdict",
        WATCHED,
        cfg,
        vars,
        ModelPurpose::VerdictReady,
    );
    assert_eq!(both(&ran).stop.as_deref(), Some("invariant 1"));
}

/// A probe may leave out a PROPERTY the compiled search does not check, and its module says so:
/// unwrapped and verified again for a verdict, it is refused, and a verdict's compile declines
/// the check rather than leave it out
#[test]
fn a_probe_that_leaves_out_a_property_never_verifies_as_a_verdict() {
    let cfg = "CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nPROPERTY Two\nVIEW Key\nSYMMETRY Sym\n";
    let vars: Vars = |_| vec![(Sort::Int, int(0, 2))];
    let run = |name, purpose| {
        let extra = Extra {
            view: Some(|_| vec![(Sort::Int, int(0, 2))]),
            adjust: Some(|plan| plan.has_symmetry = true),
            ..Extra::default()
        };
        run_with(name, WATCHED, cfg, vars, extra, purpose)
    };
    let probe = run("dropped_probe", ModelPurpose::Probe);
    let Some(Ok(CompiledArtifact::Probe(p))) = &probe.compiled else {
        panic!("a probe module");
    };
    assert!(matches!(
        p.meta.checks,
        warpspec_lir::CheckCoverage::Incomplete(warpspec_lir::MissingChecks::Configured(_))
    ));
    // the metadata a GPU search reads keeps the mark, which its search refuses
    assert_eq!(ModelMeta::new("Watched", p, None).checks, p.meta.checks);
    assert_eq!(
        warpspec_lir::verify(p.clone().into_module()).err(),
        Some(warpspec_lir::VerifyError::DroppedChecks)
    );
    let verdict = run("dropped_verdict", ModelPurpose::VerdictReady);
    assert_eq!(verdict.core.err(), Some(Declined::Uncompiled("Two".into())));
}

const LARGE_SUBSET: &str = r#"---- MODULE LargeSubset ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = IF Cardinality(SUBSET (1 .. 17)) > 0 THEN 0 ELSE 1
====
"#;

/// A value larger than the compiled path lists stops the compile with that limit as its typed
/// cause, never an unsupported feature, a layout limit or a TLC error, while the interpreter
/// still checks the model as TLC does
#[test]
fn a_store_limit_at_compile_time_keeps_its_typed_cause() {
    let large = |set: &str| LARGE_SUBSET.replace("SUBSET (1 .. 17)", set);
    let (interval, records, product) = (
        large("1 .. 5000"),
        large("[a : 1 .. 100, b : 1 .. 100]"),
        large("(1 .. 100) \\X (1 .. 100)"),
    );
    let doubled = LARGE_SUBSET
        .replace("FiniteSets", "FiniteSets, Sequences")
        .replace(
            "VARIABLE x",
            "VARIABLE x\nRECURSIVE D(_, _)\nD(s, n) == IF n = 0 THEN s ELSE D(s \\o s, n - 1)",
        )
        .replace("Cardinality(SUBSET (1 .. 17))", "Len(D(<<1>>, 13))");
    for (name, spec, what, size) in [
        ("large_subset", LARGE_SUBSET, "SUBSET of a set", 17),
        ("large_interval", interval.as_str(), "an interval", 5000),
        (
            "large_records",
            records.as_str(),
            "a set of records",
            10_000,
        ),
        ("large_sequence", doubled.as_str(), "a sequence", 8192),
        (
            "large_product",
            product.as_str(),
            "a product of sets",
            10_000,
        ),
    ] {
        let ran = run(
            name,
            spec,
            "INIT Init\nNEXT Next\n",
            |_| vec![(Sort::Int, int(0, 1))],
            ModelPurpose::VerdictReady,
        );
        assert_eq!(passed(&ran), (1, 2), "{name}");
        assert_eq!(
            ran.core.err(),
            Some(Declined::Resource(ResourceStop::TooLarge { what, size })),
            "{name}"
        );
    }
}

/// TLC lists the subsets of a successor's value to fingerprint it, and its 32-bit count fails
/// from 31 elements on: the compiled step raises that error at the set, under either integer
/// policy, and no set of 30 elements does
#[test]
fn a_successor_raises_tlcs_error_for_subsets_it_cannot_list() {
    use warpspec_sema::IntegerPolicy;
    for integers in [IntegerPolicy::Math, IntegerPolicy::Tlc32] {
        for (n, raises) in [(30, false), (31, true), (32, true), (63, true), (64, true)] {
            let spec = format!(
                "---- MODULE Large ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
                 Next == x' = IF x = 0 THEN SUBSET (1 .. {n}) ELSE 1\n====\n"
            );
            let ran = run_with(
                &format!("large_successor_{n}_{integers:?}"),
                &spec,
                "INIT Init\nNEXT Next\n",
                |_| vec![(Sort::Int, int(0, 1))],
                Extra {
                    integers,
                    ..Extra::default()
                },
                ModelPurpose::VerdictReady,
            );
            let m = verdict(&ran);
            let init = &m.meta.init[..m.meta.words as usize];
            let stop = stop_site(m, init, 0);
            if raises {
                let site = warpspec_abi::GENERATED_SITE;
                assert_eq!(stop, Some((site, Some(FaultKind::EvalError))), "{n}");
            } else {
                // the layout holds integers alone
                let trap = FaultKind::Trap(warpspec_abi::TrapReason::Capacity);
                assert_eq!(stop, Some((warpspec_abi::NO_SITE, Some(trap))), "{n}");
            }
            assert_eq!(both(&ran).stop.as_deref(), Some("fault"), "{n}");
        }
    }
}

#[test]
fn dynamic_integer_guards_distinguish_encoding_from_tlc_errors() {
    use warpspec_sema::IntegerPolicy;
    for (integers, site, expected) in [
        (
            IntegerPolicy::Math,
            warpspec_abi::NO_SITE,
            FaultKind::Trap(warpspec_abi::TrapReason::Capacity),
        ),
        (IntegerPolicy::Tlc32, 0, FaultKind::ModuleError),
    ] {
        let ran = run_with(
            "dynamic_integer_guard",
            "---- MODULE Guard ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 1\nNext == x' = IF x = 1 THEN x + 2147483647 ELSE 1\n====\n",
            "INIT Init\nNEXT Next\n",
            |_| vec![(Sort::Int, int(0, 1))],
            Extra {
                integers,
                ..Extra::default()
            },
            ModelPurpose::VerdictReady,
        );
        let m = verdict(&ran);
        let init = &m.meta.init[..m.meta.words as usize];
        assert_eq!(stop_site(m, init, 0), Some((site, Some(expected))));
        assert_eq!(both(&ran).stop.as_deref(), Some("fault"));
    }
}

#[test]
fn invariant_register_reads_follow_each_initial_occurrence() {
    let spec = r#"---- MODULE RegOrder ----
EXTENDS TLC
VARIABLE x
Init == (x = 0) \/ (x = 1 /\ TLCSet(1, 5))
Next == x' = x
Inv == (x = 0 /\ TLCGet(1) = 0) \/ (x = 1 /\ TLCGet(1) = 5)
Keep == x = 1
====
"#;
    let cfg = "INIT Init NEXT Next INVARIANT Inv";
    let vars: Vars = |_| vec![(Sort::Int, int(0, 1))];
    let direct = Extra { ..Extra::default() };
    let check = |name, text: &str, config: &str| {
        run_with(name, text, config, vars, direct, ModelPurpose::VerdictReady)
    };
    let unset = check("unset_before_write", spec, cfg);
    let m = verdict(&unset);
    let it = Interp::new(m).unwrap();
    let jit = CompiledModel::compile_with(m, Some(jit_runtime())).unwrap();
    RT.with_borrow_mut(|rt| *rt = TestRt::default());
    let mut states = m.meta.init.chunks_exact(m.meta.words as usize);
    for code in [warpspec_abi::INV_EVAL_ERROR | 1, 0] {
        let s = states.next().unwrap();
        if code == 0 {
            it.call("rt_start", &mut [], Some(&mut Collect::default()))
                .unwrap();
        }
        assert_eq!(
            it.call(
                "invariants_hold",
                &mut [state(s)],
                Some(&mut Collect::default())
            )
            .unwrap()
            .bits(),
            Some(code.into())
        );
        assert_eq!(jit.invariants_hold(s), code);
        assert_eq!(jit.invariant_failed(s, 1), Some(code));
    }
    let seeded = spec.replace("VARIABLE x", "VARIABLE x\nASSUME TLCSet(1, \"hello\")");
    let text = check("string_before_write", &seeded, cfg);
    assert_eq!(text.core.unwrap_err(), Declined::Effect);
    let intermediate = spec.replace("(x = 0)", "(x = 0 /\\ TLCSet(1, \"hello\"))");
    let text = check("string_during_init", &intermediate, cfg);
    assert!(matches!(text.compiled, Some(Err(Declined::Effect))));
    let pruned = check("pruned_register", spec, &format!("{cfg} CONSTRAINT Keep"));
    assert!(matches!(
        reference(&pruned).report.verdict,
        Verdict::InvariantError { .. }
    ));
    let m = verdict(&pruned);
    assert!(m.meta.runtime && !m.meta.one_worker);
}
