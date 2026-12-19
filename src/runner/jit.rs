//! The Cranelift JIT runner: a verified CPU verdict package compiled in this process and searched
//! by the host's drivers through the model ABI ([`super::native`]), so checking it runs no rustc
//!
//! [`JitRun::new`] admits a package and a claim request before compiling anything: only a
//! verdict package compiled for the CPU, whose states the host's drivers take and the request
//! admits. It then compiles the package's verified module with `warpspec-cranelift`: the search's
//! entry points ([`CompiledModel`]), the trace walks ([`TracedModel`]) and, when the PROPERTIES
//! need the pass, the liveness atoms ([`LiveModel`]), all against one [`Hosts`], so the
//! checker's runtime and the model's interned-value arena are the same to each. The table this
//! module builds only forwards the host's calls to that code; the host searches, and
//! [`JitRun::search`] returns its [`HostExit`] as the child runner's decoder admits it
//!
//! Everything the table points at lives in the [`JitRun`], which outlives the one run the host
//! installs it for and is freed after it, so no run sees another's code, names or initial states

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::ffi::c_void;
use std::fmt;
use std::ops::ControlFlow;
use std::sync::Arc;

use warpspec_abi::FaultKind;
use warpspec_abi::wire::claim::Request;
use warpspec_cranelift::{
    EntryPoints, FirstFailure, Forwarded, Hosts, LiveImage, LiveModel, Runtime, SinkEvent,
    StateBuf, TracedModel,
};
use warpspec_gen::pipeline::{CompileTarget, CompiledPackage, ModelPurpose};
use warpspec_host::HostExit;
use warpspec_host::generated::{FAULT_PRUNING, Fault, ModelCode, TRUNCATED_SITE};
use warpspec_host::model_abi::{
    ABI_VERSION, EmitBuild, EmitPruned, EmitState, EmitSuccessor, EmitTraced, Extras, Fairness,
    KIND_FUN, KIND_REC, KIND_SEQ, KIND_SET, LiveSolutionAbi, LiveSolutions, LivenessCheck,
    LivenessTables, ModelAbiMeta, ModelIntern, ModelPruned, ModelRuntime, ModelVTable,
    PRUNED_TRUNCATED, PropertyAtom, SUCC_CONSTRAINED, SUCC_KEPT, SUCC_OVERFLOW, SUCC_PRUNED,
    StrRef, SuccessorBatch, TableauNode, U32Slice, ValueVisitor, WriteBytes,
};
use warpspec_host::rt::{HOOKS, Hooks};
use warpspec_intern::{ArenaVal, InternArena, Rt, gm};
use warpspec_lir::cpu::{CpuLowered, lower_cpu_module};
use warpspec_lir::interp;
use warpspec_lir::ir::{ArenaFn, HostFn, InitStop, VisitOp};
use warpspec_lir::meta::{LiveMeta, Liveness, ModelMeta};
use warpspec_lir::pruned::{ArenaHost, Decoder};
use warpspec_lir::traced::{Event as WalkEvent, TraceWalk};
use warpspec_lir::{Blocker, VerifiedModule};
use warpspec_trace::{Layout, Val};

use super::native::{Admission, Admitted, Checks};
pub use super::native::{NativeError, Refusal};

/// Why the JIT runner gave no [`HostExit`]
#[derive(Debug)]
pub enum JitError {
    /// A probe package, which carries no verdict
    Probe,
    /// A package compiled for a target other than the CPU's
    Target(CompileTarget),
    /// The host's drivers do not take the model's states, or the request is for another model
    Refused(Refusal),
    /// The CPU lowering refused the verified module: liveness atoms it cannot translate, or
    /// invariant codes not at the ABI's bits
    Lowering(Blocker),
    /// Cranelift could not compile the module
    Compile(warpspec_cranelift::Error),
    /// The host's search stopped with no exit
    Host(NativeError),
}

impl fmt::Display for JitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Probe => f.write_str("a probe package carries no verdict"),
            Self::Target(t) => write!(f, "the package was compiled for {t:?}, not the CPU"),
            Self::Refused(r) => r.fmt(f),
            Self::Lowering(b) => write!(f, "{b}"),
            Self::Compile(e) => write!(f, "compile the model with Cranelift: {e}"),
            Self::Host(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for JitError {}

impl From<NativeError> for JitError {
    fn from(e: NativeError) -> Self {
        match e {
            NativeError::Refused(r) => Self::Refused(r),
            NativeError::Host(_) => Self::Host(e),
        }
    }
}

/// A verified CPU package compiled for one claim request, ready for the host to search
pub struct JitRun {
    tables: Tables,
    /// Reference-counted so moving `JitRun` never invalidates the raw `ctx` pointer held by `tables.vt`
    model: Arc<JitModel>,
    request: Request,
    /// What the package checks, which the request was admitted against
    deadlock: bool,
    liveness: bool,
}

impl JitRun {
    /// Admits `package` to the run `request` asks for, then compiles it under `request.model`.
    /// Refuses, before lowering or compiling anything, a probe, a package compiled for another
    /// target than the CPU, and a model [`Admission`] refuses: a state wider than the host's
    /// drivers take, or a request whose width, deadlock, liveness or search disagrees with the
    /// package
    pub fn new(package: &CompiledPackage, request: &Request) -> Result<Self, JitError> {
        Self::with_image(package, request, || None)
    }

    pub(crate) fn with_image(
        package: &CompiledPackage,
        request: &Request,
        image: impl FnOnce() -> Option<warpspec_cranelift::wscode::Artifact>,
    ) -> Result<Self, JitError> {
        let target = package.request().target();
        if !matches!(target, CompileTarget::Cpu(_)) {
            return Err(JitError::Target(target));
        }
        if package.request().purpose() != ModelPurpose::VerdictReady {
            return Err(JitError::Probe);
        }
        let m = package.lir().ok_or(JitError::Probe)?;
        let name = request.model.as_str();
        let words = usize::try_from(m.meta.words)
            .map_err(|_| JitError::Refused(Refusal::Request("state width")))?;
        let checks = Checks {
            // the model is compiled under the request's name, which is the run's identity
            name,
            words,
            deadlock: m.meta.check_deadlock,
            liveness: package.checks_liveness(),
        };
        // admitted before cloning, lowering or compiling anything
        Admission::check(checks, request).map_err(JitError::Refused)?;
        let CpuLowered { meta, .. } =
            lower_cpu_module(m.clone(), name).map_err(JitError::Lowering)?;
        let model = Arc::new(JitModel::compile(
            m,
            &meta,
            package.layout().clone(),
            image(),
        )?);
        let tables = Tables::new(&model, &meta)?;
        Ok(Self {
            tables,
            model,
            request: request.clone(),
            deadlock: checks.deadlock,
            liveness: checks.liveness,
        })
    }

    /// Runs the host's claim search over the compiled model and returns its exit as the child
    /// runner's decoder admits it
    pub fn search(&self) -> Result<HostExit, JitError> {
        self.search_with(&warpspec_host::Storage::default())
    }

    /// Search with this run's explicit storage policy
    pub fn search_with(&self, storage: &warpspec_host::Storage) -> Result<HostExit, JitError> {
        let extras = self.extras();
        // SAFETY: the table and everything it points at live in `self`, which outlives the
        // call, and its callbacks keep the ABI's contract over the model's own states
        let admitted = unsafe {
            Admitted::new(
                &self.tables.vt,
                Checks {
                    name: &self.tables.name,
                    words: self.model.words,
                    deadlock: self.deadlock,
                    liveness: self.liveness,
                },
                // a claim search takes no checkpoint, which is what the code identifies
                ModelCode::Library(0),
                extras,
                &self.request,
            )
        }
        .map_err(JitError::Refused)?;
        Ok(admitted.search_with(storage)?)
    }

    /// What the host knows of the model beside its table
    fn extras(&self) -> Extras {
        let live = self.model.live.as_ref();
        Extras {
            init_error: self.tables.view_init_error,
            inv_one_code: self.tables.inv_one_code,
            dense_key_bits: self.tables.dense_key_bits,
            live_init: live.and_then(LiveModel::init_entry),
            live_atom_fault: live.and_then(LiveModel::atom_fault_entry),
        }
    }
}

/// What the callbacks reach through the table's context: the compiled code, all of it against
/// one [`Hosts`], with what decodes the model's states
struct JitModel {
    words: usize,
    entry: EntryPoints,
    /// Keeps `entry` valid
    _compiled: warpspec_cranelift::CompiledModel,
    traced: TracedModel,
    live: Option<LiveModel>,
    layout: Layout,
    init: Vec<u64>,
    /// Where Init's evaluation stops after its states, as the module records it
    init_stop: Option<InitStop>,
    hosts: Hosts,
    /// The decoders of the states CONSTRAINT or ACTION_CONSTRAINT prunes, or why there are none
    pruned: Result<Decoder, String>,
}

impl JitModel {
    fn compile(
        m: &VerifiedModule,
        meta: &ModelMeta,
        layout: Layout,
        image: Option<warpspec_cranelift::wscode::Artifact>,
    ) -> Result<Self, JitError> {
        let compile = JitError::Compile;
        // one runtime and one arena for the search, its trace walks and its liveness atoms, so
        // a handle means the same value to each
        let hosts = Hosts::new(m, meta.runtime.is_some().then(runtime));
        let (compiled, live) = match image {
            Some(image) => (image.model.load_in(&hosts).map_err(compile)?, image.live),
            None => (
                warpspec_cranelift::CompiledModel::compile_in(m, &hosts).map_err(compile)?,
                LiveImage::compile(m).map_err(compile)?,
            ),
        };
        let traced = TracedModel::compile_with(m, &hosts).map_err(compile)?;
        let live = live
            .map(|l| l.load_in(&hosts))
            .transpose()
            .map_err(compile)?;
        if live.is_some() != matches!(meta.liveness, Some(Liveness::Lowered(_))) {
            return Err(JitError::Compile(warpspec_cranelift::Error {
                item: "live".into(),
                reason: "the liveness atoms and the model's liveness tables disagree".into(),
            }));
        }
        Ok(Self {
            words: meta.words,
            entry: compiled.entry_points(),
            _compiled: compiled,
            traced,
            live,
            layout,
            init: meta.init.clone(),
            init_stop: m.meta.init_stop.clone(),
            hosts,
            pruned: Decoder::new(m.module()),
        })
    }

    fn arena(&self) -> Option<&warpspec_cranelift::Arena> {
        self.hosts.arena.as_deref()
    }
}

/// The table and everything it points at, owned here so it is freed with the run
struct Tables {
    vt: ModelVTable,
    name: String,
    view_init_error: bool,
    inv_one_code: bool,
    dense_key_bits: u32,
    /// The allocations the table's pointers point into
    _hold: Hold,
}

impl Tables {
    fn new(model: &Arc<JitModel>, meta: &ModelMeta) -> Result<Self, JitError> {
        let mut h = Hold::default();
        let liveness = match &meta.liveness {
            Some(Liveness::Lowered(t)) => Some(t),
            _ => None,
        };
        let live_tables = liveness.map_or(std::ptr::null(), |t| h.liveness(t));
        let (var_names, n_vars) = h.names(model.layout.var_names());
        let (slot_names, n_slots) = h.names(model.layout.slot_names().iter().map(String::as_str));
        let (invariant_names, n_invariants) =
            h.names(meta.invariant_names.iter().map(String::as_str));
        let name = h.str(&meta.name);
        let abi_meta = h.one(ModelAbiMeta {
            words: meta.words,
            name,
            check_deadlock: meta.check_deadlock,
            has_symmetry: meta.symmetry,
            has_view: meta.view,
            init_generated: meta.init_generated,
            var_names,
            n_vars,
            slot_names,
            n_slots,
            invariant_names,
            n_invariants,
            liveness: live_tables,
        });
        let live = model.live.as_ref();
        let live_tableau = live.and_then(LiveModel::tableau_entry);
        if meta.view
            && liveness.is_some_and(|t| !t.tableau_atoms.is_empty())
            && live_tableau.is_none()
        {
            return Err(JitError::Compile(warpspec_cranelift::Error {
                item: "live".into(),
                reason: "the model checks liveness under its VIEW and its atoms do not test the tableaux's alone".into(),
            }));
        }
        let m = model.layout.words();
        if m != meta.words {
            return Err(JitError::Compile(warpspec_cranelift::Error {
                item: "module".into(),
                reason: format!("a {m}-word state layout for {}-word states", meta.words),
            }));
        }
        let pruned = match &meta.pruned {
            warpspec_lir::meta::Pruned::Checked(codes) => {
                let init_codes = h.u32s(&codes.init);
                h.one(ModelPruned {
                    init_codes,
                    traced: Some(traced_pruned),
                    decode_var: Some(decode_pruned_var),
                    decode_init_var: Some(decode_init_pruned_var),
                })
            }
            warpspec_lir::meta::Pruned::None => std::ptr::null(),
            // the lowering refuses it, as a verdict search over it would pass a pruned violation
            warpspec_lir::meta::Pruned::Skipped => {
                return Err(JitError::Lowering(Blocker::construct(
                    "Cranelift",
                    "the module skips the checks TLC makes on pruned states",
                )));
            }
        };
        let runtime = match &meta.runtime {
            Some(rt) => {
                let recovery_through = h.u32s(rt.recovery.as_ref().map_or(&[], |r| &r.through));
                h.one(ModelRuntime {
                    install: Some(rt_install),
                    start: Some(rt_start),
                    one_worker: rt.one_worker,
                    prints: rt.prints,
                    recovery_known: rt.recovery.is_some(),
                    seeds: rt.recovery.as_ref().map_or(0, |r| r.seeds),
                    init_reads: rt.recovery.as_ref().is_some_and(|r| r.init_reads),
                    recovery_through,
                })
            }
            None => std::ptr::null(),
        };
        let intern = if model.arena().is_some() {
            h.one(ModelIntern {
                export: Some(intern_export),
                install: Some(intern_install),
                unanswered: Some(intern_unanswered),
            })
        } else {
            std::ptr::null()
        };
        let live_solutions = match liveness {
            Some(t) => {
                let solutions: Vec<LiveSolutionAbi> = t
                    .solutions
                    .iter()
                    .map(|s| {
                        let nodes: Vec<U32Slice> = s.nodes.iter().map(|n| h.u32s(n)).collect();
                        let (nodes, n_nodes) = h.slice(nodes);
                        LiveSolutionAbi {
                            action: h.u32s(&s.action),
                            state: h.u32s(&s.state),
                            init_nodes: s.init_nodes,
                            nodes,
                            n_nodes,
                        }
                    })
                    .collect();
                let (solutions, n_solutions) = h.slice(solutions);
                h.one(LiveSolutions {
                    solutions,
                    n_solutions,
                })
            }
            None => std::ptr::null(),
        };
        // a VIEW's error on Init reaches the host beside the table ([`Extras::init_error`])
        let (init_error, init_constraint_error) = match &model.init_stop {
            Some(InitStop::Eval(why)) => (h.str(why), h.str("")),
            Some(InitStop::Constraint(why)) => (h.str(""), h.str(why)),
            Some(InitStop::View) | None => (h.str(""), h.str("")),
        };
        let entry = model.entry;
        let vt = ModelVTable {
            abi_version: ABI_VERSION,
            meta: abi_meta,
            ctx: Arc::as_ptr(model).cast_mut().cast(),
            init: Some(init),
            successors: Some(successors),
            traced_successors: Some(traced_successors),
            // the compiled code takes the table's context first and ignores it, so the table
            // points at it with no call in between
            invariants_hold: Some(entry.invariants_hold),
            decode_var: Some(decode_var),
            fingerprint: Some(entry.fingerprint),
            canonicalize: None,
            live_state: live.map(|l| l.entry_points().0),
            live_step: live.map(|l| l.entry_points().1),
            overflow_slot: Some(overflow_slot),
            runtime,
            pruned,
            invariant_failed: entry.invariant_failed,
            intern,
            overflow_fault: Some(overflow_fault),
            action_fault: live.and_then(LiveModel::step_fault_entry),
            init_error,
            // a model that calls the runtime hands each successor on as Next builds it
            successors_batch: entry
                .rt_start
                .is_none()
                .then_some(successors_batch as SuccBatch),
            overflow_site: Some(overflow_site),
            // under a VIEW only: the host tests the tableaux's atoms alone on each successor
            live_tableau: if meta.view { live_tableau } else { None },
            init_at: h.u32s(&meta.init_at),
            live_solutions,
            decode_overflow_var: Some(decode_overflow_var),
            overflow_next: Some(overflow_next),
            init_constraint_error,
            live_safety_sinks: h.u32s(liveness.map_or(&[], |t| &t.safety_sinks)),
            fingerprint_hi: entry.fingerprint_hi,
            tlc_action_ids: h.u32s(&meta.tlc_action_ids),
            traced_ordered: Some(traced_ordered),
        };
        Ok(Self {
            vt,
            name: meta.name.clone(),
            view_init_error: meta.view_init_error,
            inv_one_code: meta.inv_one_code,
            dense_key_bits: meta.dense_key_bits,
            _hold: h,
        })
    }
}

/// Allocations a table points into: each lives behind an `Arc` so moving the holder never
/// retags or invalidates the raw pointers stored in `ModelVTable`
#[derive(Default)]
struct Hold(Vec<Arc<dyn Any>>);

impl Hold {
    /// `v`, kept; its pointer and length
    fn slice<T: 'static>(&mut self, v: Vec<T>) -> (*const T, usize) {
        let a: Arc<[T]> = Arc::from(v);
        let out = (Arc::as_ptr(&a).cast::<T>(), a.len());
        self.0.push(Arc::new(a));
        out
    }

    /// `v`, kept; its pointer
    fn one<T: 'static>(&mut self, v: T) -> *const T {
        let a: Arc<T> = Arc::new(v);
        let p = Arc::as_ptr(&a);
        self.0.push(a);
        p
    }

    fn str(&mut self, s: &str) -> StrRef {
        let (ptr, len) = self.slice(s.as_bytes().to_vec());
        StrRef { ptr, len }
    }

    fn u32s(&mut self, xs: &[u32]) -> U32Slice {
        let (ptr, len) = self.slice(xs.to_vec());
        U32Slice { ptr, len }
    }

    fn names<'a>(&mut self, names: impl Iterator<Item = &'a str>) -> (*const StrRef, usize) {
        let refs: Vec<StrRef> = names.map(|n| self.str(n)).collect();
        self.slice(refs)
    }

    /// The liveness pass's tables as the model ABI reads them
    fn liveness(&mut self, l: &LiveMeta) -> *const LivenessTables {
        let props = |h: &mut Self, ps: &[(String, u32)]| {
            let v: Vec<PropertyAtom> = ps
                .iter()
                .map(|(p, atom)| PropertyAtom {
                    property: h.str(p),
                    atom: *atom,
                })
                .collect();
            h.slice(v)
        };
        let fairness: Vec<Fairness> = l
            .fair
            .iter()
            .map(|f| Fairness {
                strong: f.strong,
                enabled_atom: f.enabled,
                step_atom: f.step,
            })
            .collect();
        let (fairness, n_fairness) = self.slice(fairness);
        let checks: Vec<LivenessCheck> = l
            .checks
            .iter()
            .map(|c| {
                let nodes: Vec<TableauNode> = c
                    .nodes
                    .iter()
                    .map(|n| TableauNode {
                        initial: n.init,
                        literals: self.u32s(&n.lits),
                        successors: self.u32s(&n.succ),
                    })
                    .collect();
                let (nodes, n_nodes) = self.slice(nodes);
                let accepting: Vec<U32Slice> = c.accept.iter().map(|a| self.u32s(a)).collect();
                let (accepting, n_accepting) = self.slice(accepting);
                LivenessCheck {
                    property: self.str(&c.property),
                    nodes,
                    n_nodes,
                    accepting,
                    n_accepting,
                }
            })
            .collect();
        let (checks, n_checks) = self.slice(checks);
        let (atom_names, _) = self.names(l.atom_names.iter().map(String::as_str));
        let (init, n_init) = props(self, &l.init);
        let (action, n_action) = props(self, &l.action);
        let (tableau_atoms, n_tableau_atoms) = self.slice(l.tableau_atoms.clone());
        self.one(LivenessTables {
            n_state_atoms: l.state_atoms as usize,
            n_step_atoms: l.step_atoms as usize,
            atom_names,
            fairness,
            n_fairness,
            init,
            n_init,
            action,
            n_action,
            checks,
            n_checks,
            tableau_atoms,
            n_tableau_atoms,
        })
    }
}

/// The host's runtime functions, which the compiled code calls by address
fn runtime() -> Runtime {
    let h: &Hooks = &HOOKS;
    let addrs = HostFn::ALL.map(|f| match f {
        HostFn::Level => h.level as usize,
        HostFn::RegHas => h.reg_has as usize,
        HostFn::RegGet => h.reg_get as usize,
        HostFn::RegSet => h.reg_set as usize,
        HostFn::PrBegin => h.pr_begin as usize,
        HostFn::PrText => h.pr_text as usize,
        HostFn::PrInt => h.pr_int as usize,
        HostFn::PrNext => h.pr_next as usize,
        HostFn::PrEnd => h.pr_end as usize,
        HostFn::ExpandBegin => h.expand_begin as usize,
        HostFn::VisitInt
        | HostFn::VisitBool
        | HostFn::VisitString
        | HostFn::VisitModelValue
        | HostFn::VisitOpen
        | HostFn::VisitField
        | HostFn::VisitClose
        | HostFn::VisitHandle => unreachable!("HostFn::ALL lists only the runtime's functions"),
    });
    // SAFETY: each hook is a static `extern "C"` function whose signature `Hooks` fixes to the
    // one `HostFn::sig` gives, and the runtime it calls is thread safe
    unsafe { Runtime::new(addrs) }
}

fn model<'a>(ctx: *mut c_void) -> &'a JitModel {
    // SAFETY: `ctx` is the `Arc<JitModel>` address the table was built with, which outlives the run
    unsafe { &*ctx.cast::<JitModel>() }
}

/// The `words` words at `s`
///
/// # Safety
/// `s` must point at a state of the model, as the ABI's callbacks are passed
unsafe fn state<'a>(m: &JitModel, s: *const u64) -> &'a [u64] {
    // SAFETY: the caller's contract
    unsafe { std::slice::from_raw_parts(s, m.words) }
}

/// The model's arena, which the ABI asks for only when the table has `intern`
fn arena_of<'a>(ctx: *mut c_void) -> &'a warpspec_cranelift::Arena {
    model(ctx)
        .arena()
        .expect("the table has intern only with an arena")
}

unsafe extern "C" fn intern_export(ctx: *mut c_void, write: WriteBytes, user: *mut c_void) -> u32 {
    let bytes = arena_of(ctx).export();
    // SAFETY: the ABI's export contract; `bytes` outlives the call
    unsafe { write(user, bytes.as_ptr(), bytes.len()) };
    0
}

unsafe extern "C" fn intern_unanswered(
    ctx: *mut c_void,
    write: WriteBytes,
    user: *mut c_void,
) -> u32 {
    let Some(why) = arena_of(ctx).unanswered() else {
        return 0;
    };
    let why = why.to_string();
    // SAFETY: the ABI's unanswered contract; `why` outlives the call
    unsafe { write(user, why.as_ptr(), why.len()) };
    1
}

unsafe extern "C" fn intern_install(ctx: *mut c_void, bytes: *const u8, len: usize) -> u32 {
    let bytes = if len == 0 {
        &[][..]
    } else {
        // SAFETY: the ABI's install contract: `len` readable bytes
        unsafe { std::slice::from_raw_parts(bytes, len) }
    };
    match arena_of(ctx).install(bytes) {
        Ok(()) => 0,
        Err(_) => 1,
    }
}

/// The value handle `x` names in arena `a`, as the generated model's `dyn_visit` decodes it
fn arena_val(a: &InternArena, x: u32) -> Rt<Val> {
    let each = |xs: &[warpspec_intern::Handle]| {
        xs.iter().map(|x| arena_val(a, x.raw())).collect::<Rt<_>>()
    };
    Ok(match gm::get(a, x)? {
        ArenaVal::Bool(b) => Val::Bool(*b),
        ArenaVal::Int(i) => Val::Int(i64::from(*i)),
        ArenaVal::Str(s) => Val::Str(gm::str_of(a, *s).to_string()),
        ArenaVal::Model(m) => Val::Model(gm::model_name(a, *m).to_string()),
        ArenaVal::Set(xs) => Val::Set(each(xs)?),
        ArenaVal::Seq(xs) => Val::Seq(each(xs)?),
        ArenaVal::Record(fs) if !a.prints_as_record(fs) => Val::Fun(
            fs.iter()
                .map(|(n, x)| {
                    Ok((
                        Val::Str(gm::str_of(a, *n).to_string()),
                        arena_val(a, x.raw())?,
                    ))
                })
                .collect::<Rt<_>>()?,
        ),
        ArenaVal::Record(fs) => Val::Rec(
            fs.iter()
                .map(|(n, x)| Ok((gm::str_of(a, *n).to_string(), arena_val(a, x.raw())?)))
                .collect::<Rt<_>>()?,
        ),
        ArenaVal::Func(kv) => Val::Fun(
            kv.iter()
                .map(|(k, x)| Ok((arena_val(a, k.raw())?, arena_val(a, x.raw())?)))
                .collect::<Rt<_>>()?,
        ),
    })
}

/// The search's arena, as a pruned state's decoders reach it
struct JitArena<'a>(&'a warpspec_cranelift::Arena);

impl ArenaHost for JitArena<'_> {
    fn call(&self, f: ArenaFn, args: &[interp::Value]) -> Result<interp::Value, String> {
        self.0.eval(f, args)
    }

    fn visit(&self, h: u32, out: &mut Vec<VisitOp>) -> Result<(), String> {
        val_ops(&arena_val(self.0.get(), h).map_err(|e| e.to_string())?, out);
        Ok(())
    }
}

/// The visitor calls that decode `val`, in the order [`visit`] makes them
fn val_ops(val: &Val, out: &mut Vec<VisitOp>) {
    match val {
        Val::Int(i) => out.push(VisitOp::Int(*i)),
        Val::Bool(b) => out.push(VisitOp::Bool(*b)),
        Val::Str(s) => out.push(VisitOp::String(s.clone())),
        Val::Model(s) => out.push(VisitOp::ModelValue(s.clone())),
        Val::Set(xs) | Val::Seq(xs) => {
            out.push(VisitOp::Open(if matches!(val, Val::Set(_)) {
                KIND_SET
            } else {
                KIND_SEQ
            }));
            xs.iter().for_each(|x| val_ops(x, out));
            out.push(VisitOp::Close);
        }
        Val::Rec(fs) => {
            out.push(VisitOp::Open(KIND_REC));
            for (n, x) in fs {
                out.push(VisitOp::Field(n.clone()));
                val_ops(x, out);
            }
            out.push(VisitOp::Close);
        }
        Val::Fun(ps) => {
            out.push(VisitOp::Open(KIND_FUN));
            for (k, x) in ps {
                val_ops(k, out);
                val_ops(x, out);
            }
            out.push(VisitOp::Close);
        }
    }
}

/// The code was compiled against the host's own runtime, so there is nothing to install
unsafe extern "C" fn rt_install(_ctx: *mut c_void, _runtime: *const Hooks) {}

unsafe extern "C" fn rt_start(ctx: *mut c_void) {
    if let Some(start) = model(ctx).entry.rt_start {
        // SAFETY: the compiled `rt_start` takes nothing and calls only the runtime
        unsafe { start() };
    }
}

unsafe extern "C" fn init(ctx: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
    let m = model(ctx);
    for s in m.init.chunks_exact(m.words) {
        // SAFETY: the ABI's emit contract; `s` is one aligned state
        unsafe { emit(user, s.as_ptr()) };
    }
    0
}

thread_local! {
    /// Each search thread's successor buffer, reused between calls
    static BUF: RefCell<Option<StateBuf>> = const { RefCell::new(None) };
    /// Each search thread's batch events, for a state whose successors are not all kept
    static EVENTS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
}

/// Clears the thread's buffer for reuse, replacing it when another run's states had another
/// width
fn prepare_buf(buf: &mut Option<StateBuf>, words: usize) -> &mut StateBuf {
    if buf.as_ref().is_some_and(|b| b.state_words() != words) {
        *buf = None;
    }
    match buf {
        Some(b) => {
            b.clear();
            b
        }
        None => buf.insert(StateBuf::new(words)),
    }
}

/// One successor event, as the ABI reports them
enum Event<'a> {
    Kept(&'a [u64]),
    Overflow,
    Constrained,
    Pruned(u32),
}

/// The events of the successors in `buf`, in the exact order Next generated them
fn each_event(buf: &StateBuf, mut f: impl FnMut(Event<'_>)) {
    let mut states = buf.states();
    if buf.events().is_empty() {
        for t in states {
            f(Event::Kept(t));
        }
        return;
    }
    for &e in buf.events() {
        match e {
            SinkEvent::Kept => f(Event::Kept(
                states.next().expect("a kept state for each Kept event"),
            )),
            SinkEvent::Overflow => f(Event::Overflow),
            SinkEvent::Constrained => f(Event::Constrained),
            SinkEvent::Pruned(code) => f(Event::Pruned(code)),
        }
    }
}

/// Emits one event through the ABI's `emit`
///
/// # Safety
/// `emit` and `user` are the ones the host passed `successors`
unsafe fn emit_event(emit: EmitSuccessor, user: *mut c_void, e: Event<'_>) {
    // SAFETY: the ABI's emit contract: a kept state is one aligned state, a pruned event's state
    // its one-word code, and the others carry none
    unsafe {
        match e {
            Event::Kept(t) => emit(user, SUCC_KEPT, t.as_ptr()),
            Event::Overflow => emit(user, SUCC_OVERFLOW, std::ptr::null()),
            Event::Constrained => emit(user, SUCC_CONSTRAINED, std::ptr::null()),
            Event::Pruned(code) => emit(user, SUCC_PRUNED, &u64::from(code)),
        }
    }
}

unsafe extern "C" fn successors(
    ctx: *mut c_void,
    s: *const u64,
    emit: EmitSuccessor,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    BUF.with_borrow_mut(|buf| {
        let buf = prepare_buf(buf, m.words);
        if m.entry.rt_start.is_some() {
            // a model that calls the runtime hands each successor on as it builds it, so the
            // host checks it before the next one prints or sets anything, as TLC does
            let mut each = |x: Forwarded<'_>| {
                let e = match x {
                    Forwarded::Overflow => Event::Overflow,
                    Forwarded::Constrained => Event::Constrained,
                    Forwarded::State(t) => Event::Kept(t),
                    Forwarded::Pruned(code) => Event::Pruned(code),
                };
                // SAFETY: the host's emit and user
                unsafe { emit_event(emit, user, e) }
            };
            // SAFETY: the ABI passes one state, which is not the buffer's, and the compiled
            // code keeps the sink's contract
            unsafe {
                buf.forward(&mut each, |sink| {
                    (m.entry.successors)(s, sink);
                })
            };
            return;
        }
        // SAFETY: the ABI passes one state, which is not the buffer's; the compiled code keeps
        // the sink's contract, and `finish` follows the call
        unsafe {
            (m.entry.successors)(s, buf.sink());
            buf.finish();
        }
        // SAFETY: the host's emit and user
        each_event(buf, |e| unsafe { emit_event(emit, user, e) });
    });
    0
}

type SuccBatch = unsafe extern "C" fn(*mut c_void, *const u64, *mut SuccessorBatch) -> u32;

/// `successors`, its kept states handed over in place: the host copies them out of this
/// thread's buffer before it next calls the model, so nothing is copied or called per state
unsafe extern "C" fn successors_batch(
    ctx: *mut c_void,
    s: *const u64,
    out: *mut SuccessorBatch,
) -> u32 {
    let m = model(ctx);
    let batch = BUF.with_borrow_mut(|buf| {
        let buf = prepare_buf(buf, m.words);
        // SAFETY: as `successors`
        unsafe {
            (m.entry.successors)(s, buf.sink());
            buf.finish();
        }
        let kept = buf.words();
        let mut batch = SuccessorBatch {
            kept: kept.as_ptr(),
            n_kept: buf.len(),
            ..SuccessorBatch::EMPTY
        };
        // the usual case is every successor Next generated kept, with no events
        if !buf.events().is_empty() {
            EVENTS.with_borrow_mut(|events| {
                events.clear();
                events.extend(buf.events().iter().map(|&e| match e {
                    SinkEvent::Kept => u64::from(SUCC_KEPT),
                    SinkEvent::Overflow => u64::from(SUCC_OVERFLOW),
                    SinkEvent::Constrained => u64::from(SUCC_CONSTRAINED),
                    SinkEvent::Pruned(code) => u64::from(SUCC_PRUNED) | (u64::from(code) << 32),
                }));
                batch.events = events.as_ptr();
                batch.n_events = events.len();
            });
        }
        batch
    });
    // SAFETY: the ABI passes a batch to fill; the buffers it points into are this thread's,
    // which only the next call on this thread changes
    unsafe { out.write(batch) };
    0
}

unsafe extern "C" fn traced_successors(
    ctx: *mut c_void,
    s: *const u64,
    emit: EmitTraced,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    m.traced.traced_successors(st, &mut |slot, t| {
        // SAFETY: the ABI's emit contract
        unsafe { emit(user, slot, t.as_ptr()) }
    });
    0
}

/// The ordered walk over one state: every enabled build, in Next's order, handed to the host
/// as the shared walk reports it, until the host stops it
unsafe extern "C" fn traced_ordered(
    ctx: *mut c_void,
    s: *const u64,
    emit: EmitBuild,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    m.traced.walk(TraceWalk::Ordered, st, &mut |ev| {
        let WalkEvent::Build {
            slot,
            copies,
            outcome,
            cursor,
            state,
        } = ev
        else {
            // the ordered walk reports builds alone; the host refuses a walk that stops early
            // with fewer copies than it counted
            return ControlFlow::Break(());
        };
        let (outcome, code, site) = outcome.operands();
        // SAFETY: the ABI's emit contract: the cursor and the state outlive the call
        let stop = unsafe {
            emit(
                user,
                slot,
                copies,
                outcome,
                code,
                site,
                cursor.as_ptr(),
                cursor.len(),
                state.as_ptr(),
            )
        };
        if stop == 0 {
            ControlFlow::Continue(())
        } else {
            ControlFlow::Break(())
        }
    })
}

/// The first build, in Next's order and a family's copy by copy, whose action from `st`
/// overflows or raises an error, or whose pruned successor has a sequence its slot cut short,
/// which the CPU search, checking pruned states, counts as an overflow too; with its slot,
/// what stopped it and the site its failed check names
fn first_overflow(traced: &TracedModel, st: &[u64]) -> Option<(u32, FaultKind, u64)> {
    Some(match traced.first_failure(st, Some(PRUNED_TRUNCATED))? {
        FirstFailure::Overflow {
            slot, fault, site, ..
        } => (slot, fault, site),
        // a cut is a value the encoding cannot hold, whatever error a later build raises
        FirstFailure::Pruned { slot } => (slot, FaultKind::EncodingLimit, TRUNCATED_SITE),
    })
}

unsafe extern "C" fn overflow_slot(ctx: *mut c_void, s: *const u64) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    first_overflow(&m.traced, st).map_or(0, |(k, ..)| k + 1)
}

unsafe extern "C" fn overflow_fault(ctx: *mut c_void, s: *const u64) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    first_overflow(&m.traced, st).map_or(0, |(_, fault, _)| fault.to_code())
}

unsafe extern "C" fn overflow_site(ctx: *mut c_void, s: *const u64) -> u64 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    // the model's NO_SITE names none, as 0 does here
    first_overflow(&m.traced, st)
        .and_then(|(_, _, site)| site.checked_add(1))
        .unwrap_or(0)
}

unsafe extern "C" fn overflow_next(ctx: *mut c_void, s: *const u64, slot_out: *mut u32) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state and a writable slot_out
    let st = unsafe { state(m, s) };
    match m
        .traced
        .first_failure_skipping(st, Some(PRUNED_TRUNCATED), FAULT_PRUNING)
    {
        Some(FirstFailure::Overflow {
            slot, fault, site, ..
        }) => {
            // SAFETY: the ABI's overflow_next contract
            unsafe { *slot_out = slot };
            warpspec_abi::fault::NextFault::from_build(fault.to_code(), Some(site)).code()
        }
        Some(FirstFailure::Pruned { slot }) => {
            // SAFETY: the ABI's overflow_next contract
            unsafe { *slot_out = slot };
            Fault::Overflow.code()
        }
        None => 0,
    }
}

unsafe extern "C" fn traced_pruned(
    ctx: *mut c_void,
    s: *const u64,
    emit: EmitPruned,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    m.traced.traced_pruned(st, &mut |slot, code, it| {
        // SAFETY: the ABI's emit contract
        unsafe { emit(user, slot, code, it.as_ptr(), it.len()) }
    });
    0
}

/// Hands a decoder's visitor calls to the ABI's visitor
///
/// # Safety
/// `v`'s callbacks must accept `user`
unsafe fn visit_ops(ops: &[VisitOp], v: &ValueVisitor, user: *mut c_void) {
    for op in ops {
        // SAFETY: the caller's contract
        unsafe {
            match op {
                VisitOp::Int(i) => (v.int)(user, *i),
                VisitOp::Bool(b) => (v.boolean)(user, *b),
                VisitOp::String(s) => (v.string)(user, str_ref(s)),
                VisitOp::ModelValue(s) => (v.model_value)(user, str_ref(s)),
                VisitOp::Open(k) => (v.open)(user, *k),
                VisitOp::Field(s) => (v.field)(user, str_ref(s)),
                VisitOp::Close => (v.close)(user),
            }
        }
    }
}

/// Decodes variable `var` of the successor `slot` builds from `st` with its cursor at `it`
///
/// # Safety
/// As [`visit_ops`]
unsafe fn decode_successor(
    m: &JitModel,
    st: &[u64],
    slot: u32,
    it: &[u64],
    var: usize,
    v: &ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let Ok(decoder) = &m.pruned else {
        return 1;
    };
    let arena = m.arena().map(JitArena);
    let host = arena.as_ref().map(|a| a as &dyn ArenaHost);
    match decoder.successor_var_in(st, slot, it, var, host) {
        Ok(ops) => {
            // SAFETY: the caller's contract
            unsafe { visit_ops(&ops, v, user) };
            0
        }
        Err(_) => 1,
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "the model ABI's callback signature"
)]
unsafe extern "C" fn decode_pruned_var(
    ctx: *mut c_void,
    s: *const u64,
    slot: u32,
    it: *const u64,
    it_len: usize,
    var: usize,
    v: *const ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state, `it_len` cursor words and a valid visitor
    unsafe {
        let it = if it_len == 0 {
            &[][..]
        } else {
            std::slice::from_raw_parts(it, it_len)
        };
        decode_successor(m, state(m, s), slot, it, var, &*v, user)
    }
}

unsafe extern "C" fn decode_overflow_var(
    ctx: *mut c_void,
    s: *const u64,
    var: usize,
    v: *const ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    // the build `overflow_slot` names, which `overflow_fault` flags FAULT_PRUNING when its
    // check ran on the successor Next built
    let Some(FirstFailure::Overflow {
        slot, fault, it, ..
    }) = m.traced.first_failure(st, Some(PRUNED_TRUNCATED))
    else {
        return 1;
    };
    if !fault.is_pruning() {
        return 1;
    }
    // SAFETY: the ABI passes a valid visitor
    unsafe { decode_successor(m, st, slot, &it, var, &*v, user) }
}

unsafe extern "C" fn decode_init_pruned_var(
    ctx: *mut c_void,
    j: usize,
    var: usize,
    v: *const ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let Ok(decoder) = &model(ctx).pruned else {
        return 1;
    };
    // a variable the generator could not print visits nothing, as its Rust decoder does
    // SAFETY: the ABI passes a valid visitor
    unsafe { visit_ops(decoder.init_var(j, var), &*v, user) };
    0
}

unsafe extern "C" fn decode_var(
    ctx: *mut c_void,
    s: *const u64,
    var: usize,
    v: *const ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state and a valid visitor
    let (st, v) = unsafe { (state(m, s), &*v) };
    let decoded = match m.arena() {
        Some(a) => {
            // the layout callback cannot return an error, so discard the entire decode
            // before the first visitor call if any handle failed
            let failed = Cell::new(false);
            let decoded = m.layout.decode_var_with(st, var, &|x| {
                arena_val(a.get(), x).unwrap_or_else(|_| {
                    failed.set(true);
                    Val::Seq(Vec::new())
                })
            });
            decoded.filter(|_| !failed.get())
        }
        None => m.layout.decode_var(st, var),
    };
    match decoded {
        Some(val) => {
            // SAFETY: the visitor's callbacks take what the ABI says
            unsafe { visit(&val, v, user) };
            0
        }
        None => 1,
    }
}

fn str_ref(s: &str) -> StrRef {
    StrRef {
        ptr: s.as_ptr(),
        len: s.len(),
    }
}

/// Visits `val` depth first, as the ABI's `decode_var` does
///
/// # Safety
/// `v`'s callbacks must accept `user`
unsafe fn visit(val: &Val, v: &ValueVisitor, user: *mut c_void) {
    let mut ops = Vec::new();
    val_ops(val, &mut ops);
    // SAFETY: the caller's contract
    unsafe { visit_ops(&ops, v, user) }
}
