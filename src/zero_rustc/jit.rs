//! A model Cranelift compiles in this process, installed into the host drivers through the
//! model ABI's table (`warpspec_host::model_abi`)
//!
//! Cranelift compiles the staged module in the generator's IR file. The description
//! provides names, initial states and the layout for decoding traces. Its liveness
//! tables must match the module's atoms. The tables and code live until exit
//!
//! A model whose states hold handles into an interned-value arena gets one arena
//! (`warpspec_cranelift::Arena`), which its search, traced successors and liveness atoms all
//! call, its states' decoder reads and a checkpoint saves through the table's `intern`
//!
//! The code is compiled once per model and build: [`prepare`] reads it from the code cache
//! (`code_cache`) when an earlier check compiled it, and otherwise compiles it and files it
//! there. The IR is only needed again for a counterexample trace, which lowers it on demand

use std::cell::RefCell;
use std::ffi::c_void;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

use color_eyre::eyre::{Result, WrapErr, eyre};
use warpspec_cranelift::wscode::Artifact;
use warpspec_cranelift::{
    Arena, EntryPoints, FirstFailure, Forwarded, Hosts, LiveImage, LiveModel, LiveStateFn,
    LiveStepFn, ModelImage, Runtime, SinkEvent, StateBuf, TracedModel,
};
use warpspec_host::generated::{FAULT_PRUNING, Fault, ModelCode, TRUNCATED_SITE};
use warpspec_host::model_abi::{
    self, ABI_VERSION, EmitPruned, EmitState, EmitSuccessor, EmitTraced, Fairness, INV_EVAL_ERROR,
    INV_OVERFLOW, KIND_FUN, KIND_REC, KIND_SEQ, KIND_SET, LiveSolutionAbi, LiveSolutions,
    LivenessCheck, LivenessTables, ModelAbiMeta, ModelIntern, ModelPruned, ModelRuntime,
    ModelVTable, PRUNED_PROPERTY, PRUNED_TRUNCATED, PropertyAtom, SUCC_CONSTRAINED, SUCC_KEPT,
    SUCC_OVERFLOW, SUCC_PRUNED, StrRef, SuccessorBatch, TableauNode, U32Slice, ValueVisitor,
    WriteBytes,
};
use warpspec_host::rt::{HOOKS, Hooks};
use warpspec_intern::{ArenaVal, InternArena, gm};
use warpspec_lir::VerifiedModule;
use warpspec_lir::interp;
use warpspec_lir::ir::{ArenaFn, HostFn, Module, VisitOp};
use warpspec_lir::meta::{LiveMeta, Liveness};
use warpspec_lir::pruned::{ArenaHost, Decoder};
use warpspec_trace::{Layout, Val};

use super::Description;
use super::code_cache::{CodeCache, Key};

/// What the callbacks reach through the table's `ctx`
struct JitModel {
    words: usize,
    entry: EntryPoints,
    /// Keeps `entry` valid
    _compiled: warpspec_cranelift::CompiledModel,
    /// The liveness atoms, for a model whose PROPERTIES need the pass
    live: Option<(LiveStateFn, LiveStepFn)>,
    /// Keeps `live` valid, and tells apart the errors of the `[][A]_v` conjuncts
    _live: Option<LiveModel>,
    /// The generated model and its IR's text, which a trace lowers the IR from
    src: &'static str,
    lir: String,
    /// The IR: this process's lowering, or lowered the first time a trace needs it
    module: OnceLock<Option<VerifiedModule>>,
    /// For `traced_successors`, compiled the first time a trace asks
    traced: OnceLock<Option<TracedModel>>,
    layout: Layout,
    init: Vec<u64>,
    /// The checker's runtime, for a model that calls it, and the arena, for a model whose
    /// states hold handles into one
    hosts: Hosts,
    /// The decoders of the states CONSTRAINT or ACTION_CONSTRAINT prunes, which the
    /// interpreter runs, or why the model has none; made the first time a trace asks
    pruned_trace: OnceLock<Result<Decoder, String>>,
}

impl JitModel {
    /// The model's IR, lowered on a large stack the first time it is needed
    fn module(&self) -> Option<&VerifiedModule> {
        self.module
            .get_or_init(|| on_big_stack(|| module(self.src, &self.lir)).ok())
            .as_ref()
    }

    /// The model's slot functions, compiled the first time a trace asks, or `None` when the
    /// model has none
    fn traced(&self) -> Option<&TracedModel> {
        self.traced
            .get_or_init(|| {
                let m = self.module()?;
                // the first trace asks from a search or trace thread, whose stack a large model
                // overflows as it would the main thread's
                on_big_stack(|| TracedModel::compile_with(m, &self.hosts).map_err(|e| eyre!("{e}")))
                    .ok()
            })
            .as_ref()
    }

    fn pruned_trace(&self) -> &Result<Decoder, String> {
        self.pruned_trace.get_or_init(|| match self.module() {
            // the decoders clone the module's functions, which recurses as deeply as compiling
            // them, on a search or trace thread
            Some(module) => {
                on_big_stack(|| Ok(Decoder::new(module))).unwrap_or_else(|e| Err(format!("{e:#}")))
            }
            None => Err("cannot load the model's IR for the trace".into()),
        })
    }
}

fn model<'a>(ctx: *mut c_void) -> &'a JitModel {
    // SAFETY: `ctx` is the leaked JitModel `install` put in the table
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

fn leak_str(s: &str) -> StrRef {
    let s: &'static str = String::leak(s.to_owned());
    StrRef {
        ptr: s.as_ptr(),
        len: s.len(),
    }
}

/// A table of `names`, leaked; its pointer and length
fn leak_names<'a>(names: impl Iterator<Item = &'a str>) -> (*const StrRef, usize) {
    let v: &'static [StrRef] = Vec::leak(names.map(leak_str).collect());
    (v.as_ptr(), v.len())
}

/// Read only the matching IR, verified with all verdict checks intact
fn module(src: &str, text: &str) -> Result<VerifiedModule> {
    warpspec_lir::wire::from_str(text, src).map_err(|e| eyre!("{e}"))
}

/// The stack lowering, compiling, cloning and dropping a model's IR run on: they recurse as
/// deeply as the model's expressions nest, which a large model takes past a main thread's stack
/// (8 MiB on Linux by default, 1 MiB on Windows)
const COMPILE_STACK: usize = 256 << 20;

/// Runs `f` on a thread with `COMPILE_STACK` bytes of stack
fn on_big_stack<T: Send>(f: impl FnOnce() -> Result<T> + Send) -> Result<T> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(COMPILE_STACK)
            .spawn_scoped(s, f)
            .wrap_err("start the thread the model compiles on")?
            .join()
            .unwrap_or_else(|p| std::panic::resume_unwind(p))
    })
}

/// Lowers and compiles the generated model `src`, on a thread with room for a large model:
/// its IR, and its code with its liveness atoms when the PROPERTIES need them
///
/// A module it refuses is dropped there too, as dropping it recurses as deeply as building it
fn build(src: &str, lir: &str, desc: &Description) -> Result<(VerifiedModule, Artifact)> {
    on_big_stack(|| {
        let module = module(src, lir)?;
        check_codes(&module)?;
        let model = ModelImage::compile(&module, module.meta.runtime).map_err(|e| eyre!("{e}"))?;
        if model.meta().words as usize != desc.meta.words {
            return Err(eyre!(
                "the model has {}-word states and its description {}",
                model.meta().words,
                desc.meta.words
            ));
        }
        let live = compile_live(&module, desc.meta.liveness.as_ref())?;
        Ok((module, Artifact { model, live }))
    })
}

/// The codes `module` reports a pruned state's failure with must be the model ABI's
fn check_codes(module: &Module) -> Result<()> {
    let m = &module.meta;
    if m.inv_eval_error != INV_EVAL_ERROR || m.inv_overflow != INV_OVERFLOW {
        return Err(eyre!("the model's invariant codes are not the model ABI's"));
    }
    if m.pruned_lowered
        && (m.pruned_property != PRUNED_PROPERTY || m.pruned_truncated != PRUNED_TRUNCATED)
    {
        return Err(eyre!(
            "the model's pruned-state codes are not the model ABI's"
        ));
    }
    Ok(())
}

fn leak_u32s(xs: &[u32]) -> U32Slice {
    let v: &'static [u32] = Vec::leak(xs.to_vec());
    U32Slice {
        ptr: v.as_ptr(),
        len: v.len(),
    }
}

/// The liveness pass's tables as the model ABI reads them, leaked
fn leak_liveness(l: &LiveMeta) -> &'static LivenessTables {
    let props = |ps: &[(String, u32)]| -> &'static [PropertyAtom] {
        Vec::leak(
            ps.iter()
                .map(|(p, atom)| PropertyAtom {
                    property: leak_str(p),
                    atom: *atom,
                })
                .collect(),
        )
    };
    let fairness: &'static [Fairness] = Vec::leak(
        l.fair
            .iter()
            .map(|f| Fairness {
                strong: f.strong,
                enabled_atom: f.enabled,
                step_atom: f.step,
            })
            .collect(),
    );
    let checks: &'static [LivenessCheck] = Vec::leak(
        l.checks
            .iter()
            .map(|c| {
                let nodes: &'static [TableauNode] = Vec::leak(
                    c.nodes
                        .iter()
                        .map(|n| TableauNode {
                            initial: n.init,
                            literals: leak_u32s(&n.lits),
                            successors: leak_u32s(&n.succ),
                        })
                        .collect(),
                );
                let accepting: &'static [U32Slice] =
                    Vec::leak(c.accept.iter().map(|a| leak_u32s(a)).collect());
                LivenessCheck {
                    property: leak_str(&c.property),
                    nodes: nodes.as_ptr(),
                    n_nodes: nodes.len(),
                    accepting: accepting.as_ptr(),
                    n_accepting: accepting.len(),
                }
            })
            .collect(),
    );
    let (atom_names, _) = leak_names(l.atom_names.iter().map(String::as_str));
    let (init, action) = (props(&l.init), props(&l.action));
    Box::leak(Box::new(LivenessTables {
        n_state_atoms: l.state_atoms as usize,
        n_step_atoms: l.step_atoms as usize,
        atom_names,
        fairness: fairness.as_ptr(),
        n_fairness: fairness.len(),
        init: init.as_ptr(),
        n_init: init.len(),
        action: action.as_ptr(),
        n_action: action.len(),
        checks: checks.as_ptr(),
        n_checks: checks.len(),
        // under a VIEW, the atoms `live_tableau` evaluates on each successor; empty otherwise
        tableau_atoms: Vec::leak(l.tableau_atoms.clone()).as_ptr(),
        n_tableau_atoms: l.tableau_atoms.len(),
    }))
}

/// The liveness atoms of `module`, compiled: `None` for a model without a pass, and an error,
/// never a model without its checks, when the atoms do not compile or the description's tables
/// are not the model's, which the install reads them from
fn compile_live(module: &VerifiedModule, liveness: Option<&Liveness>) -> Result<Option<LiveImage>> {
    let live = LiveImage::compile(module)
        .map_err(|e| eyre!("compile the liveness atoms with Cranelift: {e}"))?;
    let tables = match &module.live {
        warpspec_lir::ir::Liveness::Lowered(l) => Some(
            l.meta()
                .map_err(|e| eyre!("the model's liveness atoms: {e}"))?,
        ),
        _ => None,
    };
    match (liveness, live, tables) {
        (None, None, None) => Ok(None),
        // the description is only a cross-check: a cached one edited or from another
        // generator must not drop or change a check the model has
        (Some(Liveness::Lowered(d)), Some(live), Some(t)) if *d == t => Ok(Some(live)),
        (Some(Liveness::Unsupported(why)), ..) => {
            Err(eyre!("the model's liveness atoms did not lower: {why}"))
        }
        _ => Err(eyre!(
            "the model's liveness atoms and its description's liveness tables disagree"
        )),
    }
}

/// A model ready to install: its compiled code, built here or read from the code cache, and
/// what the install reads beside it
pub struct Ready {
    artifact: Artifact,
    /// The IR, when this process lowered it
    module: Option<VerifiedModule>,
    src: String,
    lir: String,
    desc: Description,
    /// The description, which names the model in this process
    description: PathBuf,
    /// The code came from the cache, so nothing was compiled
    pub cached: bool,
    /// The time lowering and compiling, or reading the code, took
    pub seconds: f64,
}

/// The model the zero-rustc check last prepared in this process, which an install of the same
/// description takes rather than reading it again
static PREPARED: Mutex<Option<Ready>> = Mutex::new(None);

/// Reads the generated model at `model_rs` and the generator's `description` of its CPU
/// lowering, and compiles the model, or reads the code an earlier check compiled from `code`,
/// filing what it compiles there; keeps the result for an install in this process. Whether the
/// code came from the cache, and the time it took
pub fn prepare(
    model_rs: &Path,
    description: &Path,
    code: Option<&CodeCache>,
) -> Result<(bool, f64, warpspec_trace::gen_meta::RunnerFeatures)> {
    let ready = ready(model_rs, description, code)?;
    let meta = &ready.desc.meta;
    let out = (
        ready.cached,
        ready.seconds,
        warpspec_trace::gen_meta::RunnerFeatures {
            one_worker: meta.runtime.as_ref().map(|r| r.one_worker),
            invariant_failed: meta.invariant_failed,
        },
    );
    *PREPARED.lock().unwrap_or_else(|p| p.into_inner()) = Some(ready);
    Ok(out)
}

fn ready(model_rs: &Path, description: &Path, code: Option<&CodeCache>) -> Result<Ready> {
    let start = Instant::now();
    // code this process may not map executable cannot run, however it was compiled, so a check
    // learns it here, where it can still take another backend, rather than once it runs
    warpspec_cranelift::can_run_code().map_err(|e| eyre!("{e}"))?;
    let src = std::fs::read_to_string(model_rs)
        .wrap_err_with(|| format!("read the generated model {}", model_rs.display()))?;
    let text = std::fs::read_to_string(description)
        .wrap_err_with(|| format!("read the model description {}", description.display()))?;
    let lir = std::fs::read_to_string(super::ModelFiles::lir_of(description))
        .wrap_err("read the model IR")?;
    let desc = Description::parse(&text, description)?;
    // a key needs the CPU target, which a host Cranelift cannot compile for has none of
    let key = code.and_then(|_| Key::of(src.as_bytes(), lir.as_bytes(), text.as_bytes()).ok());
    if let (Some(code), Some(key)) = (code, &key)
        && let Some(artifact) = code.get(key)
    {
        return Ok(Ready {
            artifact,
            module: None,
            src,
            lir,
            desc,
            description: description.to_path_buf(),
            cached: true,
            seconds: start.elapsed().as_secs_f64(),
        });
    }
    let (module, artifact) =
        build(&src, &lir, &desc).wrap_err("compile the model with Cranelift")?;
    // everything the compile built but the module and the code is dropped, but glibc keeps the
    // heap it grew to, which for a large model is tens of GB the search would run beside: in
    // this process, as `warpspec check` searches here, in a runner that compiles before it
    // searches, or in a check that waits on a runner child
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    // SAFETY: malloc_trim only returns free memory to the system
    unsafe {
        libc::malloc_trim(0);
    }
    if let (Some(code), Some(key)) = (code, &key) {
        // only spares the next check this compile, so failing to file it fails nothing
        let _ = code.put(key, &artifact);
    }
    Ok(Ready {
        artifact,
        module: Some(module),
        src,
        lir,
        desc,
        description: description.to_path_buf(),
        cached: false,
        seconds: start.elapsed().as_secs_f64(),
    })
}

/// A compiled model loaded in-process without leaking, for replaying simulated behaviors to
/// `-simulate file=PREFIX`
pub(crate) struct SimLoaded {
    pub compiled: warpspec_cranelift::CompiledModel,
    pub layout: Layout,
    pub init: Vec<u64>,
    pub words: usize,
    pub hosts: Hosts,
}

/// Compiles or loads from `code` the model at `model_rs`/`description` for writing simulated
/// behaviors to disk without installing it into the global model ABI table.
///
/// Uses a silent print runtime so `Print`/`PrintT` never re-execute or leak outside `-tool`
/// frames, and refuses models whose runtime mutates TLC registers (`one_worker`), whose
/// per-step register state is owned by the runner process.
pub(crate) fn load_for_sim(
    model_rs: &Path,
    description: &Path,
    code: Option<&CodeCache>,
) -> Result<SimLoaded> {
    let r = ready(model_rs, description, code)?;
    if r.desc.meta.runtime.as_ref().is_some_and(|rt| rt.one_worker) {
        return Err(eyre!(
            "-simulate file= does not support models that mutate TLC registers (TLCSet) during simulation"
        ));
    }
    let image_meta = r.artifact.model.meta();
    let hosts = r
        .artifact
        .model
        .hosts(image_meta.runtime.then(silent_runtime));
    let compiled = r
        .artifact
        .model
        .load_in(&hosts)
        .map_err(|e| eyre!("load the compiled model: {e}"))?;
    if let Some(start) = compiled.entry_points().rt_start {
        // Seed startup registers read by `Next` without printing
        // SAFETY: `rt_start` takes no arguments and initializes runtime register state
        let _ = unsafe { start() };
        warpspec_host::rt::start_rest();
        warpspec_host::rt::started();
    }
    Ok(SimLoaded {
        compiled,
        layout: r.desc.layout,
        init: r.desc.meta.init,
        words: r.desc.meta.words,
        hosts,
    })
}

/// Installs the generated model at `model_rs`, described by the generator's `description`, as
/// the model the drivers run: the one [`prepare`] made in this process, or one read from
/// `code` or compiled now
pub fn install(model_rs: &Path, description: &Path, code: Option<&CodeCache>) -> Result<()> {
    let held = PREPARED
        .lock()
        .unwrap_or_else(|p| p.into_inner())
        .take()
        .filter(|r| r.description == description);
    let ready = match held {
        Some(r) => r,
        None => ready(model_rs, description, code)?,
    };
    install_ready(ready)
}

fn install_ready(ready: Ready) -> Result<()> {
    let Ready {
        artifact,
        module,
        src,
        lir,
        desc,
        ..
    } = ready;
    let image_meta = artifact.model.meta();
    // one arena for the search, its traced successors and its liveness atoms, so a handle
    // means the same value to each
    let hosts = artifact.model.hosts(image_meta.runtime.then(runtime));
    let meta = &desc.meta;
    // the code's own VIEW flags, which its description must not drop
    let (view, init_error) = (image_meta.view, image_meta.view_init_error());
    if (view, init_error) != (meta.view, meta.view_init_error) {
        return Err(eyre!("the model's VIEW and its description's disagree"));
    }
    if image_meta.words as usize != meta.words {
        return Err(eyre!(
            "the model has {}-word states and its description {}",
            image_meta.words,
            meta.words
        ));
    }
    let pruned_checks = image_meta.pruned_checks;
    let init_codes = leak_u32s(&image_meta.init_pruned);
    let init_at = leak_u32s(&image_meta.init_at);
    let compiled = artifact
        .model
        .load_in(&hosts)
        .map_err(|e| eyre!("load the compiled model: {e}"))?;
    let live = artifact
        .live
        .as_ref()
        .map(|l| l.load_in(&hosts))
        .transpose()
        .map_err(|e| eyre!("load the compiled liveness atoms: {e}"))?;
    // the description's tables are the ones the atoms were checked against when compiled
    let liveness: *const LivenessTables = match (&live, &meta.liveness) {
        (None, None) => std::ptr::null(),
        (Some(_), Some(Liveness::Lowered(tables))) => leak_liveness(tables),
        _ => {
            return Err(eyre!(
                "the model's liveness atoms and its description's liveness tables disagree"
            ));
        }
    };
    // TLC checks PROPERTIES under a VIEW on its graph of views, testing only the tableaux's
    // atoms on each successor, which `live_tableau` evaluates alone
    let live_tableau = live.as_ref().and_then(LiveModel::tableau_entry);
    if let (true, Some(Liveness::Lowered(tables))) = (view, &meta.liveness)
        && !tables.tableau_atoms.is_empty()
        && live_tableau.is_none()
    {
        return Err(eyre!(
            "the model checks liveness PROPERTIES under its VIEW and its compiled atoms do not test the tableaux's alone"
        ));
    }
    let (var_names, n_vars) = leak_names(desc.layout.var_names());
    let (slot_names, n_slots) = leak_names(desc.layout.slot_names().iter().map(String::as_str));
    let (invariant_names, n_invariants) =
        leak_names(meta.invariant_names.iter().map(String::as_str));
    let abi_meta: &'static ModelAbiMeta = Box::leak(Box::new(ModelAbiMeta {
        words: meta.words,
        name: leak_str(&meta.name),
        check_deadlock: meta.check_deadlock,
        has_symmetry: meta.symmetry,
        has_view: view,
        init_generated: meta.init_generated,
        var_names,
        n_vars,
        slot_names,
        n_slots,
        invariant_names,
        n_invariants,
        liveness,
    }));
    let src: &'static str = String::leak(src);
    let jit: &'static JitModel = Box::leak(Box::new(JitModel {
        words: meta.words,
        entry: compiled.entry_points(),
        _compiled: compiled,
        live: live.as_ref().map(LiveModel::entry_points),
        _live: live,
        src,
        lir,
        module: module.map_or_else(OnceLock::new, |m| OnceLock::from(Some(m))),
        traced: OnceLock::new(),
        layout: desc.layout,
        init: desc.meta.init.clone(),
        hosts,
        pruned_trace: OnceLock::new(),
    }));
    let vt: &'static ModelVTable = Box::leak(Box::new(ModelVTable {
        abi_version: ABI_VERSION,
        meta: abi_meta,
        ctx: std::ptr::from_ref(jit).cast_mut().cast(),
        init: Some(init),
        successors: Some(successors),
        traced_successors: Some(traced_successors),
        // the compiled code takes the table's context first and ignores it, so the table
        // points at it with no call in between
        invariants_hold: Some(jit.entry.invariants_hold),
        decode_var: Some(decode_var),
        fingerprint: Some(jit.entry.fingerprint),
        fingerprint_hi: jit.entry.fingerprint_hi,
        tlc_action_ids: leak_u32s(&image_meta.tlc_action_ids),
        canonicalize: None,
        live_state: jit.live.map(|(state, _)| state),
        live_step: jit.live.map(|(_, step)| step),
        overflow_slot: Some(overflow_slot),
        overflow_fault: Some(overflow_fault),
        action_fault: jit._live.as_ref().and_then(LiveModel::step_fault_entry),
        // under a VIEW only: the runner tests the tableaux's atoms alone on each successor
        live_tableau: if view { live_tableau } else { None },
        init_error: leak_str(match &image_meta.init_stop {
            Some(warpspec_lir::ir::InitStop::Eval(why)) => why,
            _ => "",
        }),
        runtime: match &meta.runtime {
            Some(rt) => Box::leak(Box::new(ModelRuntime {
                install: Some(rt_install),
                start: Some(rt_start),
                one_worker: rt.one_worker,
                prints: rt.prints,
                recovery_known: rt.recovery.is_some(),
                seeds: rt.recovery.as_ref().map_or(0, |r| r.seeds),
                init_reads: rt.recovery.as_ref().is_some_and(|r| r.init_reads),
                recovery_through: leak_u32s(
                    rt.recovery.as_ref().map_or(&[], |r| r.through.as_slice()),
                ),
            })),
            None => std::ptr::null(),
        },
        pruned: if pruned_checks {
            Box::leak(Box::new(ModelPruned {
                init_codes,
                traced: Some(traced_pruned),
                decode_var: Some(decode_pruned_var),
                decode_init_var: Some(decode_init_pruned_var),
            }))
        } else {
            std::ptr::null()
        },
        // checks one invariant at a time on initial states under `--continue`
        invariant_failed: jit.entry.invariant_failed,
        // a model that calls the runtime hands each successor on as Next builds it
        successors_batch: jit
            .entry
            .rt_start
            .is_none()
            .then_some(successors_batch as SuccessorBatchAbi),
        intern: if jit.hosts.arena.is_some() {
            Box::leak(Box::new(ModelIntern {
                export: Some(intern_export),
                install: Some(intern_install),
                unanswered: Some(intern_unanswered),
            }))
        } else {
            std::ptr::null()
        },
        overflow_site: Some(overflow_site),
        live_solutions: match &meta.liveness {
            Some(Liveness::Lowered(tables)) => {
                let sols: &'static [LiveSolutionAbi] = Vec::leak(
                    tables
                        .solutions
                        .iter()
                        .map(|s| {
                            let nodes: &'static [U32Slice] =
                                Vec::leak(s.nodes.iter().map(|n| leak_u32s(n)).collect());
                            LiveSolutionAbi {
                                action: leak_u32s(&s.action),
                                state: leak_u32s(&s.state),
                                init_nodes: s.init_nodes,
                                nodes: nodes.as_ptr(),
                                n_nodes: nodes.len(),
                            }
                        })
                        .collect(),
                );
                Box::leak(Box::new(LiveSolutions {
                    solutions: sols.as_ptr(),
                    n_solutions: sols.len(),
                }))
            }
            _ => std::ptr::null(),
        },
        init_at,
        init_constraint_error: leak_str(match &image_meta.init_stop {
            Some(warpspec_lir::ir::InitStop::Constraint(why)) => why,
            _ => "",
        }),
        decode_overflow_var: Some(decode_overflow_var),
        overflow_next: Some(overflow_next),
        live_safety_sinks: match &meta.liveness {
            Some(Liveness::Lowered(tables)) => leak_u32s(&tables.safety_sinks),
            _ => leak_u32s(&[]),
        },
    }));
    // a checkpoint is the generated model's, whichever backend compiled it
    let code = ModelCode::Generated(src.as_bytes());
    // the C table has no room for a VIEW's error on Init, the initial predicates alone or an
    // atom's checks told apart, which a model compiled here hands the runner beside it
    let extras = model_abi::Extras {
        init_error,
        inv_one_code: image_meta.inv_one_code,
        dense_key_bits: image_meta.dense_key_bits,
        live_init: jit._live.as_ref().and_then(LiveModel::init_entry),
        live_atom_fault: jit._live.as_ref().and_then(LiveModel::atom_fault_entry),
    };
    // what the process freed before the search, and glibc kept, goes back to the system: the
    // generator's and tier 0's heaps in a check that searches in its own process, a compile's
    // in a process that compiled, and the file a model read from the code cache came in
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    // SAFETY: malloc_trim only returns free memory to the system
    unsafe {
        libc::malloc_trim(0);
    }
    // SAFETY: the table, its names and the code it points at are leaked, so they live as long
    // as the process, and the callbacks below keep the ABI's contract
    unsafe { model_abi::install_with(vt, None, code, extras) }
}

extern "C" fn silent_pr_begin(_: bool, _: u64) -> u64 {
    0
}
extern "C" fn silent_pr_text(_: u64, _: bool, _: u64, _: u32) -> u64 {
    0
}
extern "C" fn silent_pr_int(_: u64, _: bool, _: i64) -> u64 {
    0
}
extern "C" fn silent_pr_next(_: u64, _: bool) -> u64 {
    0
}
extern "C" fn silent_pr_end(_: u64, _: bool) -> u64 {
    0
}

/// Like [`runtime`], but drops `Print`/`PrintT` output so replaying behaviors for `-simulate file=`
/// never prints twice or writes outside `-tool` frames
fn silent_runtime() -> Runtime {
    let h: &Hooks = &HOOKS;
    let addrs = HostFn::ALL.map(|f| match f {
        HostFn::Level => h.level as usize,
        HostFn::RegHas => h.reg_has as usize,
        HostFn::RegGet => h.reg_get as usize,
        HostFn::RegSet => h.reg_set as usize,
        HostFn::PrBegin => silent_pr_begin as *const () as usize,
        HostFn::PrText => silent_pr_text as *const () as usize,
        HostFn::PrInt => silent_pr_int as *const () as usize,
        HostFn::PrNext => silent_pr_next as *const () as usize,
        HostFn::PrEnd => silent_pr_end as *const () as usize,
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
    // SAFETY: each hook is a static `extern "C"` function matching the runner's `Hooks` ABI
    unsafe { Runtime::new(addrs) }
}

/// The runner's runtime functions, which the compiled code calls by address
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

/// The model's arena, which the ABI asks for only when the table has `intern`
fn arena_of(ctx: *mut c_void) -> &'static Arena {
    let m: &'static JitModel = model(ctx);
    m.hosts
        .arena
        .as_deref()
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
pub(crate) fn arena_val(a: &InternArena, x: u32) -> Val {
    let each = |xs: &[warpspec_intern::Handle]| xs.iter().map(|x| arena_val(a, x.raw())).collect();
    match gm::get(a, x) {
        ArenaVal::Bool(b) => Val::Bool(*b),
        ArenaVal::Int(i) => Val::Int(i64::from(*i)),
        ArenaVal::Str(s) => Val::Str(gm::str_of(a, *s).to_string()),
        ArenaVal::Model(m) => Val::Model(gm::model_name(a, *m).to_string()),
        ArenaVal::Set(xs) => Val::Set(each(xs)),
        ArenaVal::Seq(xs) => Val::Seq(each(xs)),
        ArenaVal::Record(fs) if !a.prints_as_record(fs) => Val::Fun(
            fs.iter()
                .map(|(n, x)| {
                    (
                        Val::Str(gm::str_of(a, *n).to_string()),
                        arena_val(a, x.raw()),
                    )
                })
                .collect(),
        ),
        ArenaVal::Record(fs) => Val::Rec(
            fs.iter()
                .map(|(n, x)| (gm::str_of(a, *n).to_string(), arena_val(a, x.raw())))
                .collect(),
        ),
        ArenaVal::Func(kv) => Val::Fun(
            kv.iter()
                .map(|(k, x)| (arena_val(a, k.raw()), arena_val(a, x.raw())))
                .collect(),
        ),
    }
}

/// The search's arena, as a pruned state's decoders reach it
struct JitArena<'a>(&'a Arena);

impl ArenaHost for JitArena<'_> {
    fn call(&self, f: ArenaFn, args: &[interp::Value]) -> Result<interp::Value, String> {
        self.0.eval(f, args)
    }

    fn visit(&self, h: u32, out: &mut Vec<VisitOp>) -> Result<(), String> {
        val_ops(&arena_val(self.0.get(), h), out);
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

/// The code was compiled against the runner's own runtime, so there is nothing to install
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
}

/// Clears the thread's buffer for reuse, replacing it when the model's state width changes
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
            // runner checks it before the next one prints or sets anything, as TLC does
            let mut each = |x: Forwarded<'_>| match x {
                // SAFETY: the ABI's emit contract; an overflow or constrained event carries no state
                Forwarded::Overflow => unsafe { emit(user, SUCC_OVERFLOW, std::ptr::null()) },
                Forwarded::Constrained => unsafe { emit(user, SUCC_CONSTRAINED, std::ptr::null()) },
                // SAFETY: the ABI's emit contract; `t` is one aligned state
                Forwarded::State(t) => unsafe { emit(user, SUCC_KEPT, t.as_ptr()) },
                Forwarded::Pruned(code) => {
                    let word = u64::from(code);
                    // SAFETY: the ABI's emit contract; the event's state is one word
                    unsafe { emit(user, SUCC_PRUNED, &word) }
                }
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
        // SAFETY: the ABI passes one state, which is not the buffer's; the compiled code
        // keeps the sink's contract, and `finish` follows the call
        unsafe {
            (m.entry.successors)(s, buf.sink());
            buf.finish();
        }
        each_event(buf, |e| match e {
            // SAFETY: the ABI's emit contract; `t` is one aligned state
            Event::Kept(t) => unsafe { emit(user, SUCC_KEPT, t.as_ptr()) },
            // SAFETY: the ABI's emit contract; an overflow or a pruned state carries no state
            Event::Overflow => unsafe { emit(user, SUCC_OVERFLOW, std::ptr::null()) },
            Event::Constrained => unsafe { emit(user, SUCC_CONSTRAINED, std::ptr::null()) },
            Event::Pruned(code) => {
                let word = u64::from(code);
                // SAFETY: the ABI's emit contract; the event's state is one word
                unsafe { emit(user, SUCC_PRUNED, &word) }
            }
        });
    });
    0
}

type SuccessorBatchAbi = unsafe extern "C" fn(*mut c_void, *const u64, *mut SuccessorBatch) -> u32;

thread_local! {
    /// Each search thread's batch events, for a state whose successors are not all kept
    static EVENTS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
}

/// `successors`, its kept states handed over in place: the runner copies them out of this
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
        // the usual case: every successor Next generated is kept
        if !buf.events().is_empty() {
            EVENTS.with_borrow_mut(|events| {
                events.clear();
                events.extend(buf.events().iter().map(|&e| match e {
                    SinkEvent::Kept => u64::from(SUCC_KEPT),
                    SinkEvent::Overflow => u64::from(SUCC_OVERFLOW),
                    SinkEvent::Constrained => u64::from(SUCC_CONSTRAINED),
                    SinkEvent::Pruned(code) => u64::from(SUCC_PRUNED) | u64::from(code) << 32,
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
            SinkEvent::Kept => {
                f(Event::Kept(
                    states.next().expect("a kept state for each Kept event"),
                ));
            }
            SinkEvent::Overflow => f(Event::Overflow),
            SinkEvent::Constrained => f(Event::Constrained),
            SinkEvent::Pruned(code) => f(Event::Pruned(code)),
        }
    }
}

unsafe extern "C" fn traced_successors(
    ctx: *mut c_void,
    s: *const u64,
    emit: EmitTraced,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // a model without the slot functions, which no generator writes, fails the trace
    let Some(traced) = m.traced() else {
        return 1;
    };
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    traced.traced_successors(st, &mut |slot, t| {
        // SAFETY: the ABI's emit contract
        unsafe { emit(user, slot, t.as_ptr()) }
    });
    0
}

unsafe extern "C" fn overflow_slot(ctx: *mut c_void, s: *const u64) -> u32 {
    let m = model(ctx);
    // without the slot functions the overflow goes unnamed, as the ABI allows
    let Some(traced) = m.traced() else {
        return 0;
    };
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    first_overflow(traced, st).map_or(0, |(k, ..)| k + 1)
}

unsafe extern "C" fn overflow_fault(ctx: *mut c_void, s: *const u64) -> u32 {
    let m = model(ctx);
    // without `fault` the overflow's kind goes untold, as the ABI allows
    let Some(traced) = m.traced() else {
        return 0;
    };
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    first_overflow(traced, st).map_or(0, |(_, fault, _)| fault.to_code())
}

unsafe extern "C" fn overflow_next(ctx: *mut c_void, s: *const u64, slot_out: *mut u32) -> u32 {
    let m = model(ctx);
    let Some(traced) = m.traced() else {
        return 0;
    };
    // SAFETY: the ABI passes one state and a writable slot_out
    let st = unsafe { state(m, s) };
    match traced.first_failure_skipping(st, Some(PRUNED_TRUNCATED), FAULT_PRUNING) {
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
    let Some(traced) = m.traced() else {
        return 1;
    };
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    traced.traced_pruned(st, &mut |slot, code, it| {
        // SAFETY: the ABI's emit contract
        unsafe { emit(user, slot, code, it.as_ptr(), it.len()) }
    });
    0
}

/// Hands a trace decoder's visitor calls to the ABI's visitor
struct VisitSink<'a> {
    v: &'a ValueVisitor,
    user: *mut c_void,
}

impl VisitSink<'_> {
    fn op(&self, op: &VisitOp) {
        // SAFETY: the visitor's callbacks take what the ABI says
        unsafe {
            match op {
                VisitOp::Int(i) => (self.v.int)(self.user, *i),
                VisitOp::Bool(b) => (self.v.boolean)(self.user, *b),
                VisitOp::String(s) => (self.v.string)(self.user, str_ref(s)),
                VisitOp::ModelValue(s) => (self.v.model_value)(self.user, str_ref(s)),
                VisitOp::Open(k) => (self.v.open)(self.user, *k),
                VisitOp::Field(s) => (self.v.field)(self.user, str_ref(s)),
                VisitOp::Close => (self.v.close)(self.user),
            }
        }
    }
}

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
    let Ok(decoder) = m.pruned_trace() else {
        return 1;
    };
    // SAFETY: the ABI passes one state, `it_len` cursor words and a valid visitor
    let (st, it, v) = unsafe {
        (
            state(m, s),
            if it_len == 0 {
                &[][..]
            } else {
                std::slice::from_raw_parts(it, it_len)
            },
            &*v,
        )
    };
    let arena = m.hosts.arena.as_deref().map(JitArena);
    let host = arena.as_ref().map(|a| a as &dyn ArenaHost);
    match decoder.successor_var_in(st, slot, it, var, host) {
        Ok(ops) => {
            let sink = VisitSink { v, user };
            ops.iter().for_each(|op| sink.op(op));
            0
        }
        Err(_) => 1,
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
    let (Some(traced), Ok(decoder)) = (m.traced(), m.pruned_trace()) else {
        return 1;
    };
    // SAFETY: the ABI passes one state and a valid visitor
    let (st, v) = unsafe { (state(m, s), &*v) };
    // the build `overflow_slot` names, which `overflow_fault` flags FAULT_PRUNING when its
    // check ran on the successor Next built
    let Some(FirstFailure::Overflow {
        slot, fault, it, ..
    }) = traced.first_failure(st, Some(PRUNED_TRUNCATED))
    else {
        return 1;
    };
    if !fault.is_pruning() {
        return 1;
    }
    let arena = m.hosts.arena.as_deref().map(JitArena);
    let host = arena.as_ref().map(|a| a as &dyn ArenaHost);
    match decoder.successor_var_in(st, slot, &it, var, host) {
        Ok(ops) => {
            let sink = VisitSink { v, user };
            ops.iter().for_each(|op| sink.op(op));
            0
        }
        Err(_) => 1,
    }
}

unsafe extern "C" fn decode_init_pruned_var(
    ctx: *mut c_void,
    j: usize,
    var: usize,
    v: *const ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    let Ok(decoder) = m.pruned_trace() else {
        return 1;
    };
    // SAFETY: the ABI passes a valid visitor
    let sink = VisitSink {
        v: unsafe { &*v },
        user,
    };
    // a variable the generator could not print visits nothing, as its Rust decoder does
    decoder.init_var(j, var).iter().for_each(|op| sink.op(op));
    0
}

unsafe extern "C" fn overflow_site(ctx: *mut c_void, s: *const u64) -> u64 {
    let m = model(ctx);
    // without the slot functions the overflow's site goes unnamed, as the ABI allows
    let Some(traced) = m.traced() else {
        return 0;
    };
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    // the model's NO_SITE names none, as 0 does here
    first_overflow(traced, st)
        .and_then(|(_, _, site)| site.checked_add(1))
        .unwrap_or(0)
}

/// The first build, in Next's order and a family's copy by copy, whose action from `st`
/// overflows or raises an error, or whose pruned successor has a sequence its slot cut short,
/// which the CPU search, checking pruned states, counts as an overflow too; with its slot,
/// what stopped it as a `FAULT_*` code, and the site its failed check names
fn first_overflow(traced: &TracedModel, st: &[u64]) -> Option<(u32, warpspec_abi::FaultKind, u64)> {
    Some(match traced.first_failure(st, Some(PRUNED_TRUNCATED))? {
        FirstFailure::Overflow {
            slot, fault, site, ..
        } => (slot, fault, site),
        // a cut is a value the encoding cannot hold, whatever error a later build raises
        FirstFailure::Pruned { slot } => {
            (slot, warpspec_abi::FaultKind::EncodingLimit, TRUNCATED_SITE)
        }
    })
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
    let decoded = match m.hosts.arena.as_deref() {
        Some(a) => m
            .layout
            .decode_var_with(st, var, &|x| arena_val(a.get(), x)),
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
    // SAFETY: the caller's contract, for every call below
    unsafe {
        match val {
            Val::Int(i) => (v.int)(user, *i),
            Val::Bool(b) => (v.boolean)(user, *b),
            Val::Str(s) => (v.string)(user, str_ref(s)),
            Val::Model(s) => (v.model_value)(user, str_ref(s)),
            Val::Set(xs) | Val::Seq(xs) => {
                (v.open)(
                    user,
                    if matches!(val, Val::Set(_)) {
                        KIND_SET
                    } else {
                        KIND_SEQ
                    },
                );
                for x in xs {
                    visit(x, v, user);
                }
                (v.close)(user);
            }
            Val::Rec(fs) => {
                (v.open)(user, KIND_REC);
                for (n, x) in fs {
                    (v.field)(user, str_ref(n));
                    visit(x, v, user);
                }
                (v.close)(user);
            }
            Val::Fun(ps) => {
                (v.open)(user, KIND_FUN);
                for (k, x) in ps {
                    visit(k, v, user);
                    visit(x, v, user);
                }
                (v.close)(user);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn test_jit_model(words: usize, start: u64, count: u32) -> JitModel {
        use warpspec_lir::{
            build::{ModuleBuilder, StagedVal as V, TypedVal},
            ir::{Int, Pass, Ty},
        };
        let mut builder = ModuleBuilder::new();
        let u = Ty::Int(Int::U64);
        let state = Ty::Array(Box::new(u.clone()), words as u64);
        builder.set_init(words as u64, vec![0; words], 1);
        builder.add_abi_model_consts().unwrap();
        builder
            .func("successors", Ty::Int(Int::U32), true, |f| {
                let s = f.param("s", state.clone(), Pass::Ref)?;
                let mut b = f.body();
                b.for_range(
                    "i",
                    TypedVal::lit(start),
                    TypedVal::lit(start + u64::from(count)),
                    |b, i| {
                        let mut values = Vec::new();
                        for j in 0..words as u64 {
                            let offset = i
                                .clone()
                                .into_val()
                                .wrapping_mul(V::u64(j + 1))?
                                .wrapping_add(V::u64(j))?;
                            values.push(s.get().index(V::u64(j))?.wrapping_add(offset)?);
                        }
                        b.sink_generated()?;
                        b.sink_emit(V::array(u.clone(), values)?)
                    },
                )?;
                b.ret(V::u32(count))
            })
            .unwrap();
        builder
            .func("invariants_hold", Ty::Int(Int::U32), false, |f| {
                f.param("s", state.clone(), Pass::Ref)?;
                f.body().ret(V::u32(0))
            })
            .unwrap();
        builder
            .func("fingerprint", u, false, |f| {
                let s = f.param("s", state, Pass::Ref)?;
                f.body().ret(s.get().index(V::u64(0))?)
            })
            .unwrap();
        let m = warpspec_lir::verify(builder.finish().unwrap()).expect("a verified test model");
        let compiled = warpspec_cranelift::CompiledModel::compile(&m).expect("compile test model");
        assert_eq!(compiled.words(), words);
        let entry = compiled.entry_points();
        JitModel {
            words,
            entry,
            _compiled: compiled,
            live: None,
            _live: None,
            src: "",
            lir: String::new(),
            module: OnceLock::new(),
            traced: OnceLock::new(),
            layout: Layout::new(words, Vec::new(), Vec::new(), Vec::new()).expect("empty layout"),
            init: vec![0; words],
            hosts: Hosts::default(),
            pruned_trace: OnceLock::new(),
        }
    }

    unsafe extern "C" fn dummy_rt_start() -> u64 {
        0
    }

    struct Collected {
        words: usize,
        states: Vec<Vec<u64>>,
    }

    unsafe extern "C" fn collect_kept(user: *mut c_void, kind: u32, state: *const u64) {
        assert_eq!(kind, SUCC_KEPT);
        // SAFETY: `user` points to `Collected` for the duration of `successors`, and `state`
        // points to one state of `out.words` words per the ABI's kept-event contract
        let out = unsafe { &mut *user.cast::<Collected>() };
        let slice = unsafe { std::slice::from_raw_parts(state, out.words) };
        out.states.push(slice.to_vec());
    }

    fn run_successors(m: &JitModel, s: &[u64]) -> Vec<Vec<u64>> {
        assert_eq!(s.len(), m.words);
        let mut out = Collected {
            words: m.words,
            states: Vec::new(),
        };
        let ctx = std::ptr::from_ref(m).cast_mut().cast::<c_void>();
        let user = std::ptr::from_mut(&mut out).cast::<c_void>();
        // SAFETY: `ctx` points to `m`, `s` holds one state of `m.words` words, and `collect_kept`
        // accepts `user`
        let rc = unsafe { successors(ctx, s.as_ptr(), collect_kept, user) };
        assert_eq!(rc, 0);
        out.states
    }

    fn run_successors_batch(m: &JitModel, s: &[u64]) -> Vec<u64> {
        assert_eq!(s.len(), m.words);
        let mut batch = SuccessorBatch::EMPTY;
        let ctx = std::ptr::from_ref(m).cast_mut().cast::<c_void>();
        // SAFETY: `ctx` points to `m`, `s` holds one state of `m.words` words, and `batch` is a
        // valid out-parameter
        let rc = unsafe { successors_batch(ctx, s.as_ptr(), &mut batch) };
        assert_eq!(rc, 0);
        assert!(batch.events.is_null());
        assert_eq!(batch.n_events, 0);
        // SAFETY: `batch.kept` holds `batch.n_kept * m.words` words in this thread's `BUF`, which
        // stays valid until the next successor call on this thread
        let slice = unsafe { std::slice::from_raw_parts(batch.kept, batch.n_kept * m.words) };
        slice.to_vec()
    }

    fn expected_narrow(s: &[u64; 1]) -> Vec<Vec<u64>> {
        (1..=3).map(|i| vec![s[0] + i]).collect()
    }

    fn expected_wide(s: &[u64; 4]) -> Vec<Vec<u64>> {
        (0..70)
            .map(|i| {
                vec![
                    s[0] + i,
                    s[1] + i * 2 + 1,
                    s[2] + i * 3 + 2,
                    s[3] + i * 4 + 3,
                ]
            })
            .collect()
    }

    #[test]
    fn thread_local_buf_reallocates_when_model_width_changes() {
        let narrow = test_jit_model(1, 1, 3);
        let wide = test_jit_model(4, 0, 70);
        let mut wide_forward = test_jit_model(4, 0, 70);
        wide_forward.entry.rt_start = Some(dummy_rt_start);

        let s1 = [10u64];
        let s4 = [100u64, 200, 300, 400];
        let want_narrow = expected_narrow(&s1);
        let want_wide = expected_wide(&s4);
        let want_narrow_flat: Vec<u64> = want_narrow.iter().flatten().copied().collect();
        let want_wide_flat: Vec<u64> = want_wide.iter().flatten().copied().collect();

        // Start from a clean thread-local slot even under `--test-threads=1`
        BUF.with_borrow_mut(|b| *b = None);

        // `successors`: narrow (1 word) -> wide (4 words, 70 states) -> narrow (1 word)
        assert_eq!(run_successors(&narrow, &s1), want_narrow);
        assert_eq!(
            BUF.with_borrow(|b| b.as_ref().map(StateBuf::state_words)),
            Some(1)
        );

        assert_eq!(run_successors(&wide, &s4), want_wide);
        assert_eq!(
            BUF.with_borrow(|b| b.as_ref().map(StateBuf::state_words)),
            Some(4)
        );

        assert_eq!(run_successors(&narrow, &s1), want_narrow);
        assert_eq!(
            BUF.with_borrow(|b| b.as_ref().map(StateBuf::state_words)),
            Some(1)
        );

        // `successors` forwarding path (`rt_start.is_some()`): narrow -> wide
        assert_eq!(run_successors(&wide_forward, &s4), want_wide);
        assert_eq!(
            BUF.with_borrow(|b| b.as_ref().map(StateBuf::state_words)),
            Some(4)
        );

        // `successors_batch`: narrow (1 word) -> wide (4 words, 70 states) -> narrow (1 word)
        assert_eq!(run_successors_batch(&narrow, &s1), want_narrow_flat);
        assert_eq!(
            BUF.with_borrow(|b| b.as_ref().map(StateBuf::state_words)),
            Some(1)
        );

        let wide_batch = run_successors_batch(&wide, &s4);
        assert_eq!(wide_batch.len(), 70 * 4);
        assert_eq!(wide_batch, want_wide_flat);
        assert_eq!(
            BUF.with_borrow(|b| b.as_ref().map(StateBuf::state_words)),
            Some(4)
        );

        assert_eq!(run_successors_batch(&narrow, &s1), want_narrow_flat);
        assert_eq!(
            BUF.with_borrow(|b| b.as_ref().map(StateBuf::state_words)),
            Some(1)
        );

        // Same-width calls reuse the existing allocation rather than reallocating
        let ptr_before = BUF.with_borrow(|b| b.as_ref().expect("allocated").words().as_ptr());
        assert_eq!(run_successors_batch(&narrow, &s1), want_narrow_flat);
        let ptr_after = BUF.with_borrow(|b| b.as_ref().expect("allocated").words().as_ptr());
        assert_eq!(ptr_before, ptr_after);
    }
}
