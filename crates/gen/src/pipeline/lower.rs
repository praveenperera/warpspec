//! Single lowering pass from verified Core and `LayoutPlan` to verified `warpspec-lir`
//!
//! A [`VerifiedCore`] lowers once into an LIR module with the slot protocol every backend
//! runs: Init's states enumerated at compile time (`init`), one `build` per slot whose
//! cursor names the emission it returns at (`walk`), `fault` over the same walk,
//! `invariants_hold`, `pruned` for a verdict model that drops states a CONSTRAINT prunes, and
//! `successors` and the fingerprints over them, with the decoders of pruned states a
//! counterexample prints (`decode`). The module is then verified for its purpose: a verdict
//! module must keep the pruned checks, a probe may leave them out
//!
//! The layout plan is checked, never revised: every variable inside the state and apart from
//! every other, every enumeration nonempty and without repeats, every record field ranked in
//! the startup name table, which the lowering only reads. Values live in registers in the
//! forms `rep` gives each sort, and state variables in the bits their layout gives
//! (`state`). The PROPERTIES lower into the module's liveness functions and tables (`live`).
//! A VIEW keys each state the search keeps through its own packed key, and a
//! SYMMETRY keys each by its least image (`symmetry`), which a VIEW is evaluated on. Print,
//! PrintT and integer registers call the checker's runtime: Next's effects where the walk
//! meets them, each by the number Core gave it, so the runtime does it once per state
//! expanded, and Init's again through `rt_start`, each at its place in Init's order. What
//! these forms cannot hold is declined, for the
//! interpreter to check; a broken invariant of the lowering, a plan that breaks the layout
//! contract or a module the builder refuses is a defect ([`LowerError::Internal`]), never a
//! decline

mod arena;
mod codec;
mod compare;
mod decode;
mod edge;
pub mod init;
mod live;
mod mask;
mod parts;
mod regions;
pub(crate) mod rep;
mod state;
mod stop;
mod symmetry;
mod view;
mod walk;
mod weight;

pub use self::stop::LowerError;

use std::ops::Range;

use warpspec_abi::InitEffect;
use warpspec_lir::budget::NodeBudget;
use warpspec_lir::build::abi::build_outcome;
use warpspec_lir::build::{
    BlockBuilder, BuildResult, ModuleBuilder, StagedArg, StagedLocal, StagedVal, TypedVal,
};
use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::{HostFn, InitReplay, Int, Pass, RecoveryEffects, Ty};
use warpspec_lir::{verify, verify_probe};
use warpspec_sema::startup::{CompilerInput, StartupRegister};
use warpspec_value::canon::{CanonValue, Node, Reader, Tree, to_tlc_string};

use self::codec::Codecs;
use self::compare::Compared;
use self::parts::{Parts, Vars};
use self::regions::Regions;
use self::rep::{CompoundKeys, Rep, Universes};
use self::state::Field;
use self::stop::{LR, Stop, bug, carry};
use self::walk::{
    Ctx, Cursor, FAULT_SHIFT, Lowering, Meter, PRUNED_PROPERTIES, PrunedChecks as EdgeChecks, Role,
    SinkWalk, ViewKey, ViewShape, stopped, write_text,
};
pub(super) use self::weight::Weight;
use super::analysis::{temporal_plan, uncompiled_checks};
use super::control::{ControlledError, PollState, Polling, Unbounded};
use super::core_ir::emission::{Batch, ExecutableSlot, Prefix, Storage, executable_slots};
use super::core_ir::{
    CoreProgram, Effect, InitAction, Stmt, VerifiedCore, each_search_stmt, invariant_needs_runtime,
    needs_runtime, prunes,
};
use super::types::{
    Budget, CompiledArtifact, CompiledPackage, DeclineReason, GenerationLimit, LayoutPlan,
    ModelPurpose, StateSchema, VarRepr,
};

fn unsupported(why: impl Into<String>) -> DeclineReason {
    DeclineReason::UnsupportedFeature { why: why.into() }
}

fn words_ty(n: u64) -> Ty {
    Ty::Array(Box::new(Ty::Int(Int::U64)), n)
}

const U32: Ty = Ty::Int(Int::U32);

/// The code `pruned` answers when rebuilding a pruned successor gives another outcome: both
/// error flags and no invariant, which no invariant's code is, so the rebuilt event is never
/// read as a pass
const WRONG_REBUILD: u32 = warpspec_abi::INV_EVAL_ERROR | warpspec_abi::INV_OVERFLOW;

/// Lowers `core` into a verified LIR module for the purpose its input requests, declines it,
/// or reports a defect in the compiler
pub fn lower(core: VerifiedCore<'_, '_>) -> Result<CompiledPackage, LowerError> {
    let state = super::control::PollState::default();
    lower_under(&core, Polling::new(&super::control::Unbounded, &state))
        .map(|(package, _)| package)
        .map_err(ControlledError::unbounded)
}

/// Lowers `core` checked against `control`, returning the package and its heaviest weight
pub(super) fn lower_under(
    core: &VerifiedCore<'_, '_>,
    control: Polling<'_>,
) -> Result<(CompiledPackage, Weight), ControlledError> {
    let opts = core.layout().program().options();
    if let Some(limit) = opts.max_temps {
        stop::budget(Budget::Temporaries, core.program().temps.len(), limit)?;
    }
    let request = core.layout().input().request;
    let (optimized, decoder, weight) = match optimized(core, Repeats::InPlace, control) {
        Ok(made @ (_, _, weight)) if !weight.light() => {
            match optimized(core, Repeats::Called, control) {
                Ok(other) if other.2.under(weight) => other,
                Ok(_) | Err(ControlledError::Lower(LowerError::Declined(_))) => made,
                Err(e) => return Err(e),
            }
        }
        Err(ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(_)))) => {
            optimized(core, Repeats::Called, control)?
        }
        other => other?,
    };
    let artifact = verified(optimized, request.purpose())?;
    if let Some(limit) = opts.max_code_bytes {
        use warpspec_lir::rust_emit::emit_rust;
        let source = match &artifact {
            CompiledArtifact::Verdict(m) => emit_rust(m),
            CompiledArtifact::Probe(m) => emit_rust(m),
        }
        .map_err(|why| unsupported(why.to_string()))?;
        stop::budget(
            Budget::CodeBytes,
            source.len(),
            GenerationLimit::Requested(limit),
        )?;
    }
    if request.target().is_gpu() {
        gpu_admitted(&artifact)?;
    }
    let package = CompiledPackage::new(
        core.layout().input().identity.clone(),
        artifact,
        super::types::CompiledFor {
            made_strings: core
                .layout()
                .input()
                .startup
                .tree
                .names()
                .made_strings()
                .map_err(|why| DeclineReason::IdentitySensitive {
                    op: None,
                    expr: None,
                    why: why.to_string(),
                })?,
            request,
            successor_sink: core.layout().program().compilation.successor_sink,
        },
        core.layout().plan().clone(),
        decoder,
        core.program().traps(),
        core.program().temps.len(),
    )?;
    Ok((package, weight))
}

/// How the lowering writes a statement the program repeats
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Repeats {
    /// At each place, which runs fastest
    #[default]
    InPlace,
    /// As a call of one function, for a program too large otherwise
    Called,
}

impl Repeats {
    /// The fewest leaves a part of a state has a function to read or write it for
    fn packed(self) -> usize {
        match self {
            Self::InPlace => 8,
            Self::Called => 2,
        }
    }

    /// The fewest parts a form has a function to compare its values for
    fn compared(self) -> usize {
        match self {
            Self::InPlace => 8,
            Self::Called => 4,
        }
    }

    /// How a function takes what it only reads. The CPU's code generator writes the body of one
    /// taking a reference out at every call, which a call meant to save code may not do
    fn pass(self) -> Pass {
        match self {
            Self::InPlace => Pass::Ref,
            Self::Called => Pass::Value,
        }
    }
}

/// The optimized module of `core`, how its states decode and what compiling it takes, within
/// the limit on code
fn optimized(
    core: &VerifiedCore<'_, '_>,
    repeats: Repeats,
    control: Polling<'_>,
) -> Result<(warpspec_lir::ir::Module, warpspec_trace::Layout, Weight), ControlledError> {
    let mut budget = core.budget;
    let (raw, decoder) = build_raw(core, repeats, &mut budget, control)?;
    let m = match raw {
        CompiledArtifact::Verdict(m) => m.into_module(),
        CompiledArtifact::Probe(m) => m.into_module(),
    };
    control.check()?;
    let optimized = warpspec_lir::opt::optimize_lowered(&m);
    let (expressions, statements) = warpspec_lir::opt::node_counts(&optimized);
    // the backend works through the optimized module, whatever building it took
    NodeBudget::default()
        .charge(u64::try_from(expressions.saturating_add(statements)).unwrap_or(u64::MAX))
        .map_err(DeclineReason::from)?;
    let weight = Weight::of(&optimized);
    Ok((optimized, decoder, weight))
}

/// Declines a module a GPU target cannot run as compiled: one whose kernels reach the
/// checker's runtime, the interned-value arena or a CPU-only function, or whose metadata
/// leaves out a check TLC makes. A GPU target never runs a module with fewer checks than its
/// purpose needs, so what the GPU refuses is declined here rather than dropped
fn gpu_admitted(artifact: &CompiledArtifact) -> Result<(), DeclineReason> {
    let refused = |why: String| DeclineReason::UnsupportedFeature {
        why: format!("a GPU target: {why}"),
    };
    let blocker = |b: warpspec_lir::Blocker| {
        if b.kind == warpspec_lir::gpu::Kind::InternedHandle {
            DeclineReason::InternedHandle { variable: None }
        } else {
            refused(b.to_string())
        }
    };
    match artifact {
        CompiledArtifact::Verdict(m) => {
            let m = warpspec_lir::GpuModule::try_from(m.clone()).map_err(blocker)?;
            gpu_checks::<warpspec_lir::VerdictReady>(&m)
        }
        CompiledArtifact::Probe(m) => {
            let m = warpspec_lir::GpuModule::try_from(m.clone()).map_err(blocker)?;
            gpu_checks::<warpspec_lir::Probe>(&m)
        }
    }
}

/// The checks a GPU host makes on `m`'s metadata before it runs or emits a kernel, each of
/// which parses Init's evidence against the states Init generated
fn gpu_checks<P: warpspec_lir::Purpose>(
    m: &warpspec_lir::GpuModule<P>,
) -> Result<(), DeclineReason> {
    use warpspec_lir::meta::ChecksRefusal;
    let refused = |why: String| DeclineReason::UnsupportedFeature {
        why: format!("a GPU target: {why}"),
    };
    let live = warpspec_lir::meta::Liveness::of_module(&m.live);
    let meta = warpspec_lir::ModelMeta::new("model", m, live);
    if P::VERDICT {
        warpspec_lir::meta::check_model_checks(&meta).map_err(|refusal| match refusal {
            ChecksRefusal::MissingLiveness(_)
            | ChecksRefusal::PrunedLiveness
            | ChecksRefusal::SymmetryLiveness
            | ChecksRefusal::ViewLiveness
            | ChecksRefusal::SafetyTemporal => DeclineReason::DeviceLiveness(refusal),
            ChecksRefusal::Init(_)
            | ChecksRefusal::SkippedPruned
            | ChecksRefusal::DroppedChecks => refused(refusal.to_string()),
        })?;
    } else {
        meta.init_evidence().map_err(|e| refused(e.to_string()))?;
    }
    Ok(())
}

/// What lowering reads of a check besides its program: the universes its values range over,
/// each state variable's packed field and register form, and words per state
struct Prepared {
    u: Universes,
    fields: Vec<Field>,
    var_reps: Vec<Rep>,
    words: u64,
}

/// Checks a damaged copy of the state schema without giving it to lowering
#[cfg(feature = "fixtures")]
pub fn check_fixture_layout(
    core: &VerifiedCore<'_, '_>,
    damage: impl FnOnce(&mut LayoutPlan),
) -> Result<(), LowerError> {
    let mut plan = core.layout().plan().clone();
    damage(&mut plan);
    let state = PollState::default();
    (prepare_layout(core, &plan, Polling::new(&Unbounded, &state)).map(drop))
        .map_err(ControlledError::unbounded)
}

/// Checks the layout contract and the features lowering holds, then places every variable
fn prepare(core: &VerifiedCore<'_, '_>, control: Polling<'_>) -> Result<Prepared, ControlledError> {
    prepare_layout(core, core.layout().plan(), control)
}

fn prepare_layout(
    core: &VerifiedCore<'_, '_>,
    layout: &LayoutPlan,
    control: Polling<'_>,
) -> Result<Prepared, ControlledError> {
    let input = core.layout().input();
    let program = core.program();
    let symmetry = core.layout().program().symmetry();
    if layout.has_symmetry != symmetry.is_some() {
        return Err(LowerError::Internal(
            "a layout that disagrees with the check on its SYMMETRY".into(),
        )
        .into());
    }
    let words = layout.schema.state_words;
    if words == 0 {
        return Err(LowerError::Internal(
            "a layout of no words, which the layout contract rules out".into(),
        )
        .into());
    }
    if layout.schema.vars.is_empty() {
        return Err(unsupported("a state of no variables").into());
    }
    if layout.schema.vars.len() != program.vars {
        return Err(LowerError::Internal(format!(
            "a layout of {} variables for a program of {}",
            layout.schema.vars.len(),
            program.vars
        ))
        .into());
    }
    check_schema(&layout.schema, &input.startup.tree)?;
    if let Some(v) = &layout.view {
        check_schema(v, &input.startup.tree)?;
    }
    let u = Universes::collect(
        program,
        layout,
        &input.startup.tree,
        input.names,
        match input.request.target().is_gpu() {
            true => CompoundKeys::Refused,
            false => CompoundKeys::Indexed,
        },
        symmetry,
        core.registers(),
    )?;
    if let Some(group) = symmetry {
        symmetry::check_layout(layout, group, &input.startup.tree)?;
    }
    let mut fields = Vec::with_capacity(layout.schema.vars.len());
    let mut var_reps = Vec::with_capacity(layout.schema.vars.len());
    for v in &layout.schema.vars {
        let f = Field::of(v, words, control)?;
        let r = Rep::of(&v.sort, &u)?;
        if !f.fits_rep(&r, &u)? {
            return Err(DeclineReason::LayoutLimit {
                var: Some(v.var),
                why: format!(
                    "the layout of {} holds a sequence longer than its register form",
                    v.name
                ),
            }
            .into());
        }
        fields.push(f);
        var_reps.push(r);
    }
    Ok(Prepared {
        u,
        fields,
        var_reps,
        words,
    })
}

/// Init's whole evidence for `core`, in TLC's order: the states it generates, kept and pruned,
/// and whether it ran to its end or stopped with an error after some of them
pub fn init_states(core: &VerifiedCore<'_, '_>) -> Result<init::InitStates, LowerError> {
    let state = PollState::default();
    let control = Polling::new(&Unbounded, &state);
    prepare(core, control)
        .and_then(|p| {
            let words = p.words as usize;
            init::states(core.verified(), &p.fields, &p.u, words, control)
        })
        .map_err(ControlledError::unbounded)
}

/// Lower without optimization for differential execution of the verified entries
pub fn lower_raw(
    core: &VerifiedCore<'_, '_>,
) -> Result<(CompiledArtifact, warpspec_trace::Layout), LowerError> {
    let mut budget = core.budget;
    let state = PollState::default();
    build_raw(
        core,
        Repeats::InPlace,
        &mut budget,
        Polling::new(&Unbounded, &state),
    )
    .map_err(ControlledError::unbounded)
}

fn build_raw(
    core: &VerifiedCore<'_, '_>,
    repeats: Repeats,
    budget: &mut NodeBudget,
    control: Polling<'_>,
) -> Result<(CompiledArtifact, warpspec_trace::Layout), ControlledError> {
    let input = core.layout().input();
    let request = input.request;
    let layout = core.layout().plan();
    let program = core.program();
    let Prepared {
        mut u,
        fields,
        var_reps,
        words,
    } = prepare(core, control)?;
    u.compared = Compared::of(program, &var_reps, &u, repeats);
    let mut init = init::states(core.verified(), &fields, &u, words as usize, control)?;
    let view = if init.words.is_empty() && program.view.is_none() && layout.view.is_none() {
        None
    } else {
        view_key(
            program,
            input,
            layout,
            core.layout().view_values(),
            &u,
            control,
        )?
    };
    let tested = rep::tested_sets(program);
    let vars = Vars {
        fields: &fields,
        reps: &var_reps,
        u: &u,
        words: words as usize,
    };
    let parts = Parts::of(program, vars);
    let codecs = Codecs::of(program, vars, &parts, repeats);
    let regions = match repeats {
        Repeats::InPlace => Regions::default(),
        Repeats::Called => Regions::of(program, &u, &parts, &tested),
    };
    let l = Lowering {
        u: &u,
        fields: &fields,
        var_reps: &var_reps,
        sites: &program.sites,
        tree: &input.startup.tree,
        view,
        symmetry: core.layout().program().symmetry(),
        tested: &tested,
        parts: &parts,
        codecs: &codecs,
        regions: &regions,
        words,
        control,
    };
    if l.view.is_some() {
        initial_views(budget, &l, input, &mut init, words)?;
    }
    if init.writes_registers()
        && (!input.plan.postconditions.is_empty() || input.plan.alias.is_some())
    {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "Init sets a register a POSTCONDITION or ALIAS may read".into(),
        }
        .into());
    }
    let any_pruned = !init.pruned.is_empty() || program.next.iter().any(|s| prunes(&s.body));
    // TLC checks the invariants and the initial-state and `[][A]_v` PROPERTIES on a state
    // before a CONSTRAINT drops it
    let live = program.live.as_ref();
    let checks = !program.invariants.is_empty()
        || live.is_some_and(|l| {
            l.init_properties().next().is_some() || l.action_properties().next().is_some()
        });
    let unchecked = !checks || !any_pruned;
    let rt = runtime_plan(program, input, &init, core.verified().effect_cuts())?;
    let pruned = if unchecked {
        PrunedChecks::None
    } else if request.purpose() == ModelPurpose::VerdictReady {
        PrunedChecks::Kept {
            init: initial_pruned(budget, &l, input, program, &init, words)?,
        }
    } else {
        PrunedChecks::Dropped
    };
    let (mut m, decoder) = module(budget, &l, core, &init, rt.as_ref(), &pruned)?;
    m.meta.layout = Some(warpspec_lir::ir::LayoutId::for_model(
        &decoder,
        m.intern.as_ref(),
    ));
    // the one-word fingerprint below is a bijection of the packed state itself
    let plan = core.layout().plan();
    if !request.target().is_gpu()
        && !m.meta.view
        && !plan.has_symmetry
        && words == 1
        && plan.schema.total_bits.bits() < 64
        && plan.schema.vars.iter().all(|v| {
            matches!(
                v.repr,
                VarRepr::Bool | VarRepr::Int { .. } | VarRepr::Enum { .. } | VarRepr::BitSet { .. }
            )
        })
    {
        m.meta.dense_key_bits = plan.schema.total_bits.bits();
    }
    // a probe may leave out an active check, which its module records so that no verdict
    // reader takes it; the analysis declined a verdict's compile of such a check already
    m.meta.dropped_checks = match uncompiled_checks(input) {
        Ok(()) => false,
        Err(d) => match request.purpose() {
            ModelPurpose::Probe => true,
            ModelPurpose::VerdictReady => return Err(d.into()),
        },
    };
    Ok((verified(m, request.purpose())?, decoder))
}

fn verified(
    m: warpspec_lir::ir::Module,
    purpose: ModelPurpose,
) -> Result<CompiledArtifact, LowerError> {
    let malformed = |e: warpspec_lir::VerifyError| {
        LowerError::Internal(format!("the LIR module does not verify: {e}"))
    };
    match purpose {
        ModelPurpose::VerdictReady => verify(m).map(CompiledArtifact::Verdict),
        ModelPurpose::Probe => verify_probe(m).map(CompiledArtifact::Probe),
    }
    .map_err(malformed)
}

/// Checks the layout contract on `schema`: every variable inside the state and apart from
/// every other, and every record field it names ranked in the startup name table. The rest
/// (enumerations, widths) [`Field::of`] checks as it places each part
fn check_schema(schema: &StateSchema, tree: &Tree) -> Result<(), LowerError> {
    let mut spans: Vec<(u64, u64, &str)> = Vec::with_capacity(schema.vars.len());
    let bits = schema.state_words.saturating_mul(64);
    for v in &schema.vars {
        let at = u64::from(v.bit_offset.bits());
        let end = at + u64::from(v.bit_width.bits());
        if end > bits {
            return Err(LowerError::Internal(format!(
                "the layout places {} at bits {at}..{end}, past the state's {bits}",
                v.name
            )));
        }
        if let Some((_, _, other)) = spans.iter().find(|(a, e, _)| at < *e && *a < end) {
            return Err(LowerError::Internal(format!(
                "the layout places {} over {other}",
                v.name
            )));
        }
        spans.push((at, end, &v.name));
        ranked(&v.repr, tree)?;
    }
    Ok(())
}

/// Checks that every record field `r` names has a rank in the startup name table
fn ranked(r: &VarRepr, tree: &Tree) -> Result<(), LowerError> {
    match r {
        VarRepr::Bool
        | VarRepr::Int { .. }
        | VarRepr::Enum { .. }
        | VarRepr::BitSet { .. }
        | VarRepr::Interned => Ok(()),
        VarRepr::Tuple(xs) => xs.iter().try_for_each(|x| ranked(x, tree)),
        VarRepr::Record(fs) => fs.iter().try_for_each(|(n, x)| {
            if tree.names().get(n).is_none() {
                return Err(LowerError::Internal(format!(
                    "the layout names the record field {n:?}, which has no rank in the name table"
                )));
            }
            ranked(x, tree)
        }),
        VarRepr::Function { range, .. } | VarRepr::Map { range, .. } => ranked(range, tree),
        VarRepr::Seq { elem, .. } | VarRepr::SparseSet { elem, .. } => ranked(elem, tree),
    }
}

/// The VIEW's key: the value of the program's VIEW in the one packed field the layout's view
/// schema gives it, or none without a VIEW
fn view_key<'m>(
    program: &'m CoreProgram,
    input: &CompilerInput<'_>,
    layout: &LayoutPlan,
    view_values: Option<&'m [warpspec_value::canon::CanonValue]>,
    u: &Universes,
    control: Polling<'_>,
) -> Result<Option<ViewKey<'m>>, ControlledError> {
    let (Some(body), Some(schema)) = (&program.view, &layout.view) else {
        return match (&program.view, &layout.view, &input.plan.view) {
            (None, None, None) => Ok(None),
            (Some(body), None, Some(_)) => Ok(Some(ViewKey { body, shape: None })),
            _ => Err(unsupported("a VIEW the program and the layout do not both give").into()),
        };
    };
    let [v] = schema.vars.as_slice() else {
        return Err(LowerError::Internal(
            "a view layout that does not place the VIEW's value in one field".into(),
        )
        .into());
    };
    if schema.state_words == 0 {
        return Err(LowerError::Internal("a view layout of no words".into()).into());
    }
    let field = Field::of(v, schema.state_words, control)?;
    let rep = Rep::of(&v.sort, u)?;
    if !field.fits_rep(&rep, u)? {
        return Err(DeclineReason::LayoutLimit {
            var: None,
            why: format!(
                "the view layout of {} does not hold its sort {:?}",
                v.name, v.sort
            ),
        }
        .into());
    }
    let alternatives = if schema.uses_intern {
        match view_values {
            Some(values) if !values.is_empty() && !input.request.target().is_gpu() => Some(values),
            _ => return Err(DeclineReason::InternedHandle { variable: None }.into()),
        }
    } else {
        None
    };
    Ok(Some(ViewKey {
        body,
        shape: Some(ViewShape {
            alternatives,
            field,
            rep,
        }),
    }))
}

/// Evaluates the VIEW of each initial state on the LIR interpreter, through the same lowering
/// the search runs. Preserve the failed occurrence separately: earlier invariants take
/// precedence and the row that raised must never be fingerprinted again by the runner
fn initial_views(
    budget: &mut NodeBudget,
    l: &Lowering<'_>,
    input: &CompilerInput<'_>,
    init: &mut init::InitStates,
    words: u64,
) -> Result<(), ControlledError> {
    let mut out = ModuleBuilder::with_budget(*budget);
    l.declare(&mut out)?;
    if let Some(group) = l.symmetry {
        symmetry::canon(&mut out, l, group, words)?;
    }
    carry(|k| {
        out.func("view_fault", U32, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let s = l.keyed(&mut b, s)?;
            let mut cx = Ctx::new(l, Role::InitialView, s, None, None);
            k.hold(cx.view_fault(&mut b))?;
            b.ret(StagedVal::u32(0))
        })
    })?;
    *budget = out.budget();
    let m = out.finish().map_err(Stop::from)?;
    let it = Interp::new(&m).map_err(|e| ran("the VIEW check", e))?;
    let mut sink = intern_spec(l, input)?.map(|spec| arena::ArenaSink::new(&spec));
    for (i, s) in init.words.chunks_exact(words as usize).enumerate() {
        let code = it
            .call(
                "view_fault",
                &mut [packed(s)],
                sink.as_mut()
                    .map(|s| s as &mut dyn warpspec_lir::interp::Sink),
            )
            .map_err(|e| ran("the VIEW check", e))?;
        check_arena_sink("the VIEW check", sink.as_ref())?;
        if code.bits() != Some(0) {
            let kind = code
                .bits()
                .and_then(|v| u32::try_from(v).ok())
                .and_then(warpspec_abi::FaultKind::from_code);
            let raised = match kind.and_then(|f| f.raised()) {
                Some(r) if r != warpspec_abi::RaisedKind::Unknown => r,
                _ => {
                    let why = match kind.and_then(|f| f.trap_reason()) {
                        Some(trap) => format!("initial VIEW stopped: {trap}"),
                        None => "an unclassified initial VIEW failure".into(),
                    };
                    return Err(unsupported(why).into());
                }
            };
            let at = init.at[i];
            init.end = init::InitEnd::View {
                at,
                state: s.to_vec(),
                raised,
            };
            init.generated = u64::from(at) + 1;
            init.at.truncate(i);
            init.words.truncate(i * init.state_words);
            init.pruned.retain(|p| p.at < at);
            init.start.retain(|(e, _)| e.place() <= u64::from(at));
            break;
        }
    }
    Ok(())
}

/// A state's words as the LIR interpreter passes them
fn packed(s: &[u64]) -> Value {
    Value::Array(
        s.iter()
            .map(|w| Value::int(Int::U64, i128::from(*w)))
            .collect(),
    )
}

/// A function of a verified module the LIR interpreter would not run: a compiler defect
fn ran(what: &str, e: impl std::fmt::Display) -> LowerError {
    LowerError::Internal(format!("{what} does not run on the LIR interpreter: {e}"))
}

/// The checks TLC makes on the successors a CONSTRAINT or ACTION_CONSTRAINT prunes
#[derive(Clone, Debug, PartialEq, Eq)]
enum PrunedChecks {
    /// No check, or no state pruned
    None,
    /// Left out of a probe, which reports no verdict
    Dropped,
    /// Kept, as a verdict needs them, with each pruned initial state that fails an invariant
    Kept { init: Vec<FailingInit> },
}

/// A pruned initial state that fails an invariant or an initial-state PROPERTY
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FailingInit {
    /// Its place in Init's order
    at: u32,
    /// The code of the check it fails
    code: u32,
    /// Its position among `InitStates::pruned`
    pruned: usize,
}

/// Each initial state the CONSTRAINT prunes that fails an invariant or an initial-state
/// PROPERTY, which TLC still checks there in that order, evaluated on the LIR interpreter
/// through the same lowering the search runs. A pruned state the layout cannot hold is declined
fn initial_pruned(
    budget: &mut NodeBudget,
    l: &Lowering<'_>,
    input: &CompilerInput<'_>,
    program: &CoreProgram,
    init: &init::InitStates,
    words: u64,
) -> Result<Vec<FailingInit>, ControlledError> {
    if init.pruned.is_empty() {
        return Ok(Vec::new());
    }
    // this evaluator has no runtime at the pruned occurrence's position in Init
    if program.invariants.iter().any(invariant_needs_runtime) {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "a runtime invariant on a pruned initial state".into(),
        }
        .into());
    }
    let mut out = ModuleBuilder::with_budget(*budget);
    l.declare(&mut out)?;
    invariants_fn(&mut out, l, program, words)?;
    let properties = program.live.iter().flat_map(|l| l.init_properties());
    live::pruned_properties(&mut out, l, properties, false, words)?;
    *budget = out.budget();
    let m = out.finish().map_err(Stop::from)?;
    let it = Interp::new(&m).map_err(|e| ran("the initial checks", e))?;
    let mut sink = intern_spec(l, input)?.map(|spec| arena::ArenaSink::new(&spec));
    let mut failing = Vec::new();
    for (j, p) in init.pruned.iter().enumerate() {
        let Some(s) = &p.words else {
            return Err(DeclineReason::LayoutLimit {
                var: None,
                why: "an initial state the CONSTRAINT prunes, which TLC still checks, does not \
                      fit the layout"
                    .into(),
            }
            .into());
        };
        let mut check = |name: &str| -> Result<u32, LowerError> {
            let result = it
                .call(
                    name,
                    &mut [packed(s)],
                    sink.as_mut()
                        .map(|s| s as &mut dyn warpspec_lir::interp::Sink),
                )
                .map_err(|e| ran("the initial checks", e))?;
            check_arena_sink("the initial checks", sink.as_ref())?;
            result
                .bits()
                .and_then(|c| u32::try_from(c).ok())
                .ok_or_else(|| LowerError::Internal("a check's code out of range".into()))
        };
        let code = match check("invariants_hold")? {
            0 => check(PRUNED_PROPERTIES)?,
            code => code,
        };
        if code != 0 {
            failing.push(FailingInit {
                at: p.at,
                code,
                pruned: j,
            });
        }
    }
    Ok(failing)
}

/// Builds the module's interning seed descriptor (including symmetry permutations) once
/// lowering has registered all constant handles
fn intern_spec(
    l: &Lowering<'_>,
    input: &CompilerInput<'_>,
) -> Result<Option<warpspec_lir::ir::Intern>, DeclineReason> {
    let Some(seed) = &l.u.seed else {
        return Ok(None);
    };
    let mut spec = seed.borrow().descriptor();
    use warpspec_value::canon::{Node, Read, Reader};
    let atom = |v: &warpspec_value::canon::CanonValue| match v.node() {
        Node::Model(m) if Reader.model_type(m).is_none() => Ok(Reader.model_name(m).to_owned()),
        _ => Err(unsupported("SYMMETRY over typed or non-model values")),
    };
    for permutation in &input.permutations {
        spec.perms.push(
            permutation
                .moves
                .iter()
                .map(|(a, b)| Ok((atom(a)?, atom(b)?)))
                .collect::<Result<_, DeclineReason>>()?,
        );
    }
    Ok(Some(spec))
}

/// Checks whether the compile-time LIR arena sink recorded an unanswered operation
fn check_arena_sink(what: &str, sink: Option<&arena::ArenaSink>) -> Result<(), LowerError> {
    let Some(unanswered) = sink.and_then(arena::ArenaSink::unanswered) else {
        return Ok(());
    };
    match unanswered {
        warpspec_intern::Unanswered::InvalidHandle(h) => Err(LowerError::Internal(format!(
            "{what} passed an invalid arena handle: {h:?}"
        ))),
        warpspec_intern::Unanswered::Declined(d @ warpspec_value::canon::Decline::NameOrder(_)) => {
            Err(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: d.to_string(),
            }
            .into())
        }
        warpspec_intern::Unanswered::Declined(d) => {
            Err(unsupported(format!("{what} hit an arena decline: {d}")).into())
        }
        warpspec_intern::Unanswered::Stopped(s) => {
            Err(unsupported(format!("{what} hit an arena limit: {s}")).into())
        }
    }
}

/// CPU claims need a concrete row at every ordinal, including passing pruned states
fn initial_evidence(
    meta: &mut warpspec_lir::ir::Meta,
    init: &init::InitStates,
    input: &CompilerInput<'_>,
) -> LR<()> {
    use warpspec_abi::wire::claim::{Check, Fault, UnkeyedInit};
    use warpspec_lir::ir::InitStop;

    let gpu = input.request.target().is_gpu();
    if meta.view || !gpu {
        for p in &init.pruned {
            let state = p
                .words
                .clone()
                .ok_or_else(|| unsupported("a pruned initial row outside the model's layout"))?;
            meta.unkeyed_init
                .push(UnkeyedInit::Pruned { at: p.at, state });
        }
    }
    meta.init_stop =
        match &init.end {
            init::InitEnd::Complete => None,
            init::InitEnd::View { at, state, raised } => {
                meta.unkeyed_init.push(UnkeyedInit::View {
                    at: *at,
                    state: state.clone(),
                    fault: Fault {
                        site: 0,
                        raised: *raised,
                    },
                });
                Some(InitStop::View)
            }
            init::InitEnd::Fault(f) => {
                // devices cannot replay a fault after a checked prefix, and a trap
                // (such as an incomplete assignment) is not a TLC exception
                let Some(raised) = f.fault.raised().filter(|&r| {
                    !gpu && init.generated != 0 && r != warpspec_abi::RaisedKind::Unknown
                }) else {
                    return Err(unsupported(format!(
                        "an Init that stops with an error ({:?} at {}) after {} initial states",
                        f.fault, f.label, f.after
                    ))
                    .into());
                };
                let candidate = matches!(f.stage, init::InitStage::Constraint { .. });
                if u64::from(f.after) + u64::from(candidate) != init.generated {
                    return bug("an Init fault out of order");
                }
                let message = format!("Evaluating Init failed: {}", f.label)
                    .try_into()
                    .expect("nonempty diagnostic");
                Some(match &f.stage {
                    init::InitStage::Init => InitStop::Generation {
                        fault: Fault { site: 0, raised },
                        message,
                    },
                    init::InitStage::Constraint { index, state } => {
                        let Some(predicate) = input.checks.constraints.get(*index) else {
                            return bug("initial constraint outside the active checks");
                        };
                        let Some(name) = predicate.name else {
                            return Err(unsupported("a raising initial _POSSIBLE tracker").into());
                        };
                        let which = Check {
                            index: u32::try_from(*index)
                                .map_err(|_| unsupported("too many initial constraints"))?,
                            name: name
                                .to_owned()
                                .try_into()
                                .map_err(|_| Stop::Bug("empty constraint name".into()))?,
                        };
                        meta.unkeyed_init.push(UnkeyedInit::Constraint {
                            at: f.after,
                            state: state.clone(),
                            which,
                            fault: Fault {
                                site: u64::from(f.site.0) + 1,
                                raised,
                            },
                        });
                        InitStop::Constraint(message)
                    }
                })
            }
        };
    Ok(())
}

fn module(
    budget: &mut NodeBudget,
    l: &Lowering<'_>,
    core: &VerifiedCore<'_, '_>,
    init: &init::InitStates,
    rt: Option<&RuntimePlan>,
    pruned: &PrunedChecks,
) -> LR<(warpspec_lir::ir::Module, warpspec_trace::Layout)> {
    let input = core.layout().input();
    let layout = core.layout().plan();
    let program = core.program();
    let packed =
        l.view.is_none() && !l.u.has_arena() && l.var_reps.iter().all(|rep| *rep == Rep::Int);
    let actions = executable_slots(program, packed).map_err(DeclineReason::from)?;
    let batch = if input.request.target().is_gpu() {
        Batch::Unchecked
    } else {
        Batch::plan(
            &actions,
            layout.schema.state_words,
            core.layout().program().compilation.successor_sink,
            input.config.expansion,
            rt.is_none(),
            l.u.has_arena(),
        )
    };
    let parts = slot_parts(
        actions.len(),
        l.codecs.pass() == Pass::Value,
        input.request.target().is_gpu(),
    );
    let decoder = decode::layout(l, &layout.schema, &actions)?;
    let pruned_checks = *pruned != PrunedChecks::None;
    let checking = matches!(pruned, PrunedChecks::Kept { .. });
    let words = layout.schema.state_words;
    let Ok(slots) = u32::try_from(actions.len()) else {
        return l.no("more actions than a slot number holds");
    };
    if slots == 0 {
        return l.no("a program with no action");
    }
    let masks = u64::from(slots.div_ceil(64));
    let mut out = ModuleBuilder::with_budget(*budget);
    out.set_init(words, init.words.clone(), init.generated)
        .set_check_deadlock(input.config.check_deadlock)
        .set_invariants(
            program.invariants.iter().map(|i| i.name.clone()).collect(),
            false,
        );
    {
        let meta = out.meta_mut();
        meta.tlc_action_ids = actions.iter().map(|s| s.source.tlc_action_id).collect();
        meta.sites = program
            .sites
            .iter()
            .map(|s| warpspec_lir::ir::FaultSite {
                id: s.id.0,
                fault: s.fault(),
                label: s.label.clone(),
                expr: s.expr.and_then(|e| std::num::NonZeroU64::new(e.get())),
            })
            .collect();
        meta.pruned_checks = pruned_checks;
        if !init.pruned.is_empty() {
            // the places of the kept states, then of the pruned ones that fail a check
            let failing: &[FailingInit] = match pruned {
                PrunedChecks::Kept { init } => init,
                PrunedChecks::None | PrunedChecks::Dropped => &[],
            };
            meta.init_pruned = failing.iter().map(|p| p.code).collect();
            meta.init_at = init
                .at
                .iter()
                .copied()
                .chain(failing.iter().map(|p| p.at))
                .collect();
        }
        meta.view = input.plan.view.is_some();
        initial_evidence(meta, init, input)?;
        // specialization can fold a startup register into a constant. witness
        // verification runs the original predicate and constraints, not the fold
        let facts = core.layout().program();
        meta.init_replay = if std::iter::once(facts.search.init)
            .chain(input.checks.constraints.iter().map(|c| c.expr))
            .any(|e| facts.effects.at(e.id()).reads_registers)
        {
            InitReplay::LiveRegisters
        } else {
            InitReplay::Independent
        };
        meta.symmetry = layout.has_symmetry;
        if let Some(rt) = rt {
            meta.runtime = true;
            meta.one_worker = rt.one_worker;
            meta.prints = rt.prints;
            meta.recovery = Some(rt.recovery.clone());
        }
        if checking {
            meta.pruned_lowered = true;
            meta.pruned_property = warpspec_abi::PRUNED_PROPERTY;
            meta.pruned_truncated = warpspec_abi::PRUNED_TRUNCATED;
        }
    }
    out.add_abi_model_consts()?;
    l.declare(&mut out)?;
    out.add_runner_metadata()?;
    out.add_u64_const("W", words)?;
    out.add_u64_const("SLOTS", u64::from(slots))?;
    out.add_u64_const("MASK_WORDS", masks)?;
    out.add_u64_const("FAM", 1)?;
    out.add_bool_const("CHECK_DEADLOCK", input.config.check_deadlock)?;
    out.add_bool_const("INV_ONE_CODE", false)?;
    out.add_bool_const("VIEW", input.plan.view.is_some())?;
    out.add_bool_const("HAS_PRUNED_CHECKS", pruned_checks)?;
    if let Some(rt) = rt {
        out.add_bool_const("RT_ONE_WORKER", rt.one_worker)?;
        out.add_bool_const("RT_PRINTS", rt.prints)?;
        rt_start(&mut out, rt)?;
    }

    if let Some(group) = l.symmetry {
        symmetry::canon(&mut out, l, group, words)?;
    }
    invariants_fn(&mut out, l, program, words)?;
    out.func("enabled", words_ty(masks), false, |f| {
        f.param("s", words_ty(words), Pass::Ref)?;
        let mut b = f.body();
        // every slot runs its walk, which answers DISABLED where its guard fails
        let mut mask = Vec::with_capacity(masks as usize);
        for w in 0..masks {
            let n = (u64::from(slots) - w * 64).min(64);
            mask.push(StagedVal::u64(if n == 64 {
                u64::MAX
            } else {
                (1u64 << n) - 1
            }));
        }
        b.ret(StagedVal::array(Ty::Int(Int::U64), mask)?)
    })?;
    out.func("cursor_done", Ty::Bool, false, |f| {
        let it = f.param("it", words_ty(1), Pass::Ref)?;
        f.body()
            .ret(it.get().index(StagedVal::u64(0))?.eq(StagedVal::u64(0))?)
    })?;
    let action_properties = program.live.iter().flat_map(|l| l.action_properties());
    let edge_checks = EdgeChecks {
        properties: checking && action_properties.clone().next().is_some(),
    };
    if edge_checks.properties {
        live::pruned_properties(&mut out, l, action_properties, true, words)?;
    }
    if let Batch::Measure(storage, _) = batch {
        batch_fits(&mut out, l, &actions, &parts, words, storage)?;
    }
    let seek = rt.is_none() && !l.u.has_arena() && !input.request.target().is_gpu();
    slot_fn(&mut out, l, &actions, &parts, words, batch, seek)?;
    if let PrunedChecks::Kept { init: failing } = pruned {
        let vals = failing
            .iter()
            .map(|p| init.pruned.get(p.pruned).map(|q| q.vals.as_slice()))
            .collect::<Option<Vec<_>>>()
            .map_or_else(
                || bug("a failing pruned initial state past the pruned ones"),
                Ok,
            )?;
        let trace = decode::pruned_trace(&mut out, l, words, rt.is_some(), &vals)?;
        out.set_pruned_trace(trace);
        edge_checks.declare(&mut out, words)?;
        out.func("pruned", U32, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let k = f.param("k", U32, Pass::Value)?;
            let from = f.param("it", words_ty(1), Pass::Ref)?;
            let mut b = f.body();
            // the pruned successor is rebuilt from the cursor it was built at, and TLC still
            // checks it; a rebuild that prunes nothing is no pass
            let t = b.let_val("t", s.get())?;
            let it = b.let_val("cur", from.get())?;
            let r = b.call(
                "build",
                vec![
                    StagedArg::local_ref(&s),
                    StagedArg::local_ref(&t),
                    StagedArg::value(k.get()),
                    StagedArg::local_ref(&it),
                ],
            )?;
            let outcome = build_outcome(TypedVal::from_val(r)?).into_val();
            b.guard(
                outcome.eq(StagedVal::u32(warpspec_abi::CONSTRAINED))?,
                |b| b.ret(StagedVal::u32(WRONG_REBUILD)),
            )?;
            let code = edge_checks.code(&mut b, &s, &t)?;
            b.ret(code)
        })?;
    }
    let sink = checking.then_some(edge_checks);
    successors_fn(&mut out, l, &actions, words, sink, rt.is_some(), batch)?;
    fingerprints(&mut out, l, words, layout)?;
    if let Some(program) = &program.live {
        let schedule = temporal_plan(input).map(|p| p.schedule);
        live::build(&mut out, l, program, schedule, words)?;
    }
    if let Some(spec) = intern_spec(l, input)? {
        out.set_intern(spec);
    }
    *budget = out.budget();
    Ok((out.finish()?, decoder))
}

/// The slots each function of a walk that stops at one successor takes, where the program is
/// `outlined`. The CPU's code generator takes memory that grows faster than a function, and only
/// traces and replays run these walks there
fn slot_parts(slots: usize, outlined: bool, gpu: bool) -> Vec<Range<usize>> {
    const MOST: usize = 16;
    let each = match (outlined, gpu) {
        (false, _) => slots,
        (true, true) => MOST,
        (true, false) => slots.div_ceil(MOST).min(MOST),
    };
    (0..slots)
        .step_by(each.max(1))
        .map(|from| from..slots.min(from + each))
        .collect()
}

/// Whether every candidate the row of `s` keeps fits `storage`. The ordered walk restarts the
/// slot at each ordinal, so this checks room before it does, without retaining any candidates
fn batch_fits(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    slots: &[ExecutableSlot<'_>],
    parts: &[Range<usize>],
    words: u64,
    storage: Storage,
) -> LR<()> {
    let name = |g: usize| format!("batch_fits_{g}");
    for (g, part) in parts.iter().enumerate() {
        carry(|held| {
            out.func(name(g), Meter::measured_ty(), false, |f| {
                let s = f.param("s", words_ty(words), Pass::Value)?;
                let used = f.param_typed("retained", Pass::Value)?;
                let meter = Meter::resume(storage, used);
                let mut b = f.body();
                for slot in &slots[part.clone()] {
                    b.block(|b| {
                        let t = b.let_val("t", s.get())?;
                        let mut cx = Ctx::new(l, Role::Measure, s.clone(), Some(t), None);
                        cx.meter = Some(meter.clone());
                        held.hold(cx.slot(b, &slot.prefix, &slot.body))
                    })?;
                }
                b.ret(meter.measured(false, true))
            })
        })?;
    }
    out.func("batch_fits", Ty::Bool, false, |f| {
        let s = f.param("s", words_ty(words), Pass::Value)?;
        let mut b = f.body();
        let meter = Meter::new(&mut b, storage)?;
        for g in 0..parts.len() {
            let args = vec![StagedArg::local_ref(&s), StagedArg::value(meter.used.get())];
            let row = b.let_val("row", b.call(&name(g), args)?)?;
            b.if_then(row.get().field(0)?, |b| b.ret(row.get().field(1)?))?;
            b.assign_typed(&meter.used, TypedVal::from_val(row.get().field(2)?)?)?;
        }
        b.ret(StagedVal::bool(true))
    })?;
    Ok(())
}

/// Slot `k`'s walk from `s` into `t`, returning at the emission the cursor `it` names: `build`
/// answers how it ended and `fault` the code of the fault that ended it, 0 for none
fn slot_fn(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    slots: &[ExecutableSlot<'_>],
    parts: &[Range<usize>],
    words: u64,
    batch: Batch,
    seek: bool,
) -> LR<()> {
    let u64s = Ty::Int(Int::U64);
    let build = "build";
    let by_value = l.codecs.pass() == Pass::Value;
    let emit_arms = |sw: &mut warpspec_lir::build::SwitchBuilder<'_, '_>,
                     part: Range<usize>,
                     s: &StagedLocal,
                     t: &StagedLocal,
                     it: &StagedLocal,
                     mark: &StagedLocal,
                     role: Role,
                     held: &stop::Carry|
     -> warpspec_lir::build::BuildResult<()> {
        for (i, slot) in part.clone().zip(&slots[part]) {
            let (s, t, it, mark, role) = (
                s.clone(),
                t.clone(),
                it.clone(),
                Some(mark.clone()),
                role.clone(),
            );
            sw.arm(&[i as i128], |b| {
                let want = b.let_val("want", it.get().index(StagedVal::u64(0))?)?;
                let at = b.let_val("at", StagedVal::u64(0))?;
                let cursor = Cursor {
                    it: it.clone(),
                    want,
                    at,
                    mark_site: mark,
                };
                let mut cx = Ctx::new(l, role.clone(), s.clone(), Some(t.clone()), Some(cursor));
                if let Batch::Inline(storage) = batch {
                    cx.meter = Some(Meter::new(b, storage)?);
                }
                if let Some(ordinal) = batch.check_at(i) {
                    b.if_then(
                        it.get()
                            .index(StagedVal::u64(0))?
                            .eq(StagedVal::u64(ordinal))?,
                        |b| {
                            let fits = b.call("batch_fits", vec![StagedArg::local_ref(&s)])?;
                            b.guard(fits, |b| held.hold(cx.batch_stop(b)))
                        },
                    )?;
                }
                let exhausted = |b: &mut BlockBuilder<'_, '_>| {
                    b.assign(it.place().index(StagedVal::u64(0))?, StagedVal::u64(0))?;
                    let ended = StagedVal::u64(warpspec_abi::DISABLED.into());
                    match role {
                        Role::BuildValue => b.ret(StagedVal::tuple(vec![ended, t.get(), it.get()])),
                        _ => b.ret(ended),
                    }
                };
                // a failed guard ends this slot, so later checks need no nested block
                for part in slot.prefix.iter() {
                    match part {
                        Prefix::Statements(stmts) => held.hold(cx.stmts(b, stmts))?,
                        Prefix::Guard(cond) => b.guard(held.hold(cx.boolean(cond))?, exhausted)?,
                    }
                }
                if !seek || !held.hold(cx.seek_product(b, &slot.body))? {
                    held.hold(cx.slot_body(b, &slot.body))?;
                }
                exhausted(b)
            })?;
        }
        Ok(())
    };
    let walk = format!("{build}_walk");
    if by_value {
        let ret_ty = Ty::Tuple(vec![u64s.clone(), words_ty(words), words_ty(1)]);
        let chunk = |g: usize| match parts {
            [_] => walk.clone(),
            _ => format!("{build}_chunk_{g}"),
        };
        for (g, part) in parts.iter().enumerate() {
            let cname = chunk(g);
            carry(|held| {
                out.func(cname.as_str(), ret_ty.clone(), false, |f| {
                    let s = f.param("s", words_ty(words), Pass::Value)?;
                    let t_in = f.param("t", words_ty(words), Pass::Value)?;
                    let k = f.param("k", U32, Pass::Value)?;
                    let it_in = f.param("it", words_ty(1), Pass::Value)?;
                    let mark = f.param("mark", Ty::Bool, Pass::Value)?;
                    let mut b = f.body();
                    let t = b.let_val("t_mut", t_in.get())?;
                    let it = b.let_val("it_mut", it_in.get())?;
                    b.switch(k.get(), |sw| {
                        emit_arms(sw, part.clone(), &s, &t, &it, &mark, Role::BuildValue, held)?;
                        sw.default(|b| {
                            b.ret(StagedVal::tuple(vec![
                                stopped(warpspec_abi::FAULT_OVERFLOW),
                                t.get(),
                                it.get(),
                            ]))
                        })
                    })
                })
            })?;
        }
        if parts.len() > 1 {
            out.func(walk.as_str(), ret_ty.clone(), false, |f| {
                let s = f.param("s", words_ty(words), Pass::Value)?;
                let t = f.param("t", words_ty(words), Pass::Value)?;
                let k = f.param("k", U32, Pass::Value)?;
                let it = f.param("it", words_ty(1), Pass::Value)?;
                let mark = f.param("mark", Ty::Bool, Pass::Value)?;
                let mut b = f.body();
                b.switch(k.get(), |sw| {
                    for (g, part) in parts.iter().enumerate() {
                        let arms: Vec<_> = part.clone().map(|i| i as i128).collect();
                        let cname = chunk(g);
                        let (s, t, k, it, mark) =
                            (s.clone(), t.clone(), k.clone(), it.clone(), mark.clone());
                        sw.arm(&arms, |b| {
                            let res = b.call(
                                &cname,
                                vec![
                                    StagedArg::local_ref(&s),
                                    StagedArg::local_ref(&t),
                                    StagedArg::value(k.get()),
                                    StagedArg::local_ref(&it),
                                    StagedArg::value(mark.get()),
                                ],
                            )?;
                            b.ret(res)
                        })?;
                    }
                    sw.default(|b| {
                        b.ret(StagedVal::tuple(vec![
                            stopped(warpspec_abi::FAULT_OVERFLOW),
                            t.get(),
                            it.get(),
                        ]))
                    })
                })
            })?;
        }
    } else {
        carry(|held| {
            out.func(walk.as_str(), u64s, false, |f| {
                let s = f.param("s", words_ty(words), Pass::Ref)?;
                let t = f.param("t", words_ty(words), Pass::RefMut)?;
                let k = f.param("k", U32, Pass::Value)?;
                let it = f.param("it", words_ty(1), Pass::RefMut)?;
                let mark = f.param("mark", Ty::Bool, Pass::Value)?;
                f.body().switch(k.get(), |sw| {
                    emit_arms(sw, 0..slots.len(), &s, &t, &it, &mark, Role::Build, held)?;
                    sw.default(|b| b.ret(stopped(warpspec_abi::FAULT_OVERFLOW)))
                })
            })
        })?;
    }
    let answers = [(build, 0, true), ("fault", FAULT_SHIFT, false)];
    for (name, shift, mark_site) in answers {
        out.func(name, U32, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let t = f.param("t", words_ty(words), Pass::RefMut)?;
            let k = f.param("k", U32, Pass::Value)?;
            let it = f.param("it", words_ty(1), Pass::RefMut)?;
            let mut b = f.body();
            let args = vec![
                StagedArg::local_ref(&s),
                StagedArg::local_ref(&t),
                StagedArg::value(k.get()),
                StagedArg::local_ref(&it),
                StagedArg::value(StagedVal::bool(mark_site)),
            ];
            let ended = b.call(&walk, args)?;
            if by_value {
                let res = b.let_val("walk_res", ended)?;
                b.assign_local(&t, res.get().field(1)?)?;
                b.assign_local(&it, res.get().field(2)?)?;
                b.ret(
                    res.get()
                        .field(0)?
                        .shift_right(StagedVal::u64(shift))?
                        .cast(Int::U32)?,
                )
            } else {
                b.ret(ended.shift_right(StagedVal::u64(shift))?.cast(Int::U32)?)
            }
        })?;
    }
    Ok(())
}

fn invariants_fn(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    program: &CoreProgram,
    words: u64,
) -> LR<()> {
    let mut checks = Vec::with_capacity(program.invariants.len());
    for (i, inv) in program.invariants.iter().enumerate() {
        let Some(code) = u32::try_from(i + 1).ok().filter(|c| {
            c & (warpspec_abi::INV_EVAL_ERROR
                | warpspec_abi::INV_OVERFLOW
                | warpspec_abi::INV_TRAP_MASK
                | warpspec_abi::PRUNED_PROPERTY
                | warpspec_abi::PRUNED_TRUNCATED)
                == 0
        }) else {
            return l.no("more invariants than an invariant code holds");
        };
        let name = warpspec_lir::build::invariant_entry(i + 1);
        if l.codecs.pass() == Pass::Value {
            let body = format!("invariant_body_{}", i + 1);
            carry(|held| {
                out.func(&body, U32, false, |f| {
                    let s = f.param("s", words_ty(words), Pass::Value)?;
                    let mut b = f.body();
                    held.hold(Ctx::check(l, s, None, &mut b, &inv.body, code))?;
                    b.ret(StagedVal::u32(0))
                })
            })?;
            out.func(&name, U32, false, |f| {
                let s = f.param("s", words_ty(words), Pass::Ref)?;
                let mut b = f.body();
                let result = b.call(&body, vec![StagedArg::local_ref(&s)])?;
                b.ret(result)
            })?;
        } else {
            carry(|held| {
                out.func(&name, U32, false, |f| {
                    let s = f.param("s", words_ty(words), Pass::Ref)?;
                    let mut b = f.body();
                    held.hold(Ctx::check(l, s, None, &mut b, &inv.body, code))?;
                    b.ret(StagedVal::u32(0))
                })
            })?;
        }
        checks.push((code, name));
    }
    out.func("invariants_hold", U32, false, |f| {
        let s = f.param("s", words_ty(words), Pass::Ref)?;
        let mut b = f.body();
        for (_, name) in &checks {
            let result = b.call(name, vec![StagedArg::local_ref(&s)])?;
            let result = b.let_val("result", result)?;
            b.guard(result.get().eq(StagedVal::u32(0))?, |b| b.ret(result.get()))?;
        }
        b.ret(StagedVal::u32(0))
    })?;
    out.func("invariant_failed", U32, false, |f| {
        let s = f.param("s", words_ty(words), Pass::Ref)?;
        let k = f.param("k", U32, Pass::Value)?;
        let mut b = f.body();
        for (code, name) in &checks {
            b.if_then(k.get().eq(StagedVal::u32(*code))?, |b| {
                let result = b.call(name, vec![StagedArg::local_ref(&s)])?;
                b.ret(result)
            })?;
        }
        b.ret(StagedVal::u32(0))
    })?;
    Ok(())
}

/// `successors`: every slot walked once in order, each event calling the sink; every stop
/// returns the successors counted so far, so no later slot runs
fn successors_fn(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    slots: &[ExecutableSlot<'_>],
    words: u64,
    pruned: Option<EdgeChecks>,
    runtime: bool,
    batch: Batch,
) -> LR<()> {
    const CHUNK: usize = 8;
    let storage = batch.search_storage();
    let begin = |b: &mut BlockBuilder<'_, '_>| -> BuildResult<Option<Meter>> {
        if runtime {
            b.host_stmt(HostFn::ExpandBegin, vec![])?;
        }
        storage.map(|s| Meter::new(b, s)).transpose()
    };
    let chunked = l.codecs.pass() == Pass::Value && slots.len() > CHUNK;
    if chunked {
        let mut fields = vec![U32, Ty::Bool];
        if storage.is_some() {
            fields.push(Ty::Int(Int::U64));
        }
        let ret_ty = Ty::Tuple(fields);
        for (g, chunk) in slots.chunks(CHUNK).enumerate() {
            let cname = format!("successors_chunk_{g}");
            carry(|held| {
                out.func(&cname, ret_ty.clone(), true, |f| {
                    let s = f.param("s", words_ty(words), Pass::Value)?;
                    let count_in = f.param("count_in", U32, Pass::Value)?;
                    let meter = storage
                        .map(|storage| {
                            f.param_typed("retained", Pass::Value)
                                .map(|used| Meter::resume(storage, used))
                        })
                        .transpose()?;
                    let mut b = f.body();
                    let count = b.let_typed("count", TypedVal::<u32>::from_val(count_in.get())?)?;
                    let sink = SinkWalk {
                        count,
                        pruned,
                        chunked: true,
                    };
                    for slot in chunk {
                        let s = s.clone();
                        b.block(|b| {
                            let t = b.let_val("t", s.get())?;
                            let mut cx = Ctx::search(l, s, t, sink.clone());
                            cx.meter = meter.clone();
                            held.hold(cx.slot(b, &slot.prefix, &slot.body))
                        })?;
                    }
                    b.ret(sink.chunk_result(false, meter.as_ref()))
                })
            })?;
        }
        return Ok(out.func("successors", U32, true, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let meter = begin(&mut b)?;
            let count = b.let_val("count", StagedVal::u32(0))?;
            let chunks = slots.len().div_ceil(CHUNK);
            for g in 0..chunks {
                let cname = format!("successors_chunk_{g}");
                let mut args = vec![StagedArg::local_ref(&s), StagedArg::value(count.get())];
                if let Some(meter) = &meter {
                    args.push(StagedArg::value(meter.used.get()));
                }
                let res = b.let_val("chunk", b.call(&cname, args)?)?;
                b.assign_local(&count, res.get().field(0)?)?;
                b.if_then(res.get().field(1)?, |b| b.ret(count.get()))?;
                if let Some(meter) = &meter {
                    b.assign_typed(&meter.used, TypedVal::from_val(res.get().field(2)?)?)?;
                }
            }
            b.ret(count.get())
        })?);
    }
    carry(|held| {
        out.func("successors", U32, true, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let count = b.let_typed("count", TypedVal::lit(0u32))?;
            let meter = begin(&mut b)?;
            for slot in slots {
                let s = s.clone();
                let count = count.clone();
                b.block(|b| {
                    let t = b.let_val("t", s.get())?;
                    let sink = SinkWalk {
                        count,
                        pruned,
                        chunked: false,
                    };
                    let mut cx = Ctx::search(l, s, t, sink);
                    cx.meter = meter.clone();
                    held.hold(cx.slot(b, &slot.prefix, &slot.body))
                })?;
            }
            b.ret(count.get())
        })
    })
}

/// The two fingerprint mixers the CPU model uses, over the packed state or its VIEW key,
/// each of the state's least image where the cfg has a SYMMETRY
fn fingerprints(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    words: u64,
    layout: &LayoutPlan,
) -> LR<()> {
    let (n, bits) = match (&l.view, &layout.view) {
        (Some(_), Some(schema)) => (schema.state_words, schema.total_bits.bits()),
        _ => (words, layout.schema.total_bits.bits()),
    };
    let one = n == 1 && bits < 64;
    for (name, high) in [("fingerprint", false), ("fingerprint_hi", true)] {
        carry(|held| {
            out.func(name, Ty::Int(Int::U64), false, |f| {
                let s = f.param("s", words_ty(words), Pass::Ref)?;
                let mut b = f.body();
                let s = l.keyed(&mut b, s)?;
                if !high && l.view.is_some() {
                    let mut cx = Ctx::new(l, Role::Fingerprint, s, None, None);
                    held.hold(cx.view_hash(&mut b))?;
                    return Ok(());
                }
                let key = if l.view.is_some() {
                    let key = b.let_val("key", StagedVal::fill(StagedVal::u64(0), n))?;
                    let mut cx = Ctx::new(l, Role::Fingerprint, s, None, None);
                    held.hold(cx.view_key(&mut b, &key))?;
                    key
                } else {
                    s
                };
                let (seed, steps, last) = if high {
                    (
                        0x6a09_e667_f3bc_c909u64,
                        [
                            (33u32, 0xff51_afd7_ed55_8ccdu64),
                            (33, 0xc4ce_b9fe_1a85_ec53),
                        ],
                        33u32,
                    )
                } else {
                    (
                        if one {
                            0x9e37_79b9_7f4a_7c15
                        } else {
                            0x243f_6a88_85a3_08d3
                        },
                        view::STEPS,
                        31,
                    )
                };
                let h = b.let_val("hash", StagedVal::u64(seed))?;
                for i in 0..n {
                    mix(
                        &mut b,
                        &h,
                        key.get().index(StagedVal::u64(i))?,
                        &steps,
                        last,
                    )?;
                }
                if high || !one {
                    b.if_then(h.get().eq(StagedVal::u64(0))?, |b| b.ret(StagedVal::u64(1)))?;
                }
                b.ret(h.get())
            })
        })?;
    }
    Ok(())
}

fn mix(
    b: &mut BlockBuilder<'_, '_>,
    h: &StagedLocal,
    word: StagedVal,
    steps: &[(u32, u64); 2],
    last: u32,
) -> BuildResult<()> {
    b.assign_local(h, h.get().bit_xor(word)?)?;
    for (shift, factor) in steps {
        let x = h
            .get()
            .bit_xor(h.get().shift_right(StagedVal::u32(*shift))?)?;
        b.assign_local(h, x.wrapping_mul(StagedVal::u64(*factor))?)?;
    }
    b.assign_local(
        h,
        h.get()
            .bit_xor(h.get().shift_right(StagedVal::u32(last))?)?,
    )
}

/// What the program does with the checker's runtime: Init's effects `rt_start` does again,
/// each at its place in Init's order, and how the search must run
struct RuntimePlan {
    start: Vec<(InitEffect, StartEffect)>,
    one_worker: bool,
    prints: bool,
    recovery: RecoveryEffects,
}

/// One effect `rt_start` does
enum StartEffect {
    Set(i64, i64),
    Print(Vec<String>),
}

/// The runtime the program calls, or none when it calls none. `through` holds the last
/// number of each slot's effects, as Core numbered them across the slots
fn runtime_plan(
    program: &CoreProgram,
    input: &CompilerInput<'_>,
    init: &init::InitStates,
    through: &[u64],
) -> Result<Option<RuntimePlan>, DeclineReason> {
    if !needs_runtime(program) {
        return Ok(None);
    }
    let int = |v: &CanonValue| match v.node() {
        Node::Int(i) => Some(i64::from(i)),
        Node::Bool(_)
        | Node::Str(_)
        | Node::Model(_)
        | Node::Set(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => None,
    };
    let index = |k: &StartupRegister| match k {
        StartupRegister::Index(i) => Some(*i),
        StartupRegister::Named(_) => None,
    };
    // the search starts from the registers startup left; one holding no integer is never
    // read as the search runs (the specializer declines that read), so it is left out
    let mut start: Vec<(InitEffect, StartEffect)> = input
        .startup
        .registers
        .iter()
        .filter_map(|(k, v)| {
            let v = v.as_ref().ok().and_then(int)?;
            Some((InitEffect::Own(0), StartEffect::Set(index(k)?, v)))
        })
        .collect();
    let seeds = start.len();
    for (at, e) in &init.start {
        start.push((
            *at,
            match e {
                InitAction::WriteRegister { key: k, value: v } => match (index(k), int(v)) {
                    (Some(i), Some(v)) => StartEffect::Set(i, v),
                    (Some(_) | None, Some(_) | None) => {
                        return Err(DeclineReason::UnsupportedEffect {
                            op: None,
                            why: "an Init that sets a register to no integer, which the run \
                                  replays"
                                .into(),
                        });
                    }
                },
                InitAction::Print { label, value } => StartEffect::Print(vec![
                    to_tlc_string(&Reader, label),
                    to_tlc_string(&Reader, value),
                ]),
                InitAction::PrintT { value } => {
                    StartEffect::Print(vec![to_tlc_string(&Reader, value)])
                }
            },
        ));
    }
    // Init finishes before workers start, and a search that only reads sees the registers it
    // left, so only search writes serialize the workers; `prints` is the search's alone, as
    // `rt_start` replays Init's before the workers start and the host reads those from it
    let mut search_writes = false;
    let mut prints = false;
    each_search_stmt(program, &mut |s| {
        if let Stmt::Effect { effect, .. } = s {
            match effect {
                Effect::WriteRegister { .. } => search_writes = true,
                Effect::Print { .. } | Effect::PrintT { .. } => prints = true,
            }
        }
    });
    let last = through.last().copied().unwrap_or(0);
    let through = if last == 0 {
        Vec::new()
    } else {
        through
            .iter()
            .map(|&cut| {
                // recovering a trace through the last numbered effect does every one
                if cut == last {
                    Ok(warpspec_abi::trace_recovery::ALL_NUMBERED_EFFECTS)
                } else {
                    u32::try_from(cut).map_err(|_| unsupported("too many effects in Next"))
                }
            })
            .collect::<Result<_, _>>()?
    };
    Ok(Some(RuntimePlan {
        start,
        one_worker: search_writes,
        prints,
        recovery: RecoveryEffects {
            seeds,
            // the specializer declines an Init that reads a register when the run replays it
            init_reads: false,
            through,
        },
    }))
}

/// `rt_start`: Init's effects in Init's order, each numbered by its place there
fn rt_start(out: &mut ModuleBuilder, plan: &RuntimePlan) -> BuildResult<()> {
    out.func("rt_start", Ty::Int(Int::U64), false, |f| {
        let mut b = f.body();
        let on = || StagedVal::bool(true);
        for (at, e) in &plan.start {
            match e {
                StartEffect::Set(i, v) => b.host_stmt(
                    HostFn::RegSet,
                    vec![
                        on(),
                        StagedVal::u64(at.number()),
                        StagedVal::i64(*i),
                        StagedVal::i64(*v),
                    ],
                )?,
                StartEffect::Print(parts) => {
                    let tok = b.let_val(
                        "tok",
                        StagedVal::host(HostFn::PrBegin, vec![on(), StagedVal::u64(at.number())])?,
                    )?;
                    for (k, part) in parts.iter().enumerate() {
                        if k > 0 {
                            b.assign_local(
                                &tok,
                                StagedVal::host(HostFn::PrNext, vec![tok.get(), on()])?,
                            )?;
                        }
                        write_text(&mut b, &tok, part)?;
                    }
                    b.host_stmt(HostFn::PrEnd, vec![tok.get(), on()])?;
                }
            }
        }
        b.ret(StagedVal::u64(0))
    })?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    use crate::pipeline::control::{PollState, Unbounded};
    use crate::pipeline::types::{CompileRequest, CompileTarget, EffectGrant};
    use crate::pipeline::{analysis, core_ir, schema, specialize};

    fn with_core(name: &str, tla: &str, test: impl FnOnce(&VerifiedCore<'_, '_>, Polling<'_>)) {
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        with_config(name, tla, cfg, test);
    }

    fn with_config(
        name: &str,
        tla: &str,
        cfg: &str,
        test: impl FnOnce(&VerifiedCore<'_, '_>, Polling<'_>),
    ) {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join(format!("{name}.tla"));
        let config = dir.path().join(format!("{name}.cfg"));
        fs::write(&spec, tla).unwrap();
        fs::write(&config, cfg).unwrap();
        let snapshot = startup(
            &spec,
            &config,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| match outcome {
                StartupOutcome::Ready(ready) => Ok(ready.snapshot().unwrap().clone()),
                StartupOutcome::Settled(_) => panic!("unexpected settled startup"),
            },
        )
        .unwrap();
        let input = snapshot
            .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                EffectGrant::Denied,
            )))
            .unwrap();
        let state = PollState::default();
        let control = Polling::new(&Unbounded, &state);
        let facts = analysis::analyze_under(&input, Default::default(), control).unwrap();
        let layout = std::rc::Rc::new(schema::infer_schema(facts).unwrap());
        let specialized =
            specialize::unrolled(layout, control, [0], Ok, |_| true, |_, _| false).unwrap();
        let core = core_ir::verify_core(specialized).unwrap();
        test(&core, control);
    }

    #[test]
    fn shared_comparison_reads_only_the_successor() {
        use warpspec_cranelift::{CompiledModel, LiveModel, StateBuf};
        use warpspec_lir::ir::Liveness;

        let tla = r"---- MODULE SharedEdge ----
EXTENDS Naturals
VARIABLES x, s
vars == <<x, s>>
Init == x = 0 /\ s = {}
Next == x' = 1 - x /\ s' = IF x = 0 THEN {1} ELSE {}
Calm == \A i \in 1..3 : s' = {} \/ i \in s'
A == [][x = 0 => Calm]_vars
B == [][x = 1 => Calm]_vars
====";
        let cfg = "INIT Init\nNEXT Next\nPROPERTIES A B\n";
        with_config("SharedEdge", tla, cfg, |core, control| {
            let (mut m, _, _) = optimized(core, Repeats::Called, control).unwrap();
            assert!(m.funcs.iter().any(|f| {
                f.name.starts_with("part_")
                    && matches!(f.params.as_slice(), [first, ..] if f.locals[first.local.0 as usize].name == "t")
            }));
            let module = verify(m.clone()).unwrap();
            let model = CompiledModel::compile(&module).unwrap();
            let live = LiveModel::compile(&module).unwrap().unwrap();
            let s = &module.meta.init;
            let mut out = StateBuf::new(model.words());
            assert_eq!(model.successors(s, &mut out), 1);
            let t = out.states().next().unwrap();

            let Liveness::Lowered(atoms) = std::mem::take(&mut m.live) else {
                panic!("missing action properties");
            };
            assert_eq!(atoms.step_atoms, 2);
            m.funcs.extend(atoms.funcs);
            let lir = Interp::new(&m).unwrap();
            let words = |s: &[u64]| {
                Value::Array(s.iter().map(|&w| Value::int(Int::U64, w.into())).collect())
            };
            for (from, to, want) in [(s.as_slice(), t, 0b10), (t, s.as_slice(), 0b11)] {
                let mut bits = [0];
                assert_eq!(live.live_step(from, to, true, &mut bits), 0);
                assert_eq!(bits, [want]);
                let mut args = [words(from), words(to), Value::Bool(true), words(&[0])];
                assert_eq!(
                    lir.call("live_step", &mut args, None).unwrap().bits(),
                    Some(0)
                );
                assert_eq!(args[3], words(&[want]));
            }
        });
    }

    #[test]
    fn guard_factors_share_argument_reads_across_members() {
        use warpspec_cranelift::{CompiledModel, StateBuf};

        // the first member forces d, so the other thirty each have one path
        let tla = r"---- MODULE FoldFirst ----
EXTENDS Naturals, TLC
VARIABLE x
P(d) == (\A i \in 1..31 : IF i = 1 THEN d = TRUE ELSE d) /\ x' = 1
Init == x = 0
Next == x = 0 /\ P(TRUE \/ TRUE)
====";
        with_core("FoldFirst", tla, |core, control| {
            let (m, _, _) = optimized(core, Repeats::InPlace, control).unwrap();
            let module = verify(m).unwrap();
            let jit = CompiledModel::compile(&module).unwrap();
            let mut out = StateBuf::new(jit.words());
            assert_eq!(jit.successors(&module.meta.init, &mut out), 1);
            assert_eq!(out.states().len(), 1);
            assert_eq!(out.overflow_count(), 0);
        });
    }

    #[test]
    fn a_chunk_reserves_packed_copies_after_the_previous_chunk() {
        use warpspec_cranelift::{CompiledModel, StateBuf};

        // the ninth slot alone fits exactly. The first eight emissions must
        // make its reservation fail before it materializes any of its copies
        let tla = r"---- MODULE ChunkBudget ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step(v) == x = 0 /\ \E i \in 1..(1+x) : x' = v
Next ==
    \/ Step(1)
    \/ Step(2)
    \/ Step(3)
    \/ Step(4)
    \/ Step(5)
    \/ Step(6)
    \/ Step(7)
    \/ Step(8)
    \/ /\ x = 0
       /\ \E a \in 1..256 : TRUE
       /\ \E b \in 1..256 : TRUE
       /\ \E c \in 1..256 : TRUE
       /\ x' = 9
====";
        with_core("ChunkBudget", tla, |core, control| {
            let (m, _, _) = optimized(core, Repeats::Called, control).unwrap();
            assert_eq!(m.meta.tlc_action_ids.len(), 9);
            assert!(m.funcs.iter().any(|f| f.name == "successors_chunk_1"));
            let module = verify(m).unwrap();
            let jit = CompiledModel::compile(&module).unwrap();
            let mut out = StateBuf::new(jit.words());
            assert_eq!(jit.successors(&module.meta.init, &mut out), 8);
            assert_eq!(out.states().len(), 8);
            assert_eq!(out.overflow_count(), 1);
        });
    }

    #[test]
    fn a_walk_split_across_functions_measures_and_builds_every_slot() {
        let steps: Vec<_> = (1..=20).map(|v| format!("Step({v})")).collect();
        let wide = r"/\ \E a \in 1..256 : TRUE /\ \E b \in 1..256 : TRUE /\ \E c \in 1..256 : TRUE";
        for (last, fits) in [("", true), (wide, false)] {
            let tla = format!(
                r"---- MODULE SplitWalk ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step(v) == x < v /\ \E i \in 1..(1 + x) : x' = v
Next == {} \/ (x = 0 {last} /\ x' = 21)
====",
                steps.join(r" \/ ")
            );
            with_core("SplitWalk", &tla, |core, control| {
                let (m, _, _) = optimized(core, Repeats::Called, control).unwrap();
                for name in ["batch_fits_10", "build_chunk_10"] {
                    assert!(m.funcs.iter().any(|f| f.name == name), "{name}");
                }
                let interp = Interp::new(&m).unwrap();
                let word = |n: u64| Value::int(Int::U64, n.into());
                let state = Value::Array(m.meta.init.iter().copied().map(word).collect());
                let room = interp
                    .call("batch_fits", &mut [state.clone()], None)
                    .unwrap();
                assert_eq!(room.bits(), Some(fits.into()));
                for slot in 0..20 {
                    let mut args = [
                        state.clone(),
                        state.clone(),
                        Value::int(Int::U32, slot),
                        Value::Array(vec![word(0)]),
                    ];
                    let built = interp.call("build", &mut args, None).unwrap();
                    assert_eq!(built.bits(), Some(walk::one(warpspec_abi::BUILT).into()));
                    assert_eq!(args[1], Value::Array(vec![word(slot as u64 + 1)]));
                    let end = interp.call("build", &mut args, None).unwrap();
                    // a row past the storage stops the replay before it restarts
                    let row_ends = match fits {
                        true => warpspec_abi::DISABLED,
                        false => walk::one(warpspec_abi::OVERFLOW),
                    };
                    assert_eq!(end.bits(), Some(row_ends.into()), "{slot}");
                }
            });
        }
    }

    #[test]
    fn product_axes_reject_gaps_across_the_integer_range() {
        use walk::dense_axis;

        assert_eq!(dense_axis(&[0, i64::MAX]), None);
        assert_eq!(dense_axis(&[-i64::MAX, i64::MAX]), None);
        assert_eq!(dense_axis(&[i64::MIN, i64::MAX]), None);
        assert_eq!(
            dense_axis(&[i64::MAX - 1, i64::MAX]),
            Some((i64::MAX - 1, i64::MAX))
        );
    }

    #[test]
    fn integer_product_ordinals_follow_the_search_order() {
        use warpspec_cranelift::{CompiledModel, StateBuf};

        let tla = r"---- MODULE IndexedRow ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 1 /\ \E i \in (-1)..(1 + x), j \in 1..3 : x' = (i+2) + 3*(j-1)
====";
        with_core("IndexedRow", tla, |core, control| {
            let (m, _, _) = optimized(core, Repeats::InPlace, control).unwrap();
            let module = verify(m).unwrap();
            let jit = CompiledModel::compile(&module).unwrap();
            let mut out = StateBuf::new(jit.words());
            assert_eq!(jit.successors(&module.meta.init, &mut out), 9);
            let interp = Interp::new(&module).unwrap();
            let word = |n: u64| Value::int(Int::U64, n.into());
            let state = Value::Array(module.meta.init.iter().copied().map(word).collect());
            let mut args = [
                state.clone(),
                state,
                Value::int(Int::U32, 0),
                Value::Array(vec![word(0)]),
            ];
            for (i, expected) in out.states().enumerate() {
                let result = interp.call("build", &mut args, None).unwrap();
                assert_eq!(result.bits(), Some(walk::one(warpspec_abi::BUILT).into()));
                assert_eq!(
                    args[1],
                    Value::Array(expected.iter().copied().map(word).collect())
                );
                assert_eq!(args[3], Value::Array(vec![word(i as u64 + 1)]));
            }
            let end = interp.call("build", &mut args, None).unwrap();
            assert_eq!(end.bits(), Some(warpspec_abi::DISABLED.into()));
            assert_eq!(args[3], Value::Array(vec![word(0)]));
        });
    }

    #[test]
    fn ordered_replay_can_measure_an_interned_sequence() {
        let tla = r"---- MODULE MixTiny ----
EXTENDS Naturals, Sequences
VARIABLES x, q
Init == x = 0 /\ q = <<[a |-> 0]>>
Next == x < 2 /\ q' = Append(q, [b |-> IF x = 0 THEN [c |-> 1] ELSE [d |-> 1]])
              /\ \E i \in 1..(3 + x), j \in 1..3 : x' = x + 1
====";
        with_core("MixTiny", tla, |core, control| {
            let (m, _, _) = optimized(core, Repeats::InPlace, control).unwrap();
            let mut arena = arena::ArenaSink::new(m.intern.as_ref().expect("interned records"));
            let interp = Interp::new(&m).unwrap();
            let word = |n: u64| Value::int(Int::U64, n.into());
            let state = Value::Array(m.meta.init.iter().copied().map(word).collect());
            let mut args = [
                state.clone(),
                state,
                Value::int(Int::U32, 0),
                Value::Array(vec![word(1)]),
            ];
            let result = interp.call("build", &mut args, Some(&mut arena)).unwrap();
            assert_eq!(result.bits(), Some(walk::one(warpspec_abi::BUILT).into()));
            assert_eq!(args[3], Value::Array(vec![word(2)]));
            assert!(arena.unanswered().is_none());
        });
    }

    #[test]
    fn called_regions_handle_narrowing_coercion_without_arena() {
        let tla = r#"---- MODULE CalledNarrowing ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLES t, x, c, n
Small(k) == {<<k, 1>>, <<k, 2>>}
Big(k) == {<<k, 1>>, <<k, 2>>, <<k + 1, 1>>, <<k + 1, 2>>}
Pick(flag, sm) == IF flag THEN sm ELSE t
Init == x \in 1..2 /\ t = {<<x>>, <<x, 2>>} /\ c \in BOOLEAN /\ n = 0
Next == LET sm == Small(x) IN
        \/ /\ n = 0 /\ n' = 1
           /\ c' = ~c
           /\ <<x, 2>> \in Pick(c, sm)
           /\ Cardinality(Big(x)) = 4
           /\ UNCHANGED <<t, x>>
        \/ /\ n = 1 /\ n' = 0
           /\ c' = ~c
           /\ <<x, 2>> \in Pick(c, sm)
           /\ UNCHANGED <<t, x>>
        \/ /\ n = 0 /\ n' = 0
           /\ c' = c
           /\ <<x, 2>> \in Pick(c, sm)
           /\ UNCHANGED <<t, x>>
        \/ /\ n = 1 /\ n' = 1
           /\ c' = c
           /\ <<x, 2>> \in Pick(c, sm)
           /\ UNCHANGED <<t, x>>
====
"#;
        with_core("CalledNarrowing", tla, |core, control| {
            let layout = core.layout();
            assert!(
                !layout.plan().schema.uses_intern
                    && !core
                        .program()
                        .temps
                        .iter()
                        .any(crate::pipeline::specialize::sorts::has_dynamic),
                "test must exercise non-arena lowering: uses_intern={} vars={:?} dyn_temps={:?}",
                layout.plan().schema.uses_intern,
                layout
                    .plan()
                    .schema
                    .vars
                    .iter()
                    .map(|v| (&v.name, &v.sort, &v.repr))
                    .collect::<Vec<_>>(),
                core.program()
                    .temps
                    .iter()
                    .enumerate()
                    .filter(|(_, s)| crate::pipeline::specialize::sorts::has_dynamic(s))
                    .collect::<Vec<_>>(),
            );
            let (module, _decoder, _weight) = optimized(core, Repeats::Called, control)
                .expect("Repeats::Called must lower narrowing coercion without internal defect");
            assert!(module.intern.is_none(), "expected no intern arena");
            let outlined = module.funcs.iter().any(|f| {
                f.name.contains("part_")
                    && matches!(&f.ret, Ty::Tuple(ts) if matches!(ts.first(), Some(Ty::Int(Int::U32))))
            });
            assert!(
                outlined,
                "expected Repeats::Called to outline a stopping shared region function; funcs: {:?}",
                module
                    .funcs
                    .iter()
                    .map(|f| (&f.name, &f.ret))
                    .collect::<Vec<_>>()
            );
        });
    }
}
