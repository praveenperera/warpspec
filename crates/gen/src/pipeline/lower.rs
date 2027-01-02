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
mod entry;
mod finish;
pub mod init;
mod init_views;
mod live;
mod mask;
mod parts;
mod regions;
pub(crate) mod rep;
mod runtime;
mod state;
mod stop;
mod symmetry;
mod view;
mod walk;
mod weight;

use std::cell::RefCell;

use entry::{
    batch_fits, fingerprints, initial_fns, invariants_fn, mix, slot_fn, slot_parts, successors_fn,
};
use finish::{Repeats, check_schema, gpu_admitted, optimized, verified};
use init_views::{
    FailingInit, PrunedChecks, initial_evidence, initial_pruned, initial_views, view_key,
};
use runtime::{RuntimePlan, rt_start, runtime_plan};
use warpspec_abi::FaultKind;
use warpspec_lir::budget::NodeBudget;
use warpspec_lir::build::abi::build_outcome;
use warpspec_lir::build::{ModuleBuilder, StagedArg, StagedVal, TypedVal};
use warpspec_lir::ir::{InitReplay, Int, Pass, TrapPlaces, Ty};
use warpspec_lir::{CheckCoverage, MissingChecks, PrunedCodes};
use warpspec_value::canon::Tree;

use self::codec::Codecs;
use self::compare::Compared;
use self::parts::{Parts, Vars};
use self::regions::Regions;
use self::rep::{CompoundKeys, Rep, Universes};
use self::state::{Diagnoses, Field};
use self::stop::{LR, bug};
use self::walk::{Lowering, PrunedChecks as EdgeChecks};
use super::analysis::{temporal_plan, uncompiled_checks};
use super::control::{ControlledError, PollState, Polling, Unbounded};
use super::core_ir::emission::{Batch, ExecutableSlot, Prefix, executable_slots};
use super::core_ir::{VerifiedCore, prunes};
use super::symmetry::{CanonMode, Group};
use super::types::{
    Budget, CompiledArtifact, CompiledPackage, DeclineReason, DeclineRule, GenerationLimit,
    LayoutPlan, ModelPurpose, VarRepr,
};

pub use self::stop::LowerError;
pub(super) use self::weight::Weight;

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
    let (_, made) = chosen(core, control)?;
    packaged(core, made)
}

/// [`lower_under`] with the module it optimized
pub(super) fn lower_both(
    core: &VerifiedCore<'_, '_>,
    control: Polling<'_>,
) -> Result<((CompiledPackage, Raw), Weight), ControlledError> {
    let (repeats, made) = chosen(core, control)?;
    let raw = raw_under(core, repeats, control)?;
    let (package, weight) = packaged(core, made)?;
    Ok(((package, raw), weight))
}

/// The package of an optimized module, once the target and the limits admit it
fn packaged(
    core: &VerifiedCore<'_, '_>,
    (optimized, decoder, weight): finish::Optimized,
) -> Result<(CompiledPackage, Weight), ControlledError> {
    let opts = core.layout().program().options();
    let request = core.layout().input().request;
    let artifact = verified(optimized, request.purpose())?;
    if let Some(limit) = opts.max_code_bytes {
        use warpspec_lir::rust_emit::emit_rust;
        let source = match &artifact {
            CompiledArtifact::Verdict(m) => emit_rust(m),
            CompiledArtifact::Probe(m) => emit_rust(m),
        }
        .map_err(|why| DeclineRule::LoweringCapacityLimit.with_detail(why.to_string()))?;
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
        super::package::CompiledFor {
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

/// The optimized module of `core` with its repeated statements in place, or called where that
/// module is too large and calls make it lighter, and which of the two it is
fn chosen(
    core: &VerifiedCore<'_, '_>,
    control: Polling<'_>,
) -> Result<(Repeats, finish::Optimized), ControlledError> {
    let called = || optimized(core, Repeats::Called, control).map(|made| (Repeats::Called, made));
    match optimized(core, Repeats::InPlace, control) {
        Ok(made) if !made.2.light() => match called() {
            Ok(other) if other.1.2.under(made.2) => Ok(other),
            Ok(_) | Err(ControlledError::Lower(LowerError::Declined(_))) => {
                Ok((Repeats::InPlace, made))
            }
            Err(e) => Err(e),
        },
        Err(ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(_)))) => called(),
        made => made.map(|made| (Repeats::InPlace, made)),
    }
}

/// What lowering reads of a check besides its program: the universes its values range over,
/// each state variable's packed field and register form, and words per state
struct Prepared {
    u: Universes,
    fields: Vec<Field>,
    var_reps: Vec<Rep>,
    words: u64,
    symmetry_mode: Option<CanonMode>,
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
        return Err(DeclineRule::IncompatibleRegisterForm
            .with_detail("a state of no variables")
            .into());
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
        let (field, rep) = Field::loaded(v, Some(v.var), words, &u, control)?;
        fields.push(field);
        var_reps.push(rep);
    }
    let symmetry_mode = match symmetry {
        Some(group) => Some(symmetry::canon_mode(layout, group, &var_reps, &u)?),
        None => None,
    };
    Ok(Prepared {
        u,
        fields,
        var_reps,
        words,
        symmetry_mode,
    })
}

/// The group each initial state is judged by, none where every state of the layout has a key
fn judge<'a>(core: &'a VerifiedCore<'_, '_>, mode: Option<&CanonMode>) -> Option<&'a Group> {
    let symmetry = core.layout().program().symmetry();
    symmetry.filter(|_| mode.is_some_and(CanonMode::judges))
}

/// Init's whole evidence for `core`, in TLC's order: the states it generates, kept and pruned,
/// and whether it ran to its end or stopped with an error after some of them
pub fn init_states(core: &VerifiedCore<'_, '_>) -> Result<init::InitStates, LowerError> {
    let state = PollState::default();
    let control = Polling::new(&Unbounded, &state);
    prepare(core, control)
        .and_then(|p| {
            let words = p.words as usize;
            let judge = judge(core, p.symmetry_mode.as_ref());
            init::states(core.verified(), &p.fields, &p.u, judge, words, control)
        })
        .map_err(ControlledError::unbounded)
}

/// The module [`lower`] optimizes for `core`, before it is optimized, for differential
/// execution of the verified entries
pub fn lower_raw(core: &VerifiedCore<'_, '_>) -> Result<Raw, LowerError> {
    let state = PollState::default();
    let control = Polling::new(&Unbounded, &state);
    chosen(core, control)
        .and_then(|(repeats, _)| raw_under(core, repeats, control))
        .map_err(ControlledError::unbounded)
}

/// A module before it is optimized, and how its states decode
pub type Raw = (CompiledArtifact, warpspec_trace::Layout);

fn raw_under(
    core: &VerifiedCore<'_, '_>,
    repeats: Repeats,
    control: Polling<'_>,
) -> Result<Raw, ControlledError> {
    let mut budget = core.budget;
    build_raw(core, repeats, &mut budget, control)
}

fn build_raw(
    core: &VerifiedCore<'_, '_>,
    repeats: Repeats,
    budget: &mut NodeBudget,
    control: Polling<'_>,
) -> Result<Raw, ControlledError> {
    let input = core.layout().input();
    let request = input.request;
    let layout = core.layout().plan();
    let program = core.program();
    let Prepared {
        mut u,
        fields,
        var_reps,
        words,
        symmetry_mode,
    } = prepare(core, control)?;
    u.compared = Compared::of(program, &var_reps, &u, repeats);
    let judge = judge(core, symmetry_mode.as_ref());
    let mut init = init::states(core.verified(), &fields, &u, judge, words as usize, control)?;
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
    let made = walk::Made::by(program, &fields);
    let keyed = view.as_ref().and_then(|view| view.shape.as_ref());
    let stored = (fields.iter().zip(&var_reps)).chain(keyed.map(|k| (&k.field, &k.rep)));
    let diagnoses = Diagnoses::of(stored, &u)?;
    let l = Lowering {
        u: &u,
        fields: &fields,
        var_reps: &var_reps,
        sites: &program.sites,
        unsited: RefCell::default(),
        misfits: RefCell::default(),
        diagnoses: &diagnoses,
        names: &input.program.vars,
        made: &made,
        tree: &input.startup.tree,
        view,
        symmetry: core.layout().program().symmetry(),
        symmetry_mode: symmetry_mode.as_ref(),
        tested: &tested,
        parts: &parts,
        codecs: &codecs,
        regions: &regions,
        words,
        control,
    };
    if l.view.is_some() {
        initial_views(budget, &l, &mut init, words)?;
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
            init: initial_pruned(budget, &l, program, &init, words)?,
        }
    } else {
        PrunedChecks::Dropped
    };
    // a probe may leave out an active check, which its module records so that no verdict
    // reader takes it; the analysis declined a verdict's compile of such a check already
    let configured = match uncompiled_checks(input) {
        Ok(()) => ConfiguredChecks::Compiled,
        Err(d) => match request.purpose() {
            ModelPurpose::Probe => ConfiguredChecks::LeftOut,
            ModelPurpose::VerdictReady => return Err(d.into()),
        },
    };
    let (mut m, decoder) = module(budget, &l, core, &init, rt.as_ref(), &pruned, configured)?;
    m.meta.layout = Some(warpspec_lir::ir::LayoutId::for_model(
        &decoder,
        m.intern.as_ref(),
    ));
    m.meta.trap_places = TrapPlaces::of(&m.meta.sites, &l.unsited.take());
    // the one-word fingerprint below is a bijection of the packed state itself
    let plan = core.layout().plan();
    if !m.meta.view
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
    Ok((verified(m, request.purpose())?, decoder))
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

/// Builds the module's interning seed descriptor (including symmetry permutations) once
/// lowering has registered all constant handles
fn intern_spec(l: &Lowering<'_>) -> Result<Option<warpspec_lir::ir::Intern>, DeclineReason> {
    let Some(seed) = &l.u.seed else {
        return Ok(None);
    };
    let mut spec = seed.borrow().descriptor();
    use warpspec_value::canon::{Node, Read, Reader};
    let atom = |v: &warpspec_value::canon::CanonValue| match v.node() {
        Node::Model(m) if Reader.model_type(m).is_none() => Ok(Reader.model_name(m).to_owned()),
        _ => Err(DeclineRule::SymmetryTypedModelIntern.into_reason()),
    };
    // only `canon` permutes a handle, and only where it walks the whole group
    if l.symmetry_mode == Some(&CanonMode::Whole)
        && let Some(whole) = l.symmetry.and_then(Group::whole)
    {
        for moves in whole.moves() {
            let moves = moves.into_iter().map(|(a, b)| Ok((atom(a)?, atom(b)?)));
            spec.perms
                .push(moves.collect::<Result<_, DeclineReason>>()?);
        }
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
        warpspec_intern::Unanswered::Declined(d) => Err(DeclineRule::LoweringCapacityLimit
            .with_detail(format!("{what} hit an arena decline: {d}"))
            .into()),
        warpspec_intern::Unanswered::Stopped(s) => Err(DeclineRule::LoweringCapacityLimit
            .with_detail(format!("{what} hit an arena limit: {s}"))
            .into()),
    }
}

/// Whether every INVARIANT and PROPERTY of the cfg has code
#[derive(Clone, Copy)]
enum ConfiguredChecks {
    Compiled,
    LeftOut,
}

/// Which of the checks TLC makes the module lowered from these holds
fn coverage(pruned: &PrunedChecks, configured: ConfiguredChecks) -> CheckCoverage {
    let lowered = match pruned {
        PrunedChecks::None => Some(warpspec_lir::PrunedChecks::NotNeeded),
        PrunedChecks::Kept { init } => Some(warpspec_lir::PrunedChecks::Lowered(
            PrunedCodes::canonical(init.iter().map(|p| p.code).collect()),
        )),
        PrunedChecks::Dropped => None,
    };
    match (configured, lowered) {
        (ConfiguredChecks::Compiled, Some(pruned)) => CheckCoverage::Complete(pruned),
        (ConfiguredChecks::Compiled, None) => CheckCoverage::Incomplete(MissingChecks::Pruned),
        (ConfiguredChecks::LeftOut, Some(pruned)) => {
            CheckCoverage::Incomplete(MissingChecks::Configured(pruned))
        }
        (ConfiguredChecks::LeftOut, None) => {
            CheckCoverage::Incomplete(MissingChecks::ConfiguredAndPruned)
        }
    }
}

fn module(
    budget: &mut NodeBudget,
    l: &Lowering<'_>,
    core: &VerifiedCore<'_, '_>,
    init: &init::InitStates,
    rt: Option<&RuntimePlan>,
    pruned: &PrunedChecks,
    configured: ConfiguredChecks,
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
    let coverage = coverage(pruned, configured);
    let pruned_checks = coverage.needs_pruned_checks();
    let checking = matches!(pruned, PrunedChecks::Kept { .. });
    let words = layout.schema.state_words;
    let Ok(slots) = u32::try_from(actions.len()) else {
        return l.no(
            DeclineRule::LoweringCapacityLimit,
            "more actions than a slot number holds",
        );
    };
    if slots == 0 {
        return l.no(
            DeclineRule::UnsupportedActionEntry,
            "a program with no action",
        );
    }
    let masks = u64::from(slots.div_ceil(64));
    let mut out = ModuleBuilder::with_budget(*budget, coverage);
    out.set_init(words, init.words.clone(), init.generated)
        .set_check_deadlock(input.config.run.deadlock)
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
                misfit: None,
            })
            .collect();
        if !init.pruned.is_empty() {
            // the places of the kept states, then of the pruned ones that fail a check
            let failing: &[FailingInit] = match pruned {
                PrunedChecks::Kept { init } => init,
                PrunedChecks::None | PrunedChecks::Dropped => &[],
            };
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
            .chain(input.checks.constraints.iter().map(|c| c.asked()))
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
    }
    out.add_abi_model_consts()?;
    l.declare(&mut out)?;
    l.diagnoses.declare(&mut out, l.u)?;
    out.add_u64_const("W", words)?;
    out.add_u64_const("SLOTS", u64::from(slots))?;
    out.add_u64_const("MASK_WORDS", masks)?;
    out.add_u64_const("FAM", 1)?;
    out.add_bool_const("CHECK_DEADLOCK", input.config.run.deadlock)?;
    out.add_bool_const("INV_ONE_CODE", false)?;
    out.add_bool_const("VIEW", input.plan.view.is_some())?;
    out.add_bool_const("HAS_PRUNED_CHECKS", pruned_checks)?;
    if let Some(rt) = rt {
        out.add_bool_const("RT_ONE_WORKER", rt.one_worker)?;
        out.add_bool_const("RT_PRINTS", rt.prints)?;
        rt_start(&mut out, rt)?;
    }

    if let (Some(group), Some(mode)) = (l.symmetry, l.symmetry_mode) {
        symmetry::canon(&mut out, l, group, mode, words)?;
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
    if let Ok(initial) = &program.initial
        && !input.request.target().is_gpu()
    {
        initial_fns(&mut out, l, initial, words)?;
    }
    if let Some(program) = &program.live {
        let schedule = temporal_plan(input).map(|p| p.schedule);
        live::build(&mut out, l, program, schedule, words)?;
    }
    if let Some(spec) = intern_spec(l)? {
        out.set_intern(spec);
    }
    // the functions above number the values that may not fit after Core's own sites
    let sites = &mut out.meta_mut().sites;
    for misfit in l.misfits.take() {
        let Ok(id) = u32::try_from(sites.len()) else {
            return l.no(
                DeclineRule::LoweringCapacityLimit,
                "more checks than a site number counts",
            );
        };
        sites.push(warpspec_lir::ir::FaultSite {
            id,
            fault: FaultKind::EncodingLimit,
            label: misfit.to_string(),
            expr: None,
            misfit: Some(misfit),
        });
    }
    out.add_runner_metadata()?;
    *budget = out.budget();
    Ok((out.finish()?, decoder))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
    use warpspec_lir::interp::{Interp, Value};
    use warpspec_lir::ir::MisfitKind;
    use warpspec_lir::verify;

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

    /// The values a build of `tla` can stop on, each with the variable whose place was too small
    fn misfits(name: &str, tla: &str) -> Vec<(MisfitKind, String, Option<u32>)> {
        let mut found = Vec::new();
        with_core(name, tla, |core, control| {
            let (m, _, _) = optimized(core, Repeats::InPlace, control).unwrap();
            let misfits = m.meta.sites.iter().filter_map(|s| s.misfit.as_ref());
            found.extend(misfits.map(|v| (v.kind, v.at.clone(), v.stored)));
        });
        found
    }

    #[test]
    fn each_limit_of_one_place_is_a_misfit_of_its_own() {
        // a record that does not fit says which of its parts was past which limit
        let found = misfits(
            "ManyLimits",
            r"---- MODULE ManyLimits ----
EXTENDS Integers, Sequences
VARIABLE r
Init == r = [n |-> 0, log |-> <<>>, s |-> {}]
Next == r' = [n |-> r.n + 1, log |-> Append(r.log, r.n), s |-> r.s \cup {r.n * 1000}]
====",
        );
        let stored: Vec<_> = (found.iter())
            .filter(|(_, _, stored)| *stored == Some(0))
            .map(|(kind, at, _)| (*kind, at.as_str()))
            .collect();
        assert_eq!(
            stored,
            [
                (MisfitKind::SeqLen, "Append"),
                // one for the elements of the log and one for the counter
                (MisfitKind::Int, "r"),
                (MisfitKind::Int, "r"),
                (MisfitKind::SetCap, "r"),
                (MisfitKind::Value, "r"),
            ]
        );
    }

    #[test]
    fn a_value_is_named_by_the_one_place_it_goes_to() {
        let named = |name: &str, next: &str| {
            let tla = format!(
                "---- MODULE {name} ----\n\
                 EXTENDS Integers, Sequences\n\
                 VARIABLES p, q\n\
                 Init == p = <<>> /\\ q = <<>>\n\
                 Next == {next}\n\
                 ===="
            );
            misfits(name, &tla)
        };
        // where q's own words have no bits for one more element, no wider store would hold the
        // result either, and the operator is named. One value for two variables names neither
        for (name, next, operator, store) in [
            ("OneHome", r"q' = Append(q, 1) /\ p' = p", "q", &["q"][..]),
            (
                "TwoHomes",
                r"LET x == Append(q, 1) IN q' = x /\ p' = x",
                "Append",
                &["p", "q"],
            ),
            (
                "FullHome",
                r"q' = Append(q, Len(q)) /\ p' = p",
                "Append",
                &["Append"],
            ),
            (
                "Chosen",
                r"q' = (IF Len(q) = 3 THEN Append(q, Len(q)) ELSE Append(q, 0)) /\ p' = p",
                "Append",
                &["Append"],
            ),
            (
                "Mixed",
                r"q' = (IF Len(q) = 3 THEN Append(q, Len(q)) ELSE q \o <<0>>) /\ p' = p",
                "Append",
                &["q"],
            ),
            ("Joined", r"q' = q \o <<Len(q)>> /\ p' = p", r"\o", &[r"\o"]),
        ] {
            let found = named(name, next);
            let long = |stored: bool| {
                (found.iter())
                    .filter(move |(kind, _, at)| {
                        *kind == MisfitKind::SeqLen && at.is_some() == stored
                    })
                    .map(|(_, at, _)| at.as_str())
                    .collect::<Vec<_>>()
            };
            assert_eq!(long(false)[0], operator, "{name}");
            assert_eq!(long(true), store, "{name}");
        }
    }

    #[test]
    fn a_shared_statement_leaves_no_number_for_a_value_that_does_not_fit() {
        let shared = |name: &str, next: &str| {
            format!(
                "---- MODULE {name} ----\n\
                 EXTENDS Naturals, Sequences, SequencesExt\n\
                 VARIABLES n, q\n\
                 Init == n = 0 /\\ q = <<>>\n\
                 Next == \\/ n = 0 /\\ n' = 1 /\\ q' = {next}\n\
                 \x20       \\/ n = 1 /\\ n' = 0 /\\ q' = {next}\n\
                 ===="
            )
        };
        let word = |n: u64| Value::int(Int::U64, n.into());
        // one Append is too small for a function of its own, so its place has a number however
        // repeats are lowered. The function of a fold answers only the code of its stop
        let append = ("SharedAppend", "Append(q, Len(q))");
        let folded = (
            "SharedFold",
            "FoldLeft(LAMBDA a, x : Append(a, x + 1), q, <<1, 2, 3, 4>>)",
        );
        for ((name, next), repeats, named) in [
            (append, Repeats::InPlace, Some(MisfitKind::SeqLen)),
            (append, Repeats::Called, Some(MisfitKind::SeqLen)),
            (folded, Repeats::InPlace, Some(MisfitKind::SeqLen)),
            (folded, Repeats::Called, None),
        ] {
            with_core(name, &shared(name, next), |core, control| {
                let called = matches!(repeats, Repeats::Called);
                let (m, _, _) = optimized(core, repeats, control).unwrap();
                let shared = m.funcs.iter().any(|f| f.name.starts_with("part_"));
                assert_eq!(shared, called && name == folded.0, "{name}");
                let mut arena = m.intern.as_ref().map(arena::ArenaSink::new);
                let interp = Interp::new(&m).unwrap();
                let mut state = Value::Array(m.meta.init.iter().copied().map(word).collect());
                let site = (0..4096u32)
                    .find_map(|step| {
                        let mut args = [
                            state.clone(),
                            state.clone(),
                            Value::int(Int::U32, (step % 2).into()),
                            Value::Array(vec![word(0)]),
                        ];
                        let sink = arena
                            .as_mut()
                            .map(|a| a as &mut dyn warpspec_lir::interp::Sink);
                        let ended = interp.call("build", &mut args, sink).unwrap().bits();
                        if ended == Some(walk::one(warpspec_abi::BUILT).into()) {
                            state = args[1].clone();
                            return None;
                        }
                        assert_eq!(ended, Some(walk::one(warpspec_abi::OVERFLOW).into()));
                        let Value::Array(t) = &args[1] else {
                            panic!("a state is an array");
                        };
                        Some(u64::try_from(t[0].bits().unwrap()).unwrap())
                    })
                    .expect("the sequence outgrows its room");
                let site = warpspec_abi::classify_site(site);
                let found = m.meta.misfit(site).map(|v| v.kind);
                assert_eq!(found, named, "{name} {site:?}");
                // the report lists this one as possible
                assert!(m.meta.sites.iter().any(|s| s.misfit.is_some()));
            });
        }
    }
}
