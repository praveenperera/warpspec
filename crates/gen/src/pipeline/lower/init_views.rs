//! The VIEW keys and pruned checks of the initial states, run on the module at compile time

use warpspec_lir::budget::NodeBudget;
use warpspec_lir::build::{ModuleBuilder, StagedVal};
use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::{Int, Pass};
use warpspec_lir::{CheckCoverage, MissingChecks};
use warpspec_sema::startup::CompilerInput;

use super::super::control::{ControlledError, Polling};
use super::super::core_ir::{CoreProgram, End, invariant_needs_runtime};
use super::super::types::{DeclineReason, DeclineRule, LayoutPlan};
use super::entry::invariants_fn;
use super::rep::Universes;
use super::state::Field;
use super::stop::{LR, LowerError, Stop, bug, carry};
use super::walk::{Ctx, Lowering, PRUNED_PROPERTIES, Role, ViewKey, ViewShape};
use super::{U32, arena, check_arena_sink, init, intern_spec, live, symmetry, words_ty};

/// These modules answer one question at compile time and are never a runner's, so no verdict may
/// come from them
const SCRATCH: CheckCoverage = CheckCoverage::Incomplete(MissingChecks::ConfiguredAndPruned);

/// The VIEW's key: the value of the program's VIEW in the one packed field the layout's view
/// schema gives it, or none without a VIEW
pub(in crate::pipeline) fn view_key<'m>(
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
            _ => Err(DeclineRule::IncompatibleRegisterForm
                .with_detail("a VIEW the program and the layout do not both give")
                .into()),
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
    let (field, rep) = Field::loaded(v, None, schema.state_words, u, control)?;
    let alternatives = if schema.uses_intern {
        match view_values {
            Some(values) if !values.is_empty() && !input.request.target().is_gpu() => Some(values),
            // no state has a key to hold
            _ if matches!(body.end, End::Raise(_)) => None,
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
pub(in crate::pipeline) fn initial_views(
    budget: &mut NodeBudget,
    l: &Lowering<'_>,
    init: &mut init::InitStates,
    words: u64,
) -> Result<(), ControlledError> {
    let mut out = ModuleBuilder::with_budget(*budget, SCRATCH);
    l.declare(&mut out)?;
    if let (Some(group), Some(mode)) = (l.symmetry, l.symmetry_mode) {
        symmetry::canon(&mut out, l, group, mode, words)?;
    }
    carry(|k| {
        out.func("view_fault", U32, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let s = l.keyed(&mut b, s)?;
            let mut cx = Ctx::new(l, Role::InitialView, s, None);
            k.hold(cx.view_fault(&mut b))?;
            b.ret(StagedVal::u32(0))
        })
    })?;
    *budget = out.budget();
    let m = out.finish().map_err(Stop::from)?;
    let it = Interp::new(&m).map_err(|e| ran("the VIEW check", e))?;
    let mut sink = intern_spec(l)?.map(|spec| arena::ArenaSink::new(&spec));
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
                    return Err(DeclineRule::InitViewTrap.with_detail(why).into());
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
pub(in crate::pipeline) fn packed(s: &[u64]) -> Value {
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
pub(in crate::pipeline) enum PrunedChecks {
    /// No check, or no state pruned
    None,
    /// Left out of a probe, which reports no verdict
    Dropped,
    /// Kept, as a verdict needs them, with each pruned initial state that fails an invariant
    Kept { init: Vec<FailingInit> },
}

/// A pruned initial state that fails an invariant or an initial-state PROPERTY
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::pipeline) struct FailingInit {
    /// Its place in Init's order
    pub(super) at: u32,
    /// The code of the check it fails
    pub(super) code: u32,
    /// Its position among `InitStates::pruned`
    pub(super) pruned: usize,
}

/// Each initial state the CONSTRAINT prunes that fails an invariant or an initial-state
/// PROPERTY, which TLC still checks there in that order, evaluated on the LIR interpreter
/// through the same lowering the search runs. A pruned state the layout cannot hold is declined
pub(in crate::pipeline) fn initial_pruned(
    budget: &mut NodeBudget,
    l: &Lowering<'_>,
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
    let mut out = ModuleBuilder::with_budget(*budget, SCRATCH);
    l.declare(&mut out)?;
    invariants_fn(&mut out, l, program, words)?;
    let properties = program.live.iter().flat_map(|l| l.init_properties());
    live::pruned_properties(&mut out, l, properties, false, words)?;
    *budget = out.budget();
    let m = out.finish().map_err(Stop::from)?;
    let it = Interp::new(&m).map_err(|e| ran("the initial checks", e))?;
    let mut sink = intern_spec(l)?.map(|spec| arena::ArenaSink::new(&spec));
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

/// CPU claims need a concrete row at every ordinal, including passing pruned states
pub(in crate::pipeline) fn initial_evidence(
    meta: &mut warpspec_lir::ir::Meta,
    init: &init::InitStates,
    input: &CompilerInput<'_>,
) -> LR<()> {
    use warpspec_abi::wire::claim::{
        Check, Fault, InitGeneration, InitGenerationStage, UnkeyedInit,
    };
    use warpspec_lir::ir::InitStop;

    let gpu = input.request.target().is_gpu();
    if meta.view || !gpu {
        for p in &init.pruned {
            let state = p
                .words
                .clone()
                .ok_or_else(|| DeclineRule::PrunedInitOutsideLayout.into_reason())?;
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
                    return Err(DeclineRule::InitPartialFault
                        .with_detail(format!(
                            "an Init that stops with an error ({:?} at {}) after {} initial states",
                            f.fault, f.label, f.after
                        ))
                        .into());
                };
                let counted = match f.stage {
                    init::InitStage::Init => 0,
                    init::InitStage::Constraint { .. } | init::InitStage::Fingerprint => 1,
                };
                if u64::from(f.after) + counted != init.generated {
                    return bug("an Init fault out of order");
                }
                let message = format!("Evaluating Init failed: {}", f.label)
                    .try_into()
                    .expect("nonempty diagnostic");
                let generation = |stage| InitGeneration {
                    fault: Fault { site: 0, raised },
                    stage,
                };
                Some(match &f.stage {
                    init::InitStage::Init => InitStop::Generation {
                        fault: generation(InitGenerationStage::Init),
                        message,
                    },
                    init::InitStage::Fingerprint => InitStop::Generation {
                        fault: generation(InitGenerationStage::Fingerprint),
                        message,
                    },
                    init::InitStage::Constraint { index, state } => {
                        let Some(predicate) = input.checks.constraints.get(*index) else {
                            return bug("initial constraint outside the active checks");
                        };
                        let Some(name) = predicate.name else {
                            return Err(DeclineRule::InitPartialFault
                                .with_detail("a raising initial _POSSIBLE tracker")
                                .into());
                        };
                        let which = Check {
                            index: u32::try_from(*index).map_err(|_| {
                                DeclineRule::LoweringCapacityLimit
                                    .with_detail("too many initial constraints")
                            })?,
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
