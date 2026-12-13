//! Counterexample traces found and decoded on a GPU, shared by Metal (`crate::metal`) and
//! CUDA (`crate::cuda`): the trace kernels expand states for `warpspec_trace`'s searches, the
//! layout the generator writes beside the lowered model decodes the states the search keeps,
//! and the interpreter decodes a pruned state a trace ends in from the generated Rust model's
//! decoders, so a trace needs neither rustc nor a CPU rerun

use std::path::Path;

use serde_json::{Value, json};
use warpspec_abi::trace_recovery::{
    self as tr, ExpandedState, RecoveryPhase, StepEvidence, TraceFailure,
};
use warpspec_lir::ir::VisitOp;
use warpspec_lir::meta::{InvFailure, ModelMeta, PrunedFail, Stop as KernelStop};
use warpspec_trace::search::{Error as SearchError, RecoveryCounts};
use warpspec_trace::{
    End, Expand, Failure, InvKind, Layout, Path as TracePath, PrunedEnd, Rendered, Val,
};

use crate::outcome::{
    EvalError, InvariantReplay, KeepCallStack, OverflowSite, PrunedCause, Verdict,
};

/// How a model's states decode for its counterexample trace on the GPU
pub enum TraceLayout {
    /// As wide as the model's states
    Ready(Layout),
    /// Why the GPU cannot decode the states, which costs the trace but not the search
    Unavailable(String),
}

/// How the model's states decode for a counterexample, from the metadata the generator writes
/// beside the lowered model, parsed apart from the rest so a layout the decoder refuses
/// leaves the search on the GPU
#[derive(serde::Deserialize)]
struct Decode {
    layout: Option<Value>,
    /// Why the generator could not describe the layout, in its place
    layout_error: Option<String>,
}

/// Takes the layout out of the generator's metadata `json`, for `words`-word states; an
/// error for metadata that holds both a layout and why there is none, or neither
pub fn take_layout(json: &mut Value, words: usize) -> Result<TraceLayout, String> {
    let (layout, layout_error) = match json.as_object_mut() {
        Some(o) => (o.remove("layout"), o.remove("layout_error")),
        None => (None, None),
    };
    let decode: Decode =
        serde_json::from_value(json!({"layout": layout, "layout_error": layout_error}))
            .map_err(|e| e.to_string())?;
    Ok(match (decode.layout, decode.layout_error) {
        (Some(l), None) => match serde_json::from_value::<Layout>(l) {
            Ok(l) if l.words() == words => TraceLayout::Ready(l),
            Ok(l) => TraceLayout::Unavailable(format!(
                "a {}-word layout for {words}-word states",
                l.words()
            )),
            Err(e) => TraceLayout::Unavailable(e.to_string()),
        },
        (None, Some(e)) => TraceLayout::Unavailable(e),
        (l, _) => {
            let has = if l.is_some() { "both" } else { "neither" };
            return Err(format!("{has} a layout and a layout_error"));
        }
    })
}

/// The failure a trace leads to for the invariant code `code`, as the kernels report it
pub fn invariant(meta: &ModelMeta, code: u32) -> Option<Failure> {
    let (kind, name) = match meta.inv_failure(code)? {
        InvFailure::Violated(n) => (InvKind::Violated, n),
        InvFailure::EvalError(n) => (InvKind::EvalError, n),
        InvFailure::Overflow(n) => (InvKind::Overflow, n),
    };
    Some(Failure::Invariant { code, kind, name })
}

/// The failure a trace leads to for a simulation's `cause`, which only Metal traces on the GPU
#[cfg(all(feature = "metal", target_os = "macos"))]
pub fn of_cause(meta: &ModelMeta, cause: crate::gpu_sim::Cause) -> Result<Failure, NoTrace> {
    Ok(match cause {
        crate::gpu_sim::Cause::Deadlock => Failure::Deadlock,
        crate::gpu_sim::Cause::Invariant(code) => invariant(meta, code)
            .ok_or_else(|| NoTrace::Gpu(format!("no invariant has code {code}")))?,
        crate::gpu_sim::Cause::Overflow => Failure::Overflow,
    })
}

/// The failure a trace leads to for a search's verdict that has one: a failed invariant names
/// its code, as the kernels reported it in `stop`, a deadlock, or an overflow in Next
pub fn failure(meta: &ModelMeta, verdict: &Verdict, stop: &KernelStop) -> Option<Failure> {
    match verdict {
        Verdict::Violated { .. }
        | Verdict::Error(
            EvalError::Invariant { .. }
            | EvalError::InitInvariant(_)
            | EvalError::PrunedInvariant { .. }
            | EvalError::SimInitInvariant(_),
        )
        | Verdict::EncodingLimit(OverflowSite::Invariant(_)) => invariant(meta, stop.inv),
        Verdict::Deadlock => Some(Failure::Deadlock),
        Verdict::EncodingLimit(OverflowSite::Next { .. }) => Some(Failure::Overflow),
        _ => None,
    }
}

/// Failures that require a recovery check even when trace output is disabled
pub fn settled_by_trace(verdict: &Verdict) -> bool {
    matches!(
        verdict,
        Verdict::Deadlock | Verdict::EncodingLimit(OverflowSite::Next { .. })
    ) || invariant_failure(verdict)
}

/// Whether `verdict` is an invariant's error on a successor whose exit TLC's replay of the
/// step decides, in a search, which only the CPU runner's search in TLC's order replays
pub fn replay_unsettled(verdict: &Verdict, simulate: bool) -> bool {
    !simulate
        && matches!(
            verdict,
            Verdict::Error(EvalError::Invariant { replay, .. }) if replay.outcome().is_none()
        )
}

/// Whether `verdict` is a failed invariant, which a trace settles in TLC's order
pub fn invariant_failure(verdict: &Verdict) -> bool {
    matches!(
        verdict,
        Verdict::Violated { .. }
            | Verdict::Error(
                EvalError::Invariant { .. }
                    | EvalError::InitInvariant(_)
                    | EvalError::PrunedInvariant { .. }
            )
            | Verdict::EncodingLimit(OverflowSite::Invariant(_))
    )
}

/// The note for a failed invariant whose GPU trace search, which `why` says stopped, could not
/// settle which failure TLC meets first, so the CPU runner's search in TLC's order does
pub fn settled_on_cpu(why: &str) -> String {
    format!(
        "the GPU trace search could not settle which failed invariant TLC meets first ({why}); the CPU runner settles it"
    )
}

/// A counterexample the GPU's trace search found: rendered, where its path ends, and the
/// failure it ends in, which for an invariant is the first TLC meets
pub struct Traced {
    pub rendered: Rendered,
    pub end: End,
    pub failure: Failure,
    /// Whether the path ends at an initial state, kept or pruned
    pub initial: bool,
}

impl Traced {
    /// `verdict` settled by this trace: an overflow in Next named (`name_overflow`), a failed
    /// invariant replaced by the one TLC meets first where the trace found another, and an
    /// invariant's evaluation error that a successor CONSTRAINT or ACTION_CONSTRAINT prunes
    /// raised told apart, as TLC then fails to fingerprint that successor printing the trace
    pub fn settle(&self, verdict: &mut Verdict) {
        name_overflow(verdict, &self.rendered);
        if let Failure::Invariant { kind, name, .. } = &self.failure
            && invariant_failure(verdict)
            && !names(verdict, *kind, name)
        {
            let name = name.clone();
            *verdict = match kind {
                InvKind::Violated => Verdict::Violated { property: name },
                InvKind::Overflow => Verdict::EncodingLimit(OverflowSite::Invariant(name)),
                InvKind::EvalError if self.initial => {
                    Verdict::Error(EvalError::InitInvariant(name))
                }
                InvKind::EvalError => Verdict::Error(EvalError::Invariant {
                    name,
                    replay: crate::outcome::InvariantReplay::unreplayed(),
                }),
            };
        }
        if let (
            Verdict::Error(EvalError::Invariant { name: n, replay }),
            End::Pruned(PrunedEnd::Successor { .. }),
        ) = (&*verdict, &self.end)
        {
            *verdict = Verdict::Error(EvalError::PrunedInvariant {
                name: n.clone(),
                cause: PrunedCause::Eval,
                keep_call_stack: match replay {
                    InvariantReplay::Skipped => KeepCallStack::Cleared,
                    _ => KeepCallStack::Kept,
                },
            });
        }
    }
}

/// Whether the failed invariant `verdict` is invariant `name` failing as `kind` says
fn names(verdict: &Verdict, kind: InvKind, name: &str) -> bool {
    match (verdict, kind) {
        (Verdict::Violated { property }, InvKind::Violated) => property == name,
        (
            Verdict::Error(
                EvalError::Invariant { name: n, .. }
                | EvalError::InitInvariant(n)
                | EvalError::PrunedInvariant { name: n, .. },
            ),
            InvKind::EvalError,
        ) => n == name,
        (Verdict::EncodingLimit(OverflowSite::Invariant(n)), InvKind::Overflow) => n == name,
        _ => false,
    }
}

/// `verdict` with an overflow in Next told apart as the trace `r` tells it: the action that
/// overflowed and the site of its failed check named, or the false Assert or error TLC raises
/// there, as the CPU runner's trace tells it (outcome.rs)
pub fn name_overflow(verdict: &mut Verdict, r: &Rendered) {
    if let Verdict::EncodingLimit(OverflowSite::Next { .. }) = verdict {
        *verdict = crate::outcome::next_failure(Some(&r.json));
    }
}

/// Why the GPU gave no trace
#[derive(Debug, PartialEq, Eq)]
pub enum NoTrace {
    /// The GPU could not trace it, where the CPU runner may: the GPU cannot decode the
    /// model's states, its trace kernels failed, or a bug of the GPU trace
    Gpu(String),
    /// The CPU runner would give none either, with the note that says so
    Final(String),
}

/// The trace search's failure `e` as the reason there is no trace; `run` names what ran,
/// for a bug's note, and `view` whether the model fingerprints its states by the cfg's VIEW
fn no_trace<E: std::fmt::Display>(e: SearchError<E>, run: &str, view: bool) -> NoTrace {
    match e {
        SearchError::Limit(_) => NoTrace::Final(format!(
            "no counterexample trace: {e}; rerun with a higher --trace-limit, which bounds the states the trace search keeps"
        )),
        SearchError::Unreached(_) if view => NoTrace::Final(unreached_under_view()),
        SearchError::Unreached(_) | SearchError::Broken(_) => {
            NoTrace::Gpu(format!("{e}, a bug in the {run}"))
        }
        SearchError::Expand(e) => kernels(e),
    }
}

/// Why a trace search under the cfg's VIEW may not reach the failure the search stopped on:
/// it keeps the first state of each view in Next's order, where the search kept whichever
/// thread's insert won, so it may keep another state for a view, as two runs of TLC with
/// several workers may. The search's failure is still a real behavior's, so it stands, and
/// the CPU runner, in Next's order too, would not reach it either
pub fn unreached_under_view() -> String {
    "no counterexample trace: the trace search, in Next's order, kept another state for one of the cfg's views than the GPU search did, as two runs of TLC with several workers can, and did not reach the failure; the violation stands, and --cpu checks in Next's order".to_string()
}

/// The trace kernels' failure `e`
pub fn kernels(e: impl std::fmt::Display) -> NoTrace {
    NoTrace::Gpu(format!("the GPU trace kernels failed ({e:#})"))
}

/// The layout of a model whose states the GPU decodes
pub fn ready(layout: &TraceLayout) -> Result<&Layout, NoTrace> {
    match layout {
        TraceLayout::Ready(l) => Ok(l),
        TraceLayout::Unavailable(why) => Err(NoTrace::Gpu(format!(
            "the GPU cannot decode this model's states ({why})"
        ))),
    }
}

/// The shortest counterexample to `failure` a search reported, found with `x` within `limit`
/// states and decoded with `layout`, `view` when the model fingerprints by the cfg's VIEW; a
/// pruned state it ends in is decoded with the generated Rust model at `rs`
pub fn search<X: Expand>(
    x: &mut X,
    meta: &ModelMeta,
    layout: &Layout,
    failure: &Failure,
    (limit, view): (u64, bool),
    rs: &Path,
) -> Result<Traced, NoTrace> {
    let (path, failure) = match failure {
        // the kernels report the level's lowest invariant code, while TLC stops at the first
        // state in its order that fails any invariant
        Failure::Invariant { .. } => {
            let is_invariant = |c: u32| {
                meta.pruned
                    .codes()
                    .is_none_or(|p| matches!(p.parse(c), PrunedFail::Invariant(_)))
            };
            let first = warpspec_trace::reconstruct_first_invariant(x, &is_invariant, limit)
                .map_err(|e| no_trace(e, "GPU trace", view))?;
            let found = invariant(meta, first.code).ok_or_else(|| {
                NoTrace::Gpu(format!(
                    "no invariant has code {:#x}, a bug in the GPU trace",
                    first.code
                ))
            })?;
            (first.path, found)
        }
        _ => (
            warpspec_trace::reconstruct(x, failure.target(), limit)
                .map_err(|e| no_trace(e, "GPU trace", view))?,
            failure.clone(),
        ),
    };
    let initial = check_recovery(meta, &path, &failure, x.recovery_counts())?;
    Ok(Traced {
        rendered: finish(layout, &path, &failure, rs)?,
        end: path.end,
        failure,
        initial,
    })
}

fn check_recovery(
    meta: &ModelMeta,
    path: &TracePath,
    failure: &Failure,
    counts: Option<RecoveryCounts>,
) -> Result<bool, NoTrace> {
    let initial = match &path.end {
        End::Pruned(PrunedEnd::Init(_)) => true,
        End::Last => path.states.len() == 1,
        End::Pruned(PrunedEnd::Successor { .. }) | End::Overflow(..) => false,
    };
    let successor = matches!(failure, Failure::Invariant { .. }) && !initial;
    let expanded = if path.len() > 1 + usize::from(successor) {
        ExpandedState::Reached
    } else {
        ExpandedState::Initial
    };
    let site = match failure {
        Failure::Deadlock => TraceFailure::Deadlock(expanded),
        Failure::Invariant {
            kind: InvKind::EvalError,
            ..
        } => TraceFailure::EvalError(if initial {
            tr::EvalErrorSite::InitialState
        } else {
            tr::EvalErrorSite::SuccessorCheck(expanded)
        }),
        Failure::Invariant { .. } => TraceFailure::Invariant(if initial {
            tr::InvariantSite::InitialState
        } else {
            tr::InvariantSite::Successor(expanded)
        }),
        Failure::Overflow | Failure::Raised(_) => TraceFailure::EvalError(
            tr::EvalErrorSite::Expansion(expanded, tr::DeadlockAfterError::NotReported),
        ),
    };
    // an incomplete successor belongs in the trace, but the kernel returns only its parent
    if matches!(
        path.end,
        End::Overflow(_, Some(warpspec_abi::INCOMPLETE_SITE))
    ) {
        return Err(NoTrace::Gpu(
            "the GPU cannot recover an incomplete successor".into(),
        ));
    }
    // the overflow search stops at the first failing expansion. Its parent is the
    // last state to recover, so TLC never rebuilds the failing action itself
    let expansion_fault = matches!(path.end, End::Overflow(..));
    let pruned = counts.is_none_or(|c| c.pruned)
        || meta.init_generated > (meta.init.len() / meta.words.max(1)) as u64;
    let features = tr::SpecFeatures {
        symmetry: meta.symmetry,
        view: meta.view,
        constraint: pruned,
        action_constraint: pruned,
    };
    let plan = tr::plan_trace_recovery(&tr::RecoveryContext {
        mode: warpspec_abi::check_order::CheckMode::Bfs,
        storage: tr::StorageMode::Exact,
        engine_states: tr::StateSource::RecoveredFromFingerprint,
        features,
        failure: site,
        display: tr::TraceDisplayPolicy::Full,
    });
    let evidence = |phase: RecoveryPhase| {
        if !plan.performs(phase) {
            StepEvidence::NotRequired
        } else if phase.matches_by_fingerprint()
            && plan.requirements().pruned_twins() == tr::PrunedTwinRisk::Present
        {
            StepEvidence::Undetermined(tr::Uncertainty::PrunedTwin)
        } else if counts.is_none_or(|c| {
            (!expansion_fault && c.failed)
                || u64::from(c.maximum) > warpspec_interp::DEFAULT_MAX_SET_SIZE
        }) {
            StepEvidence::NotGathered
        } else {
            StepEvidence::Clean
        }
    };
    let decided = tr::decide_recovery(
        &plan,
        tr::RecoveryObservation {
            path: tr::PathEvidence::SearchStates,
            effects: if meta.runtime.is_some() {
                tr::EffectEvidence::NotReplayed
            } else {
                tr::EffectEvidence::NoEffects
            },
            first: tr::PassEvidence {
                prefix: evidence(RecoveryPhase::PrefixRecovery),
                last_state: evidence(RecoveryPhase::LastStateRecovery),
                final_step: evidence(RecoveryPhase::FinalActionRebuild),
            },
            second: tr::PassEvidence::NOT_REQUIRED,
        },
    );
    if let tr::TraceEmission::StopUnresolved(why) = tr::trace_emission(&decided) {
        return Err(NoTrace::Gpu(format!(
            "the GPU cannot verify TLC trace recovery ({why:?})"
        )));
    }
    Ok(initial)
}

/// The counterexample of a random walk through `states` that failed as `failure` says, each
/// step's action named with `x`; only Metal traces a simulation on the GPU, as CUDA's walks
/// run apart from the search's kernels, which hold the trace kernels
#[cfg(all(feature = "metal", target_os = "macos"))]
pub fn walk<X: Expand>(
    x: &mut X,
    layout: &Layout,
    failure: &Failure,
    states: Vec<Vec<u64>>,
    rs: &Path,
) -> Result<Rendered, NoTrace> {
    let path = warpspec_trace::label(x, states, failure.target())
        .map_err(|e| no_trace(e, "GPU simulation", false))?;
    finish(layout, &path, failure, rs)
}

/// `path` rendered, the pruned state it ends in decoded from the generated Rust model at `rs`
pub fn finish(
    layout: &Layout,
    path: &TracePath,
    failure: &Failure,
    rs: &Path,
) -> Result<Rendered, NoTrace> {
    let vals = match &path.end {
        End::Pruned(end) => Some(pruned_vals(layout, path, end, rs)?),
        End::Last | End::Overflow(..) => None,
    };
    // the kernels leave the model's `fault` out, so the CPU tells a false Assert or an error
    // TLC raises from a value outside the encoding; a sequence cut short is always the latter
    let raised = match (failure, &path.end, path.states.last()) {
        (Failure::Overflow, End::Overflow(_, site), Some(last))
            if *site != Some(warpspec_host::generated::TRUNCATED_SITE) =>
        {
            let pruning = warpspec_host::generated::FAULT_PRUNING;
            match cpu_fault(rs, last) {
                // TLC generated the successor whose CONSTRAINT or ACTION_CONSTRAINT check
                // raised the error, and its trace ends there, at a state the GPU trace does not
                // decode
                Some(c) if c & pruning != 0 && warpspec_trace::Raised::of_fault(c).is_some() => {
                    return Err(NoTrace::Gpu(
                        "the error came from a CONSTRAINT or ACTION_CONSTRAINT check on a successor, which the GPU trace does not show".into(),
                    ));
                }
                c => c
                    .and_then(warpspec_trace::Raised::of_fault)
                    .map(Failure::Raised),
            }
        }
        _ => None,
    };
    warpspec_trace::render(
        layout,
        path,
        raised.as_ref().unwrap_or(failure),
        vals.as_deref(),
    )
    .map_err(|e| NoTrace::Gpu(format!("{e}, a bug in the GPU trace")))
}

/// The `FAULT_*` code of what stops the first slot that overflows from `s`, from the model's
/// Rust at `src` compiled for the CPU, as the kernels leave the model's `fault` out; `None`
/// when that cannot be had, which leaves the failure an overflow. A build whose pruned
/// successor has a sequence its slot cut short counts, as the kernels count it, so an error
/// a later build raises is never taken for the cut
fn cpu_fault(src: &Path, s: &[u64]) -> Option<u32> {
    let text = std::fs::read_to_string(src).ok()?;
    // with the checks on pruned states, as the kernels ran them, so a cut shows
    let mut module = warpspec_lir::lower(&text).ok()?;
    if module.meta.pruned_checks {
        module = warpspec_lir::rust::lower_checking_pruned(&text).ok()?;
    }
    warpspec_cranelift::TracedModel::compile(&module)
        .ok()?
        .first_failure(s, Some(warpspec_host::model_abi::PRUNED_TRUNCATED))
        .and_then(|f| match f {
            warpspec_cranelift::FirstFailure::Overflow { fault, .. } => fault,
            warpspec_cranelift::FirstFailure::Pruned { .. } => None,
        })
}

/// The stack decoding a pruned state runs on: lowering the model recurses as deeply as its
/// expressions nest, as for the direct PTX emitter
const DECODE_STACK: usize = 256 << 20;

/// The values of the pruned state `end` past `path`'s states, one per variable of `layout`,
/// from the generated Rust model at `rs`, whose `trace` module decodes it from its parent
fn pruned_vals(
    layout: &Layout,
    path: &TracePath,
    end: &PrunedEnd,
    rs: &Path,
) -> Result<Vec<Val>, NoTrace> {
    let src = std::fs::read_to_string(rs).map_err(|e| {
        NoTrace::Gpu(format!(
            "the pruned state it ends in cannot be decoded: read the generated model {}: {e}",
            rs.display()
        ))
    })?;
    let names: Vec<&str> = layout.var_names().collect();
    let decoded = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(DECODE_STACK)
            .spawn_scoped(s, || decode_pruned(&src, &names, path, end))
            .map(|h| h.join())
    });
    match decoded {
        Ok(Ok(r)) => r,
        Ok(Err(_)) => Err(NoTrace::Gpu(
            "the pruned state it ends in cannot be decoded: the decoder panicked".into(),
        )),
        Err(e) => Err(NoTrace::Gpu(format!(
            "the pruned state it ends in cannot be decoded: start the decoder's thread: {e}"
        ))),
    }
}

fn decode_pruned(
    src: &str,
    names: &[&str],
    path: &TracePath,
    end: &PrunedEnd,
) -> Result<Vec<Val>, NoTrace> {
    let undecoded = |why: String| {
        NoTrace::Gpu(format!(
            "the pruned state it ends in cannot be decoded: {why}"
        ))
    };
    let module = warpspec_lir::rust::lower_checking_pruned(src)
        .map_err(|b| undecoded(format!("lower the model: {}", b.reason)))?;
    let decoder = warpspec_lir::pruned::Decoder::new(&module).map_err(undecoded)?;
    names
        .iter()
        .enumerate()
        .map(|(i, name)| {
            let ops = match end {
                PrunedEnd::Successor { slot, it } => {
                    let from = path.states.last().ok_or_else(|| {
                        undecoded("a pruned successor with no state before it".into())
                    })?;
                    decoder
                        .successor_var(from, *slot, it, i)
                        .map_err(undecoded)?
                }
                PrunedEnd::Init(j) => decoder.init_var(*j, i).to_vec(),
            };
            // the generator leaves a value it cannot print undecoded, as the CPU runner's
            // trace reports it
            val_of(&ops).ok_or_else(|| {
                NoTrace::Final(format!(
                    "no counterexample trace: the pruned state's {name} cannot be printed"
                ))
            })
        })
        .collect()
}

/// The value a decoder's visitor calls build, or None for calls that build no one value
fn val_of(ops: &[VisitOp]) -> Option<Val> {
    /// A compound value being built: its kind (0 to 3: set, sequence, record, function),
    /// items and record fields
    struct Frame {
        kind: u32,
        items: Vec<Val>,
        fields: Vec<String>,
    }
    let mut stack: Vec<Frame> = Vec::new();
    let mut done = None;
    let mut push = |stack: &mut Vec<Frame>, v: Val| match stack.last_mut() {
        Some(f) => {
            f.items.push(v);
            true
        }
        None => done.replace(v).is_none(),
    };
    for op in ops {
        let v = match op {
            VisitOp::Int(i) => Val::Int(*i),
            VisitOp::Bool(b) => Val::Bool(*b),
            VisitOp::String(s) => Val::Str(s.clone()),
            VisitOp::ModelValue(s) => Val::Model(s.clone()),
            VisitOp::Open(kind) => {
                stack.push(Frame {
                    kind: *kind,
                    items: Vec::new(),
                    fields: Vec::new(),
                });
                continue;
            }
            VisitOp::Field(name) => {
                stack.last_mut()?.fields.push(name.clone());
                continue;
            }
            VisitOp::Close => {
                let f = stack.pop()?;
                match f.kind {
                    0 => Val::Set(f.items),
                    1 => Val::Seq(f.items),
                    2 => Val::Rec(f.fields.into_iter().zip(f.items).collect()),
                    3 => {
                        let mut it = f.items.into_iter();
                        let mut kv = Vec::new();
                        while let (Some(k), Some(v)) = (it.next(), it.next()) {
                            kv.push((k, v));
                        }
                        Val::Fun(kv)
                    }
                    _ => return None,
                }
            }
        };
        if !push(&mut stack, v) {
            return None;
        }
    }
    if !stack.is_empty() {
        return None;
    }
    done
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn jit_trace_refuses_a_missing_pruned_callback() {
        let mut model =
            warpspec_lir::rust::lower_checking_pruned(include_str!("../model/gen/trace_pruned.rs"))
                .unwrap();
        model.funcs.retain(|f| f.name != "pruned");
        let err = warpspec_cranelift::TracedModel::compile(&model)
            .err()
            .unwrap();
        assert!(
            err.reason.contains("missing pruned successor callback"),
            "{err}"
        );
    }

    #[test]
    fn a_fault_on_the_expanded_state_does_not_invalidate_its_prefix() {
        let module = warpspec_lir::lower(include_str!("../model/gen/trace_overflow.rs")).unwrap();
        let meta = ModelMeta::new("overflow", &module, None);
        let mut path = TracePath {
            states: vec![vec![0], vec![1], vec![2]],
            slots: vec![0, 0],
            end: End::Overflow(1, Some(0)),
        };
        let counts = Some(RecoveryCounts {
            maximum: 1,
            pruned: false,
            failed: true,
        });
        assert_eq!(
            check_recovery(&meta, &path, &Failure::Overflow, counts),
            Ok(false)
        );
        path.end = End::Overflow(1, Some(warpspec_abi::INCOMPLETE_SITE));
        assert!(check_recovery(&meta, &path, &Failure::Overflow, counts).is_err());
        path.end = End::Last;
        assert!(check_recovery(&meta, &path, &Failure::Deadlock, counts).is_err());
    }

    /// Under a VIEW, a trace search that keeps another state for a view and so never reaches
    /// the failure leaves the violation standing with a note, as the CPU, in Next's order
    /// too, would not reach it either; without one it is a bug the CPU runner may trace past
    #[test]
    fn an_unreached_failure_under_a_view_keeps_the_violation() {
        let e = || SearchError::<String>::Unreached(17);
        assert_eq!(
            no_trace(e(), "GPU trace", true),
            NoTrace::Final(unreached_under_view())
        );
        let NoTrace::Gpu(why) = no_trace(e(), "GPU trace", false) else {
            panic!("a bug the CPU runner traces")
        };
        assert!(why.ends_with(", a bug in the GPU trace"), "{why}");
        // the view changes nothing for a trace limit, which the CPU runner would meet too
        assert!(matches!(
            no_trace(SearchError::<String>::Limit(5), "GPU trace", true),
            NoTrace::Final(n) if n.contains("--trace-limit")
        ));
    }

    /// FamilyCut's first copy of Next cuts s short at its CONSTRAINT cap and its second
    /// divides by zero: the fault the CPU finds for a GPU trace is the cut's, which TLC never
    /// raises, not the later error, while TraceOverflow's division by zero from x = 2 is
    /// TLC's error
    #[test]
    fn the_cpu_fault_of_a_cut_is_no_error_tlc_raises() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("model/gen");
        let family = dir.join("trace_familycut.rs");
        let text = std::fs::read_to_string(&family).expect("read the model");
        let m = warpspec_lir::lower(&text).expect("lowers");
        assert!(m.meta.pruned_checks);
        let init = m.meta.init[..m.meta.words as usize].to_vec();
        assert_eq!(cpu_fault(&family, &init), None);
        assert_eq!(
            cpu_fault(&dir.join("trace_overflow.rs"), &[2]),
            Some(warpspec_trace::FAULT_EVAL | warpspec_trace::FAULT_MODULE)
        );
    }

    /// A single failure code still needs recovery evidence under --no-trace
    #[test]
    fn even_a_single_failure_needs_recovery_evidence() {
        assert!(settled_by_trace(&Verdict::Violated {
            property: "Inv".into()
        }));
        assert!(settled_by_trace(&Verdict::Deadlock));
    }

    #[test]
    fn visitor_calls_build_one_value() {
        use VisitOp::*;
        let rec = [
            Open(2),
            Field("a".into()),
            Int(2),
            Field("b".into()),
            String("lo".into()),
            Close,
        ];
        assert_eq!(
            val_of(&rec),
            Some(Val::Rec(vec![
                ("a".into(), Val::Int(2)),
                ("b".into(), Val::Str("lo".into()))
            ]))
        );
        let fun = [
            Open(3),
            Int(1),
            Bool(true),
            Int(2),
            ModelValue("m".into()),
            Close,
        ];
        assert_eq!(
            val_of(&fun).map(|v| v.to_tla()),
            Some("(1 :> TRUE @@ 2 :> m)".into())
        );
        assert_eq!(
            val_of(&[Open(0), Int(0), Int(2), Close]),
            Some(Val::Set(vec![Val::Int(0), Val::Int(2)]))
        );
        // nothing, two values, or a value left open builds none
        assert_eq!(val_of(&[]), None);
        assert_eq!(val_of(&[Int(1), Int(2)]), None);
        assert_eq!(val_of(&[Open(1), Int(1)]), None);
    }

    #[test]
    fn decodes_a_pruned_successor_and_initial_state() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let read =
            |n: &str| std::fs::read_to_string(root.join(format!("model/gen/{n}.rs"))).unwrap();
        // Up(2) from x = 0: x' = 2, pair' = {2, 0}, r' = [a |-> 2, b |-> "lo"]
        let words = warpspec_lir::rust::lower_checking_pruned(&read("trace_pruned"))
            .unwrap()
            .meta
            .words as usize;
        let path = TracePath {
            states: vec![vec![0; words]],
            slots: vec![],
            end: End::Pruned(PrunedEnd::Successor {
                slot: 1,
                it: vec![0],
            }),
        };
        let End::Pruned(end) = &path.end else {
            unreachable!()
        };
        let vals = decode_pruned(&read("trace_pruned"), &["x", "pair", "r"], &path, end).unwrap();
        let tla: Vec<String> = vals.iter().map(Val::to_tla).collect();
        assert_eq!(tla, ["2", "{0, 2}", "[a |-> 2, b |-> \"lo\"]"]);
        // the pruned initial state x = 3 of TracePrunedInit
        let init = warpspec_trace::pruned_init(0);
        let End::Pruned(end) = &init.end else {
            unreachable!()
        };
        let vals = decode_pruned(&read("trace_pruned_init"), &["x"], &init, end).unwrap();
        assert_eq!(vals, [Val::Int(3)]);
    }

    #[test]
    fn pruning_fault_triggers_gpu_trace_fallback_for_both_constraint_stages() {
        let rs = Path::new(env!("CARGO_MANIFEST_DIR")).join("crates/ptx/fixtures/pruning_fault.rs");
        let layout = Layout::new(
            1,
            vec![warpspec_trace::layout::Var {
                name: "x".into(),
                lay: warpspec_trace::layout::Lay::Leaf {
                    at: warpspec_trace::layout::Pos {
                        word: 0,
                        off: 0,
                        width: 5,
                    },
                    ty: warpspec_trace::layout::Ty::Int { lo: 0 },
                },
            }],
            vec!["Next".into(); 4],
            vec![],
        )
        .expect("layout builds");
        // x = 0 hits state CONSTRAINT Assert (FAULT_ASSERT | FAULT_CONSTRAINT = 7), and x = 1
        // hits ACTION_CONSTRAINT div-by-zero, which the Integers module raises
        // (FAULT_EVAL | FAULT_ACTION_CONSTRAINT | FAULT_MODULE = 26)
        for (x, slot, want_code) in [
            (
                0u64,
                1u32,
                warpspec_trace::FAULT_ASSERT | warpspec_host::generated::FAULT_CONSTRAINT,
            ),
            (
                1u64,
                2u32,
                warpspec_trace::FAULT_EVAL
                    | warpspec_host::generated::FAULT_ACTION_CONSTRAINT
                    | warpspec_host::generated::FAULT_MODULE,
            ),
        ] {
            assert_eq!(cpu_fault(&rs, &[x]), Some(want_code), "x = {x}");
            let path = TracePath {
                states: vec![vec![x]],
                slots: vec![],
                end: End::Overflow(slot, Some(0)),
            };
            let err = finish(&layout, &path, &Failure::Overflow, &rs)
                .expect_err("pruning fault hands off to CPU");
            assert!(matches!(err, NoTrace::Gpu(_)), "x = {x}: {err:?}");
        }
    }
}
