//! Single lowering pass from `CoreModel` and `LayoutPlan` to verified `warpspec-lir`
//!
//! The ordered ANF model lowers once into an LIR module with the slot protocol every backend
//! runs: Init's states enumerated at compile time ([`init`]), one `build` per slot whose
//! cursor names the emission it returns at ([`walk`]), `fault` over the same walk,
//! `invariants_hold`, `pruned` for a verdict model that drops states a CONSTRAINT prunes, and
//! `successors` and the fingerprints over them, with the decoders of pruned states a
//! counterexample prints ([`decode`]). The module is then verified for its purpose: a verdict
//! module must keep the pruned checks, a probe may leave them out
//!
//! Values live in registers in the forms [`rep`] gives each sort, and state variables in
//! the bits their layout gives ([`state`]). A VIEW keys each state the search keeps through its
//! own packed key. Print, PrintT and integer registers call the checker's runtime: Next's
//! effects where the walk meets them, each numbered so the runtime does it once per state
//! expanded, and Init's again through `rt_start`, each at its place in Init's order. What
//! these forms cannot hold (symmetry, liveness, interned values, a random draw) is declined,
//! for the interpreter to check; a broken invariant of the lowering, a plan that breaks the
//! layout contract or a module the builder refuses is a defect ([`LowerError::Internal`]),
//! never a decline

mod decode;
mod init;
mod rep;
mod state;
mod stop;
mod walk;

pub use self::stop::LowerError;

use warpspec_lir::build::abi::build_outcome;
use warpspec_lir::build::{
    BlockBuilder, BuildResult, ModuleBuilder, StagedArg, StagedVal, TypedVal,
};
use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::{HostFn, Int, Pass, RecoveryEffects, Ty};
use warpspec_lir::{verify, verify_probe};
use warpspec_sema::startup::{CompilerInput, StartupRegister};
use warpspec_value::canon::{CanonValue, Node};

use self::rep::{Rep, Universes};
use self::state::Field;
use self::stop::{LR, Stop, bug, carry};
use self::walk::{Ctx, Cursor, Lowering, Role, SinkWalk, ViewKey, one, write_text};
use super::core_ir::{needs_runtime, walk_stmts};
use super::types::{
    CompileOptions, CompiledArtifact, CoreEffect, CoreModel, CoreStmt, DeclineReason, LayoutPlan,
    ModelPurpose,
};

fn unsupported(why: impl Into<String>) -> DeclineReason {
    DeclineReason::UnsupportedFeature { why: why.into() }
}

fn words_ty(n: u64) -> Ty {
    Ty::Array(Box::new(Ty::Int(Int::U64)), n)
}

const U32: Ty = Ty::Int(Int::U32);

/// Lowers `model` into a verified LIR module for `opts.purpose`, declines it, or reports a
/// defect in the compiler
pub fn lower(
    model: &CoreModel,
    input: &CompilerInput<'_>,
    layout: &LayoutPlan,
    opts: &CompileOptions,
) -> Result<CompiledArtifact, LowerError> {
    if layout.has_symmetry || input.plan.symmetry.is_some() {
        return Err(unsupported("SYMMETRY").into());
    }
    if layout.has_liveness {
        return Err(unsupported("a liveness PROPERTY").into());
    }
    if layout.schema.uses_intern {
        return Err(unsupported("interned values").into());
    }
    let words = layout.schema.state_words;
    if words == 0 {
        return Err(LowerError::Internal(
            "a layout of no words, which the layout contract rules out".into(),
        ));
    }
    if layout.schema.vars.is_empty() {
        return Err(unsupported("a state of no variables").into());
    }
    let u = Universes::collect(model, layout, &input.startup.tree)?;
    let mut fields = Vec::with_capacity(layout.schema.vars.len());
    let mut var_reps = Vec::with_capacity(layout.schema.vars.len());
    for v in &layout.schema.vars {
        let f = Field::of(v, words)?;
        let r = Rep::of(&v.sort, &u)?;
        if !f.fits_rep(&r, &u) {
            return Err(DeclineReason::LayoutLimit {
                var: Some(v.var),
                why: format!(
                    "the layout of {} does not hold its sort {:?}",
                    v.name, v.sort
                ),
            }
            .into());
        }
        fields.push(f);
        var_reps.push(r);
    }
    let view = view_key(model, input, layout, &u)?;
    let init = init::states(&model.init, &fields, &u, words as usize)?;
    if init.writes_registers
        && (!input.plan.postconditions.is_empty() || input.plan.alias.is_some())
    {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "Init sets a register a POSTCONDITION or ALIAS may read".into(),
        }
        .into());
    }
    let through = effect_cuts(model);
    let rt = runtime_plan(model, input, &init, &through)?;
    let any_pruned = !init.pruned.is_empty()
        || model
            .slots
            .iter()
            .any(|s| prunes(&s.guard) || prunes(&s.body));
    let unchecked = model.invariants.is_empty() || !any_pruned;
    let l = Lowering {
        u: &u,
        fields: &fields,
        var_reps: &var_reps,
        sites: &model.fault_sites,
        tree: &input.startup.tree,
        view,
        effect_cuts: through.clone(),
    };
    if l.view.is_some() {
        initial_views(&l, &init, words)?;
    }
    let pruned = if unchecked {
        PrunedChecks::None
    } else if opts.purpose == ModelPurpose::VerdictReady {
        PrunedChecks::Kept {
            init: initial_pruned(&l, model, &init, words)?,
        }
    } else {
        PrunedChecks::Dropped
    };
    let m = module(&l, model, input, layout, &init, rt.as_ref(), &pruned)?;
    let malformed = |e: warpspec_lir::VerifyError| {
        LowerError::Internal(format!("the LIR module does not verify: {e}"))
    };
    Ok(match opts.purpose {
        ModelPurpose::VerdictReady => CompiledArtifact::Verdict(verify(m).map_err(malformed)?),
        ModelPurpose::Probe => CompiledArtifact::Probe(verify_probe(m).map_err(malformed)?),
    })
}

/// The VIEW's key: one packed field per value of the model's VIEW, as the layout's view schema
/// places them, or none without a VIEW
fn view_key<'m>(
    model: &'m CoreModel,
    input: &CompilerInput<'_>,
    layout: &LayoutPlan,
    u: &Universes,
) -> Result<Option<ViewKey<'m>>, LowerError> {
    let (Some((stmts, values)), Some(schema)) = (&model.view, &layout.view) else {
        return match (&model.view, &layout.view, &input.plan.view) {
            (None, None, None) => Ok(None),
            _ => Err(unsupported("a VIEW the model and the layout do not both give").into()),
        };
    };
    if values.len() != schema.vars.len() || schema.state_words == 0 {
        return Err(LowerError::Internal(
            "a view layout that does not place the VIEW's values one each".into(),
        ));
    }
    let mut fields = Vec::with_capacity(values.len());
    let mut reps = Vec::with_capacity(values.len());
    for v in &schema.vars {
        let f = Field::of(v, schema.state_words)?;
        let r = Rep::of(&v.sort, u)?;
        if !f.fits_rep(&r, u) {
            return Err(DeclineReason::LayoutLimit {
                var: None,
                why: format!(
                    "the view layout of {} does not hold its sort {:?}",
                    v.name, v.sort
                ),
            }
            .into());
        }
        fields.push(f);
        reps.push(r);
    }
    Ok(Some(ViewKey {
        stmts,
        values,
        fields,
        reps,
        words: schema.state_words,
    }))
}

/// Evaluates the VIEW of each initial state on the LIR interpreter, through the same lowering
/// the search runs: TLC stops when one fails, which this module does not model, so that case
/// is declined
fn initial_views(l: &Lowering<'_>, init: &init::InitStates, words: u64) -> Result<(), LowerError> {
    let mut out = ModuleBuilder::new();
    carry(|k| {
        out.func("view_fault", U32, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let mut cx = Ctx::new(l, Role::Fault, s, None, None);
            k.hold(cx.view_fault(&mut b))?;
            b.ret(StagedVal::u32(0))
        })
    })?;
    let m = out.finish().map_err(Stop::from)?;
    let it = Interp::new(&m).map_err(|e| ran("the VIEW check", e))?;
    for s in init.words.chunks_exact(words as usize) {
        let code = it
            .call("view_fault", &mut [packed(s)], None)
            .map_err(|e| ran("the VIEW check", e))?;
        if code.bits() != Some(0) {
            return Err(unsupported("a VIEW that fails on an initial state").into());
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
    /// No invariant, or no state pruned
    None,
    /// Left out of a probe, which reports no verdict
    Dropped,
    /// Kept, as a verdict needs them, with each pruned initial state that fails an invariant
    Kept { init: Vec<FailingInit> },
}

/// A pruned initial state that fails an invariant
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FailingInit {
    /// Its place in Init's order
    at: u32,
    /// The code of the invariant it fails
    code: u32,
    /// Its position among `InitStates::pruned`
    pruned: usize,
}

/// Each initial state the CONSTRAINT prunes that fails an invariant, which TLC still checks there, evaluated on the LIR interpreter through the
/// `invariants_hold` the search runs. A pruned state the layout cannot hold is declined
fn initial_pruned(
    l: &Lowering<'_>,
    model: &CoreModel,
    init: &init::InitStates,
    words: u64,
) -> Result<Vec<FailingInit>, LowerError> {
    if init.pruned.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = ModuleBuilder::new();
    invariants_fn(&mut out, l, model, words)?;
    let m = out.finish().map_err(Stop::from)?;
    let it = Interp::new(&m).map_err(|e| ran("the invariants", e))?;
    let mut failing = Vec::new();
    for (j, p) in init.pruned.iter().enumerate() {
        let Some(s) = &p.words else {
            return Err(DeclineReason::LayoutLimit {
                var: None,
                why: "an initial state the CONSTRAINT prunes, whose invariants TLC checks, does \
                      not fit the layout"
                    .into(),
            }
            .into());
        };
        let code = it
            .call("invariants_hold", &mut [packed(s)], None)
            .map_err(|e| ran("the invariants", e))?
            .bits()
            .and_then(|c| u32::try_from(c).ok())
            .ok_or_else(|| LowerError::Internal("an invariant code out of range".into()))?;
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

/// Whether `stmts` prune a successor anywhere
fn prunes(stmts: &[CoreStmt]) -> bool {
    stmts.iter().any(|s| match s {
        CoreStmt::Prune { .. } => true,
        CoreStmt::If {
            then_branch,
            else_branch,
            ..
        } => prunes(then_branch) || prunes(else_branch),
        CoreStmt::Fork { branches } => branches.iter().any(|b| prunes(b)),
        CoreStmt::Loop { body, .. } | CoreStmt::Thunk { body, .. } => prunes(body),
        _ => false,
    })
}

fn module(
    l: &Lowering<'_>,
    model: &CoreModel,
    input: &CompilerInput<'_>,
    layout: &LayoutPlan,
    init: &init::InitStates,
    rt: Option<&RuntimePlan>,
    pruned: &PrunedChecks,
) -> LR<warpspec_lir::ir::Module> {
    let pruned_checks = *pruned != PrunedChecks::None;
    let checking = matches!(pruned, PrunedChecks::Kept { .. });
    let words = layout.schema.state_words;
    let Ok(slots) = u32::try_from(model.slots.len()) else {
        return l.no("more actions than a slot number holds");
    };
    if slots == 0 {
        return l.no("a model with no action");
    }
    let masks = u64::from(slots.div_ceil(64));
    let mut out = ModuleBuilder::new();
    out.set_init(words, init.words.clone(), init.generated)
        .set_check_deadlock(input.config.check_deadlock)
        .set_invariants(
            model.invariants.iter().map(|(n, _, _)| n.clone()).collect(),
            false,
        );
    {
        let meta = out.meta_mut();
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
        meta.view = l.view.is_some();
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
    if let PrunedChecks::Kept { init: failing } = pruned {
        let vals = failing
            .iter()
            .map(|p| init.pruned.get(p.pruned).map(|q| q.vals.as_slice()))
            .collect::<Option<Vec<_>>>()
            .map_or_else(
                || bug("a failing pruned initial state past the pruned ones"),
                Ok,
            )?;
        out.set_pruned_trace(decode::pruned_trace(l, model, words, rt.is_some(), &vals)?);
    }
    out.add_abi_model_consts()?;
    out.add_u64_const("W", words)?;
    out.add_u64_const("SLOTS", u64::from(slots))?;
    out.add_u64_const("MASK_WORDS", masks)?;
    out.add_u64_const("FAM", 1)?;
    out.add_bool_const("CHECK_DEADLOCK", input.config.check_deadlock)?;
    out.add_bool_const("INV_ONE_CODE", false)?;
    out.add_bool_const("VIEW", l.view.is_some())?;
    out.add_bool_const("HAS_PRUNED_CHECKS", pruned_checks)?;
    if let Some(rt) = rt {
        out.add_bool_const("RT_ONE_WORKER", rt.one_worker)?;
        out.add_bool_const("RT_PRINTS", rt.prints)?;
        rt_start(&mut out, rt)?;
    }

    invariants_fn(&mut out, l, model, words)?;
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
    for role in [Role::Build, Role::Fault] {
        let name = if role == Role::Build {
            "build"
        } else {
            "fault"
        };
        slot_fn(&mut out, l, model, words, role, name)?;
    }
    if checking {
        out.func("pruned", U32, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let k = f.param("k", U32, Pass::Value)?;
            let from = f.param("it", words_ty(1), Pass::Ref)?;
            let mut b = f.body();
            // the pruned successor is rebuilt from the cursor it was built at, and TLC still
            // checks the invariants on it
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
                |b| b.ret(StagedVal::u32(0)),
            )?;
            let code = b.call("invariants_hold", vec![StagedArg::local_ref(&t)])?;
            b.ret(code)
        })?;
    }
    successors_fn(&mut out, l, model, words, checking, rt.is_some())?;
    fingerprints(&mut out, l, words, layout)?;
    Ok(out.finish()?)
}

/// `build` or `fault` (by `role`) under `name`: slot `k`'s walk from `s` into `t`, returning at
/// the emission the cursor `it` names
fn slot_fn(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    model: &CoreModel,
    words: u64,
    role: Role,
    name: &str,
) -> LR<()> {
    carry(|held| {
        out.func(name, U32, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let t = f.param("t", words_ty(words), Pass::RefMut)?;
            let k = f.param("k", U32, Pass::Value)?;
            let it = f.param("it", words_ty(1), Pass::RefMut)?;
            f.body().switch(k.get(), |sw| {
                for (i, slot) in model.slots.iter().enumerate() {
                    let (s, t, it) = (s.clone(), t.clone(), it.clone());
                    sw.arm(&[i as i128], |b| {
                        let want = b.let_val("want", it.get().index(StagedVal::u64(0))?)?;
                        let at = b.let_val("at", StagedVal::u64(0))?;
                        let cursor = Cursor {
                            it: it.clone(),
                            want,
                            at,
                        };
                        let mut cx = Ctx::new(l, role, s, Some(t), Some(cursor)).numbering(i);
                        held.hold(cx.stmts(b, &slot.guard))?;
                        let ok = held.hold(cx.guard_value(&slot.guard_val))?;
                        b.if_then(ok, |b| held.hold(cx.stmts(b, &slot.body)))?;
                        held.hold(cx.numbered(i))?;
                        if role == Role::Build {
                            b.assign(it.place().index(StagedVal::u64(0))?, StagedVal::u64(0))?;
                            b.ret(StagedVal::u32(warpspec_abi::DISABLED))
                        } else {
                            b.ret(StagedVal::u32(0))
                        }
                    })?;
                }
                sw.default(|b| {
                    b.ret(StagedVal::u32(if role == Role::Build {
                        one(warpspec_abi::OVERFLOW)
                    } else {
                        warpspec_abi::FAULT_OVERFLOW
                    }))
                })
            })
        })
    })
}

fn invariants_fn(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    model: &CoreModel,
    words: u64,
) -> LR<()> {
    let mut codes = Vec::with_capacity(model.invariants.len());
    for i in 1..=model.invariants.len() {
        match u32::try_from(i)
            .ok()
            .filter(|c| c & (warpspec_abi::INV_EVAL_ERROR | warpspec_abi::INV_OVERFLOW) == 0)
        {
            Some(code) => codes.push(code),
            None => return l.no("more invariants than an invariant code holds"),
        }
    }
    carry(|held| {
        out.func("invariants_hold", U32, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            for ((_, stmts, v), &code) in model.invariants.iter().zip(&codes) {
                let s = s.clone();
                b.block(|b| {
                    let mut cx = Ctx::new(l, Role::Invariant(code), s, None, None);
                    held.hold(cx.stmts(b, stmts))?;
                    let holds = held.hold(cx.guard_value(v))?;
                    b.guard(holds, |b| b.ret(StagedVal::u32(code)))
                })?;
            }
            b.ret(StagedVal::u32(0))
        })
    })
}

/// `successors`: every slot walked once in order, each emission point calling the sink
fn successors_fn(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    model: &CoreModel,
    words: u64,
    checking: bool,
    runtime: bool,
) -> LR<()> {
    carry(|held| {
        out.func("successors", U32, true, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            if runtime {
                // the runtime does each numbered effect once per state expanded from here
                b.host_stmt(HostFn::ExpandBegin, vec![])?;
            }
            let count = b.let_typed("count", TypedVal::lit(0u32))?;
            for (i, slot) in model.slots.iter().enumerate() {
                let t = b.let_val("t", s.get())?;
                let stop = b.let_val("stop", StagedVal::bool(false))?;
                let sink = SinkWalk {
                    count: count.clone(),
                    stop,
                    checking,
                };
                let mut cx = Ctx::search(l, s.clone(), t, sink).numbering(i);
                // the slot runs inside a loop of one pass, which a failing check leaves early
                b.infinite_loop(|b| {
                    held.hold(cx.stmts(b, &slot.guard))?;
                    let ok = held.hold(cx.guard_value(&slot.guard_val))?;
                    b.if_then(ok, |b| held.hold(cx.stmts(b, &slot.body)))?;
                    b.break_loop()
                })?;
                held.hold(cx.numbered(i))?;
            }
            b.ret(count.get())
        })
    })
}

/// The two fingerprint mixers the CPU model uses, over the packed state or its VIEW key
fn fingerprints(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    words: u64,
    layout: &LayoutPlan,
) -> LR<()> {
    let (n, bits) = match (&l.view, &layout.view) {
        (Some(v), Some(schema)) => (v.words, schema.total_bits.bits()),
        _ => (words, layout.schema.total_bits.bits()),
    };
    let one = n == 1 && bits < 64;
    for (name, high) in [("fingerprint", false), ("fingerprint_hi", true)] {
        carry(|held| {
            out.func(name, Ty::Int(Int::U64), false, |f| {
                let s = f.param("s", words_ty(words), Pass::Ref)?;
                let mut b = f.body();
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
                        [(30, 0xbf58_476d_1ce4_e5b9), (27, 0x94d0_49bb_1331_11eb)],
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
    h: &warpspec_lir::build::StagedLocal,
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

/// What the model does with the checker's runtime: Init's effects `rt_start` does again, each
/// at its place in Init's order, and how the search must run
struct RuntimePlan {
    start: Vec<(u64, StartEffect)>,
    one_worker: bool,
    prints: bool,
    recovery: RecoveryEffects,
}

/// One effect `rt_start` does
enum StartEffect {
    Set(i64, i64),
    Print(Vec<String>),
}

/// The last number through each slot when each effect of Next's slots is numbered from 1 in
/// slot order and walk order, as the checker's runtime knows them, leaving out effects inside
/// a run-time loop, which have none. Each slot walk numbers its effects in the same order and
/// checks it reaches its cut (`Ctx::numbered`)
fn effect_cuts(model: &CoreModel) -> Vec<u64> {
    fn count(stmts: &[CoreStmt]) -> u64 {
        stmts
            .iter()
            .map(|s| match s {
                CoreStmt::Effect(_) => 1,
                CoreStmt::If {
                    then_branch,
                    else_branch,
                    ..
                } => count(then_branch) + count(else_branch),
                CoreStmt::Fork { branches } => branches.iter().map(|b| count(b)).sum(),
                CoreStmt::Let { .. }
                | CoreStmt::Check { .. }
                | CoreStmt::Loop { .. }
                | CoreStmt::Thunk { .. }
                | CoreStmt::Force { .. }
                | CoreStmt::AssignVar { .. }
                | CoreStmt::Prune { .. }
                | CoreStmt::Emit { .. } => 0,
            })
            .sum()
    }
    model
        .slots
        .iter()
        .scan(0, |next, slot| {
            *next += count(&slot.guard) + count(&slot.body);
            Some(*next)
        })
        .collect()
}

/// The runtime the model calls, or none when it calls none
fn runtime_plan(
    model: &CoreModel,
    input: &CompilerInput<'_>,
    init: &init::InitStates,
    through: &[u64],
) -> Result<Option<RuntimePlan>, DeclineReason> {
    if !needs_runtime(model) {
        return Ok(None);
    }
    let int = |v: &CanonValue| match v.node() {
        Node::Int(i) => Some(i64::from(i)),
        _ => None,
    };
    let index = |k: &StartupRegister| match k {
        StartupRegister::Index(i) => Some(*i),
        StartupRegister::Named(_) => None,
    };
    // the search starts from the registers startup left; one holding no integer is never
    // read as the search runs (the specializer declines that read), so it is left out
    let mut start: Vec<(u64, StartEffect)> = input
        .startup
        .registers
        .iter()
        .filter_map(|(k, v)| {
            let v = v.as_ref().ok().and_then(int)?;
            Some((0, StartEffect::Set(index(k)?, v)))
        })
        .collect();
    let seeds = start.len();
    for (at, e) in &init.start {
        start.push((
            *at,
            match e {
                init::Start::Set(k, v) => match (index(k), int(v)) {
                    (Some(i), Some(v)) => StartEffect::Set(i, v),
                    _ => {
                        return Err(DeclineReason::UnsupportedEffect {
                            op: None,
                            why: "an Init that sets a register to no integer, which the run \
                                  replays"
                                .into(),
                        });
                    }
                },
                init::Start::Print(parts) => StartEffect::Print(parts.clone()),
            },
        ));
    }
    let mut writes = init.writes_registers;
    let mut prints = start
        .iter()
        .any(|(_, e)| matches!(e, StartEffect::Print(_)));
    for slot in &model.slots {
        for stmts in [&slot.guard, &slot.body] {
            walk_stmts(stmts, &mut |s| match s {
                CoreStmt::Effect(CoreEffect::WriteRegister { .. }) => writes = true,
                CoreStmt::Effect(CoreEffect::Print { .. } | CoreEffect::PrintT { .. }) => {
                    prints = true;
                }
                _ => {}
            });
        }
    }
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
        one_worker: writes,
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
                        StagedVal::u64(*at),
                        StagedVal::i64(*i),
                        StagedVal::i64(*v),
                    ],
                )?,
                StartEffect::Print(parts) => {
                    let tok = b.let_val(
                        "tok",
                        StagedVal::host(HostFn::PrBegin, vec![on(), StagedVal::u64(*at)])?,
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
