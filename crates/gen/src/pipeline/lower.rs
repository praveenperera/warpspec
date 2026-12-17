//! Single lowering pass from `CoreModel` and `LayoutPlan` to verified `warpspec-lir`
//!
//! The ordered ANF model lowers once into an LIR module with the slot protocol every backend
//! runs: Init's states enumerated at compile time ([`init`]), one `build` per slot whose
//! cursor names the emission it returns at ([`walk`]), `fault` over the same walk,
//! `invariants_hold`, `pruned` for a verdict model that drops states a CONSTRAINT prunes, and
//! `successors` and the fingerprints over them. The module is then verified for its purpose:
//! a verdict module must keep the pruned checks, a probe may leave them out
//!
//! Values live in registers in the forms [`rep`] gives each sort, and state variables in
//! the bits their layout gives ([`state`]). What these forms cannot hold (symmetry, a VIEW,
//! liveness, sequences of varying length, interned values, runtime effects) is declined,
//! for the interpreter to check

mod init;
mod rep;
mod state;
mod walk;

use warpspec_lir::build::abi::build_outcome;
use warpspec_lir::build::{
    BlockBuilder, BuildError, BuildResult, ModuleBuilder, StagedArg, StagedVal, TypedVal,
};
use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::{Int, Pass, Ty};
use warpspec_lir::{verify, verify_probe};
use warpspec_sema::startup::CompilerInput;

use self::rep::{Rep, Universes};
use self::state::Field;
use self::walk::{Ctx, Cursor, Lowering, Role, SinkWalk, ViewKey, one};
use super::types::{
    CompileOptions, CompiledArtifact, CoreModel, CoreStmt, DeclineReason, LayoutPlan, ModelPurpose,
};

fn unsupported(why: impl Into<String>) -> DeclineReason {
    DeclineReason::UnsupportedFeature { why: why.into() }
}

fn words_ty(n: u64) -> Ty {
    Ty::Array(Box::new(Ty::Int(Int::U64)), n)
}

const U32: Ty = Ty::Int(Int::U32);

/// Lowers `model` into a verified LIR module for `opts.purpose`, or declines it
pub fn lower(
    model: &CoreModel,
    input: &CompilerInput<'_>,
    layout: &LayoutPlan,
    opts: &CompileOptions,
) -> Result<CompiledArtifact, DeclineReason> {
    if layout.has_symmetry || input.plan.symmetry.is_some() {
        return Err(unsupported("SYMMETRY"));
    }
    if layout.has_liveness {
        return Err(unsupported("a liveness PROPERTY"));
    }
    if layout.schema.uses_intern {
        return Err(unsupported("interned values"));
    }
    let words = layout.schema.state_words;
    if words == 0 || layout.schema.vars.is_empty() {
        return Err(unsupported("a state of no variables"));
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
            });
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
        });
    }
    let pruned_checks = !model.invariants.is_empty()
        && model
            .slots
            .iter()
            .any(|s| prunes(&s.guard) || prunes(&s.body));
    let checking = pruned_checks && opts.purpose == ModelPurpose::VerdictReady;
    let l = Lowering {
        u: &u,
        fields: &fields,
        var_reps: &var_reps,
        sites: &model.fault_sites,
        tree: &input.startup.tree,
        view,
        decline: Default::default(),
    };
    if l.view.is_some() {
        initial_views(&l, &init, words)?;
    }
    let m = match module(&l, model, input, layout, &init, pruned_checks, checking) {
        Ok(m) => m,
        Err(e) => {
            return Err(l
                .decline
                .into_inner()
                .unwrap_or_else(|| unsupported(format!("the LIR module does not build: {e}"))));
        }
    };
    let malformed =
        |e: warpspec_lir::VerifyError| unsupported(format!("the LIR module does not verify: {e}"));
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
) -> Result<Option<ViewKey<'m>>, DeclineReason> {
    let (Some((stmts, values)), Some(schema)) = (&model.view, &layout.view) else {
        return match (&model.view, &layout.view, &input.plan.view) {
            (None, None, None) => Ok(None),
            _ => Err(unsupported(
                "a VIEW the model and the layout do not both give",
            )),
        };
    };
    if values.len() != schema.vars.len() || schema.state_words == 0 {
        return Err(unsupported(
            "a VIEW whose values the view layout does not place one each",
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
            });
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
fn initial_views(
    l: &Lowering<'_>,
    init: &init::InitStates,
    words: u64,
) -> Result<(), DeclineReason> {
    let built = (|| {
        let mut out = ModuleBuilder::new();
        out.func("view_fault", U32, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let mut cx = Ctx::new(l, Role::Fault, s, None, None);
            cx.view_fault(&mut b)?;
            b.ret(StagedVal::u32(0))
        })?;
        out.finish()
    })();
    let m = built.map_err(|e| {
        l.decline
            .borrow_mut()
            .take()
            .unwrap_or_else(|| unsupported(format!("the VIEW check does not build: {e}")))
    })?;
    let it =
        Interp::new(&m).map_err(|e| unsupported(format!("the VIEW check does not run: {e}")))?;
    for s in init.words.chunks_exact(words as usize) {
        let state = Value::Array(
            s.iter()
                .map(|w| Value::int(Int::U64, i128::from(*w)))
                .collect(),
        );
        let code = it
            .call("view_fault", &mut [state], None)
            .map_err(|e| unsupported(format!("the VIEW check does not run: {e}")))?;
        if code.bits() != Some(0) {
            return Err(unsupported("a VIEW that fails on an initial state"));
        }
    }
    Ok(())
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
    pruned_checks: bool,
    checking: bool,
) -> BuildResult<warpspec_lir::ir::Module> {
    let words = layout.schema.state_words;
    let slots = u32::try_from(model.slots.len())
        .map_err(|_| BuildError::InvalidMeta("too many slots".into()))?;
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
        meta.view = l.view.is_some();
        if checking {
            meta.pruned_lowered = true;
            meta.pruned_property = warpspec_abi::PRUNED_PROPERTY;
            meta.pruned_truncated = warpspec_abi::PRUNED_TRUNCATED;
        }
    }
    if checking {
        out.set_pruned_trace(Err(
            "a pruned state prints through the interpreter's replay".into(),
        ));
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
                        let mut cx = Ctx::new(l, role, s, Some(t), Some(cursor));
                        cx.stmts(b, &slot.guard)?;
                        let ok = cx.guard_value(&slot.guard_val)?;
                        b.if_then(ok, |b| cx.stmts(b, &slot.body))?;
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
        })?;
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
    successors_fn(&mut out, l, model, words, checking)?;
    fingerprints(&mut out, l, words, layout)?;
    out.finish()
}

fn invariants_fn(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    model: &CoreModel,
    words: u64,
) -> BuildResult<()> {
    out.func("invariants_hold", U32, false, |f| {
        let s = f.param("s", words_ty(words), Pass::Ref)?;
        let mut b = f.body();
        for (i, (_, stmts, v)) in model.invariants.iter().enumerate() {
            let code = u32::try_from(i + 1)
                .ok()
                .filter(|c| c & (warpspec_abi::INV_EVAL_ERROR | warpspec_abi::INV_OVERFLOW) == 0)
                .ok_or_else(|| BuildError::InvalidMeta("too many invariants".into()))?;
            let s = s.clone();
            b.block(|b| {
                let mut cx = Ctx::new(l, Role::Invariant(code), s, None, None);
                cx.stmts(b, stmts)?;
                let holds = cx.guard_value(v)?;
                b.guard(holds, |b| b.ret(StagedVal::u32(code)))
            })?;
        }
        b.ret(StagedVal::u32(0))
    })
}

/// `successors`: every slot walked once in order, each emission point calling the sink
fn successors_fn(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    model: &CoreModel,
    words: u64,
    checking: bool,
) -> BuildResult<()> {
    out.func("successors", U32, true, |f| {
        let s = f.param("s", words_ty(words), Pass::Ref)?;
        let mut b = f.body();
        let count = b.let_typed("count", TypedVal::lit(0u32))?;
        for slot in &model.slots {
            let t = b.let_val("t", s.get())?;
            let stop = b.let_val("stop", StagedVal::bool(false))?;
            let sink = SinkWalk {
                count: count.clone(),
                stop,
                checking,
            };
            let mut cx = Ctx::search(l, s.clone(), t, sink);
            // the slot runs inside a loop of one pass, which a failing check leaves early
            b.infinite_loop(|b| {
                cx.stmts(b, &slot.guard)?;
                let ok = cx.guard_value(&slot.guard_val)?;
                b.if_then(ok, |b| cx.stmts(b, &slot.body))?;
                b.break_loop()
            })?;
        }
        b.ret(count.get())
    })
}

/// The two fingerprint mixers the CPU model uses, over the packed state or its VIEW key
fn fingerprints(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    words: u64,
    layout: &LayoutPlan,
) -> BuildResult<()> {
    let (n, bits) = match (&l.view, &layout.view) {
        (Some(v), Some(schema)) => (v.words, schema.total_bits.bits()),
        _ => (words, layout.schema.total_bits.bits()),
    };
    let one = n == 1 && bits < 64;
    for (name, high) in [("fingerprint", false), ("fingerprint_hi", true)] {
        out.func(name, Ty::Int(Int::U64), false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let key = if l.view.is_some() {
                let key = b.let_val("key", StagedVal::fill(StagedVal::u64(0), n))?;
                let mut cx = Ctx::new(l, Role::Fingerprint, s, None, None);
                cx.view_key(&mut b, &key)?;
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
