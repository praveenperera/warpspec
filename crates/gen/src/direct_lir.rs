//! Opt-in lowering from a staged model, independent of the generated Rust file

mod hashes;
mod live;
mod scalar;
use crate::{
    Args, InitStop, Model, Slot,
    emit::{self, FaultStage},
    stage::{self, Kind, Mult, Raise},
};
use clap::Parser;
use scalar::Values;
use std::{ffi::OsString, fmt};
use warpspec_abi as abi;
use warpspec_lir::{
    build::{
        BlockBuilder, BuildError, BuildResult as R, ModuleBuilder, StagedArg as Arg, StagedLocal,
        StagedVal as Val, TypedVal, abi as packed, state,
    },
    ir::{Int, Intern, Module, Pass, Ty},
};

/// A staged construct that cannot yet be represented by the direct backend
#[derive(Debug)]
pub struct DirectLowerUnsupported(pub String);
impl fmt::Display for DirectLowerUnsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for DirectLowerUnsupported {}

/// Stage generator arguments once for comparison with the legacy model
pub fn stage_model(
    args: impl IntoIterator<Item = impl Into<OsString> + Clone>,
) -> color_eyre::Result<(Model, crate::Report)> {
    stage_with_handles(args, &[])
}

/// Stage with the specified variables stored as arena handles for representation parity tests
pub fn stage_with_handles(
    args: impl IntoIterator<Item = impl Into<OsString> + Clone>,
    handles: &[&str],
) -> color_eyre::Result<(Model, crate::Report)> {
    let mut args = Args::try_parse_from(args)?;
    crate::const_eval::begin_generation();
    crate::ty::NULLABLE_RECORDS.set(crate::ty::Nullable::Variant);
    stage::DYN_WANT.with(|w| w.borrow_mut().clear());
    stage::SPARSIFIED.with(|s| s.borrow_mut().clear());
    stage::UNROLLED_MEMBERS.with(|u| u.set(false));
    for name in handles {
        args.dyn_vars
            .insert((*name).into(), "explicit handle representation".into());
    }
    crate::compile::generate(&args)
}

/// Render the reference model from exactly the same staging decisions
pub fn reference_source(model: &Model, report: &crate::Report) -> String {
    emit::file(model, report)
}

/// Lower without rendering or parsing a Rust model, or refuse the entire model
pub fn lower(m: &Model) -> Result<Module, DirectLowerUnsupported> {
    stage::emitting_sites(&m.sites, || build(m)).map_err(|e| DirectLowerUnsupported(e.to_string()))
}

fn refuse<T>(why: &str) -> R<T> {
    Err(BuildError::InvalidMeta(why.into()))
}
const U32: Ty = Ty::Int(Int::U32);
const U64: Ty = Ty::Int(Int::U64);
fn array(n: u64) -> Ty {
    Ty::Array(Box::new(U64), n)
}

fn build(m: &Model) -> R<Module> {
    if m.rt.is_some() {
        return refuse("host effects");
    }
    if !m.init_pruned.is_empty() {
        return refuse("pruned initial check");
    }
    if m.slots.iter().any(|s| !s.cx.family.is_empty()) {
        return refuse("family cursor");
    }
    let mut out = ModuleBuilder::new();
    let words = m.layout.words as u64;
    let n = u32::try_from(m.slots.len())
        .map_err(|_| BuildError::InvalidMeta("too many slots".into()))?;
    let inv = &m.invariants.each;
    if inv.len() >= abi::INV_EVAL_ERROR.min(abi::INV_OVERFLOW) as usize {
        return refuse("too many invariants");
    }
    let one = matches!(inv.as_slice(),[i] if i.errors.is_empty()&&i.overflows.is_empty());
    out.set_init(
        words,
        m.init.iter().flatten().copied().collect(),
        m.init_generated as u64,
    )
    .set_check_deadlock(m.check_deadlock)
    .set_invariants(inv.iter().map(|i| i.name.clone()).collect(), one);
    if m.init_at
        .iter()
        .enumerate()
        .any(|(i, &at)| at as usize != i)
    {
        out.meta_mut().init_at = m.init_at.clone()
    }
    out.meta_mut().view = m.view.is_some();
    match &m.init_error {
        Some(InitStop::View) => out.meta_mut().view_init_error = true,
        Some(InitStop::Eval(reason)) => out.meta_mut().init_error = reason.clone(),
        Some(InitStop::Constraint(reason)) => out.meta_mut().init_constraint_error = reason.clone(),
        None => {}
    }
    out.meta_mut().pruned_checks = m.slots.iter().any(|s| s.pruned.is_some());
    if m.view.is_none()
        && m.canon.is_none()
        && words == 1
        && m.layout.used_bits(0) < 64
        && let Some(bits) = m.layout.dense_key_bits()
    {
        out.meta_mut().dense_key_bits = bits;
        out.add_u32_const("DENSE_KEY_BITS", bits)?;
    }
    if let Some(p) = &m.intern {
        if !p.lazies.is_empty() {
            return refuse("lazy arena sets");
        }
        let (seed, seed_strs) = warpspec_intern::gm::encode_seed(&p.ops);
        out.set_intern(Intern {
            order: p.order.clone(),
            seed,
            seed_strs,
            lazies: vec![],
            perms: vec![],
        });
        for (i, t) in p.tables.iter().enumerate() {
            out.add_u32_table(format!("UH{i}"), t)?;
        }
    }
    out.add_abi_model_consts()?;
    out.add_u64_const("W", words)?;
    out.add_u64_const("SLOTS", u64::from(n))?;
    out.add_bool_const("SYMMETRY", m.canon.is_some())?;
    out.add_bool_const("INIT_ERROR", out.meta().view_init_error)?;
    out.add_u64_const("INIT_GENERATED", m.init_generated as u64)?;
    out.add_bool_const("CHECK_DEADLOCK", m.check_deadlock)?;
    out.add_bool_const("INV_ONE_CODE", one)?;
    out.add_bool_const("VIEW", m.view.is_some())?;
    out.add_bool_const("HAS_PRUNED_CHECKS", out.meta().pruned_checks)?;
    let masks = u64::from(n.div_ceil(64).max(1));
    out.add_u64_const("MASK_WORDS", masks)?;
    out.func("enabled", array(masks), false, |f| {
        let s = f.param("s", array(words), Pass::Ref)?;
        let mut b = f.body();
        let mask = b.let_val("mask", Val::fill(Val::u64(0), masks))?;
        for (i, sl) in m.slots.iter().enumerate() {
            let roots: Vec<_> = sl.cx.pre.iter().map(String::as_str).collect();
            b.block(|b| {
                let v = Values::bind(b, s.get(), &emit::needed(&sl.cx.stmts, &roots))?;
                let on = Val::all(roots.iter().map(|x| v.cond(x)).collect::<R<_>>()?)?;
                let w = mask.place().index(Val::u64(i as u64 / 64))?;
                let bit = on.cast(Int::U64)?.shift_left(Val::u64(i as u64 % 64))?;
                b.assign(w.clone(), w.get().bit_or(bit)?)
            })?;
        }
        b.ret(mask.get())
    })?;
    if let Some(view) = m.view.as_ref().filter(|v| !v.ok.is_true()) {
        out.func("view_ok", Ty::Bool, false, |f| {
            let s = f.param("s", array(words), Pass::Ref)?;
            let mut b = f.body();
            let stmts = emit::needed(&view.stmts, &[view.ok.code()]);
            let vars = Values::bind(&mut b, s.get(), &stmts)?;
            b.ret(vars.cond(view.ok.code())?)
        })?;
    }
    for mode in [Mode::Build, Mode::Fault] {
        out.func(
            match mode {
                Mode::Build => "build",
                Mode::Fault => "fault",
            },
            U32,
            false,
            |f| {
                let s = f.param("s", array(words), Pass::Ref)?;
                let t = f.param("t", array(words), Pass::RefMut)?;
                let k = f.param("k", U32, Pass::Value)?;
                f.body().switch(k.get(), |sw| {
                    for (i, sl) in m.slots.iter().enumerate() {
                        sw.arm(&[i as i128], |b| slot(b, m, sl, s.get(), &t, mode))?;
                    }
                    sw.default(|b| {
                        b.ret(Val::u32(match mode {
                            Mode::Build => abi::OVERFLOW,
                            Mode::Fault => abi::FAULT_OVERFLOW,
                        }))
                    })
                })
            },
        )?;
    }
    for name in ["invariants_hold", "invariant_failed"] {
        out.func(name, U32, false, |f| {
            let s = f.param("s", array(words), Pass::Ref)?;
            let k = if name == "invariant_failed" {
                Some(f.param("k", U32, Pass::Value)?)
            } else {
                None
            };
            let mut b = f.body();
            let roots: Vec<_> = inv
                .iter()
                .flat_map(|i| {
                    std::iter::once(i.holds.code())
                        .chain(i.errors.iter().chain(&i.overflows).map(String::as_str))
                })
                .collect();
            let v = Values::bind(&mut b, s.get(), &emit::needed(&m.invariants.stmts, &roots))?;
            for (index, i) in inv.iter().enumerate() {
                let code = u32::try_from(index + 1)
                    .map_err(|_| BuildError::InvalidMeta("invariant index".into()))?;
                let check = |b: &mut BlockBuilder<'_, '_>| {
                    for (conds, flag) in [
                        (&i.overflows, abi::INV_OVERFLOW),
                        (&i.errors, abi::INV_EVAL_ERROR),
                    ] {
                        for c in conds {
                            b.guard(v.cond(c)?, |b| b.ret(Val::u32(code | flag)))?;
                        }
                    }
                    b.guard(v.cond(i.holds.code())?, |b| b.ret(Val::u32(code)))
                };
                if let Some(k) = &k {
                    b.if_then(k.get().eq(Val::u32(code))?, check)?
                } else {
                    check(&mut b)?
                }
            }
            b.ret(Val::u32(0))
        })?;
    }
    out.func("successors", U32, true, |f| {
        let s = f.param("s", array(words), Pass::Ref)?;
        let mut b = f.body();
        let mask = b.let_val("mask", b.call("enabled", vec![Arg::local_ref(&s)])?)?;
        let count = b.let_typed("count", TypedVal::lit(0u32))?;
        b.for_range("k", TypedVal::lit(0u32), TypedVal::lit(n), |b, k| {
            let k = k.into_val();
            let word = mask
                .get()
                .index(k.clone().shift_right(Val::u32(6))?.cast(Int::U64)?)?;
            let bit = Val::u64(1).shift_left(k.clone().bit_and(Val::u32(63))?)?;
            b.guard(word.bit_and(bit)?.ne(Val::u64(0))?, |b| b.continue_loop())?;
            let t = b.let_val("t", s.get())?;
            let r = b.let_val(
                "r",
                b.call(
                    "build",
                    vec![Arg::local_ref(&s), Arg::local_ref(&t), Arg::value(k)],
                )?,
            )?;
            let outcome = packed::build_outcome(TypedVal::from_val(r.get())?).into_val();
            b.guard(outcome.clone().ne(Val::u32(abi::DISABLED))?, |b| {
                b.continue_loop()
            })?;
            let raw = packed::build_raw_count(TypedVal::from_val(r.get())?);
            let wide = raw.clone().eq(TypedVal::lit(0u32));
            let copies = wide.clone().select(TypedVal::lit(1u32), raw);
            let total = packed::saturating_add_u32(b, count.get(), copies.clone())?;
            b.assign_typed(&count, total)?;
            b.for_range("copy", TypedVal::lit(0u32), copies, |b, _| {
                b.sink_generated()?;
                b.if_then(outcome.clone().eq(Val::u32(abi::BUILT))?, |b| {
                    b.sink_emit(t.get())
                })?;
                b.if_then(outcome.clone().eq(Val::u32(abi::OVERFLOW))?, |b| {
                    b.sink_overflow()
                })
            })?;
            // a single representative suffices when its invariant already fails
            b.if_then(wide, |b| {
                if m.wide_forks {
                    let failed = b
                        .call("invariants_hold", vec![Arg::local_ref(&t)])?
                        .ne(Val::u32(0))?;
                    let report = outcome
                        .eq(Val::u32(abi::BUILT))?
                        .and(failed)?
                        .logical_not()?;
                    b.if_then(report, |b| b.sink_overflow())
                } else {
                    b.sink_overflow()
                }
            })
        })?;
        b.ret(count.get())
    })?;
    if m.canon.is_some() {
        crate::sym::direct::canon(&mut out, &m.layout, &m.sym_gens)?;
    }
    hashes::build(&mut out, m, words)?;
    if m.live.on() {
        live::build(&mut out, m, words)?;
    }
    out.finish()
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Build,
    Fault,
}

fn fault(kind: Kind, stage: FaultStage) -> u32 {
    let flag = match stage {
        FaultStage::Next => 0,
        FaultStage::Constraint => abi::FAULT_CONSTRAINT,
        FaultStage::ActionConstraint => abi::FAULT_ACTION_CONSTRAINT,
    };
    flag | match kind.stopping() {
        Kind::Assert => abi::FAULT_ASSERT,
        Kind::Error(r) => {
            abi::FAULT_EVAL
                | match r {
                    Raise::Core => 0,
                    Raise::Module => abi::FAULT_MODULE,
                    Raise::Undefined => abi::FAULT_UNDEFINED,
                    Raise::Unknown => abi::FAULT_UNKNOWN,
                }
        }
        _ => abi::FAULT_OVERFLOW,
    }
}

fn slot(
    b: &mut BlockBuilder<'_, '_>,
    m: &Model,
    sl: &Slot,
    s: Val,
    t: &StagedLocal,
    mode: Mode,
) -> R<()> {
    let plan = emit::slot_checks(m, sl);
    let mult = Mult::of(&sl.cx.mult).map_err(BuildError::InvalidMeta)?;
    let v = Values::bind(b, s, &plan.statements(m, sl, &mult))?;
    let disabled = if mode == Mode::Fault {
        0
    } else {
        abi::DISABLED
    };
    for c in &sl.cx.post {
        b.guard(v.cond(c)?, |b| b.ret(Val::u32(disabled)))?;
    }
    let count = if mode == Mode::Fault || sl.cx.probe {
        Val::u32(1)
    } else {
        v.count(b, mult)?
    };
    let packed = |outcome: abi::BuildOutcome| {
        count
            .clone()
            .shift_left(Val::u32(abi::COUNT_SHIFT))?
            .bit_or(Val::u32(outcome.to_bits()))
    };
    let stop = |b: &mut BlockBuilder<'_, '_>, cond: &str, kind, site, stage| {
        b.guard(v.cond(cond)?, |b| {
            if mode == Mode::Fault {
                return b.ret(Val::u32(fault(kind, stage)));
            }
            b.assign(t.place().index(Val::u64(0))?, Val::u64(site))?;
            b.ret(packed(abi::BuildOutcome::Overflow)?)
        })
    };
    if sl.cx.probe {
        for (i, (c, k)) in sl.cx.checks.iter().enumerate() {
            stop(
                b,
                c.code(),
                *k,
                emit::check_site(sl, i, *k),
                FaultStage::Next,
            )?;
        }
        return b.ret(Val::u32(disabled));
    }
    let prune = |b: &mut BlockBuilder<'_, '_>, c: &str| {
        b.guard(v.cond(c)?, |b| {
            b.ret(if mode == Mode::Fault {
                Val::u32(0)
            } else {
                packed(abi::BuildOutcome::Constrained)?
            })
        })
    };
    let group = |b: &mut BlockBuilder<'_, '_>, stops: Vec<emit::Stop>, prunes: Vec<String>| {
        for (c, k, site, stage) in stops {
            stop(b, &c, k, site, stage)?;
        }
        for c in prunes {
            prune(b, &c)?;
        }
        Ok(())
    };
    group(b, plan.stops_next, plan.cons)?;
    group(b, plan.pre_constraint, vec![])?;
    if let Some(c) = &sl.constraint {
        for (cond, k) in &c.checks {
            stop(
                b,
                cond.code(),
                *k,
                stage::generated_site_of(k.stopping()),
                FaultStage::Constraint,
            )?;
        }
        prune(b, c.holds.code())?;
    }
    group(b, plan.stops_action, plan.action_cons)?;
    group(b, plan.stops_fp, plan.fp_cons)?;
    group(b, plan.ovf, vec![])?;
    let check_view = m.view.as_ref().is_some_and(|v| !v.ok.is_true());
    if mode == Mode::Fault {
        return b.ret(Val::u32(if check_view { abi::FAULT_OVERFLOW } else { 0 }));
    }
    write(b, t, &v, &sl.writes)?;
    if check_view {
        b.guard(b.call("view_ok", vec![Arg::local_ref(t)])?, |b| {
            b.assign(t.place().index(Val::u64(0))?, Val::u64(abi::NO_SITE))?;
            b.ret(packed(abi::BuildOutcome::Overflow)?)
        })?;
    }
    b.ret(packed(abi::BuildOutcome::Built)?)
}

fn write(
    b: &mut BlockBuilder<'_, '_>,
    t: &StagedLocal,
    v: &Values,
    writes: &[(usize, u32, u32, String)],
) -> R<()> {
    let (_, words) = t
        .ty()
        .array()
        .ok_or_else(|| BuildError::InvalidLayout("state".into()))?;
    for (w, off, width, raw) in writes {
        if *width != 0 {
            state::write(
                b,
                t.place(),
                state::Leaf::new(words, *w as u64, *off, *width)?,
                v.word(raw)?,
            )?;
        }
    }
    Ok(())
}
