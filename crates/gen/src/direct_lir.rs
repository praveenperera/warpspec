//! Lowering from a staged model, independent of the generated Rust file

pub(crate) mod decoder;
mod hashes;
mod live;
mod pruned;
mod runtime;
mod scalar;
use crate::{
    Args, InitStop, Model, Slot,
    emit::{self, FaultStage},
    stage,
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

/// Stage without effects using the CLI representation and code-size retries
#[doc(hidden)]
pub fn stage_model(
    args: impl IntoIterator<Item = impl Into<OsString> + Clone>,
) -> color_eyre::Result<(Model, crate::Report)> {
    stage_with_handles(args, &[])
}

/// Stage with the specified variables stored as arena handles for representation parity tests
#[doc(hidden)]
pub fn stage_with_handles(
    args: impl IntoIterator<Item = impl Into<OsString> + Clone>,
    handles: &[&str],
) -> color_eyre::Result<(Model, crate::Report)> {
    let mut args = Args::try_parse_from(args)?;
    args.no_effects = true;
    for name in handles {
        args.dyn_vars
            .insert((*name).into(), "explicit handle representation".into());
    }
    crate::compile::generate_nullable(&args).map(|(m, r, _)| (m, r))
}

/// Build a non-verdict probe without discarded-state checks
pub fn lower_skipping_pruned_checks(m: &Model) -> Result<Module, DirectLowerUnsupported> {
    stage::emitting_sites(&m.sites, || build(m, Pruned::Omit))
        .map_err(|e| DirectLowerUnsupported(e.to_string()))
}

/// Build a verdict module with discarded-state checks and trace decoders
pub fn lower(m: &Model) -> Result<Module, DirectLowerUnsupported> {
    stage::emitting_sites(&m.sites, || build(m, Pruned::Keep))
        .map_err(|e| DirectLowerUnsupported(e.to_string()))
}
#[derive(Clone, Copy, PartialEq)]
enum Pruned {
    Keep,
    Omit,
}

fn refuse<T>(why: &str) -> R<T> {
    Err(BuildError::InvalidMeta(why.into()))
}
const U32: Ty = Ty::Int(Int::U32);
const U64: Ty = Ty::Int(Int::U64);
fn array(n: u64) -> Ty {
    Ty::Array(Box::new(U64), n)
}

fn build(m: &Model, pruned: Pruned) -> R<Module> {
    let depth = m.slots.iter().map(|s| s.cx.family.len()).max().unwrap_or(0) as u64;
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
    if !m.init_pruned.is_empty()
        || m.init_at
            .iter()
            .enumerate()
            .any(|(i, &at)| at as usize != i)
    {
        out.meta_mut().init_at = m.init_at.clone()
    }
    out.meta_mut().view = m.view.is_some();
    out.meta_mut().tlc_action_ids = m.slots.iter().map(|s| s.cx.act.id).collect();
    match &m.init_error {
        Some(InitStop::View) => out.meta_mut().view_init_error = true,
        Some(InitStop::Eval(reason)) => out.meta_mut().init_error = reason.clone(),
        Some(InitStop::Constraint(reason)) => out.meta_mut().init_constraint_error = reason.clone(),
        None => {}
    }
    out.meta_mut().pruned_checks =
        !m.init_pruned.is_empty() || m.slots.iter().any(|s| s.pruned.is_some());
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
        let (seed, seed_strs) = warpspec_intern::gm::encode_seed(&p.ops);
        out.set_intern(Intern {
            order: p.order.clone(),
            seed,
            seed_strs,
            lazies: p.lazies.clone(),
            perms: m
                .canon
                .as_ref()
                .map(crate::sym::direct::permutations)
                .unwrap_or_default(),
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
    if let Some(rt) = &m.rt {
        runtime::start(&mut out, rt)?;
    }
    let masks = u64::from(n.div_ceil(64).max(1));
    out.add_u64_const("MASK_WORDS", masks)?;
    out.func("enabled", array(masks), false, |f| {
        let s = f.param("s", array(words), Pass::Ref)?;
        let mut b = f.body();
        let mask = b.let_val("mask", Val::fill(Val::u64(0), masks))?;
        let mut v = Values::default();
        let mut group = emit::Block::default();
        let mut bindings = 0;
        for (i, sl) in m.slots.iter().enumerate() {
            if bindings >= emit::ENABLED_LETS {
                bindings = 0;
                v = Values::default();
                group = emit::Block::default();
            }
            let roots: Vec<_> = sl.cx.pre.iter().map(stage::Root::as_str).collect();
            bindings += v.shared(
                &mut b,
                s.get(),
                &mut group,
                &emit::needed(&sl.cx.stmts, &roots),
            )?;
            b.block(|b| {
                let on = Val::all(sl.cx.pre.iter().map(|x| v.cond(x)).collect::<R<_>>()?)?;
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
            b.ret(vars.check(&view.ok)?)
        })?;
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
                        .chain(i.errors.iter().chain(&i.overflows).map(stage::Root::as_str))
                })
                .collect();
            let mut vars = if m.rt.is_none() {
                Values::bind(&mut b, s.get(), &emit::needed(&m.invariants.stmts, &roots))?
            } else {
                Values::default()
            };
            for (index, i) in inv.iter().enumerate() {
                let code = u32::try_from(index + 1)
                    .map_err(|_| BuildError::InvalidMeta("invariant index".into()))?;
                let statements = if let Some(rt) = &m.rt {
                    let roots: Vec<_> = std::iter::once(i.holds.code())
                        .chain(i.errors.iter().chain(&i.overflows).map(stage::Root::as_str))
                        .chain(rt.invariants[index].iter().map(String::as_str))
                        .collect();
                    emit::needed(&m.invariants.stmts, &roots)
                } else {
                    vec![]
                };
                let check = |b: &mut BlockBuilder<'_, '_>, v: &Values| {
                    for (conds, flag) in [
                        (&i.overflows, abi::INV_OVERFLOW),
                        (&i.errors, abi::INV_EVAL_ERROR),
                    ] {
                        for c in conds {
                            b.guard(v.cond(c)?, |b| b.ret(Val::u32(code | flag)))?;
                        }
                    }
                    b.guard(v.check(&i.holds)?, |b| b.ret(Val::u32(code)))
                };
                if let Some(k) = &k {
                    b.if_then(k.get().eq(Val::u32(code))?, |b| {
                        let v = vars.clone().extend(b, s.get(), None, &statements)?;
                        check(b, &v)
                    })?
                } else {
                    vars = vars.extend(&mut b, s.get(), None, &statements)?;
                    check(&mut b, &vars)?
                }
            }
            b.ret(Val::u32(0))
        })?;
    }
    if depth > 0 {
        out.add_u64_const("FAM", depth)?;
        out.func("cursor_done", Ty::Bool, false, |f| {
            let it = f.param("it", array(depth), Pass::Ref)?;
            f.body().ret(Val::all(
                (0..depth)
                    .map(|j| it.get().index(Val::u64(j))?.eq(Val::u64(0)))
                    .collect::<R<_>>()?,
            )?)
        })?;
    }
    if let Some(plan) = m.canon.as_ref().filter(|_| !m.interned.is_empty()) {
        crate::sym::direct::orbit(&mut out, words, plan)?;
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
                let cursor = if depth > 0 {
                    Some(f.param("it", array(depth), Pass::RefMut)?)
                } else {
                    None
                };
                f.body().switch(k.get(), |sw| {
                    for (i, sl) in m.slots.iter().enumerate() {
                        sw.arm(&[i as i128], |b| {
                            slot(b, m, sl, s.get(), &t, mode, cursor.as_ref())
                        })?;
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
    let checking = pruned == Pruned::Keep && out.meta().pruned_checks;
    if checking {
        pruned::build(&mut out, m, words, depth)?;
    } else if pruned == Pruned::Keep && m.slots.iter().any(|s| s.shown.is_some()) {
        let mut trace = warpspec_lir::ir::PrunedTrace::default();
        decoder::build(m, words, depth, &mut trace)?;
        out.set_pruned_trace(Ok(trace));
    }
    out.func("successors", U32, true, |f| {
        let s = f.param("s", array(words), Pass::Ref)?;
        let mut b = f.body();
        let mask = if m.rt.is_some() {
            b.host_stmt(warpspec_lir::ir::HostFn::ExpandBegin, vec![])?;
            None
        } else {
            Some(b.let_val("mask", b.call("enabled", vec![Arg::local_ref(&s)])?)?)
        };
        let count = b.let_typed("count", TypedVal::lit(0u32))?;
        b.for_range("k", TypedVal::lit(0u32), TypedVal::lit(n), |b, k| {
            let k = k.into_val();
            if let Some(mask) = &mask {
                let word = mask
                    .get()
                    .index(k.clone().shift_right(Val::u32(6))?.cast(Int::U64)?)?;
                let bit = Val::u64(1).shift_left(k.clone().bit_and(Val::u32(63))?)?;
                b.guard(word.bit_and(bit)?.ne(Val::u64(0))?, |b| b.continue_loop())?;
            }
            let cursor = if depth > 0 {
                Some(b.let_val("cursor", Val::fill(Val::u64(0), depth))?)
            } else {
                None
            };
            let iteration = |b: &mut BlockBuilder<'_, '_>| {
                let t = b.let_val("t", s.get())?;
                let from = if checking {
                    Some(
                        b.let_val(
                            "from",
                            cursor
                                .as_ref()
                                .map_or_else(|| Val::fill(Val::u64(0), 1), StagedLocal::get),
                        )?,
                    )
                } else {
                    None
                };
                let mut args = vec![
                    Arg::local_ref(&s),
                    Arg::local_ref(&t),
                    Arg::value(k.clone()),
                ];
                if let Some(c) = &cursor {
                    args.push(Arg::local_ref(c));
                }
                let r = b.let_val("r", b.call("build", args)?)?;
                let outcome = packed::build_outcome(TypedVal::from_val(r.get())?).into_val();
                b.if_then(outcome.clone().ne(Val::u32(abi::DISABLED))?, |b| {
                    let raw = packed::build_raw_count(TypedVal::from_val(r.get())?);
                    let wide = raw.clone().eq(TypedVal::lit(0u32));
                    let copies = wide.clone().select(TypedVal::lit(1u32), raw);
                    let total = packed::saturating_add_u32(b, count.get(), copies.clone())?;
                    b.assign_typed(&count, total)?;
                    b.for_range("copy", TypedVal::lit(0u32), copies.clone(), |b, _| {
                        b.sink_generated()?;
                        b.if_then(outcome.clone().eq(Val::u32(abi::BUILT))?, |b| {
                            b.sink_emit(t.get())
                        })?;
                        b.if_then(outcome.clone().eq(Val::u32(abi::OVERFLOW))?, |b| {
                            b.sink_overflow()
                        })
                    })?;
                    // the wide sentinel needs no second error beside a failing representative
                    let fork = b.let_val(
                        "fork",
                        wide.into_val()
                            .and(outcome.clone().ne(Val::u32(abi::OVERFLOW))?)?,
                    )?;
                    if m.wide_forks {
                        b.if_then(
                            fork.get().and(outcome.clone().eq(Val::u32(abi::BUILT))?)?,
                            |b| {
                                let ok = b
                                    .call("invariants_hold", vec![Arg::local_ref(&t)])?
                                    .eq(Val::u32(0))?;
                                b.assign_local(&fork, ok)
                            },
                        )?;
                    } else {
                        b.if_then(fork.get(), |b| b.sink_overflow())?;
                    }
                    if let Some(from) = from {
                        b.if_then(outcome.eq(Val::u32(abi::CONSTRAINED))?, |b| {
                            let code = b.let_val(
                                "code",
                                b.call(
                                    "pruned",
                                    vec![Arg::local_ref(&s), Arg::value(k), Arg::local_ref(&from)],
                                )?,
                            )?;
                            b.if_then(code.get().ne(Val::u32(0))?, |b| {
                                if m.wide_forks {
                                    b.assign_local(&fork, Val::bool(false))?;
                                }
                                b.for_range("copy", TypedVal::lit(0u32), copies, |b, _| {
                                    b.sink_pruned(code.get())
                                })
                            })
                        })?;
                    }
                    if m.wide_forks {
                        b.if_then(fork.get(), |b| b.sink_overflow())?;
                    }
                    Ok(())
                })
            };
            if let Some(c) = &cursor {
                b.infinite_loop(|b| {
                    iteration(b)?;
                    let done = b.call("cursor_done", vec![Arg::local_ref(c)])?;
                    b.if_then(done, |b| b.break_loop())
                })
            } else {
                iteration(b)
            }
        })?;
        b.ret(count.get())
    })?;
    if let Some(plan) = &m.canon {
        crate::sym::direct::canon(&mut out, words, plan)?;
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

fn slot(
    b: &mut BlockBuilder<'_, '_>,
    m: &Model,
    sl: &Slot,
    s: Val,
    t: &StagedLocal,
    mode: Mode,
    cursor: Option<&StagedLocal>,
) -> R<()> {
    let plan = emit::slot_checks(m, sl);
    let mult = &sl.copies;
    let mut v = Values::with_cursor(cursor.map(StagedLocal::get)).extend(
        b,
        s.clone(),
        None,
        &plan.statements(m, sl, mult),
    )?;
    let disabled = if mode == Mode::Fault {
        0
    } else {
        abi::DISABLED
    };
    if m.rt.is_some() {
        for c in &sl.cx.pre {
            b.guard(v.cond(c)?, |b| b.ret(Val::u32(disabled)))?;
        }
    }
    if let Some(cursor) = cursor {
        v.advance(b, s, cursor, &sl.cx.family)?;
    }
    for probe in &sl.early_probes {
        let reach = v.reached(probe.family_len)?.and(Val::all(
            probe.guards.iter().map(|c| v.cond(c)).collect::<R<_>>()?,
        )?)?;
        b.if_then(reach, |b| {
            for (ok, kind, ix) in &probe.checks {
                b.guard(v.check(ok)?, |b| {
                    if mode == Mode::Fault {
                        return b.ret(Val::u32(
                            abi::FaultKind::new(emit::fault_cause(*kind), FaultStage::Next)
                                .to_code(),
                        ));
                    }
                    b.assign(
                        t.place().index(Val::u64(0))?,
                        Val::u64(emit::check_site(sl, *ix, *kind)),
                    )?;
                    b.ret(Val::u32((1 << abi::COUNT_SHIFT) | abi::OVERFLOW))
                })?;
            }
            Ok(())
        })?;
    }
    if !sl.cx.family.is_empty() {
        b.guard(v.reached(sl.cx.family.len())?, |b| {
            b.ret(Val::u32(disabled))
        })?;
    }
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
    let stop = |b: &mut BlockBuilder<'_, '_>, cond: &stage::Cond, kind, site, stage| {
        b.guard(v.check(cond)?, |b| {
            if mode == Mode::Fault {
                return b.ret(Val::u32(
                    abi::FaultKind::new(emit::fault_cause(kind), stage).to_code(),
                ));
            }
            b.assign(t.place().index(Val::u64(0))?, Val::u64(site))?;
            b.ret(packed(abi::BuildOutcome::Overflow)?)
        })
    };
    if sl.cx.probe {
        for (i, (c, k)) in sl.cx.checks.iter().enumerate() {
            stop(b, c, *k, emit::check_site(sl, i, *k), FaultStage::Next)?;
        }
        return b.ret(Val::u32(disabled));
    }
    let prune = |b: &mut BlockBuilder<'_, '_>, c: &stage::Cond| {
        b.guard(v.check(c)?, |b| {
            b.ret(if mode == Mode::Fault {
                Val::u32(0)
            } else {
                packed(abi::BuildOutcome::Constrained)?
            })
        })
    };
    let group = |b: &mut BlockBuilder<'_, '_>, stops: Vec<emit::Stop>, prunes: Vec<stage::Cond>| {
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
                cond,
                *k,
                stage::generated_site_of(k.stopping()),
                FaultStage::Constraint,
            )?;
        }
        prune(b, &c.holds)?;
    }
    group(b, plan.stops_action, plan.action_cons)?;
    let check_orbit = m.canon.is_some() && !m.interned.is_empty();
    if let Some(rt) = m.rt.as_ref().filter(|_| plan.rt_constraint) {
        group(b, plan.ovf, vec![])?;
        write(b, t, &v, &sl.writes)?;
        let c = rt
            .constraint
            .as_ref()
            .ok_or_else(|| BuildError::InvalidMeta("missing runtime constraint".into()))?;
        let roots: Vec<_> = c
            .checks
            .iter()
            .map(|(x, _)| x.as_str())
            .chain(c.effects.iter().map(String::as_str))
            .chain((mode == Mode::Build).then_some(c.holds.as_str()))
            .collect();
        let cv = Values::transition(b, t.get(), Some(t.get()), &emit::needed(&c.stmts, &roots))?;
        for (ok, kind) in &c.checks {
            b.guard(cv.cond(ok)?, |b| {
                if mode == Mode::Fault {
                    return b.ret(Val::u32(
                        abi::FaultKind::new(emit::fault_cause(*kind), FaultStage::Constraint)
                            .to_code(),
                    ));
                }
                b.assign(
                    t.place().index(Val::u64(0))?,
                    Val::u64(stage::generated_site_of(kind.stopping())),
                )?;
                b.ret(packed(abi::BuildOutcome::Overflow)?)
            })?;
        }
        if mode == Mode::Build {
            b.guard(cv.cond(&c.holds)?, |b| {
                if rt.invariants.iter().any(|xs| !xs.is_empty()) {
                    b.call_stmt("invariants_hold", vec![Arg::local_ref(t)])?;
                }
                b.ret(packed(abi::BuildOutcome::Constrained)?)
            })?;
        }
        group(b, plan.stops_fp, plan.fp_cons)?;
    } else {
        group(b, plan.stops_fp, plan.fp_cons)?;
        group(b, plan.ovf, vec![])?;
        if mode == Mode::Build || check_orbit {
            write(b, t, &v, &sl.writes)?;
        }
    }
    if check_orbit {
        let fault = b.once("orbit", b.call("sym_fault", vec![Arg::local_ref(t)])?)?;
        b.if_then(fault.clone().ne(Val::u32(0))?, |b| {
            if mode == Mode::Fault {
                return b.ret(fault);
            }
            let site = Val::select(
                fault.eq(Val::u32(abi::FAULT_OVERFLOW))?,
                Val::u64(abi::NO_SITE),
                Val::u64(abi::GENERATED_SITE),
            )?;
            b.assign(t.place().index(Val::u64(0))?, site)?;
            b.ret(packed(abi::BuildOutcome::Overflow)?)
        })?;
    }
    let check_view = m.view.as_ref().is_some_and(|v| !v.ok.is_true());
    if mode == Mode::Fault {
        return b.ret(Val::u32(if plan.rt_constraint || check_view {
            abi::FAULT_OVERFLOW
        } else {
            0
        }));
    }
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
    writes: &[(usize, u32, u32, stage::Root)],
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
