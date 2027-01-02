//! The functions a search calls: `build`, `fault`, `successors`, the invariants and the fingerprints

use crate::pipeline::DeclineRule;
use std::ops::Range;
use std::rc::Rc;

use warpspec_abi::initial::InitialEnd;
use warpspec_lir::build::{
    BlockBuilder, BuildResult, ModuleBuilder, StagedArg, StagedLocal, StagedVal, TypedVal,
};
use warpspec_lir::ir::{HostFn, Int, Pass, Ty};
use warpspec_lir::verify::{INITIAL_CONSTRAINT, INITIAL_STATES};

use super::super::core_ir::emission::{Batch, ExecutableSlot, Prefix, Storage};
use super::super::core_ir::{CoreProgram, Initial};
use super::super::types::LayoutPlan;
use super::stop::{LR, carry};
use super::walk::{
    Ctx, Cursor, Delivery, FAULT_SHIFT, Lowering, Measurement, Meter, PrunedChecks as EdgeChecks,
    Role, SinkWalk, stopped,
};
use super::{U32, stop, view, words_ty};

/// The slots each function of a walk that stops at one successor takes, where the program is
/// `outlined`. The CPU's code generator takes memory that grows faster than a function, and only
/// traces and replays run these walks there
pub(in crate::pipeline) fn slot_parts(
    slots: usize,
    outlined: bool,
    gpu: bool,
) -> Vec<Range<usize>> {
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

/// Search and measurement visit every slot with a fresh successor and
/// a single count or budget shared across the row.
fn walk_slots(
    b: &mut BlockBuilder<'_, '_>,
    l: &Lowering<'_>,
    slots: &[ExecutableSlot<'_>],
    s: &StagedLocal,
    delivery: Delivery,
    held: &stop::Carry,
) -> BuildResult<()> {
    for slot in slots {
        b.block(|b| {
            let t = b.let_val("t", s.get())?;
            let mut cx = Ctx::successor(l, s.clone(), t, delivery.clone());
            held.hold(cx.slot(b, &slot.prefix, &slot.body))
        })?;
    }
    Ok(())
}

/// Whether every candidate the row of `s` keeps fits `storage`. The ordered walk restarts the
/// slot at each ordinal, so this checks room before it does, without retaining any candidates
pub(in crate::pipeline) fn batch_fits(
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
                let meter = Rc::new(Meter::resume(storage, used));
                let mut b = f.body();
                walk_slots(
                    &mut b,
                    l,
                    &slots[part.clone()],
                    &s,
                    Delivery::Measure(meter.clone()),
                    held,
                )?;
                b.ret(meter.measured(Measurement::More))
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
pub(in crate::pipeline) fn slot_fn(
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
                     held: &stop::Carry|
     -> warpspec_lir::build::BuildResult<()> {
        for (i, slot) in part.clone().zip(&slots[part]) {
            sw.arm(&[i as i128], |b| {
                let want = b.let_val("want", it.get().index(StagedVal::u64(0))?)?;
                let at = b.let_val("at", StagedVal::u64(0))?;
                let meter = match batch {
                    Batch::Inline(storage) => Some(Meter::new(b, storage)?),
                    Batch::Measure(..) | Batch::Unchecked => None,
                };
                let delivery = Delivery::Build(Rc::new(Cursor {
                    it: it.clone(),
                    want,
                    at,
                    mark_site: mark.clone(),
                    meter,
                }));
                let mut cx = Ctx::successor(l, s.clone(), t.clone(), delivery);
                if let Some(ordinal) = batch.check_at(i) {
                    b.if_then(
                        it.get()
                            .index(StagedVal::u64(0))?
                            .eq(StagedVal::u64(ordinal))?,
                        |b| {
                            let fits = b.call("batch_fits", vec![StagedArg::local_ref(s)])?;
                            b.guard(fits, |b| held.hold(cx.batch_stop(b)))
                        },
                    )?;
                }
                let exhausted = |b: &mut BlockBuilder<'_, '_>| {
                    b.assign(it.place().index(StagedVal::u64(0))?, StagedVal::u64(0))?;
                    let ended = StagedVal::u64(warpspec_abi::DISABLED.into());
                    b.ret(l.build_result(ended, t, it))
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
                        emit_arms(sw, part.clone(), &s, &t, &it, &mark, held)?;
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
                    emit_arms(sw, 0..slots.len(), &s, &t, &it, &mark, held)?;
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

pub(in crate::pipeline) fn invariants_fn(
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
            return l.no(
                DeclineRule::LoweringCapacityLimit,
                "more invariants than an invariant code holds",
            );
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
pub(in crate::pipeline) fn successors_fn(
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
                    let sink = Rc::new(SinkWalk {
                        count,
                        pruned,
                        meter,
                        chunked: true,
                    });
                    walk_slots(&mut b, l, chunk, &s, Delivery::Search(sink.clone()), held)?;
                    b.ret(sink.result(false))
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
            let sink = Rc::new(SinkWalk {
                count,
                pruned,
                meter,
                chunked: false,
            });
            walk_slots(&mut b, l, slots, &s, Delivery::Search(sink.clone()), held)?;
            b.ret(sink.result(false))
        })
    })
}

/// Init's walk, which hands each state to its sink, and what the CONSTRAINTs say of one
pub(in crate::pipeline) fn initial_fns(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    initial: &Initial,
    words: u64,
) -> LR<()> {
    let word = Ty::Int(Int::U64);
    carry(|held| {
        out.func(INITIAL_STATES, word.clone(), true, |f| {
            let mut b = f.body();
            let t = b.let_val("t", StagedVal::fill(StagedVal::u64(0), words))?;
            held.hold(Ctx::initial(l, t).action(&mut b, &initial.walk))?;
            b.ret(StagedVal::u64(InitialEnd::Complete.to_code()))
        })
    })?;
    carry(|held| {
        out.func(INITIAL_CONSTRAINT, word, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let mut cx = Ctx::new(l, Role::InitialConstraint(None), s, None);
            held.hold(cx.judge(&mut b, &initial.judge))
        })
    })
}

/// The two fingerprint mixers the CPU model uses, over the packed state or its VIEW key,
/// each of the state's least image where the cfg has a SYMMETRY
pub(in crate::pipeline) fn fingerprints(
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
                    let mut cx = Ctx::new(l, Role::Fingerprint, s, None);
                    held.hold(cx.view_hash(&mut b))?;
                    return Ok(());
                }
                let key = if l.view.is_some() {
                    let key = b.let_val("key", StagedVal::fill(StagedVal::u64(0), n))?;
                    let mut cx = Ctx::new(l, Role::Fingerprint, s, None);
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

pub(in crate::pipeline) fn mix(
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
