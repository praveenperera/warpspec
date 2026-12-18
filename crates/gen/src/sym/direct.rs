//! Walk the canonicalizer's tables without expanding the group into code
use super::Canon;
use warpspec_abi as abi;
use warpspec_lir::build::StagedArg as Arg;
use warpspec_lir::{
    build::{BlockBuilder, BuildResult as R, ModuleBuilder, StagedLocal, StagedVal as V, state},
    ir::{ArenaFn, Int, Pass, Ty},
};

fn table(out: &mut ModuleBuilder, name: &str, items: impl Iterator<Item = u64>) -> R<V> {
    let mut values: Vec<_> = items.collect();
    if values.is_empty() {
        values.push(0);
    }
    Ok(out.add_u64_table(name, &values)?.val())
}
fn range(offsets: &V, i: &V) -> R<(V, V)> {
    Ok((
        offsets.clone().index(i.clone())?,
        offsets.clone().index(i.clone().wrapping_add(V::u64(1))?)?,
    ))
}
fn field(src: V, w: V, off: V, mask: V) -> R<V> {
    src.index(w)?.shift_right(off)?.bit_and(mask)
}

pub(crate) fn orbit(out: &mut ModuleBuilder, words: u64, plan: &Canon) -> R<()> {
    let ty = Ty::Array(Box::new(Ty::Int(Int::U64)), words);
    out.func("sym_fault", Ty::Int(Int::U32), false, |f| {
        let s = f.param("s", ty.clone(), Pass::Ref)?;
        let mut b = f.body();
        for (_, p) in &plan.handles {
            let h = s
                .get()
                .index(V::u64(p.w as u64))?
                .shift_right(V::u64(p.off.into()))?
                .cast(Int::U32)?;
            let pair = b.once("orbit", V::arena(ArenaFn::OrbitOk, vec![h])?)?;
            let comparable = pair.clone().field(0)?;
            let unknown = abi::FAULT_EVAL | abi::FAULT_UNKNOWN;
            b.guard(pair.field(1)?, |b| {
                b.ret(V::select(
                    comparable.clone(),
                    V::u32(abi::FAULT_OVERFLOW),
                    V::u32(unknown),
                )?)
            })?;
            // `plan.comparison_fault` is `EvalError` only when `layout.vars.len() == 1 &&
            // group.len() == 1`, and `UnknownError` otherwise so multi-variable states defer
            // to the interpreter
            b.guard(comparable, |b| {
                b.ret(V::u32(plan.comparison_fault.to_base_code()))
            })?;
        }
        b.ret(V::u32(0))
    })?;
    out.func("sym_less", Ty::Bool, false, |f| {
        let left = f.param("left", ty.clone(), Pass::Ref)?;
        let right = f.param("right", ty, Pass::Ref)?;
        let mut b = f.body();
        b.for_range_val("word", V::u64(0), V::u64(words), |b, w| {
            let a = left.get().index(w.clone())?;
            let z = right.get().index(w.clone())?;
            b.if_then(a.clone().ne(z.clone())?, |b| {
                for (_, p) in &plan.handles {
                    b.if_then(w.clone().eq(V::u64(p.w as u64))?, |b| {
                        let handle = |x: V| x.shift_right(V::u64(p.off.into()))?.cast(Int::U32);
                        let x = handle(a.clone())?;
                        let y = handle(z.clone())?;
                        b.if_then(x.clone().ne(y.clone())?, |b| {
                            b.ret(V::arena(ArenaFn::SymLess, vec![x, y])?)
                        })
                    })?;
                }
                b.ret(a.lt(z)?)
            })
        })?;
        b.ret(V::bool(false))
    })
}

pub(crate) fn canon(out: &mut ModuleBuilder, words: u64, plan: &Canon) -> R<()> {
    let t = &plan.tables;
    let ty = Ty::Array(Box::new(Ty::Int(Int::U64)), words);
    let offsets = |out: &mut ModuleBuilder, name, xs: &[usize]| {
        table(out, name, xs.iter().map(|&x| x as u64))
    };
    let factors = offsets(out, "SYM_FACTOR_AT", &plan.at)?;
    let shifts = offsets(out, "SYM_SHIFT_AT", &t.shift_at)?;
    let looks = offsets(out, "SYM_LOOK_AT", &t.look_at)?;
    let remap = table(out, "SYM_TAB", plan.flat.iter().copied())?;
    // columns keep the layout's integer fields unambiguous on every backend
    macro_rules! column {
        ($name:literal,$rows:expr,$row:ident,$value:expr) => {
            table(out, $name, $rows.iter().map(|$row| $value as u64))?
        };
    }
    let sw = column!("SYM_SW", t.shifts, r, r.0);
    let left = column!("SYM_L", t.shifts, r, r.1);
    let right = column!("SYM_R", t.shifts, r, r.2);
    let sm = column!("SYM_SM", t.shifts, r, r.3);
    let lw = column!("SYM_LW", t.looks, r, r.src.lo().w);
    let lo = column!("SYM_LO", t.looks, r, r.src.lo().off);
    let lm = column!("SYM_LM", t.looks, r, crate::stage::mask(r.src.lo().width));
    let hw = column!("SYM_HW", t.looks, r, r.src.hi().map_or(0, |p| p.w));
    let ho = column!("SYM_HO", t.looks, r, r.src.hi().map_or(0, |p| p.off));
    let hm = column!(
        "SYM_HM",
        t.looks,
        r,
        r.src.hi().map_or(0, |p| crate::stage::mask(p.width))
    );
    let hs = column!("SYM_HS", t.looks, r, r.src.lo().width % 64);
    let tab = column!("SYM_OFFSET", t.looks, r, r.tab);
    let dshr = column!("SYM_DSHR", t.looks, r, r.dshr);
    let dm = column!("SYM_DM", t.looks, r, crate::stage::mask(r.dst.width));
    let dst = column!("SYM_DST", t.looks, r, r.dst.off);
    let start = column!("SYM_START", t.looks, r, r.c0);
    let end = column!("SYM_END", t.looks, r, r.c1);
    let cw = column!("SYM_CW", t.conds, r, r.w);
    let co = column!("SYM_CO", t.conds, r, r.off);
    let cm = column!("SYM_CM", t.conds, r, crate::stage::mask(r.width));
    let codes = column!("SYM_CODES", t.conds, r, r.mask);
    let dyns = if t.dyns.is_empty() {
        None
    } else {
        Some((
            offsets(out, "SYM_DYN_AT", &t.dyn_at)?,
            column!("SYM_DW", t.dyns, r, r.0),
            column!("SYM_DO", t.dyns, r, r.1),
            column!("SYM_DTO", t.dyns, r, r.2),
            column!("SYM_D0", t.dyns, r, r.3),
            column!("SYM_D1", t.dyns, r, r.4),
        ))
    };
    let mut sorts = vec![];
    for (j, (n, slots)) in t.sorts.values().enumerate() {
        let at = state::Leaf::new(words, n.w as u64, n.off, n.width)?;
        let ws = table(
            out,
            &format!("SYM_SLOT_W{j}"),
            slots.iter().map(|p| p.w as u64),
        )?;
        let offs = table(
            out,
            &format!("SYM_SLOT_OFF{j}"),
            slots.iter().map(|p| p.off as u64),
        )?;
        let masks = table(
            out,
            &format!("SYM_SLOT_MASK{j}"),
            slots.iter().map(|p| crate::stage::mask(p.width)),
        )?;
        sorts.push((at, slots.len() as u64, ws, offs, masks));
    }
    out.meta_mut().symmetry = true;
    out.func("canon", ty.clone(), false, |f| {
        let s = f.param("s", ty, Pass::Ref)?;
        let mut b = f.body();
        let best = b.let_val("best", s.get())?;
        b.for_range_val(
            "factor",
            V::u64(0),
            V::u64((plan.at.len() - 1) as u64),
            |b, f| {
                let src = b.let_val("src", best.get())?;
                let (first, last) = range(&factors, &f)?;
                b.for_range_val("image", first, last, |b, k| {
                    let image = b.let_val("candidate", V::fill(V::u64(0), words))?;
                    b.for_range_val("word", V::u64(0), V::u64(words), |b, w| {
                        let g = b.once(
                            "group",
                            k.clone()
                                .wrapping_mul(V::u64(words))?
                                .wrapping_add(w.clone())?,
                        )?;
                        let x = b.let_val("bits", V::u64(0))?;
                        let (first, last) = range(&shifts, &g)?;
                        b.for_range_val("shift", first, last, |b, i| {
                            let at = |col: &V| col.clone().index(i.clone());
                            let v = src
                                .get()
                                .index(at(&sw)?)?
                                .bit_and(at(&sm)?)?
                                .shift_left(at(&left)?)?
                                .shift_right(at(&right)?)?;
                            b.assign_local(&x, x.get().bit_or(v)?)
                        })?;
                        let (first, last) = range(&looks, &g)?;
                        b.for_range_val("lookup", first, last, |b, i| {
                            let at = |col: &V| col.clone().index(i.clone());
                            let on = b.let_val("on", V::bool(true))?;
                            b.for_range_val("condition", at(&start)?, at(&end)?, |b, c| {
                                let read = |col: &V| col.clone().index(c.clone());
                                let index = field(src.get(), read(&cw)?, read(&co)?, read(&cm)?)?;
                                let bit = read(&codes)?.shift_right(index)?.bit_and(V::u64(1))?;
                                b.assign_local(&on, on.get().and(bit.ne(V::u64(0))?)?)
                            })?;
                            b.if_then(on.get(), |b| {
                                let low = field(src.get(), at(&lw)?, at(&lo)?, at(&lm)?)?;
                                let high = field(src.get(), at(&hw)?, at(&ho)?, at(&hm)?)?
                                    .shift_left(at(&hs)?)?;
                                let index = at(&tab)?.wrapping_add(low.bit_or(high)?)?;
                                let mapped = remap
                                    .index(index)?
                                    .shift_right(at(&dshr)?)?
                                    .bit_and(at(&dm)?)?
                                    .shift_left(at(&dst)?)?;
                                b.assign_local(&x, x.get().bit_or(mapped)?)
                            })
                        })?;
                        if let Some((at, sw, so, dst, c0, c1)) = &dyns {
                            let (a, z) = range(at, &g)?;
                            b.for_range_val("handle", a, z, |b, i| {
                                let at = |col: &V| col.clone().index(i.clone());
                                let on = b.let_val("on", V::bool(true))?;
                                b.for_range_val("condition", at(c0)?, at(c1)?, |b, c| {
                                    let read = |col: &V| col.clone().index(c.clone());
                                    let index =
                                        field(src.get(), read(&cw)?, read(&co)?, read(&cm)?)?;
                                    let bit =
                                        read(&codes)?.shift_right(index)?.bit_and(V::u64(1))?;
                                    b.assign_local(&on, on.get().and(bit.ne(V::u64(0))?)?)
                                })?;
                                b.if_then(on.get(), |b| {
                                    let h = field(
                                        src.get(),
                                        at(sw)?,
                                        at(so)?,
                                        V::u64(u32::MAX.into()),
                                    )?
                                    .cast(Int::U32)?;
                                    let perm = V::arena(
                                        ArenaFn::Permute,
                                        vec![h, k.clone().cast(Int::U32)?],
                                    )?
                                    .cast(Int::U64)?;
                                    b.assign_local(&x, x.get().bit_or(perm.shift_left(at(dst)?)?)?)
                                })
                            })?;
                        }
                        b.assign(image.place().index(w)?, x.get())
                    })?;
                    for (at, n, ws, off, masks) in &sorts {
                        let size = b.let_val("size", state::read(image.get(), *at)?)?;
                        sort(b, &image, size.get(), *n, ws, off, masks)?;
                    }
                    let less = if plan.checks_orbit() {
                        b.call(
                            "sym_less",
                            vec![Arg::local_ref(&image), Arg::local_ref(&best)],
                        )?
                    } else {
                        image.get().lt(best.get())?
                    };
                    b.if_then(less, |b| b.assign_local(&best, image.get()))
                })
            },
        )?;
        b.ret(best.get())
    })
}

pub(crate) fn permutations(plan: &Canon) -> Vec<Vec<(String, String)>> {
    if !plan.checks_orbit() {
        return vec![];
    }
    plan.group
        .iter()
        .map(|p| p.iter().map(|(a, b)| (a.clone(), b.clone())).collect())
        .collect()
}

// only occupied keys take part in insertion sort; padding is canonical zero
fn sort(
    b: &mut BlockBuilder<'_, '_>,
    image: &StagedLocal,
    size: V,
    n: u64,
    ws: &V,
    off: &V,
    masks: &V,
) -> R<()> {
    let read = |i: V| {
        field(
            image.get(),
            ws.clone().index(i.clone())?,
            off.clone().index(i.clone())?,
            masks.clone().index(i)?,
        )
    };
    let store = |b: &mut BlockBuilder<'_, '_>, i: V, v: V| {
        let place = image.place().index(ws.clone().index(i.clone())?)?;
        let shift = off.clone().index(i.clone())?;
        let mask = masks.clone().index(i)?.shift_left(shift.clone())?;
        b.assign(
            place.clone(),
            place
                .get()
                .bit_and(mask.bit_not()?)?
                .bit_or(v.shift_left(shift)?)?,
        )
    };
    b.for_range_val("slot", V::u64(0), V::u64(n), |b, i| {
        b.if_then(i.clone().ge(size)?, |b| {
            store(b, i.clone(), V::u64(0))?;
            b.continue_loop()
        })?;
        let x = b.let_val("key", read(i.clone())?)?;
        let j = b.let_val("pos", i)?;
        b.while_loop(j.get().gt(V::u64(0))?, |b| {
            let prev = j.get().wrapping_sub(V::u64(1))?;
            let y = b.let_val("previous", read(prev.clone())?)?;
            b.if_then(y.get().le(x.get())?, |b| b.break_loop())?;
            store(b, j.get(), y.get())?;
            b.assign_local(&j, prev)
        })?;
        store(b, j.get(), x.get())
    })
}
