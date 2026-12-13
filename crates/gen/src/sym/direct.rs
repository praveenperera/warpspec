//! Walk the canonicalizer's tables without expanding the group into code
use super::Canon;
use warpspec_lir::{
    build::{BuildError, BuildResult as R, ModuleBuilder, StagedVal as V},
    ir::{Int, Pass, Ty},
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

pub(crate) fn canon(out: &mut ModuleBuilder, words: u64, plan: &Canon) -> R<()> {
    let t = &plan.tables;
    if !t.sorts.is_empty() || !t.dyns.is_empty() {
        return Err(BuildError::InvalidLayout(
            "sparse or interned symmetry".into(),
        ));
    }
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
                            k.wrapping_mul(V::u64(words))?.wrapping_add(w.clone())?,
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
                        b.assign(image.place().index(w)?, x.get())
                    })?;
                    b.if_then(image.get().lt(best.get())?, |b| {
                        b.assign_local(&best, image.get())
                    })
                })
            },
        )?;
        b.ret(best.get())
    })
}
