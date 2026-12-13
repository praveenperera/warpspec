//! Lower the same packed images that feed the symmetry tables
use super::{Layout, Perm, SymCache, group, images};
use std::collections::HashMap;
use warpspec_lir::{
    build::{BuildError, BuildResult, ModuleBuilder, StagedVal as Val, state},
    ir::{Int, Pass, Ty},
};

pub(crate) fn canon(out: &mut ModuleBuilder, layout: &Layout, gens: &[Perm]) -> BuildResult<()> {
    let mut flat = vec![];
    let group = group(gens).map_err(BuildError::InvalidLayout)?;
    let images = images(
        layout,
        &group,
        &mut HashMap::new(),
        &mut flat,
        &mut SymCache::default(),
    )
    .map_err(BuildError::InvalidLayout)?;
    if images
        .iter()
        .any(|im| !im.sorts.is_empty() || !im.dyns.is_empty())
    {
        return Err(BuildError::InvalidLayout(
            "sparse or interned symmetry".into(),
        ));
    }
    let words = layout.words as u64;
    let ty = Ty::Array(Box::new(Ty::Int(Int::U64)), words);
    if !flat.is_empty() {
        out.add_u64_table("SYM_TAB", &flat)?;
    }
    out.meta_mut().symmetry = true;
    out.func("canon", ty.clone(), false, |f| {
        let s = f.param("s", ty, Pass::Ref)?;
        let mut b = f.body();
        let best = b.let_val("best", s.get())?;
        let field = |w: usize, off, width| {
            state::read(s.get(), state::Leaf::new(words, w as u64, off, width)?)
        };
        for image in images {
            b.block(|b| {
                let t = b.let_val("image", Val::fill(Val::u64(0), words))?;
                for ((dst, src, delta), mask) in image.shifts {
                    let x = s
                        .get()
                        .index(Val::u64(src as u64))?
                        .bit_and(Val::u64(mask))?;
                    let shift = Val::u32(delta.unsigned_abs());
                    let x = if delta < 0 {
                        x.shift_right(shift)?
                    } else {
                        x.shift_left(shift)?
                    };
                    let w = t.place().index(Val::u64(dst as u64))?;
                    b.assign(w.clone(), w.get().bit_or(x)?)?;
                }
                for l in image.looks {
                    let mut on = Val::bool(true);
                    for c in l.conds {
                        let bit = Val::u64(c.mask)
                            .shift_right(field(c.w, c.off, c.width)?)?
                            .bit_and(Val::u64(1))?;
                        on = on.and(bit.ne(Val::u64(0))?)?;
                    }
                    b.if_then(on, |b| {
                        let lo = l.src.lo();
                        let mut x = field(lo.w, lo.off, lo.width)?;
                        if let Some(hi) = l.src.hi() {
                            x = x.bit_or(
                                field(hi.w, hi.off, hi.width)?.shift_left(Val::u32(lo.width))?,
                            )?;
                        }
                        let index = x.wrapping_add(Val::u64(l.tab.into()))?;
                        let val = b
                            .const_val("SYM_TAB")?
                            .index(index)?
                            .shift_right(Val::u32(l.dshr))?;
                        let p = l.dst;
                        state::write(
                            b,
                            t.place(),
                            state::Leaf::new(words, p.w as u64, p.off, p.width)?,
                            val,
                        )
                    })?;
                }
                b.if_then(t.get().lt(best.get())?, |b| b.assign_local(&best, t.get()))
            })?;
        }
        b.ret(best.get())
    })
}
