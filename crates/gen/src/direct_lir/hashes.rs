//! The same two fingerprint mixers as the CPU model
use super::{Model, ModuleBuilder, Pass, R, U64, Val, Values, array, write};

pub(super) fn build(out: &mut ModuleBuilder, m: &Model, words: u64) -> R<()> {
    for (name, high) in [("fingerprint", false), ("fingerprint_hi", true)] {
        out.func(name, U64, false, |f| {
            let s = f.param("s", array(words), Pass::Ref)?;
            let mut b = f.body();
            let s = if m.canon.is_some() {
                b.let_val(
                    "canonical",
                    b.call("canon", vec![super::Arg::local_ref(&s)])?,
                )?
            } else {
                s
            };
            let (key, n, one) = if let Some(view) = &m.view {
                let roots: Vec<_> = view.writes.iter().map(|w| w.3.as_str()).collect();
                let v = Values::bind(&mut b, s.get(), &crate::plan::needed(&view.stmts, &roots))?;
                let key = b.let_val("view", Val::fill(Val::u64(0), view.words as u64))?;
                write(&mut b, &key, &v, &view.writes)?;
                (key, view.words as u64, view.one_word)
            } else {
                (s, words, words == 1 && m.layout.used_bits(0) < 64)
            };
            let (seed, steps, last) = if high {
                (
                    0x6a09_e667_f3bc_c909,
                    [(33, 0xff51_afd7_ed55_8ccd), (33, 0xc4ce_b9fe_1a85_ec53)],
                    33,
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
            let h = b.let_val("hash", Val::u64(seed))?;
            for i in 0..n {
                b.assign_local(&h, h.get().bit_xor(key.get().index(Val::u64(i))?)?)?;
                for (shift, factor) in steps {
                    let x = h.get().bit_xor(h.get().shift_right(Val::u32(shift))?)?;
                    b.assign_local(&h, x.wrapping_mul(Val::u64(factor))?)?;
                }
                b.assign_local(&h, h.get().bit_xor(h.get().shift_right(Val::u32(last))?)?)?;
            }
            if high || !one {
                b.if_then(h.get().eq(Val::u64(0))?, |b| b.ret(Val::u64(1)))?;
            }
            b.ret(h.get())
        })?;
    }
    Ok(())
}
