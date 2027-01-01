//! Values held in registers, and the 64-bit words they take across a device call

use warpspec_lir::ir::Ty;

use crate::isa::{Body, Class, Cmp, It, Reg};
use crate::lower::R;
use crate::lower::layout::is_wide;
use crate::wide::Wide;

/// A value: a scalar in one register, a 128-bit integer, an aggregate's parts, or nothing
#[derive(Clone, Debug)]
pub(crate) enum Val {
    S(Reg),
    W(Wide),
    Agg(Vec<Val>),
    Unit,
}

impl Val {
    pub(super) fn s(&self) -> R<Reg> {
        match self {
            Val::S(v) => Ok(*v),
            Val::W(_) => Err("a 128-bit integer where a narrower scalar is expected".into()),
            _ => Err("an aggregate where a scalar is expected".into()),
        }
    }

    pub(super) fn w(&self) -> R<Wide> {
        match self {
            Val::W(w) => Ok(*w),
            _ => Err("a value where a 128-bit integer is expected".into()),
        }
    }

    /// Each scalar leaf, 128-bit integers whole, in memory order
    pub(super) fn scalars(&self, out: &mut Vec<Val>) {
        match self {
            Val::S(_) | Val::W(_) => out.push(self.clone()),
            Val::Agg(p) => p.iter().for_each(|v| v.scalars(out)),
            Val::Unit => {}
        }
    }

    pub(super) fn parts(&self) -> R<&[Val]> {
        match self {
            Val::Agg(p) => Ok(p),
            _ => Err("a scalar where an aggregate is expected".into()),
        }
    }

    /// Each register, a 128-bit integer's low half first
    pub fn leaves(&self, out: &mut Vec<Reg>) {
        match self {
            Val::S(v) => out.push(*v),
            Val::W(w) => out.extend([w.lo, w.hi]),
            Val::Agg(p) => p.iter().for_each(|v| v.leaves(out)),
            Val::Unit => {}
        }
    }
}

// the PTX multi-result convention uses 64-bit words, low half first for wide values
pub(super) fn word_count(t: &Ty) -> usize {
    match t {
        Ty::Unit => 0,
        Ty::Bool => 1,
        Ty::Int(i) => {
            if is_wide(*i) {
                2
            } else {
                1
            }
        }
        Ty::Array(elem, n) => {
            word_count(elem).saturating_mul(usize::try_from(*n).unwrap_or(usize::MAX))
        }
        Ty::Tuple(fields) => fields.iter().map(word_count).fold(0, usize::saturating_add),
    }
}

pub(super) fn registers(b: &mut Body, t: &Ty) -> Vec<Reg> {
    (0..word_count(t)).map(|_| b.reg(Class::B64)).collect()
}

pub(super) fn pack(b: &mut Body, value: &Val) -> Vec<Reg> {
    let mut leaves = Vec::new();
    value.leaves(&mut leaves);
    leaves
        .into_iter()
        .map(|r| match r.class {
            Class::Pred => b.selp(It::U64, 1, 0, r),
            Class::B32 => b.cvt(It::U64, It::U32, r),
            Class::B64 => b.copy(r),
        })
        .collect()
}

pub(super) fn unpack(b: &mut Body, t: &Ty, words: &mut impl Iterator<Item = Reg>) -> R<Val> {
    Ok(match t {
        Ty::Unit => Val::Unit,
        Ty::Array(e, n) => Val::Agg((0..*n).map(|_| unpack(b, e, words)).collect::<R<_>>()?),
        Ty::Tuple(ts) => Val::Agg(ts.iter().map(|t| unpack(b, t, words)).collect::<R<_>>()?),
        Ty::Int(i) if is_wide(*i) => Val::W(Wide {
            lo: words.next().ok_or("missing low word")?,
            hi: words.next().ok_or("missing high word")?,
        }),
        Ty::Int(_) | Ty::Bool => {
            let word = words.next().ok_or("missing scalar")?;
            Val::S(match t {
                Ty::Bool => b.setp(Cmp::Ne, It::U64, word, 0),
                Ty::Int(i) if i.bits() < 64 => b.cvt(It::U32, It::U64, word),
                _ => word,
            })
        }
    })
}
