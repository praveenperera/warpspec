//! Where a value of each type lives: its register class, and its size, offsets and bytes in
//! memory

use warpspec_lir::ir::{ConstVal, Int, Ty};

use crate::isa::{Class, It, Mt};
use crate::lower::R;

/// The integer type of an operation on values of type `i`
pub(crate) fn it(i: Int) -> It {
    It::of(i.bits() == 64, i.signed())
}

/// Whether integer type `i` lives in a pair of registers
pub(super) fn is_wide(i: Int) -> bool {
    i.bits() == 128
}

/// The register class of a scalar of type `t` that fits one register
pub(super) fn scalar_class(t: &Ty) -> Option<Class> {
    match t {
        Ty::Bool => Some(Class::Pred),
        Ty::Int(i) if i.bits() == 64 => Some(Class::B64),
        Ty::Int(i) if i.bits() < 64 => Some(Class::B32),
        _ => None,
    }
}

/// `v`, of type `i`, as the bits its register holds: extended to the register's width by the
/// type's signedness
pub(crate) fn reg_bits(i: Int, v: i128) -> u64 {
    let bits = i.wrap(v) as i64 as u64;
    if i.bits() == 64 {
        bits
    } else {
        bits & 0xffff_ffff
    }
}

/// Size and alignment in memory, laid out as C lays out the same structs and arrays; a bool
/// is a byte
pub(crate) fn size_align(t: &Ty) -> R<(u64, u64)> {
    Ok(match t {
        Ty::Bool => (1, 1),
        Ty::Int(i) => (u64::from(i.bits() / 8), u64::from(i.bits() / 8)),
        Ty::Unit => (0, 1),
        Ty::Array(e, n) => {
            let (s, a) = size_align(e)?;
            let size = s
                .checked_mul(*n)
                .filter(|&s| s <= u64::from(u32::MAX))
                .ok_or_else(|| format!("a value of {n} elements of {s} bytes"))?;
            (size, a)
        }
        Ty::Tuple(ts) => {
            let (mut off, mut al) = (0u64, 1u64);
            for t in ts {
                let (s, a) = size_align(t)?;
                off = off.next_multiple_of(a) + s;
                al = al.max(a);
            }
            (off.next_multiple_of(al), al)
        }
    })
}

/// The offset of field `j` of a tuple of `ts`
pub(super) fn field_offset(ts: &[Ty], j: usize) -> R<u64> {
    let mut off = 0u64;
    for (k, t) in ts.iter().enumerate() {
        let (s, a) = size_align(t)?;
        off = off.next_multiple_of(a);
        if k == j {
            return Ok(off);
        }
        off += s;
    }
    Err(format!("field {j} of a {}-tuple", ts.len()))
}

/// The memory type a scalar of type `t` is stored as
pub(super) fn mem_type(t: &Ty) -> R<Mt> {
    Ok(match t {
        Ty::Bool => Mt::U8,
        Ty::Int(i) => match (i.bits(), i.signed()) {
            (8, false) => Mt::U8,
            (8, true) => Mt::S8,
            (16, false) => Mt::U16,
            (16, true) => Mt::S16,
            (32, _) => Mt::U32,
            (64, _) => Mt::U64,
            // two u64s, which load and store place themselves
            _ => return Err(format!("a scalar store of a {}-bit integer", i.bits())),
        },
        t => return Err(format!("a scalar store of {t:?}")),
    })
}

/// Writes constant `v` of type `t` into `out` at `off`, laid out as [`size_align`] lays it out
pub(super) fn const_bytes(v: &ConstVal, t: &Ty, out: &mut [u8], off: u64) -> R<()> {
    let at = off as usize;
    match (v, t) {
        (ConstVal::Int(x), Ty::Int(i)) => {
            let n = (i.bits() / 8) as usize;
            let bytes = (i.wrap(*x) as u128).to_le_bytes();
            out[at..at + n].copy_from_slice(&bytes[..n]);
        }
        (ConstVal::Bool(b), Ty::Bool) => out[at] = u8::from(*b),
        (ConstVal::Array(vs), Ty::Array(e, n)) if vs.len() as u64 == *n => {
            let (s, _) = size_align(e)?;
            for (k, v) in vs.iter().enumerate() {
                const_bytes(v, e, out, off + s * k as u64)?;
            }
        }
        (ConstVal::Tuple(vs), Ty::Tuple(ts)) if vs.len() == ts.len() => {
            for (j, (v, t)) in vs.iter().zip(ts).enumerate() {
                const_bytes(v, t, out, off + field_offset(ts, j)?)?;
            }
        }
        _ => return Err(format!("a constant value that is not a {t:?}")),
    }
    Ok(())
}
