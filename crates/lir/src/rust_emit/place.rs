//! Places as Rust: what is assigned, indexed or borrowed

use super::R;
use super::function::FnEmitter;
use super::scope::BindingKind;
use crate::analysis::Bounds;
use crate::ir::{Expr, Int, Place, Ty};

impl<'a> FnEmitter<'a> {
    /// Formats `p` as a value/place target for LHS assignment (`*r = v;` or `r[i] = v;`).
    pub(super) fn place_lhs(&mut self, p: &Place) -> R<String> {
        match p {
            Place::Local(l) => {
                let name = self.local_name(*l)?;
                Ok(match self.local_kind(*l)? {
                    BindingKind::Owned | BindingKind::Mutable => name.to_string(),
                    BindingKind::Ref | BindingKind::RefMut => format!("*{name}"),
                })
            }
            Place::Index(base, idx) => self.place_index(base, idx),
            Place::Field(base, j) => {
                let b = self.place_field_base(base)?;
                Ok(format!("{b}.{j}"))
            }
        }
    }

    fn place_index(&mut self, base: &Place, idx: &Expr) -> R<String> {
        let b = self.place_base(base)?;
        let (_, n) = self
            .f
            .place_ty(base)
            .and_then(Ty::array)
            .ok_or("an index into a non-array")?;
        let i = self.index(idx, n)?;
        Ok(format!("{b}[{i}]"))
    }

    /// Formats `i` as a `usize` index into an array of `n`, which panics unless `0 <= i < n`.
    ///
    /// An index too wide for `usize` becomes `usize::MAX`, past the end of every array. The
    /// conversion is a call, which rustc's `unconditional_panic` lint does not see through, so
    /// code that always panics, or never runs, still compiles
    pub(super) fn index(&mut self, i: &Expr, n: u64) -> R<String> {
        if Bounds(n).proven_by(i) {
            let c = self.expr_atom(i)?;
            return Ok(format!("{c} as usize"));
        }
        let it = i.ty.int().ok_or("an index that is not an integer")?;
        let c = self.expr(i)?;
        Ok(match it {
            Int::U8 | Int::U16 => format!("usize::from({c})"),
            _ => format!("usize::try_from({c}).unwrap_or(usize::MAX)"),
        })
    }

    /// Formats `p` as the base of an index projection (Rust auto-derefs `&`/`&mut` locals).
    fn place_base(&mut self, p: &Place) -> R<String> {
        match p {
            Place::Local(l) => Ok(self.local_name(*l)?.to_string()),
            Place::Index(base, idx) => self.place_index(base, idx),
            Place::Field(base, j) => {
                let b = self.place_field_base(base)?;
                Ok(format!("{b}.{j}"))
            }
        }
    }

    /// Formats `p` as the base of a `.j` tuple field projection, parenthesizing a nested field
    /// projection so Rust never lexes `.0.1` as a float literal.
    fn place_field_base(&mut self, p: &Place) -> R<String> {
        match p {
            Place::Field(..) => Ok(format!("({})", self.place_base(p)?)),
            _ => self.place_base(p),
        }
    }

    /// Formats `&p` or `&mut p` cleanly, reborrowing `&mut *r` / `&*r` for reference locals.
    pub(super) fn place_ref(&mut self, p: &Place, mutable: bool) -> R<String> {
        let prefix = if mutable { "&mut " } else { "&" };
        match p {
            Place::Local(l) => {
                let name = self.local_name(*l)?;
                Ok(match (self.local_kind(*l)?, mutable) {
                    (BindingKind::Owned | BindingKind::Mutable, _) => format!("{prefix}{name}"),
                    (BindingKind::Ref, false) => name.to_string(),
                    (BindingKind::RefMut, false) => format!("&*{name}"),
                    (BindingKind::RefMut, true) => format!("&mut *{name}"),
                    (BindingKind::Ref, true) => {
                        return Err(format!("cannot mutably borrow shared reference `{name}`"));
                    }
                })
            }
            Place::Index(..) | Place::Field(..) => {
                let target = self.place_lhs(p)?;
                Ok(format!("{prefix}{target}"))
            }
        }
    }
}
