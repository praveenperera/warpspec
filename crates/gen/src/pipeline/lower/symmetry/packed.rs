//! Orbit keys for small groups acting directly on packed fields

use super::{
    CANON, Field, Group, Leaf, Lowering, ModuleBuilder, Tree, V, read_leaf, same_scalar_encoding,
    u64v, words_ty, write_leaf,
};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal};
use warpspec_lir::ir::Pass;

/// The packed codes of an enumeration's images, indexed by the original code
#[derive(Clone, Copy)]
struct Rename {
    bits: u64,
    width: u32,
}

impl Rename {
    fn apply(self, code: V) -> BuildResult<V> {
        let shift = code.wrapping_mul(u64v(self.width.into()))?;
        u64v(self.bits)
            .shift_right(shift)?
            .bit_and(u64v((1 << self.width) - 1))
    }
}

/// The fragments of a packed payload of at most one word, split only on word boundaries
struct Payload(Vec<Leaf>);

impl Payload {
    fn of(elems: &[Field]) -> Option<Self> {
        let mut parts: Vec<Leaf> = Vec::new();
        let mut bits = 0;
        for field in elems {
            let Field::Enum {
                leaf: Some(leaf), ..
            } = field
            else {
                return None;
            };
            if !same_scalar_encoding(field, &elems[0]) {
                return None;
            }
            bits += leaf.width();
            if bits > 64 {
                return None;
            }
            if let Some(prev) = parts.last_mut()
                && prev.word() == leaf.word()
                && prev.off() + prev.width() == leaf.off()
            {
                *prev = Leaf::new(
                    prev.state_words(),
                    prev.word(),
                    prev.off(),
                    prev.width() + leaf.width(),
                )
                .ok()?;
            } else {
                parts.push(*leaf);
            }
        }
        Some(Self(parts))
    }
}

enum Movement {
    Scalar {
        from: Leaf,
        to: Leaf,
        rename: Option<Rename>,
    },
    Sequence {
        len: Leaf,
        from: Payload,
        to: Payload,
        rename: Rename,
    },
}

impl Movement {
    fn emit(&self, b: &mut BlockBuilder<'_, '_>, src: &V, dst: &StagedLocal) -> BuildResult<()> {
        match self {
            Self::Scalar { from, to, rename } => {
                let code = read_leaf(src.clone(), *from)?;
                let image = match rename {
                    Some(table) => table.apply(code)?,
                    None => code,
                };
                write_leaf(b, dst.place(), *to, image)
            }
            Self::Sequence {
                len,
                from,
                to,
                rename,
            } => {
                let mut bits = u64v(0);
                let mut offset = 0;
                for &part in &from.0 {
                    bits =
                        bits.bit_or(read_leaf(src.clone(), part)?.shift_left(V::u32(offset))?)?;
                    offset += part.width();
                }
                let bits = b.share("payload", bits)?;
                let result = b.let_val("renamed", u64v(0))?;
                // inactive slots must stay zero even if the permutation moves code zero
                b.for_range_val("pos", u64v(0), read_leaf(src.clone(), *len)?, |b, i| {
                    let at = i.wrapping_mul(u64v(rename.width.into()))?;
                    let code = bits
                        .clone()
                        .shift_right(at.clone())?
                        .bit_and(u64v((1 << rename.width) - 1))?;
                    let element = rename.apply(code)?.shift_left(at)?;
                    b.assign_local(&result, result.get().bit_or(element)?)
                })?;
                let mut offset = 0;
                for &part in &to.0 {
                    write_leaf(
                        b,
                        dst.place(),
                        part,
                        result.get().shift_right(V::u32(offset))?,
                    )?;
                    offset += part.width();
                }
                Ok(())
            }
        }
    }
}

struct Permutation<'a> {
    group: &'a Group,
    tree: &'a Tree,
    member: usize,
    moves: Vec<Movement>,
}

impl Permutation<'_> {
    fn rename(&self, field: &Field) -> Option<Rename> {
        let Field::Enum {
            leaf: Some(leaf),
            values,
        } = field
        else {
            return None;
        };
        let width = leaf.width();
        if width > 4 {
            return None;
        }
        let values: Vec<_> = values.all().cloned().collect();
        if !values
            .iter()
            .all(|x| values.iter().all(|y| self.tree.cmp(x, y).is_ok()))
        {
            return None;
        }
        let table = self.group.table(&values, self.tree).ok()?;
        let row = table.chunks_exact(values.len()).nth(self.member)?;
        let bits = row
            .iter()
            .rev()
            .fold(0u64, |bits, &code| (bits << width) | u64::from(code));
        Some(Rename { bits, width })
    }

    fn add(&mut self, from: &Field, to: &Field) -> Option<()> {
        if self.moves.len() >= 128 {
            return None;
        }
        match (from, to) {
            (
                Field::Fun { keys, range },
                Field::Fun {
                    keys: other,
                    range: dest,
                },
            ) if keys == other => {
                if keys.is_empty() {
                    return Some(());
                }
                let table = self.group.table(keys, self.tree).ok()?;
                let row = table.chunks_exact(keys.len()).nth(self.member)?;
                for (field, &j) in range.iter().zip(row) {
                    self.add(field, dest.get(j as usize)?)?;
                }
            }
            (Field::Record(xs), Field::Record(ys)) => {
                for ((_, x), (_, y)) in xs.iter().zip(ys) {
                    self.add(x, y)?;
                }
            }
            (Field::Tuple(xs), Field::Tuple(ys)) => {
                for (x, y) in xs.iter().zip(ys) {
                    self.add(x, y)?;
                }
            }
            (
                Field::Seq {
                    len: Some(len),
                    elems: xs,
                },
                Field::Seq {
                    len: Some(out),
                    elems: ys,
                },
            ) => {
                if !same_scalar_encoding(xs.first()?, ys.first()?) {
                    return None;
                }
                self.moves.push(Movement::Scalar {
                    from: *len,
                    to: *out,
                    rename: None,
                });
                self.moves.push(Movement::Sequence {
                    len: *len,
                    from: Payload::of(xs)?,
                    to: Payload::of(ys)?,
                    rename: self.rename(&xs[0])?,
                });
            }
            _ if same_scalar_encoding(from, to) => {
                let Some(src) = super::single_scalar_leaf(from)? else {
                    return Some(());
                };
                let dest = super::single_scalar_leaf(to)??;
                let rename = match from {
                    Field::Enum { .. } => Some(self.rename(from)?),
                    _ => None,
                };
                if src != dest || rename.is_some() {
                    self.moves.push(Movement::Scalar {
                        from: src,
                        to: dest,
                        rename,
                    });
                }
            }
            _ => return None,
        }
        Some(())
    }
}

/// Without a VIEW only equality of orbit keys is observable. Use the least packed
/// word vector when every moved leaf has a total order and a closed code permutation
pub(super) fn emit(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    group: &Group,
    moving: &[usize],
    words: u64,
) -> Option<BuildResult<()>> {
    if l.view.is_some() || moving.is_empty() || group.len() > 8 || words > 16 {
        return None;
    }
    let mut plans = Vec::new();
    for member in 0..group.len() {
        let mut plan = Permutation {
            group,
            tree: l.tree,
            member,
            moves: Vec::new(),
        };
        for &i in moving {
            plan.add(&l.fields[i], &l.fields[i])?;
        }
        plans.push(plan.moves);
    }
    Some(out.func(CANON, words_ty(words), false, |f| {
        let s = f.param("s", words_ty(words), Pass::Ref)?;
        let mut b = f.body();
        let best = b.let_val("least", s.get())?;
        for moves in plans {
            let candidate = b.let_val("candidate", s.get())?;
            for op in moves {
                op.emit(&mut b, &s.get(), &candidate)?;
            }
            let mut less = V::bool(false);
            for i in (0..words).rev() {
                let x = candidate.get().index(u64v(i))?;
                let y = best.get().index(u64v(i))?;
                less = x.clone().lt(y.clone())?.or(x.eq(y)?.and(less)?)?;
            }
            b.if_then(less, |b| b.assign_local(&best, candidate.get()))?;
        }
        b.ret(best.get())
    }))
}
