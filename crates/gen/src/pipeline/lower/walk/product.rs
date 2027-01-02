//! The position of a key of a function whose keys are a product, such as `Nodes \X Keys`, from
//! the positions of its parts

use warpspec_lir::build::{BlockBuilder, StagedVal};
use warpspec_lir::ir::Int;
use warpspec_value::canon::{CanonValue, Node};

use super::super::compare::eq;
use super::super::rep::{Rep, contiguous, ints};
use super::super::stop::LR;
use super::{Ctx, u64v};

/// The values of each part of tuples that are every combination of them, in order
struct Product<'k>(Vec<Vec<&'k CanonValue>>);

impl<'k> Product<'k> {
    /// The parts whose product `keys` lists, none where the keys are anything else
    fn of(keys: &'k [CanonValue]) -> Option<Self> {
        let rows: Vec<&[CanonValue]> = keys
            .iter()
            .map(|k| match k.node() {
                Node::Seq(row) => Some(row),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Unsorted(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            })
            .collect::<Option<_>>()?;
        let mut parts = vec![Vec::new(); rows.first()?.len()];
        for row in &rows {
            if row.len() != parts.len() {
                return None;
            }
            for (part, v) in parts.iter_mut().zip(*row) {
                if !part.contains(&v) {
                    part.push(v);
                }
            }
        }
        let product = Self(parts);
        let listed = (0..keys.len()).zip(&rows).all(|(at, row)| {
            (product.0.iter().zip(product.steps()).zip(*row))
                .all(|((part, step), v)| part[at / step % part.len()] == v)
        });
        (product.len() == Some(keys.len()) && listed).then_some(product)
    }

    fn len(&self) -> Option<usize> {
        (self.0.iter()).try_fold(1usize, |n, part| n.checked_mul(part.len()))
    }

    /// How many keys apart two are that differ by one place of each part alone
    fn steps(&self) -> Vec<usize> {
        let mut step = 1usize;
        let mut steps: Vec<usize> = (self.0.iter().rev())
            .map(|part| {
                let own = step;
                step = step.saturating_mul(part.len());
                own
            })
            .collect();
        steps.reverse();
        steps
    }
}

/// A tuple taken apart: whether it has the length, and the form and the value of each part
struct Parts<'r> {
    found: StagedVal,
    parts: Vec<(&'r Rep, StagedVal)>,
}

impl<'m> Ctx<'m> {
    /// Whether `v` of form `rep` is one of `keys`, and its position there (0 when not), where
    /// the keys are the product of fewer values than there are keys
    pub(super) fn product_position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        v: &StagedVal,
        keys: &[CanonValue],
    ) -> LR<Option<(StagedVal, StagedVal)>> {
        let Some(product) = Product::of(keys) else {
            return Ok(None);
        };
        if product.0.iter().map(Vec::len).sum::<usize>() >= keys.len() {
            return Ok(None);
        }
        let Some(Parts { mut found, parts }) = self.parts_of_length(b, rep, v, product.0.len())?
        else {
            return Ok(None);
        };
        let mut at = u64v(0);
        for (((rep, x), values), step) in parts.iter().zip(&product.0).zip(product.steps()) {
            let (hit, place) = self.listed_position(b, rep, x.clone(), values)?;
            found = found.and(hit)?;
            at = at.wrapping_add(place.wrapping_mul(u64v(step as u64))?)?;
        }
        let found = b.share("found", found)?;
        let at = b.share("at", StagedVal::select(found.clone(), at, u64v(0))?)?;
        Ok(Some((found, at)))
    }

    /// Whether `v` of form `rep` is a tuple of `n` parts, and the parts of one that is. None
    /// where the form holds no tuple of that length part by part
    fn parts_of_length<'r>(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &'r Rep,
        v: &StagedVal,
        n: usize,
    ) -> LR<Option<Parts<'r>>> {
        let len = u64v(n as u64);
        Ok(match rep {
            Rep::Tuple(reps) if reps.len() == n => {
                let parts = (0u32..).zip(reps).map(|(i, rep)| {
                    let x = b.share("part", v.clone().field(i)?)?;
                    Ok((rep, x))
                });
                Some(Parts {
                    found: StagedVal::bool(true),
                    parts: parts.collect::<LR<_>>()?,
                })
            }
            Rep::Seq(elem, spec) if spec.cap as usize >= n => {
                let pack = spec.pack.map(|id| self.u().seq_pack(id));
                let found = match pack {
                    Some(pack) => pack.len(v)?,
                    None => v.clone().field(0)?,
                }
                .eq(len)?;
                let parts = (0..n).map(|i| {
                    let x = match pack {
                        Some(pack) => pack.get_const(b, v, i)?,
                        None => v.clone().field(1)?.index(u64v(i as u64))?,
                    };
                    Ok((&**elem, b.share("part", x)?))
                });
                Some(Parts {
                    found,
                    parts: parts.collect::<LR<_>>()?,
                })
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Seq(..) => None,
        })
    }

    /// Whether `v` of form `rep` is one of `values`, which are distinct, and its position there
    /// (0 or none of them when not)
    fn listed_position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        v: StagedVal,
        values: &[&CanonValue],
    ) -> LR<(StagedVal, StagedVal)> {
        if let Some(first) = self.first_code(rep, values) {
            let at = v.cast(Int::I64)?.wrapping_sub(StagedVal::i64(first))?;
            let at = b.share("at", at.cast(Int::U64)?)?;
            return Ok((at.clone().lt(u64v(values.len() as u64))?, at));
        }
        let found = b.let_val("found", StagedVal::bool(false))?;
        let at = b.let_val("at", u64v(0))?;
        for (j, value) in values.iter().enumerate() {
            // a value with none in this form is one `v` never holds
            let Some(value) = rep.konst(value, self.u())? else {
                continue;
            };
            let hit = eq(b, rep, &v, &value, self.u())?;
            b.if_then(hit, |b| {
                b.assign_local(&found, StagedVal::bool(true))?;
                b.assign_local(&at, u64v(j as u64))
            })?;
        }
        Ok((found.get(), at.get()))
    }

    /// The scalar the first of `values` is held as, where the others follow it one by one
    fn first_code(&self, rep: &Rep, values: &[&CanonValue]) -> Option<i64> {
        let codes: Vec<i64> = match rep {
            Rep::Int => ints(&values.iter().map(|v| (*v).clone()).collect::<Vec<_>>()),
            Rep::Atom(kind) => {
                let all = self.u().values(*kind);
                (values.iter())
                    .filter_map(|v| i64::try_from(all.iter().position(|x| x == *v)?).ok())
                    .collect()
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Seq(..) => return None,
        };
        (codes.len() == values.len() && contiguous(&codes)).then(|| codes.first().copied())?
    }
}

#[cfg(test)]
mod tests {
    use warpspec_value::canon::{NameTable, Tree};

    use super::{CanonValue, Product};

    fn pairs(rows: &[(i32, i32)]) -> Vec<CanonValue> {
        let tree = Tree::new(NameTable::new([]));
        (rows.iter())
            .map(|&(x, y)| tree.seq(vec![tree.int(x), tree.int(y)]).unwrap())
            .collect()
    }

    #[test]
    fn a_product_is_every_pair_in_order() {
        let keys = pairs(&[(1, 4), (1, 7), (2, 4), (2, 7), (5, 4), (5, 7)]);
        let product = Product::of(&keys).expect("a product");
        assert_eq!(product.0.iter().map(Vec::len).collect::<Vec<_>>(), [3, 2]);
        assert_eq!(product.steps(), [2, 1]);
    }

    #[test]
    fn a_list_with_a_pair_missing_or_moved_is_no_product() {
        for rows in [
            &[(1, 4), (1, 7), (2, 4)][..],
            &[(1, 4), (1, 7), (2, 7), (2, 4)],
            &[(1, 4), (1, 7), (2, 4), (3, 7)],
        ] {
            assert!(Product::of(&pairs(rows)).is_none(), "{rows:?}");
        }
        assert!(Product::of(&[Tree::new(NameTable::new([])).int(1)]).is_none());
        assert!(Product::of(&[]).is_none());
    }
}
