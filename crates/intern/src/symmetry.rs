//! Permuting the model values inside interned values, for `SYMMETRY`
//!
//! A permutation maps model values to model values; applying it rebuilds a value with
//! every model value inside replaced, re-sorting sets and function graphs whose order the
//! new names change, so the image is canonical and two states that are images of one
//! another compare equal after canonicalizing. Values with no model value inside map to
//! themselves without being walked

use std::collections::HashMap;

use crate::arena::InternArena;
use warpspec_value::canon::{Decline, OpFault};

use crate::error::Rt;
use crate::value::{ArenaVal, Handle, ModelId};

/// A permutation of model values; model values it does not name map to themselves
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Perm {
    /// The image of model value `i`, for `i` below its length
    map: Vec<ModelId>,
}

impl Perm {
    /// The permutation sending each `from` to its `to`; refused unless it is a bijection
    pub fn new(pairs: &[(ModelId, ModelId)]) -> Rt<Perm> {
        let n = pairs
            .iter()
            .map(|&(a, b)| a.0.max(b.0) as usize + 1)
            .max()
            .unwrap_or(0);
        let mut map: Vec<ModelId> = (0..n as u32).map(ModelId).collect();
        let mut set = vec![false; n];
        for &(a, b) in pairs {
            if set[a.0 as usize] && map[a.0 as usize] != b {
                return Err(OpFault::DuplicateKey {
                    key: format!("model value #{} in a permutation", a.0),
                }
                .into());
            }
            set[a.0 as usize] = true;
            map[a.0 as usize] = b;
        }
        let mut seen = vec![false; n];
        for m in &map {
            if std::mem::replace(&mut seen[m.0 as usize], true) {
                return Err(OpFault::DuplicateKey {
                    key: format!("image #{} in a permutation", m.0),
                }
                .into());
            }
        }
        Ok(Perm { map })
    }

    /// The identity
    pub fn identity() -> Perm {
        Perm { map: Vec::new() }
    }

    /// The image of model value `m`
    pub fn apply(&self, m: ModelId) -> ModelId {
        self.map.get(m.0 as usize).copied().unwrap_or(m)
    }

    /// The inverse permutation
    pub fn inverse(&self) -> Perm {
        let mut map = self.map.clone();
        for (i, m) in self.map.iter().enumerate() {
            map[m.0 as usize] = ModelId(i as u32);
        }
        Perm { map }
    }
}

/// Applies one permutation to many values, remembering images already built
pub struct Permuter<'a> {
    arena: &'a InternArena,
    perm: &'a Perm,
    memo: HashMap<Handle, Handle>,
}

impl<'a> Permuter<'a> {
    pub fn new(arena: &'a InternArena, perm: &'a Perm) -> Self {
        Permuter {
            arena,
            perm,
            memo: HashMap::new(),
        }
    }

    /// The image of `h`
    pub fn permute(&mut self, h: Handle) -> Rt<Handle> {
        let a = self.arena;
        let node = a.node(a.checked(h)?);
        if !node.has_model {
            return Ok(h);
        }
        if let Some(&img) = self.memo.get(&h) {
            return Ok(img);
        }
        let img = match &node.val {
            ArenaVal::Model(m) => a.intern_model(self.perm.apply(*m))?,
            ArenaVal::Unsorted(xs) if let [part] = **xs => {
                let part = self.permute(part)?;
                a.rt_unlisted(part)?
            }
            ArenaVal::Set(xs) | ArenaVal::Unsorted(xs) => {
                let xs = xs
                    .iter()
                    .map(|&x| self.permute(x))
                    .collect::<Rt<Vec<_>>>()?;
                let img = a.intern_set(xs)?;
                if matches!(&node.val, ArenaVal::Set(_))
                    && matches!(a.get(img), ArenaVal::Unsorted(_))
                {
                    let why = "a permutation makes a set whose members do not compare";
                    return Err(Decline::Layout(why.into()).into());
                }
                img
            }
            ArenaVal::Seq(xs) => {
                let xs = xs
                    .iter()
                    .map(|&x| self.permute(x))
                    .collect::<Rt<Vec<_>>>()?;
                a.intern_seq(&xs)?
            }
            ArenaVal::Record(fs) => {
                let fs = fs
                    .iter()
                    .map(|&(n, x)| Ok((n, self.permute(x)?)))
                    .collect::<Rt<Vec<_>>>()?;
                a.intern_record(fs)?
            }
            ArenaVal::Func(kv) => {
                let kv = kv
                    .iter()
                    .map(|&(k, x)| Ok((self.permute(k)?, self.permute(x)?)))
                    .collect::<Rt<Vec<_>>>()?;
                a.intern_func(kv)?
            }
            ArenaVal::Bool(_) | ArenaVal::Int(_) | ArenaVal::Str(_) => h,
        };
        self.memo.insert(h, img);
        Ok(img)
    }
}

impl InternArena {
    /// The image of `h` under a permutation of model values, in canonical form
    pub fn rt_permute_handle(&self, h: Handle, perm: &Perm) -> Rt<Handle> {
        Permuter::new(self, perm).permute(h)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Decline;
    use crate::error::RtError;
    use crate::value::DynVal;

    #[test]
    fn unregistered_model_image_declines_layout_for_orbit_ok() {
        let a = InternArena::new();
        let m0 = a.model_id("m0").unwrap();
        let missing = ModelId(m0.0 + 99);
        let perm = Perm::new(&[(m0, missing), (missing, m0)]).unwrap();

        let model_h = a.intern_model(m0).unwrap();
        let set_h = a
            .intern(&DynVal::Set(vec![DynVal::Model("m0".into())]))
            .unwrap();
        let func_h = a
            .intern(&DynVal::Func(vec![(
                DynVal::Model("m0".into()),
                DynVal::Int(1),
            )]))
            .unwrap();

        for h in [model_h, set_h, func_h] {
            assert!(matches!(
                a.rt_permute_handle(h, &perm),
                Err(RtError::Decline(Decline::Layout(_)))
            ));
        }

        for h in [set_h, func_h] {
            let arena = InternArena::new();
            let m0 = arena.model_id("m0").unwrap();
            let missing = ModelId(m0.0 + 99);
            let perm = Perm::new(&[(m0, missing), (missing, m0)]).unwrap();
            let target = if h == set_h {
                arena
                    .intern(&DynVal::Set(vec![DynVal::Model("m0".into())]))
                    .unwrap()
            } else {
                arena
                    .intern(&DynVal::Func(vec![(
                        DynVal::Model("m0".into()),
                        DynVal::Int(1),
                    )]))
                    .unwrap()
            };
            assert_eq!(
                crate::gm::orbit_ok(&arena, target.raw(), &[perm]),
                (false, false)
            );
            assert!(arena.unanswered().is_some());
        }
    }
}
