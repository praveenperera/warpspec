//! Permuting the model values inside interned values, for `SYMMETRY`
//!
//! A permutation maps model values to model values; applying it rebuilds a value with
//! every model value inside replaced, re-sorting sets and function graphs whose order the
//! new names change, so the image is canonical and two states that are images of one
//! another compare equal after canonicalizing. Values with no model value inside map to
//! themselves without being walked

use std::collections::HashMap;

use crate::arena::InternArena;
use warpspec_value::canon::OpFault;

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
            ArenaVal::Model(m) => {
                let img = self.perm.apply(*m);
                if a.try_model(img).is_none() {
                    return Err(OpFault::TypeMismatch {
                        op: "a symmetry permutation",
                        expected: "model values of this arena",
                        got: format!("model value #{}", img.0),
                    }
                    .into());
                }
                a.intern_model(img)?
            }
            ArenaVal::Set(xs) => {
                let xs = xs
                    .iter()
                    .map(|&x| self.permute(x))
                    .collect::<Rt<Vec<_>>>()?;
                a.intern_set(xs)?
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
