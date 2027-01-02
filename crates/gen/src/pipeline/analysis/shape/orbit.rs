//! The shapes that hold every image of their values under a SYMMETRY, which a layout needs since
//! the search keys a state by its least image

use std::collections::HashMap;

use super::{MAX_SET_BITS, Row, Shape, ShapeId, Shapes};
use crate::pipeline::symmetry::Group;
use warpspec_value::canon::CanonValue;

impl Shapes<'_> {
    /// The values of `id` with their images under `group`, a function whose keys it renames to
    /// keys outside its domain now on any of them
    pub fn closed(&mut self, id: ShapeId, group: &Group) -> ShapeId {
        let shape = match self.get(id).clone() {
            Shape::Bottom | Shape::Int(_) | Shape::Dynamic => return id,
            Shape::Value(v) => {
                if !group.moves(std::slice::from_ref(&v)) {
                    return id;
                }
                if let Ok(Some(orbit)) = group.close(vec![v], MAX_SET_BITS, self.tree)
                    && let [_] = orbit.as_slice()
                {
                    return id;
                }
                let open = self.open(id);
                return self.closed(open, group);
            }
            Shape::Atoms(vs) => match group.close(vs.to_vec(), MAX_SET_BITS, self.tree) {
                Ok(Some(all)) => return self.atoms(all),
                Ok(None) | Err(_) => return Self::DYNAMIC,
            },
            Shape::Set { elem, card } => Shape::Set {
                elem: self.closed(elem, group),
                card,
            },
            Shape::Seq { elem, len } => Shape::Seq {
                elem: self.closed(elem, group),
                len,
            },
            Shape::Tuple(xs) => Shape::Tuple(xs.iter().map(|x| self.closed(*x, group)).collect()),
            Shape::Records(rows) => {
                let rows = rows.iter().map(|row| {
                    let fields = row.0.iter();
                    Row(fields
                        .map(|(n, x)| (n.clone(), self.closed(*x, group)))
                        .collect())
                });
                Shape::Records(rows.collect())
            }
            Shape::Fun { keys, range, own } => match group.preserves(&keys, self.tree) {
                Ok(true) => {
                    let range = self.closed(range, group);
                    let own = own.and_then(|own| self.closed_slots(&keys, &own, group));
                    self.ranged(keys, range, own)
                }
                Ok(false) => return self.renamed(&keys, range, group),
                Err(_) => return Self::DYNAMIC,
            },
            Shape::Map { keys, range } => return self.renamed(&keys, range, group),
        };
        self.add(shape)
    }

    /// The value at each of `keys` once `group` may have brought the one at any key it renames to
    /// it, `own` by position before
    fn closed_slots(
        &mut self,
        keys: &[CanonValue],
        own: &[ShapeId],
        group: &Group,
    ) -> Option<Vec<ShapeId>> {
        let at: HashMap<&CanonValue, usize> = keys.iter().zip(0..).collect();
        let mut out = own.to_vec();
        let mut done = vec![false; keys.len()];
        for i in 0..keys.len() {
            if done[i] {
                continue;
            }
            let orbit = (group.close(vec![keys[i].clone()], keys.len(), self.tree)).ok()??;
            let orbit: Vec<usize> = (orbit.iter())
                .map(|k| at.get(k).copied())
                .collect::<Option<_>>()?;
            let all = self.join_all(orbit.iter().map(|&k| own[k]));
            let all = self.closed(all, group);
            for k in orbit {
                (out[k], done[k]) = (all, true);
            }
        }
        Some(out)
    }

    fn renamed(&mut self, keys: &[CanonValue], range: ShapeId, group: &Group) -> ShapeId {
        let range = self.closed(range, group);
        match group.close(keys.to_vec(), MAX_SET_BITS, self.tree) {
            Ok(Some(keys)) => self.map(keys, range),
            Ok(None) | Err(_) => Self::DYNAMIC,
        }
    }
}
