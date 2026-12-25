//! The shapes that hold every image of their values under a SYMMETRY, which a layout needs since
//! the search keys a state by its least image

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
            Shape::Fun { keys, range } => match group.preserves(&keys, self.tree) {
                Ok(true) => Shape::Fun {
                    keys,
                    range: self.closed(range, group),
                },
                Ok(false) => return self.renamed(&keys, range, group),
                Err(_) => return Self::DYNAMIC,
            },
            Shape::Map { keys, range } => return self.renamed(&keys, range, group),
        };
        self.add(shape)
    }

    fn renamed(&mut self, keys: &[CanonValue], range: ShapeId, group: &Group) -> ShapeId {
        let range = self.closed(range, group);
        match group.close(keys.to_vec(), MAX_SET_BITS, self.tree) {
            Ok(Some(keys)) => self.map(keys, range),
            Ok(None) | Err(_) => Self::DYNAMIC,
        }
    }
}
