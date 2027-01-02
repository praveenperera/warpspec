//! How much a stored part has room for, and which limit a value it cannot hold is past
//!
//! [`Field::fits`] alone decides whether a value fits. What is here only says more of one that did
//! not, on the path where the walk stops, with a few tests that cost the same whatever a part holds

use warpspec_lir::build::{BlockBuilder, StagedVal};

use super::super::rep::{Rep, Universes, index};
use super::super::stop::{LR, carry};
use super::super::walk::u64v;
use super::Field;
use super::coding::named;

/// The most limits a stop tests for before it gives the ones left together
const TESTED: usize = 16;

/// The values there is a place for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Room {
    Integer {
        min: i64,
        max: i64,
    },
    /// Sequences up to this long
    Elements {
        most: u32,
        /// Whether the words that hold them have no bits for one more
        full: bool,
    },
    /// Sets up to this large
    Members(u32),
    /// Sets of integers in this range
    Range {
        min: i64,
        max: i64,
    },
    /// Sets of members the form has a bit or a code for
    Universe,
    /// Those the form has a code for
    Forms,
}

impl Room {
    /// Room for `most` elements of `bits` each
    pub fn elements(most: u32, bits: u32) -> Self {
        let full = match bits {
            0 => false,
            b => most.is_multiple_of(64 / b.min(64)),
        };
        Self::Elements { most, full }
    }
}

/// One limit a value may be past, with whether it is within it
struct Test {
    within: StagedVal,
    room: Room,
}

impl Field {
    /// Ends the walk with `past`, given the limit of this part that `v` is past. `v` does not
    /// fit, and where the tests leave several limits it is [`Room::Forms`]
    pub fn outgrown(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &StagedVal,
        rep: &Rep,
        u: &Universes,
        past: &dyn Fn(&mut BlockBuilder<'_, '_>, Room) -> LR<()>,
    ) -> LR<()> {
        let mut rest = Vec::new();
        self.limits(&mut rest);
        let mut tests = Vec::new();
        if rest.len() > 1 {
            rest.clear();
            self.tests(v, rep, u, &mut tests, &mut rest)?;
        }
        let last = match rest.as_slice() {
            [] => tests.pop().map_or(Room::Forms, |t| t.room),
            [room] => *room,
            _ => Room::Forms,
        };
        for Test { within, room } in tests {
            carry(|k| b.guard(within, |b| k.hold(past(b, room))))?;
        }
        past(b, last)
    }

    /// Adds each limit of this part that `out` lacks
    fn limits(&self, out: &mut Vec<Room>) {
        let mut add = |room| {
            if !out.contains(&room) {
                out.push(room);
            }
        };
        match self {
            Field::Bool(_) => {}
            Field::Int { min, max, .. } => add(Room::Integer {
                min: *min,
                max: *max,
            }),
            Field::Handle(_) | Field::Enum { .. } => add(Room::Forms),
            Field::BitSet { .. } => add(Room::Universe),
            Field::Tuple(fs) => fs.iter().for_each(|f| f.limits(out)),
            Field::Record(fs) => fs.iter().for_each(|(_, f)| f.limits(out)),
            Field::Fun { range, .. } | Field::Map { range, .. } => {
                add(Room::Forms);
                range.iter().for_each(|f| f.limits(out));
            }
            Field::Seq { elems, .. } => {
                add(longest(elems));
                elems.iter().for_each(|f| f.limits(out));
            }
            Field::Sparse { elems, .. } => {
                add(Room::Members(count(elems)));
                add(member(elems));
            }
        }
    }

    /// The tests that tell the limits of this part of `v` apart, and in `rest` those no test is for
    fn tests(
        &self,
        v: &StagedVal,
        rep: &Rep,
        u: &Universes,
        tests: &mut Vec<Test>,
        rest: &mut Vec<Room>,
    ) -> LR<()> {
        if tests.len() >= TESTED {
            self.limits(rest);
            return Ok(());
        }
        match (self, rep) {
            (Field::Int { min, max, .. }, Rep::Int) => {
                let low = v.clone().ge(StagedVal::i64(*min))?;
                tests.push(Test {
                    within: low.and(v.clone().le(StagedVal::i64(*max))?)?,
                    room: Room::Integer {
                        min: *min,
                        max: *max,
                    },
                });
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) => {
                for (i, (f, r)) in fs.iter().zip(rs).enumerate() {
                    f.tests(&v.clone().field(index(i)?)?, r, u, tests, rest)?;
                }
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                for (i, (name, r)) in rs.iter().enumerate() {
                    let part = v.clone().field(index(i)?)?;
                    named(fs, name)?.tests(&part, r, u, tests, rest)?;
                }
            }
            (Field::Fun { keys, range }, Rep::Fun(k, _)) => {
                tests.push(Test {
                    within: super::write::has_keys(v, keys, *k, u)?,
                    room: Room::Forms,
                });
                range.iter().for_each(|f| f.limits(rest));
            }
            (Field::Seq { elems, .. }, Rep::Seq(_, spec)) => {
                let len = match spec.pack {
                    Some(id) => u.seq_pack(id).len(v)?,
                    None => v.clone().field(0)?,
                };
                tests.push(Test {
                    within: len.le(u64v(elems.len() as u64))?,
                    room: longest(elems),
                });
                elems.iter().for_each(|f| f.limits(rest));
            }
            (Field::Sparse { elems, .. }, Rep::Members(..)) => {
                tests.push(Test {
                    within: v.clone().field(0)?.le(u64v(elems.len() as u64))?,
                    room: Room::Members(count(elems)),
                });
                rest.push(member(elems));
            }
            _ => self.limits(rest),
        }
        Ok(())
    }

    /// Whether this part is a sequence whose words are full, as [`Room::elements`] says
    pub fn is_full(&self) -> bool {
        match self {
            Field::Seq { elems, .. } => matches!(longest(elems), Room::Elements { full: true, .. }),
            Field::Handle(_)
            | Field::Bool(_)
            | Field::Int { .. }
            | Field::Enum { .. }
            | Field::BitSet { .. }
            | Field::Tuple(_)
            | Field::Record(_)
            | Field::Fun { .. }
            | Field::Map { .. }
            | Field::Sparse { .. } => false,
        }
    }
}

/// The room of a sequence that stores `elems`
fn longest(elems: &[Field]) -> Room {
    let mut bits = 0;
    if let Some(elem) = elems.first() {
        // a closure of `each_leaf` has no error to give here
        let _ = elem.each_leaf(&mut |l| {
            bits += l.width();
            Ok(())
        });
    }
    Room::elements(count(elems), bits)
}

/// What a set that stores `elems` has as a member
fn member(elems: &[Field]) -> Room {
    match elems.first() {
        Some(Field::Int { min, max, .. }) => Room::Range {
            min: *min,
            max: *max,
        },
        Some(_) | None => Room::Universe,
    }
}

fn count(elems: &[Field]) -> u32 {
    u32::try_from(elems.len()).unwrap_or(u32::MAX)
}
