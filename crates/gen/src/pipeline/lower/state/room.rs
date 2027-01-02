//! How much a stored part has room for, and which limit a value it cannot hold is past
//!
//! [`Field::fits`] alone decides whether a value fits. What is here only says more of one that did
//! not, on the path where the walk stops, with a few tests that cost the same whatever a part
//! holds. A model stores like parts in many places, so the tests are in functions they share

use warpspec_lir::build::{BlockBuilder, ModuleBuilder, StagedArg, StagedVal};
use warpspec_lir::ir::{Int, Pass, Ty};

use super::super::rep::{PackId, Rep, Universes, index};
use super::super::stop::{LR, carry};
use super::super::walk::u64v;
use super::Field;
use super::coding::named;
use super::write::key_bits;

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

/// The limits a value that does not fit one part may be past, with what tells them apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    tests: Vec<Test>,
    rooms: Vec<Room>,
    /// The place in `rooms` of the limit a value within every test is past
    last: usize,
}

/// A value within one limit: `check` holds for what `path` leads to
#[derive(Clone, Debug, PartialEq, Eq)]
struct Test {
    path: Vec<u32>,
    check: Check,
    /// The place of the limit in [`Limits::rooms`]
    room: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Check {
    Between {
        min: i64,
        max: i64,
    },
    /// A function with exactly the keys of these bits
    Keys(u64),
    /// At most this many elements, of a sequence packed this way
    Elements {
        most: u64,
        pack: Option<PackId>,
    },
    /// At most this many members
    Members(u64),
}

impl Limits {
    /// The limits of `field`, whose values live in registers as `rep`
    pub fn of(field: &Field, rep: &Rep, u: &Universes) -> LR<Self> {
        let mut found = Found::default();
        field.limits(&mut found.rest);
        if found.rest.len() > 1 {
            found.rest.clear();
            field.tests(&mut Vec::new(), rep, u, &mut found)?;
        }
        let Found { mut tests, rest } = found;
        let last = match rest.as_slice() {
            [] => tests.pop().map_or(Room::Forms, |(_, _, room)| room),
            [room] => *room,
            _ => Room::Forms,
        };
        let mut rooms = Vec::new();
        let mut place = |room| match rooms.iter().position(|r| *r == room) {
            Some(place) => place,
            None => {
                rooms.push(room);
                rooms.len() - 1
            }
        };
        let tests = tests.into_iter().map(|(path, check, room)| Test {
            path,
            check,
            room: place(room),
        });
        let tests = tests.collect();
        let last = place(last);
        Ok(Self { tests, rooms, last })
    }

    /// Each limit once, in the order [`Self::past`] numbers them
    pub fn rooms(&self) -> &[Room] {
        &self.rooms
    }

    /// Returns the place in [`Self::rooms`] of the limit that `v` is past. `v` does not fit, and
    /// where the tests leave several limits it is [`Room::Forms`]
    pub fn past(&self, b: &mut BlockBuilder<'_, '_>, v: &StagedVal, u: &Universes) -> LR<()> {
        for Test { path, check, room } in &self.tests {
            let mut part = v.clone();
            for &i in path {
                part = part.field(i)?;
            }
            let within = match check {
                Check::Between { min, max } => {
                    let low = part.clone().ge(StagedVal::i64(*min))?;
                    low.and(part.le(StagedVal::i64(*max))?)?
                }
                Check::Keys(keys) => part.field(0)?.eq(u64v(*keys))?,
                Check::Elements { most, pack } => {
                    let len = match pack {
                        Some(id) => u.seq_pack(*id).len(&part)?,
                        None => part.field(0)?,
                    };
                    len.le(u64v(*most))?
                }
                Check::Members(most) => part.field(0)?.le(u64v(*most))?,
            };
            b.guard(within, |b| b.ret(u64v(*room as u64)))?;
        }
        Ok(b.ret(u64v(self.last as u64))?)
    }
}

/// The functions that say which limit of a stored part a value is past
#[derive(Default)]
pub struct Diagnoses(Vec<(Rep, Limits)>);

impl Diagnoses {
    /// One for each kind of part a walk stores of `parts`, where it has limits to tell apart
    pub fn of<'f>(parts: impl Iterator<Item = (&'f Field, &'f Rep)>, u: &Universes) -> LR<Self> {
        let mut all = Self::default();
        for (field, rep) in parts {
            all.add(field, rep, u)?;
        }
        Ok(all)
    }

    /// Adds `field`, its entries and their columns, each of which a walk may store alone
    fn add(&mut self, field: &Field, rep: &Rep, u: &Universes) -> LR<()> {
        for (entry, rep) in parts(field, rep) {
            for (column, rep) in parts(entry, rep) {
                self.add_one(column, rep, u)?;
            }
            self.add_one(entry, rep, u)?;
        }
        self.add_one(field, rep, u)
    }

    fn add_one(&mut self, field: &Field, rep: &Rep, u: &Universes) -> LR<()> {
        let limits = Limits::of(field, rep, u)?;
        if !limits.tests.is_empty() && self.place(rep, &limits).is_none() {
            self.0.push((rep.clone(), limits));
        }
        Ok(())
    }

    fn place(&self, rep: &Rep, limits: &Limits) -> Option<usize> {
        self.0.iter().position(|(r, l)| r == rep && l == limits)
    }

    /// Defines the functions, once the universes are declared
    pub fn declare(&self, out: &mut ModuleBuilder, u: &Universes) -> LR<()> {
        for (i, (rep, limits)) in self.0.iter().enumerate() {
            carry(|held| {
                out.func(past(i), Ty::Int(Int::U64), false, |f| {
                    let x = f.param("x", rep.ty(u), Pass::Value)?;
                    held.hold(limits.past(&mut f.body(), &x.get(), u))
                })
            })?;
        }
        Ok(())
    }

    /// The place in `limits.rooms()` of the one that `x`, a value of `rep` that does not fit, is
    /// past, none where there is one limit or no function for such a part
    pub fn past(
        &self,
        b: &BlockBuilder<'_, '_>,
        x: &StagedVal,
        rep: &Rep,
        limits: &Limits,
    ) -> LR<Option<StagedVal>> {
        let Some(i) = self.place(rep, limits) else {
            debug_assert!(
                limits.tests.is_empty(),
                "a stored part without its diagnosis"
            );
            return Ok(None);
        };
        Ok(Some(b.call(&past(i), vec![StagedArg::value(x.clone())])?))
    }
}

fn past(i: usize) -> String {
    format!("past_limit_{i}")
}

/// The parts of `field` one level down
fn parts<'f>(field: &'f Field, rep: &'f Rep) -> Vec<(&'f Field, &'f Rep)> {
    match (field, rep) {
        (Field::Fun { range, .. } | Field::Map { range, .. }, Rep::Fun(_, r)) => {
            range.iter().map(|f| (f, &**r)).collect()
        }
        (Field::Seq { elems, .. }, Rep::Seq(r, _)) => elems.iter().map(|f| (f, &**r)).collect(),
        (Field::Tuple(fs), Rep::Tuple(rs)) => fs.iter().zip(rs).collect(),
        (Field::Record(fs), Rep::Record(rs)) => (rs.iter())
            .filter_map(|(name, r)| Some((named(fs, name).ok()?, r)))
            .collect(),
        _ => Vec::new(),
    }
}

/// The tests found so far, and the limits no test is for
#[derive(Default)]
struct Found {
    tests: Vec<(Vec<u32>, Check, Room)>,
    rest: Vec<Room>,
}

impl Field {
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

    /// Adds the tests that tell the limits of this part apart, and the limits no test is for.
    /// `path` leads to the part from the value tested
    fn tests(&self, path: &mut Vec<u32>, rep: &Rep, u: &Universes, found: &mut Found) -> LR<()> {
        if found.tests.len() >= TESTED {
            self.limits(&mut found.rest);
            return Ok(());
        }
        let mut test = |check, room| found.tests.push((path.clone(), check, room));
        match (self, rep) {
            (Field::Int { min, max, .. }, Rep::Int) => {
                let (min, max) = (*min, *max);
                test(Check::Between { min, max }, Room::Integer { min, max });
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) => {
                for (i, (f, r)) in fs.iter().zip(rs).enumerate() {
                    path.push(index(i)?);
                    f.tests(path, r, u, found)?;
                    path.pop();
                }
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                for (i, (name, r)) in rs.iter().enumerate() {
                    path.push(index(i)?);
                    named(fs, name)?.tests(path, r, u, found)?;
                    path.pop();
                }
            }
            (Field::Fun { keys, range }, Rep::Fun(k, _)) => {
                test(Check::Keys(key_bits(keys, *k, u)?), Room::Forms);
                range.iter().for_each(|f| f.limits(&mut found.rest));
            }
            (Field::Seq { elems, .. }, Rep::Seq(_, spec)) => {
                let (most, pack) = (elems.len() as u64, spec.pack);
                test(Check::Elements { most, pack }, longest(elems));
                elems.iter().for_each(|f| f.limits(&mut found.rest));
            }
            (Field::Sparse { elems, .. }, Rep::Members(..)) => {
                test(
                    Check::Members(elems.len() as u64),
                    Room::Members(count(elems)),
                );
                found.rest.push(member(elems));
            }
            _ => self.limits(&mut found.rest),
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
