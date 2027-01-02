//! How much a stored part has room for, and which limit a value it cannot hold is past
//!
//! [`Field::fits`] alone decides whether a value fits. What is here only says more of one that did
//! not, on the path where the walk stops, with a few tests that cost the same whatever a part
//! holds. A model stores like parts in many places, so the tests are in functions they share

use warpspec_lir::build::{BlockBuilder, ModuleBuilder, StagedArg, StagedVal};
use warpspec_lir::ir::{Int, Pass, Ty};
use warpspec_value::canon::CanonValue;

use super::super::rep::{Keys, PackId, Rep, Universes, index};
use super::super::stop::{LR, carry};
use super::super::walk::u64v;
use super::Field;
use super::coding::{key_position, named};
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

/// What is tested of the part `path` leads to
#[derive(Clone, Debug, PartialEq, Eq)]
struct Test {
    path: Vec<u32>,
    check: Check,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Check {
    /// A value within one limit, given with the limit's place in [`Limits::rooms`]
    One(Within, usize),
    /// Every entry of a function at one of the places of these bits
    Entries { places: u64, tests: Vec<Test> },
    /// Every element of a sequence packed this way
    Elements {
        pack: Option<PackId>,
        tests: Vec<Test>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Within {
    Between {
        min: i64,
        max: i64,
    },
    /// A function with exactly the keys of these bits
    Keys(u64),
    /// A function with no key but those of these bits
    SomeKeys(u64),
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
        let mut rest = Vec::new();
        field.limits(&mut rest);
        if let [room] = rest[..] {
            return Ok(Self {
                tests: Vec::new(),
                rooms: vec![room],
                last: 0,
            });
        }
        let mut found = Found::default();
        let mut tests = Vec::new();
        field.tests(&mut Vec::new(), rep, u, &mut found, &mut tests)?;
        let Found {
            mut rooms, rest, ..
        } = found;
        let last = match rest[..] {
            // a value past no other limit is past the one tested last
            [] => match implied(&mut tests) {
                Some(last) => last,
                None => place(&mut rooms, Room::Forms),
            },
            [room] => place(&mut rooms, room),
            _ => place(&mut rooms, Room::Forms),
        };
        Ok(Self { tests, rooms, last })
    }

    /// Each limit once, in the order [`Self::past`] numbers them
    pub fn rooms(&self) -> &[Room] {
        &self.rooms
    }

    /// Returns the place in [`Self::rooms`] of the limit that `v` is past. `v` does not fit, and
    /// where the tests leave several limits it is [`Room::Forms`]
    pub fn past(&self, b: &mut BlockBuilder<'_, '_>, v: &StagedVal, u: &Universes) -> LR<()> {
        stop_past(&self.tests, b, v, u)?;
        Ok(b.ret(u64v(self.last as u64))?)
    }
}

/// Takes the last test out of `tests`, and gives its limit
fn implied(tests: &mut Vec<Test>) -> Option<usize> {
    let Test { check, .. } = tests.last_mut()?;
    let (last, spent) = match check {
        Check::One(_, room) => (Some(*room), true),
        Check::Entries { tests, .. } | Check::Elements { tests, .. } => {
            (implied(tests), tests.is_empty())
        }
    };
    if spent {
        tests.pop();
    }
    last
}

/// Returns the limit of the first of `tests` that `v` fails, and goes on where it passes them
fn stop_past(tests: &[Test], b: &mut BlockBuilder<'_, '_>, v: &StagedVal, u: &Universes) -> LR<()> {
    for Test { path, check } in tests {
        let mut part = v.clone();
        for &i in path {
            part = part.field(i)?;
        }
        match check {
            Check::One(within, room) => {
                let within = within.holds(part, u)?;
                b.guard(within, |b| b.ret(u64v(*room as u64)))?;
            }
            Check::Entries { places, tests } => {
                let present = part.clone().field(0)?.bit_and(u64v(*places))?;
                let present = b.let_val("places", present)?;
                let end = u64v(64 - u64::from(places.leading_zeros()));
                carry(|held| {
                    b.for_range_val("i", u64v(0), end, |b, i| {
                        let bit = present.get().shift_right(i.clone())?.bit_and(u64v(1))?;
                        b.if_then(bit.ne(u64v(0))?, |b| {
                            let entry = b.let_val("entry", part.field(1)?.index(i)?)?;
                            held.hold(stop_past(tests, b, &entry.get(), u))
                        })
                    })
                })?;
            }
            Check::Elements { pack, tests } => {
                let len = length(&part, *pack, u)?;
                carry(|held| {
                    b.for_range_val("i", u64v(0), len, |b, i| {
                        let elem = match pack {
                            Some(id) => u.seq_pack(*id).get(b, &part, i)?,
                            None => part.field(1)?.index(i)?,
                        };
                        let elem = b.let_val("elem", elem)?;
                        held.hold(stop_past(tests, b, &elem.get(), u))
                    })
                })?;
            }
        }
    }
    Ok(())
}

/// The length of the sequence `v`, packed as `pack` says
fn length(v: &StagedVal, pack: Option<PackId>, u: &Universes) -> LR<StagedVal> {
    Ok(match pack {
        Some(id) => u.seq_pack(id).len(v)?,
        None => v.clone().field(0)?,
    })
}

impl Within {
    fn holds(&self, v: StagedVal, u: &Universes) -> LR<StagedVal> {
        Ok(match self {
            Self::Between { min, max } => {
                let low = v.clone().ge(StagedVal::i64(*min))?;
                low.and(v.le(StagedVal::i64(*max))?)?
            }
            Self::Keys(keys) => v.field(0)?.eq(u64v(*keys))?,
            Self::SomeKeys(keys) => v.field(0)?.bit_and(u64v(!keys))?.eq(u64v(0))?,
            Self::Elements { most, pack } => length(&v, *pack, u)?.le(u64v(*most))?,
            Self::Members(most) => v.field(0)?.le(u64v(*most))?,
        })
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

/// What a walk over the tests of a part collects beside them
#[derive(Default)]
struct Found {
    rooms: Vec<Room>,
    /// The limits no test is for
    rest: Vec<Room>,
    /// How many limits have a test
    tested: usize,
}

impl Found {
    fn one(&mut self, path: &[u32], within: Within, room: Room) -> Test {
        self.tested += 1;
        Test {
            path: path.to_vec(),
            check: Check::One(within, place(&mut self.rooms, room)),
        }
    }
}

/// The place of `room` in `rooms`, which lists each once
fn place(rooms: &mut Vec<Room>, room: Room) -> usize {
    match rooms.iter().position(|r| *r == room) {
        Some(place) => place,
        None => {
            rooms.push(room);
            rooms.len() - 1
        }
    }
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

    /// Adds to `tests` those that tell the limits of this part apart, and to `found` the limits no
    /// test is for. `path` leads to the part from the value tested
    fn tests(
        &self,
        path: &mut Vec<u32>,
        rep: &Rep,
        u: &Universes,
        found: &mut Found,
        tests: &mut Vec<Test>,
    ) -> LR<()> {
        if found.tested >= TESTED {
            self.limits(&mut found.rest);
            return Ok(());
        }
        match (self, rep) {
            (Field::Int { min, max, .. }, Rep::Int) => {
                let (min, max) = (*min, *max);
                let within = Within::Between { min, max };
                tests.push(found.one(path, within, Room::Integer { min, max }));
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) => {
                for (i, (f, r)) in fs.iter().zip(rs).enumerate() {
                    path.push(index(i)?);
                    f.tests(path, r, u, found, tests)?;
                    path.pop();
                }
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                for (i, (name, r)) in rs.iter().enumerate() {
                    path.push(index(i)?);
                    named(fs, name)?.tests(path, r, u, found, tests)?;
                    path.pop();
                }
            }
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                let within = Within::Keys(key_bits(keys, *k, u)?);
                tests.push(found.one(path, within, Room::Forms));
                entries(keys.iter().zip(range), (*k, r), path, u, found, tests)?;
            }
            (
                Field::Map {
                    universe, range, ..
                },
                Rep::Fun(k, r),
            ) => {
                let within = Within::SomeKeys(key_bits(universe, *k, u)?);
                tests.push(found.one(path, within, Room::Forms));
                entries(universe.iter().zip(range), (*k, r), path, u, found, tests)?;
            }
            (Field::Seq { elems, .. }, Rep::Seq(r, spec)) => {
                let (most, pack) = (elems.len() as u64, spec.pack);
                let within = Within::Elements { most, pack };
                tests.push(found.one(path, within, longest(elems)));
                let Some((elem, others)) = elems.split_first() else {
                    return Ok(());
                };
                let limits = |f: &Field| {
                    let mut all = Vec::new();
                    f.limits(&mut all);
                    all
                };
                let shared = limits(elem);
                if others.iter().any(|f| limits(f) != shared) {
                    elems.iter().for_each(|f| f.limits(&mut found.rest));
                    return Ok(());
                }
                let mut each = Vec::new();
                elem.tests(&mut Vec::new(), r, u, found, &mut each)?;
                if !each.is_empty() {
                    tests.push(Test {
                        path: path.clone(),
                        check: Check::Elements { pack, tests: each },
                    });
                }
            }
            (Field::Sparse { elems, .. }, Rep::Members(..)) => {
                let within = Within::Members(elems.len() as u64);
                tests.push(found.one(path, within, Room::Members(count(elems))));
                let member = member(elems);
                if !found.rest.contains(&member) {
                    found.rest.push(member);
                }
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

/// Adds the tests of a function's entries, which live in registers as `rep` says. Entries with the
/// same limits share their tests
fn entries<'f>(
    entries: impl Iterator<Item = (&'f CanonValue, &'f Field)>,
    (keys, rep): (Keys, &Rep),
    path: &[u32],
    u: &Universes,
    found: &mut Found,
    tests: &mut Vec<Test>,
) -> LR<()> {
    let mut groups: Vec<(u64, Vec<Test>)> = Vec::new();
    for (key, field) in entries {
        let place = 1u64 << key_position(u, keys, key)?;
        let tested = found.tested;
        let mut each = Vec::new();
        field.tests(&mut Vec::new(), rep, u, found, &mut each)?;
        match groups.iter_mut().find(|(_, tests)| *tests == each) {
            Some((places, _)) => {
                *places |= place;
                found.tested = tested;
            }
            None => groups.push((place, each)),
        }
    }
    let groups = groups.into_iter().filter(|(_, tests)| !tests.is_empty());
    tests.extend(groups.map(|(places, tests)| Test {
        path: path.to_vec(),
        check: Check::Entries { places, tests },
    }));
    Ok(())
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
