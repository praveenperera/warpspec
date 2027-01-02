//! Register forms shared by state, operations and trace visitors
//!
//! Sets with small finite member domains use masks in TLC order. Other sets hold
//! their count and ordered members, with room sized from producers and operands.

#![deny(clippy::wildcard_enum_match_arm)]

mod bounds;
mod capacity;
mod collect;
mod flow;
pub(super) mod join;
mod meet;
mod packed;
mod sequence;

use std::cmp::Ordering;
use std::collections::HashMap;

use capacity::Rooms;
use collect::variant_domain;
use sequence::SeqSpec;
use warpspec_lir::budget::NodeBudget;
use warpspec_lir::build::{BuildError, BuildResult, StagedVal};
use warpspec_lir::ir::{ConstVal, Int, Ty};
use warpspec_value::canon::{CanonValue, CheckError, Node, Tree};

use super::compare::Compared;
use super::mask::{Present, Universe, UniverseId, words};
use crate::pipeline::core_ir::{SLOTS, Sort};
use crate::pipeline::schema::AtomCounts;
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::{DeclineReason, DeclineRule};

pub(super) use crate::pipeline::core_ir::visit::Seen;
pub(super) use collect::contiguous;
pub use collect::{ints, tested_sets};
pub use flow::visit_program;
pub(super) use meet::meet_rep;
pub(super) use packed::bit_mask;
pub use packed::{PackLayout, PackedElem, SeqPack};

/// Index into [`Universes::packed_seqs`] naming one bit-packed sequence layout
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PackId(pub(super) u32);

/// The kind of a scalar a set or function domain holds
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Bool,
    Int,
    Str,
    Model,
    Symbol,
}

impl Kind {
    /// The kind of a scalar sort
    pub fn of(sort: &Sort) -> Option<Kind> {
        match sort {
            Sort::Bool => Some(Kind::Bool),
            Sort::Int => Some(Kind::Int),
            Sort::Str => Some(Kind::Str),
            Sort::Model => Some(Kind::Model),
            Sort::Symbol
            | Sort::Bottom
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. }
            | Sort::Dynamic => None,
        }
    }

    /// The kind of a scalar value
    pub fn of_value(v: &CanonValue) -> Option<Kind> {
        match v.node() {
            Node::Bool(_) => Some(Kind::Bool),
            Node::Int(_) => Some(Kind::Int),
            Node::Str(_) => Some(Kind::Str),
            Node::Model(_) => Some(Kind::Model),
            Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => None,
        }
    }
}

/// The universe the keys of a function register index
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Keys {
    /// Every scalar of one kind the model names, or for integers only those some function has
    /// for a key: a set of integers lists its members, so no mask of one spans the kind
    Scalar(Kind),
    /// The compound values of one sort some function has for a key, by their place among
    /// [`Universes`]' lists
    Compound(usize),
}

/// The compound values of one sort that a layout, a constant or a constructor gives some
/// function for a key, in TLC's order. No register holds a function on any other key of the
/// sort, so a value that is none of them is in no function's domain
struct Compounds {
    sort: Sort,
    keys: Vec<CanonValue>,
}

/// Whether a register may hold a function on tuples, records, sets or functions
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompoundKeys {
    /// By their place among the ones the model gives some function
    Indexed,
    /// On a GPU, where no test runs a search over them
    Refused,
}

/// The values of each scalar kind the model names, in TLC's order, and the longest sequence
/// a register holds
pub struct Universes {
    pub(super) seed: Option<std::cell::RefCell<super::arena::Seed>>,
    rooms: Rooms,
    packed_seqs: Vec<SeqPack>,
    seq_packs: HashMap<Sort, PackId>,
    bools: Vec<CanonValue>,
    ints: Vec<CanonValue>,
    int_keys: Vec<CanonValue>,
    strs: Vec<CanonValue>,
    models: Vec<CanonValue>,
    symbols: Vec<CanonValue>,
    compounds: Vec<Compounds>,
    /// The universes sets are held as bits over, each after those its members' forms name
    listed: Vec<Universe>,
    /// The tables that find a key among those of more than [`SLOTS`], named after the universes
    /// of sets
    key_tables: Vec<(Keys, Universe)>,
    /// The numbers a loop over the slots of a long sequence, set or function reads for each
    slot_tables: std::cell::RefCell<Vec<Vec<u64>>>,
    /// The longest sequence whose `DOMAIN` the model takes
    domain_seq_cap: u32,
    /// The forms compared by functions of their own
    pub(super) compared: Compared,
}

impl Universes {
    /// The universe `id` names
    pub fn universe(&self, id: UniverseId) -> &Universe {
        let at = id.0 as usize;
        match at.checked_sub(self.listed.len()) {
            None => &self.listed[at],
            Some(at) => &self.key_tables[at].1,
        }
    }

    /// The universe whose tables find a key among `k`, none where the keys are few or their form
    /// is already a place among them
    pub(super) fn key_table(&self, k: Keys) -> Option<UniverseId> {
        let at = self.key_tables.iter().position(|(keys, _)| *keys == k)?;
        u32::try_from(self.listed.len() + at).ok().map(UniverseId)
    }

    /// Makes the tables of every function sort with more keys than a lookup compares in turn
    fn index_keys(&mut self) -> BuildResult<()> {
        let compound = (0..self.compounds.len()).map(Keys::Compound);
        for k in compound.chain([Keys::Scalar(Kind::Int)]) {
            let keys = self.keys(k).to_vec();
            if keys.len() <= SLOTS || matches!(k, Keys::Scalar(_)) && contiguous(&ints(&keys)) {
                continue;
            }
            let sort = match k {
                Keys::Scalar(_) => Sort::Int,
                Keys::Compound(i) => self.compounds[i].sort.clone(),
            };
            // a sort without a form is declined where the walk meets it
            let Ok(rep) = Rep::of(&sort, self) else {
                continue;
            };
            let id = UniverseId(index(self.listed.len() + self.key_tables.len())?);
            let table = Universe::new(id, sort, rep, keys, self)?;
            self.key_tables.extend(table.map(|table| (k, table)));
        }
        Ok(())
    }

    /// Adds the tables of every listed universe to the module that reads them, and the handles
    /// of every atom and key where the module has an arena
    pub fn declare(&self, out: &mut warpspec_lir::build::ModuleBuilder) -> BuildResult<()> {
        self.listed.iter().try_for_each(|u| u.declare(out))?;
        (self.key_tables.iter()).try_for_each(|(_, u)| u.declare(out))?;
        for (i, values) in self.slot_tables.borrow().iter().enumerate() {
            out.add_u64_table(format!("slot_table_{i}"), values)?;
        }
        let Some(seed) = &self.seed else {
            return Ok(());
        };
        seed.borrow().declare_enums(out)?;
        let scalars =
            [Kind::Bool, Kind::Int, Kind::Str, Kind::Model, Kind::Symbol].map(Keys::Scalar);
        for keys in (scalars.into_iter()).chain((0..self.compounds.len()).map(Keys::Compound)) {
            let Some(name) = self.handles(keys) else {
                continue;
            };
            let values = self.keys(keys);
            let ty = Ty::Array(Box::new(Ty::Int(Int::U32)), values.len() as u64);
            let handles = (values.iter())
                .map(|v| Ok(ConstVal::Int(self.handle(v)?.into())))
                .collect::<BuildResult<_>>()?;
            out.add_const(name, ty, ConstVal::Array(handles))?;
        }
        Ok(())
    }

    /// The name of the table of `values`, one for each slot of a layout
    pub(super) fn slot_table(&self, values: Vec<u64>) -> String {
        let mut tables = self.slot_tables.borrow_mut();
        let at = tables.iter().position(|table| *table == values);
        let id = at.unwrap_or_else(|| {
            tables.push(values);
            tables.len() - 1
        });
        format!("slot_table_{id}")
    }

    /// Whether this lowering has an arena and emits handle tables
    pub(super) fn has_arena(&self) -> bool {
        self.seed.is_some()
    }

    /// The table of the handles of the keys `keys`, or `None` where no arena or keys exist
    pub(super) fn handles(&self, keys: Keys) -> Option<String> {
        if self.seed.is_none() || self.keys(keys).is_empty() {
            return None;
        }
        Some(match keys {
            Keys::Scalar(k) => format!("whole_{k:?}").to_lowercase(),
            Keys::Compound(i) => format!("whole_{i}"),
        })
    }

    /// The id the arena knows the record field `name` by
    pub(super) fn field(&self, name: &str) -> BuildResult<u32> {
        self.seeded(|seed| seed.field(name))
    }

    /// Every member of every listed universe
    pub fn listed_values(&self) -> impl Iterator<Item = &CanonValue> {
        self.listed.iter().flat_map(Universe::values)
    }

    pub(super) fn handle(&self, value: &CanonValue) -> BuildResult<u32> {
        self.seeded(|seed| seed.value(value))
    }

    fn seeded(
        &self,
        id: impl FnOnce(&mut super::arena::Seed) -> warpspec_intern::Rt<u32>,
    ) -> BuildResult<u32> {
        let seed = (self.seed.as_ref())
            .ok_or_else(|| BuildError::InvalidLayout("handle without arena".into()))?;
        id(&mut seed.borrow_mut()).map_err(|e| BuildError::InvalidLayout(e.to_string()))
    }

    fn values_mut(&mut self, k: Kind) -> &mut Vec<CanonValue> {
        match k {
            Kind::Bool => &mut self.bools,
            Kind::Int => &mut self.ints,
            Kind::Str => &mut self.strs,
            Kind::Model => &mut self.models,
            Kind::Symbol => &mut self.symbols,
        }
    }

    /// The universe of kind `k`
    pub fn values(&self, k: Kind) -> &[CanonValue] {
        match k {
            Kind::Bool => &self.bools,
            Kind::Int => &self.ints,
            Kind::Str => &self.strs,
            Kind::Model => &self.models,
            Kind::Symbol => &self.symbols,
        }
    }

    /// How many strings and model values a one-word set must have a bit for
    fn atoms(&self) -> AtomCounts {
        AtomCounts {
            strs: self.strs.len(),
            models: self.models.len(),
        }
    }

    /// The universe a function on keys of sort `dom` takes them from
    fn keys_of(&self, dom: &Sort) -> Option<Keys> {
        match Kind::of(dom) {
            Some(k) => Some(Keys::Scalar(k)),
            None => self
                .compounds
                .iter()
                .position(|c| c.sort == *dom)
                .map(Keys::Compound),
        }
    }

    /// The keys a function register over `k` has a slot for, in TLC's order
    pub fn keys(&self, k: Keys) -> &[CanonValue] {
        match k {
            Keys::Scalar(Kind::Int) => &self.int_keys,
            Keys::Scalar(k @ (Kind::Bool | Kind::Str | Kind::Model | Kind::Symbol)) => {
                self.values(k)
            }
            Keys::Compound(i) => &self.compounds[i].keys,
        }
    }

    /// How a function register over `k` tells which of those keys it has
    pub(super) fn present(&self, k: Keys) -> Present {
        Present::of(self.keys(k).len())
    }

    /// The position of `v` among the keys of `k`, none for a value no function over them has
    /// in its domain
    pub fn key_index(&self, k: Keys, v: &CanonValue) -> Option<usize> {
        self.keys(k).iter().position(|x| x == v)
    }

    /// The compound keys of every function sort the model has
    pub fn compound_keys(&self) -> impl Iterator<Item = &CanonValue> {
        self.compounds.iter().flat_map(|c| &c.keys)
    }

    /// Whether TLC compares a value of sort `key` with the keys of `k`
    pub fn comparable_key(&self, k: Keys, key: &Sort) -> bool {
        match k {
            Keys::Scalar(Kind::Str | Kind::Model) if *key == Sort::Symbol => true,
            Keys::Scalar(k) => Kind::of(key) == Some(k),
            Keys::Compound(i) => !sorts::has_dynamic(&sorts::join(&self.compounds[i].sort, key)),
        }
    }

    /// The position of the scalar `v` in its kind's universe
    pub fn index(&self, v: &CanonValue) -> Option<usize> {
        let k = Kind::of_value(v)?;
        self.values(k).iter().position(|x| x == v)
    }
}

/// `xs` merge sorted in TLC's order, declined at the first pair it cannot compare. The order is
/// partial until then, which the standard sorts may panic on
fn ordered(mut xs: Vec<CanonValue>, tree: &Tree) -> Result<Vec<CanonValue>, CheckError> {
    if xs.len() <= 1 {
        return Ok(xs);
    }
    let right = ordered(xs.split_off(xs.len() / 2), tree)?;
    let left = ordered(xs, tree)?;
    let mut out = Vec::with_capacity(left.len() + right.len());
    let (mut left, mut right) = (left.into_iter().peekable(), right.into_iter().peekable());
    while let (Some(a), Some(b)) = (left.peek(), right.peek()) {
        let next = match tree.cmp(a, b)? {
            Ordering::Less | Ordering::Equal => left.next(),
            Ordering::Greater => right.next(),
        };
        out.extend(next);
    }
    out.extend(left.chain(right));
    Ok(out)
}

/// Distinct values of one sort in TLC's order, strictly increasing so a position names one
/// value and a mask walk meets each member once; values TLC cannot order decline
fn canonical(xs: Vec<CanonValue>, tree: &Tree) -> Result<Vec<CanonValue>, DeclineReason> {
    let unordered = || DeclineReason::IdentitySensitive {
        op: None,
        expr: None,
        why: "values TLC cannot order against each other".into(),
    };
    // TLC orders model values of two types through no third value, so an untyped one between
    // them would leave the sort without a total order
    let types: std::collections::BTreeSet<char> = xs
        .iter()
        .filter_map(|v| match v.node() {
            Node::Model(m) => m.model_type(),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        })
        .collect();
    if types.len() > 1 {
        return Err(unordered());
    }
    let mut xs = ordered(xs, tree).map_err(|_| unordered())?;
    xs.dedup();
    for w in xs.windows(2) {
        if tree.cmp(&w[0], &w[1]).map_err(|_| unordered())? != Ordering::Less {
            return Err(unordered());
        }
    }
    Ok(xs)
}

/// A register field or universe index must fit the LIR operand
pub(super) fn index(i: usize) -> BuildResult<u32> {
    u32::try_from(i).map_err(|_| BuildError::InvalidLayout("register index exceeds u32".into()))
}

/// How a value of one sort lives in a register
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Rep {
    Handle,
    Bool,
    Int,
    /// An index into the string or model value universe
    Atom(Kind),
    /// A mask over the element kind's universe
    Set(Kind),
    /// The words of a mask over a listed universe
    Mask(UniverseId),
    /// Live count and sorted unique elements, with a zero suffix
    Members(Box<Rep>, u32),
    Tuple(Vec<Rep>),
    /// Fields in name order
    Record(Vec<(String, Rep)>),
    /// Record alternatives ordered by their TLC domains, with one live payload
    Variants(Vec<Rep>),
    /// The mask of the keys present over their universe and the value at each, zero where the
    /// key is absent
    Fun(Keys, Box<Rep>),
    /// The count of the keys present and the pair of each with its value, in TLC's order, with a
    /// zero suffix
    Graph(Keys, Box<Rep>, u32),
    /// A sequence of at most `spec.cap` elements, either bit-packed or an unpacked array
    /// with zero-padded trailing slots so plain equality is the value's
    Seq(Box<Rep>, SeqSpec),
}

/// A set's form and what its members are
#[derive(Clone, Copy)]
pub enum SetRep<'r> {
    Bits(Kind),
    Mask(UniverseId),
    Members(&'r Rep),
}

impl Rep {
    /// Whether both forms are of records on the same fields
    pub fn same_fields(&self, other: &Rep) -> bool {
        let (Rep::Record(xs), Rep::Record(ys)) = (self, other) else {
            return false;
        };
        xs.iter().map(|(n, _)| n).eq(ys.iter().map(|(n, _)| n))
    }

    /// The forms a value of this one may take: each record form where the fields differ, or itself
    pub fn forms(&self) -> &[Rep] {
        if let Rep::Variants(rows) = self {
            rows
        } else {
            std::slice::from_ref(self)
        }
    }

    /// The form of a set, none for any other value
    pub fn as_set(&self) -> Option<SetRep<'_>> {
        match self {
            Rep::Set(k) => Some(SetRep::Bits(*k)),
            Rep::Mask(id) => Some(SetRep::Mask(*id)),
            Rep::Members(e, _) => Some(SetRep::Members(e)),
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Seq(..) => None,
        }
    }

    /// The forms of the key and the value in an entry of a listed function
    pub(super) fn entry(pair: &Rep) -> Option<(&Rep, &Rep)> {
        let Rep::Tuple(xs) = pair else {
            return None;
        };
        let [key, value] = xs.as_slice() else {
            return None;
        };
        Some((key, value))
    }

    /// The representation of sort `sort`, or why it has none
    pub fn of(sort: &Sort, u: &Universes) -> Result<Rep, DeclineReason> {
        // preflight the full array product before constructing padding or unrolling equality
        Self::shape(sort, u, 1, &mut NodeBudget::default())
    }

    /// The form of the parts of a collection. One whose parts have no sort holds none, so any
    /// form pads it
    fn part(
        sort: &Sort,
        u: &Universes,
        copies: u64,
        width: &mut NodeBudget,
    ) -> Result<Rep, DeclineReason> {
        if *sort == Sort::Bottom {
            width.charge(copies)?;
            Ok(Rep::Bool)
        } else {
            Self::shape(sort, u, copies, width)
        }
    }

    fn shape(
        sort: &Sort,
        u: &Universes,
        copies: u64,
        width: &mut NodeBudget,
    ) -> Result<Rep, DeclineReason> {
        width.charge(copies)?;
        Ok(match sort {
            Sort::Dynamic => Rep::Handle,
            Sort::Bool => Rep::Bool,
            Sort::Int => Rep::Int,
            Sort::Str => Rep::Atom(Kind::Str),
            Sort::Model => Rep::Atom(Kind::Model),
            Sort::Symbol => Rep::Atom(Kind::Symbol),
            Sort::Set(e) => {
                let mut cap = u.rooms.set_cap(sort);
                match Kind::of(e) {
                    Some(Kind::Int) => cap = cap.max(u.domain_seq_cap),
                    Some(k) if u.atoms().fit_word(e) => return Ok(Rep::Set(k)),
                    Some(_) | None => {}
                }
                if let Some(at) = u.listed.iter().position(|x| x.sort() == &**e) {
                    let n = words(u.listed[at].len()) as u64;
                    width.charge(copies.saturating_mul(n))?;
                    return Ok(Rep::Mask(UniverseId(at as u32)));
                }
                if cap > 4096 {
                    return Err(DeclineRule::LoweringCapacityLimit
                        .with_detail(format!("a set temporary of {cap} members")));
                }
                let count = copies.saturating_mul(u64::from(cap.max(1)));
                let capacity = if **e == Sort::Bottom { 0 } else { cap.max(1) };
                Rep::Members(Box::new(Self::part(e, u, count, width)?), capacity)
            }
            Sort::Tuple(xs) if !xs.is_empty() => Rep::Tuple(
                xs.iter()
                    .map(|x| Self::shape(x, u, copies, width))
                    .collect::<Result<_, _>>()?,
            ),
            Sort::Variants(rows) => {
                let mut cases = Vec::new();
                for fields in rows {
                    let domain = variant_domain(fields.keys().map(|name| {
                        u.strs.iter().find_map(|v| {
                            let Node::Str(s) = v.node() else { return None };
                            (s.as_str() == name).then(|| s.rank())
                        })
                    }))?;
                    cases.push((
                        domain,
                        Self::shape(&Sort::Record(fields.clone()), u, copies, width)?,
                    ));
                }
                cases.sort_by(|a, b| a.0.cmp(&b.0));
                Rep::Variants(cases.into_iter().map(|(_, r)| r).collect())
            }
            Sort::Record(fs) if !fs.is_empty() => Rep::Record(
                fs.iter()
                    .map(|(n, x)| Ok((n.clone(), Self::shape(x, u, copies, width)?)))
                    .collect::<Result<_, DeclineReason>>()?,
            ),
            Sort::Function { dom, range } => {
                let k = u.keys_of(dom).ok_or_else(|| {
                    DeclineRule::UnsupportedFunctionDomainSort
                        .with_detail(format!("a function on values of sort {dom:?}"))
                })?;
                match k {
                    Keys::Scalar(_) => {}
                    // a key met at run time is compared with each of them in its own form
                    Keys::Compound(_) => {
                        Self::shape(dom, u, 1, width)?;
                    }
                }
                let n = u.keys(k).len();
                let cap = u.rooms.fun_cap(sort, n);
                if n > SLOTS && Self::lists_keys(dom, range, u, (n, cap))? {
                    let count = copies.saturating_mul(u64::from(cap));
                    let key = Self::shape(dom, u, count, width)?;
                    let value = Self::part(range, u, count, width)?;
                    return Ok(Rep::Graph(k, Box::new(Rep::Tuple(vec![key, value])), cap));
                }
                let copies = copies.saturating_mul(n as u64);
                Rep::Fun(k, Box::new(Self::part(range, u, copies, width)?))
            }
            Sort::Seq(e) => {
                let spec = u.seq_spec_of(sort);
                let elem_copies = match spec.pack {
                    Some(id) => copies.saturating_mul(u.seq_pack(id).leaf_count() as u64),
                    None => copies.saturating_mul(u64::from(spec.cap)),
                };
                Rep::Seq(Box::new(Self::part(e, u, elem_copies, width)?), spec)
            }
            Sort::Bottom => Rep::Bool,
            other @ Sort::Tuple(_) | other @ Sort::Record(_) => {
                return Err(DeclineRule::IncompatibleRegisterForm
                    .with_detail(format!("a value of sort {other:?}")));
            }
        })
    }

    /// Whether a function from `dom` to `range` takes less room as a list of the `cap` keys it
    /// has at most than with a slot for each of the `n` it may have
    fn lists_keys(
        dom: &Sort,
        range: &Sort,
        u: &Universes,
        (n, cap): (usize, u32),
    ) -> Result<bool, DeclineReason> {
        let key = Self::of(dom, u)?.width(u) as u64;
        let value = Self::part(range, u, 1, &mut NodeBudget::default())?.width(u) as u64;
        let listed = u64::from(cap).saturating_mul(key + value);
        let slots = (n as u64).saturating_mul(value) + words(n) as u64;
        Ok(1 + listed < slots)
    }

    /// The LIR type of the representation
    pub fn ty(&self, u: &Universes) -> Ty {
        match self {
            Rep::Bool => Ty::Bool,
            Rep::Int => Ty::Int(Int::I64),
            Rep::Handle | Rep::Atom(_) => Ty::Int(Int::U32),
            Rep::Set(_) => Ty::Int(Int::U64),
            Rep::Mask(id) => Ty::Array(
                Box::new(Ty::Int(Int::U64)),
                words(u.universe(*id).len()) as u64,
            ),
            Rep::Tuple(xs) => Ty::Tuple(xs.iter().map(|x| x.ty(u)).collect()),
            Rep::Variants(rows) => Ty::Tuple(
                std::iter::once(Ty::Int(Int::U32))
                    .chain(rows.iter().map(|r| r.ty(u)))
                    .collect(),
            ),
            Rep::Record(fs) => Ty::Tuple(fs.iter().map(|(_, x)| x.ty(u)).collect()),
            Rep::Fun(k, r) => Ty::Tuple(vec![
                u.present(*k).ty(),
                Ty::Array(Box::new(r.ty(u)), (u.keys(*k).len() as u64).max(1)),
            ]),
            Rep::Members(e, cap) | Rep::Graph(_, e, cap) => Ty::Tuple(vec![
                Ty::Int(Int::U64),
                Ty::Array(Box::new(e.ty(u)), u64::from(*cap).max(1)),
            ]),
            Rep::Seq(e, spec) => match spec.pack {
                Some(id) => u.seq_pack(id).ty(),
                None => Ty::Tuple(vec![
                    Ty::Int(Int::U64),
                    Ty::Array(Box::new(e.ty(u)), u64::from(spec.cap).max(1)),
                ]),
            },
        }
    }

    /// Whether a test of a function of this form for a key needs no list of its keys
    pub(super) fn tests_keys(&self) -> bool {
        match self {
            Rep::Fun(Keys::Scalar(_), _) | Rep::Graph(..) | Rep::Seq(..) | Rep::Variants(_) => true,
            Rep::Fun(Keys::Compound(_), _)
            | Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_) => false,
        }
    }

    /// The zero value, which every absent function entry holds
    pub fn zero(&self, u: &Universes) -> BuildResult<StagedVal> {
        Ok(match self {
            Rep::Bool => StagedVal::bool(false),
            Rep::Int => StagedVal::i64(0),
            Rep::Handle | Rep::Atom(_) => StagedVal::u32(0),
            Rep::Set(_) => StagedVal::u64(0),
            Rep::Mask(id) => {
                StagedVal::fill(StagedVal::u64(0), words(u.universe(*id).len()) as u64)
            }
            Rep::Tuple(xs) => {
                StagedVal::tuple(xs.iter().map(|x| x.zero(u)).collect::<BuildResult<_>>()?)
            }
            Rep::Variants(rows) => StagedVal::tuple(
                std::iter::once(Ok(StagedVal::u32(0)))
                    .chain(rows.iter().map(|r| r.zero(u)))
                    .collect::<BuildResult<_>>()?,
            ),
            Rep::Record(fs) => StagedVal::tuple(
                fs.iter()
                    .map(|(_, x)| x.zero(u))
                    .collect::<BuildResult<_>>()?,
            ),
            Rep::Fun(k, r) => StagedVal::tuple(vec![
                u.present(*k).only(std::iter::empty())?,
                StagedVal::fill(r.zero(u)?, (u.keys(*k).len() as u64).max(1)),
            ]),
            Rep::Members(e, cap) | Rep::Graph(_, e, cap) => StagedVal::tuple(vec![
                StagedVal::u64(0),
                StagedVal::fill(e.zero(u)?, u64::from(*cap).max(1)),
            ]),
            Rep::Seq(e, spec) => match spec.pack {
                Some(id) => u.seq_pack(id).zero(),
                None => StagedVal::tuple(vec![
                    StagedVal::u64(0),
                    StagedVal::fill(e.zero(u)?, u64::from(spec.cap).max(1)),
                ]),
            },
        })
    }

    /// A sequence of the register values `elems`, padded with the element form's zero
    pub fn seq(e: &Rep, cap: u32, elems: Vec<StagedVal>, u: &Universes) -> BuildResult<StagedVal> {
        let n = elems.len() as u64;
        let mut all = elems;
        while (all.len() as u64) < u64::from(cap).max(1) {
            all.push(e.zero(u)?);
        }
        Ok(StagedVal::tuple(vec![
            StagedVal::u64(n),
            StagedVal::array(e.ty(u), all)?,
        ]))
    }

    /// Choose one record domain and zero every inactive payload
    pub fn variant(
        rows: &[Rep],
        tag: usize,
        value: StagedVal,
        u: &Universes,
    ) -> BuildResult<StagedVal> {
        let mut parts = vec![StagedVal::u32(index(tag)?)];
        for (j, r) in rows.iter().enumerate() {
            parts.push(if j == tag { value.clone() } else { r.zero(u)? });
        }
        Ok(StagedVal::tuple(parts))
    }
}

/// A function value's graph, a sequence's and a record's included
pub fn graph(v: &CanonValue, u: &Universes) -> Option<Vec<(CanonValue, CanonValue)>> {
    match v.node() {
        Node::Fun(kv) => Some(kv.to_vec()),
        Node::Seq(xs) => {
            // a sequence is the function on 1..n, whose keys the function keys must name
            let ints = u.keys(Keys::Scalar(Kind::Int));
            xs.iter()
                .enumerate()
                .map(|(i, x)| {
                    let key = ints
                        .iter()
                        .find(|k| matches!(k.node(), Node::Int(j) if j as usize == i + 1))?;
                    Some((key.clone(), x.clone()))
                })
                .collect()
        }
        Node::Rec(fs) => {
            let strs = u.values(Kind::Str);
            fs.iter()
                .map(|(n, x)| {
                    let key = strs
                        .iter()
                        .find(|k| matches!(k.node(), Node::Str(s) if s.as_str() == n.as_str()))?;
                    Some((key.clone(), x.clone()))
                })
                .collect()
        }
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_value::canon::{NameTable, Tree};

    fn empty_universes(seeded: bool) -> Universes {
        let tree = Tree::new(NameTable::new([]));
        Universes {
            compared: Compared::default(),
            seed: seeded.then(|| std::cell::RefCell::new(super::super::arena::Seed::new(&[]))),
            bools: vec![tree.bool(false), tree.bool(true)],
            ints: Vec::new(),
            int_keys: Vec::new(),
            strs: Vec::new(),
            models: Vec::new(),
            symbols: Vec::new(),
            compounds: vec![Compounds {
                sort: Sort::Tuple(vec![Sort::Int]),
                keys: Vec::new(),
            }],
            listed: Vec::new(),
            key_tables: Vec::new(),
            slot_tables: Default::default(),
            rooms: Rooms::default(),
            packed_seqs: Vec::new(),
            seq_packs: HashMap::new(),
            domain_seq_cap: 0,
        }
    }

    #[test]
    fn canonical_declines_incomparable_values_without_a_total_order() {
        let tree = Tree::new(NameTable::new([]));
        let ints = |ns: &[i32]| -> Vec<CanonValue> { ns.iter().map(|&n| tree.int(n)).collect() };
        assert_eq!(
            canonical(ints(&[3, 1, 2, 3, 1]), &tree),
            Ok(ints(&[1, 2, 3]))
        );
        // no third value orders an integer against a set of integers
        let mixed = (0..64)
            .map(|i| match i * 7 % 3 {
                0 => tree.set(ints(&[i])).unwrap(),
                _ => tree.int(63 - i),
            })
            .collect();
        assert!(matches!(
            canonical(mixed, &tree),
            Err(DeclineReason::IdentitySensitive { .. })
        ));
    }

    #[test]
    fn handles_returns_none_without_arena_or_for_empty_key_tables() {
        let no_arena = empty_universes(false);
        assert!(!no_arena.has_arena());
        assert_eq!(no_arena.handles(Keys::Scalar(Kind::Bool)), None);
        assert_eq!(no_arena.handles(Keys::Compound(0)), None);

        let seeded = empty_universes(true);
        assert!(seeded.has_arena());
        assert_eq!(
            seeded.handles(Keys::Scalar(Kind::Bool)).as_deref(),
            Some("whole_bool")
        );
        assert_eq!(seeded.handles(Keys::Scalar(Kind::Str)), None);
        assert_eq!(seeded.handles(Keys::Compound(0)), None);
    }
}
