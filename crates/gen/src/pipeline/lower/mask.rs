//! Sets held as one bit per member of a listed universe
//!
//! A set over a small finite universe keeps one bit per possible member, one word
//! per 64 members, so a union, a subset test or a quantifier costs words and not members. A
//! [`Universe`] lists the members in TLC's order, so a walk over the bits meets them as TLC
//! does. Its columns are constant tables, one per scalar part of a member, which read a field
//! of the member at a position without building the member; its [`RowPlan`]s find the position
//! of a value computed at run time. A value no member equals has no bit: a test answers that
//! it is absent, and an insertion stops the run

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use warpspec_lir::build::{
    BlockBuilder, BuildError, BuildResult, ModuleBuilder, StagedLocal, StagedPlace, StagedVal,
    TypedVal,
};
use warpspec_lir::ir::{ConstVal, Int, Ty};
use warpspec_value::canon::{CanonValue, Node};

use super::rep::{Kind, PackLayout, Rep, Universes, graph, index};
use super::walk::u64v;
use crate::pipeline::core_ir::Sort;

/// The members one word holds
pub(super) const WORD: usize = 64;
/// The most scalar parts a member may have for its universe to keep a column of each
const MAX_LEAVES: usize = 512;
/// The most codes a table indexed by a scalar's value lists
const MAX_CODES: i128 = 4096;
/// The most entries of a table from ranks to positions
const MAX_RANKS: u64 = 1 << 16;
/// A table entry that names no position
const NONE: u32 = u32::MAX;

/// The first id of a table, whose set is walked and searched and never held as bits
pub(super) const TABLES: u32 = 1 << 31;

/// The place of a listed universe among the model's
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UniverseId(pub(super) u32);

/// The words a set of `members` members takes
pub fn words(members: usize) -> usize {
    members.div_ceil(WORD).max(1)
}

/// One scalar part of a register form
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Leaf {
    Bool,
    Int,
    /// An atom, a tag or a handle
    Index,
    /// A length, a function's keys or a set's word
    Bits,
}

impl Leaf {
    /// The scalar type a table holds the part in
    fn int(self) -> Int {
        match self {
            Leaf::Bool | Leaf::Index => Int::U32,
            Leaf::Int => Int::I64,
            Leaf::Bits => Int::U64,
        }
    }

    /// The part as a register holds it, from the word a table holds
    fn held(self, x: StagedVal) -> BuildResult<StagedVal> {
        match self {
            Leaf::Bool => x.ne(StagedVal::u32(0)),
            Leaf::Int | Leaf::Index | Leaf::Bits => Ok(x),
        }
    }

    /// The constant `code` as the word a table holds
    fn raw(self, code: i128) -> BuildResult<StagedVal> {
        match self {
            Leaf::Bool => Ok(StagedVal::u32(u32::from(code != 0))),
            Leaf::Int | Leaf::Index | Leaf::Bits => self.literal(code),
        }
    }

    fn literal(self, code: i128) -> BuildResult<StagedVal> {
        let past = || BuildError::InvalidLayout(format!("{code} is no {self:?} part"));
        Ok(match self {
            Leaf::Bool => StagedVal::bool(code != 0),
            Leaf::Int => StagedVal::i64(i64::try_from(code).map_err(|_| past())?),
            Leaf::Index => StagedVal::u32(u32::try_from(code).map_err(|_| past())?),
            Leaf::Bits => StagedVal::u64(u64::try_from(code).map_err(|_| past())?),
        })
    }
}

impl Rep {
    /// The scalar parts of the form, in the order [`Self::codes`] lists a value's
    fn leaves(&self, u: &Universes, out: &mut Vec<Leaf>) {
        match self {
            Rep::Handle | Rep::Atom(_) => out.push(Leaf::Index),
            Rep::Bool => out.push(Leaf::Bool),
            Rep::Int => out.push(Leaf::Int),
            Rep::Set(_) => out.push(Leaf::Bits),
            Rep::Mask(id) => out.extend(vec![Leaf::Bits; words(u.universe(*id).len())]),
            Rep::Tuple(xs) => xs.iter().for_each(|x| x.leaves(u, out)),
            Rep::Record(fs) => fs.iter().for_each(|(_, x)| x.leaves(u, out)),
            Rep::Variants(rows) => {
                out.push(Leaf::Index);
                rows.iter().for_each(|x| x.leaves(u, out));
            }
            Rep::Fun(k, r) => {
                out.extend(vec![Leaf::Bits; u.present(*k).words()]);
                (0..u.keys(*k).len()).for_each(|_| r.leaves(u, out));
            }
            Rep::Members(e, cap) | Rep::Graph(_, e, cap) => {
                out.push(Leaf::Bits);
                (0..*cap).for_each(|_| e.leaves(u, out));
            }
            Rep::Seq(e, spec) => match spec.pack {
                Some(id) => out.extend(vec![Leaf::Bits; u.seq_pack(id).leaf_count()]),
                None => {
                    out.push(Leaf::Bits);
                    (0..spec.cap).for_each(|_| e.leaves(u, out));
                }
            },
        }
    }

    pub(super) fn width(&self, u: &Universes) -> usize {
        match self {
            Rep::Handle | Rep::Atom(_) | Rep::Bool | Rep::Int | Rep::Set(_) => 1,
            Rep::Mask(id) => words(u.universe(*id).len()),
            Rep::Tuple(xs) => xs.iter().map(|x| x.width(u)).sum(),
            Rep::Record(fs) => fs.iter().map(|(_, x)| x.width(u)).sum(),
            Rep::Variants(rows) => 1 + rows.iter().map(|x| x.width(u)).sum::<usize>(),
            Rep::Fun(k, r) => u.present(*k).words() + u.keys(*k).len() * r.width(u),
            Rep::Members(e, cap) | Rep::Graph(_, e, cap) => 1 + *cap as usize * e.width(u),
            Rep::Seq(e, spec) => match spec.pack {
                Some(id) => u.seq_pack(id).leaf_count(),
                None => 1 + spec.cap as usize * e.width(u),
            },
        }
    }

    /// Lists the scalar parts of the constant `v` in this form, whose every unused part is
    /// zero, and answers whether `v` has the form
    fn codes(&self, v: &CanonValue, u: &Universes, out: &mut Vec<i128>) -> BuildResult<bool> {
        let zeros = |out: &mut Vec<i128>, n: usize| out.resize(out.len() + n, 0);
        let code = match (self, v.node()) {
            (Rep::Handle, _) => Some(i128::from(u.handle(v)?)),
            (Rep::Bool, Node::Bool(b)) => Some(i128::from(b)),
            (Rep::Int, Node::Int(i)) => Some(i128::from(i)),
            (Rep::Atom(k), _) => u
                .values(*k)
                .iter()
                .position(|x| x == v)
                .map(index)
                .transpose()?
                .map(i128::from),
            (Rep::Set(k), Node::Set(xs)) => {
                let mut mask = 0u64;
                for x in xs {
                    match u.index(x) {
                        Some(i) if Kind::of_value(x) == Some(*k) => mask |= 1 << i,
                        _ => return Ok(false),
                    }
                }
                Some(i128::from(mask))
            }
            (Rep::Mask(id), Node::Set(xs)) => {
                let universe = u.universe(*id);
                let mut mask = vec![0u64; words(universe.len())];
                for x in xs {
                    let Some(i) = universe.position(x) else {
                        return Ok(false);
                    };
                    mask[i / WORD] |= 1 << (i % WORD);
                }
                out.extend(mask.into_iter().map(i128::from));
                return Ok(true);
            }
            (Rep::Tuple(rs), Node::Seq(xs)) if rs.len() == xs.len() => {
                for (r, x) in rs.iter().zip(xs) {
                    if !r.codes(x, u, out)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            (Rep::Members(e, cap), Node::Set(xs)) => {
                if xs.len() > *cap as usize {
                    return Ok(false);
                }
                out.push(xs.len() as i128);
                for x in xs {
                    if !e.codes(x, u, out)? {
                        return Ok(false);
                    }
                }
                zeros(out, (*cap as usize - xs.len()) * e.width(u));
                return Ok(true);
            }
            (Rep::Seq(e, spec), Node::Seq(xs)) => {
                if let Some(id) = spec.pack {
                    return Ok(u.seq_pack(id).encode_const(xs, u, out));
                }
                if xs.len() > spec.cap as usize {
                    return Ok(false);
                }
                out.push(xs.len() as i128);
                for x in xs {
                    if !e.codes(x, u, out)? {
                        return Ok(false);
                    }
                }
                zeros(out, (spec.cap as usize - xs.len()) * e.width(u));
                return Ok(true);
            }
            (Rep::Variants(rows), Node::Rec(_)) => {
                for (tag, row) in rows.iter().enumerate() {
                    let mut part = Vec::new();
                    if row.codes(v, u, &mut part)? {
                        out.push(tag as i128);
                        for (i, other) in rows.iter().enumerate() {
                            match i == tag {
                                true => out.append(&mut part),
                                false => zeros(out, other.width(u)),
                            }
                        }
                        return Ok(true);
                    }
                }
                None
            }
            (Rep::Record(fs), Node::Rec(xs)) if fs.len() == xs.len() => {
                for (n, r) in fs {
                    let Some((_, x)) = xs.iter().find(|(m, _)| m.as_str() == n) else {
                        return Ok(false);
                    };
                    if !r.codes(x, u, out)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            (Rep::Graph(k, entry, cap), _) => {
                let (Some(graph), Some((key, range))) = (graph(v, u), Rep::entry(entry)) else {
                    return Ok(false);
                };
                if graph.len() > *cap as usize {
                    return Ok(false);
                }
                let (n, mut entries) = (graph.len(), Vec::with_capacity(graph.len()));
                for (x, value) in graph {
                    let Some(at) = u.key_index(*k, &x) else {
                        return Ok(false);
                    };
                    let mut part = Vec::new();
                    if !key.codes(&x, u, &mut part)? || !range.codes(&value, u, &mut part)? {
                        return Ok(false);
                    }
                    entries.push((at, part));
                }
                entries.sort_by_key(|(at, _)| *at);
                out.push(n as i128);
                entries.iter().for_each(|(_, part)| out.extend(part));
                zeros(out, (*cap as usize - n) * entry.width(u));
                return Ok(true);
            }
            (Rep::Fun(k, r), _) => {
                let Some(graph) = graph(v, u) else {
                    return Ok(false);
                };
                let (n, width) = (u.keys(*k).len(), r.width(u));
                let mut held = Vec::new();
                let mut vals = vec![0; n * width];
                for (key, x) in graph {
                    let Some(i) = u.key_index(*k, &key) else {
                        return Ok(false);
                    };
                    let mut part = Vec::with_capacity(width);
                    if !r.codes(&x, u, &mut part)? {
                        return Ok(false);
                    }
                    held.push(i);
                    vals[i * width..(i + 1) * width].copy_from_slice(&part);
                }
                let words = positions(held.into_iter(), u.present(*k).words());
                out.extend(words.into_iter().map(i128::from));
                out.append(&mut vals);
                return Ok(true);
            }
            _ => None,
        };
        out.extend(code);
        Ok(code.is_some())
    }

    /// A register value of this form from its scalar parts, asked for in order
    fn assemble(
        &self,
        u: &Universes,
        part: &mut dyn FnMut(Leaf) -> BuildResult<StagedVal>,
    ) -> BuildResult<StagedVal> {
        let run = |r: &Rep, n: usize, first: StagedVal, part: &mut dyn FnMut(Leaf) -> _| {
            let xs = (0..n)
                .map(|_| r.assemble(u, &mut *part))
                .collect::<BuildResult<_>>()?;
            Ok(StagedVal::tuple(vec![
                first,
                StagedVal::array(r.ty(u), xs)?,
            ]))
        };
        match self {
            Rep::Handle | Rep::Atom(_) => part(Leaf::Index),
            Rep::Bool => part(Leaf::Bool),
            Rep::Int => part(Leaf::Int),
            Rep::Set(_) => part(Leaf::Bits),
            Rep::Mask(id) => {
                let xs = (0..words(u.universe(*id).len()))
                    .map(|_| part(Leaf::Bits))
                    .collect::<BuildResult<_>>()?;
                StagedVal::array(Ty::Int(Int::U64), xs)
            }
            Rep::Tuple(xs) => Ok(StagedVal::tuple(
                (xs.iter().map(|x| x.assemble(u, part))).collect::<BuildResult<_>>()?,
            )),
            Rep::Record(fs) => Ok(StagedVal::tuple(
                (fs.iter().map(|(_, x)| x.assemble(u, part))).collect::<BuildResult<_>>()?,
            )),
            Rep::Variants(rows) => {
                let mut parts = vec![part(Leaf::Index)?];
                for r in rows {
                    parts.push(r.assemble(u, part)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            Rep::Fun(k, r) => {
                let present = u.present(*k);
                let words = (0..present.words())
                    .map(|_| part(Leaf::Bits))
                    .collect::<BuildResult<_>>()?;
                let first = present.held(words)?;
                let n = u.keys(*k).len();
                if n == 0 {
                    Ok(StagedVal::tuple(vec![
                        first,
                        StagedVal::fill(r.zero(u)?, 1),
                    ]))
                } else {
                    run(r, n, first, part)
                }
            }
            Rep::Members(e, cap) | Rep::Graph(_, e, cap) => {
                let first = part(Leaf::Bits)?;
                let n = *cap as usize;
                if n == 0 {
                    Ok(StagedVal::tuple(vec![
                        first,
                        StagedVal::fill(e.zero(u)?, 1),
                    ]))
                } else {
                    run(e, n, first, part)
                }
            }
            Rep::Seq(e, spec) => {
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    return match pack.layout {
                        PackLayout::Inline { .. } => part(Leaf::Bits),
                        PackLayout::Word => {
                            Ok(StagedVal::tuple(vec![part(Leaf::Bits)?, part(Leaf::Bits)?]))
                        }
                        PackLayout::Words(w) => {
                            let mut fields = Vec::with_capacity(1 + w as usize);
                            for _ in 0..=w {
                                fields.push(part(Leaf::Bits)?);
                            }
                            Ok(StagedVal::tuple(fields))
                        }
                    };
                }
                let first = part(Leaf::Bits)?;
                let n = spec.cap as usize;
                if n == 0 {
                    Ok(StagedVal::tuple(vec![
                        first,
                        StagedVal::fill(e.zero(u)?, 1),
                    ]))
                } else {
                    run(e, n, first, part)
                }
            }
        }
    }

    /// The scalar parts of the register value `x`, none for a form with an array in it
    fn split(&self, x: StagedVal, out: &mut Vec<StagedVal>) -> BuildResult<bool> {
        let parts: Vec<&Rep> = match self {
            Rep::Handle | Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => {
                out.push(x);
                return Ok(true);
            }
            Rep::Tuple(xs) => xs.iter().collect(),
            Rep::Record(fs) => fs.iter().map(|(_, r)| r).collect(),
            Rep::Mask(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Members(..)
            | Rep::Seq(..) => {
                return Ok(false);
            }
        };
        for (i, r) in parts.into_iter().enumerate() {
            if !r.split(x.clone().field(index(i)?)?, out)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The constant in this representation, or none for an incompatible shape
    pub fn konst(&self, v: &CanonValue, u: &Universes) -> BuildResult<Option<StagedVal>> {
        let mut codes = Vec::new();
        if !self.codes(v, u, &mut codes)? {
            return Ok(None);
        }
        let mut codes = codes.into_iter();
        self.assemble(u, &mut |leaf| {
            leaf.literal(codes.next().unwrap_or_default())
        })
        .map(Some)
    }
}

/// One scalar part of every member of a universe
#[derive(Clone, Copy, Debug)]
enum Column {
    /// Every member has this one
    Same(i128),
    /// The position's distance from the first is the part's from this one
    Counted(i128),
    /// The part at each position
    Table(usize),
}

/// How a computed value's position is found among the members of one record form
enum RowPlan {
    /// Each scalar part names one of the values some member has there, and their mixed radix
    /// number names the member
    Ranked {
        digits: Vec<Digit>,
        positions: usize,
    },
    /// By a binary search of the scalar parts from column `from` on, in the order of `rows`
    Sorted { from: usize, rows: Rows },
    /// By comparing it with every member
    Scan,
}

/// The members of one form in the order of their scalar parts
#[derive(Clone, Copy)]
struct Rows {
    /// How many there are
    len: usize,
    /// The position of each, none where they are the whole universe in its own order
    table: Option<usize>,
}

/// One scalar part of a rank
struct Digit {
    /// The least code some member has there
    lo: i64,
    /// Codes from `lo` a member may have
    span: u64,
    /// The digit of each code, none where every code of the span is its own
    table: Option<usize>,
    stride: u64,
}

/// A field every member that has it holds in one form
struct Shared {
    rep: Rep,
    columns: Vec<(Leaf, Column)>,
}

/// The members a set of one sort may hold, in TLC's order
pub struct Universe {
    id: UniverseId,
    sort: Sort,
    rep: Rep,
    values: Rc<[CanonValue]>,
    places: HashMap<CanonValue, usize>,
    columns: Vec<(Leaf, Column)>,
    fields: BTreeMap<String, Shared>,
    rows: Vec<RowPlan>,
    tables: Vec<(Int, Vec<i128>)>,
}

/// The tables of one universe as they are made, equal ones once
#[derive(Default)]
struct Tables {
    list: Vec<(Int, Vec<i128>)>,
    known: HashMap<(Int, Vec<i128>), usize>,
}

impl Tables {
    fn add(&mut self, ty: Int, xs: Vec<i128>) -> usize {
        *self.known.entry((ty, xs)).or_insert_with_key(|key| {
            self.list.push(key.clone());
            self.list.len() - 1
        })
    }

    fn column(&mut self, leaf: Leaf, xs: Vec<i128>) -> Column {
        match xs.first() {
            Some(&x) if xs.iter().all(|y| *y == x) => Column::Same(x),
            Some(&x) if leaf != Leaf::Bool && xs.iter().zip(x..).all(|(y, n)| *y == n) => {
                Column::Counted(x)
            }
            _ => Column::Table(self.add(leaf.int(), xs)),
        }
    }

    /// The plan finding the members at `at` by the scalar parts `rows` gives them, which start
    /// at column `from`. A table has too many members to compare with each
    fn find(
        &mut self,
        id: UniverseId,
        (leaves, from): (&[Leaf], usize),
        at: &[usize],
        rows: &[&[i128]],
    ) -> RowPlan {
        let ranked = self.rank(leaves, at, rows);
        if !matches!(ranked, RowPlan::Scan) || id.0 < TABLES {
            return ranked;
        }
        let mut order: Vec<usize> = (0..at.len()).collect();
        order.sort_unstable_by_key(|&i| rows[i]);
        let own = at.len() == at.last().map_or(0, |last| last + 1)
            && order.iter().enumerate().all(|(i, x)| i == *x);
        let table = (!own).then(|| {
            let positions = order.iter().map(|&i| at[i] as i128);
            self.add(Int::U32, positions.collect())
        });
        RowPlan::Sorted {
            from,
            rows: Rows {
                len: at.len(),
                table,
            },
        }
    }

    /// The plan ranking the members at `at` by the scalar parts `rows` gives them
    fn rank(&mut self, leaves: &[Leaf], at: &[usize], rows: &[&[i128]]) -> RowPlan {
        let mut digits = Vec::with_capacity(leaves.len());
        let mut stride = 1u64;
        for j in 0..leaves.len() {
            let mut held: Vec<i128> = rows.iter().map(|r| r[j]).collect();
            held.sort_unstable();
            held.dedup();
            let (Some(&lo), Some(&hi)) = (held.first(), held.last()) else {
                return RowPlan::Scan;
            };
            let (span, Ok(low)) = (hi - lo + 1, i64::try_from(lo)) else {
                return RowPlan::Scan;
            };
            if span > MAX_CODES.max(rows.len() as i128) {
                return RowPlan::Scan;
            }
            let table = (held.len() as i128 != span).then(|| {
                let digit = |c: i128| {
                    held.binary_search(&(lo + c))
                        .map_or(NONE.into(), |d| d as _)
                };
                self.add(Int::U32, (0..span).map(digit).collect())
            });
            digits.push(Digit {
                lo: low,
                span: span as u64,
                table,
                stride,
            });
            stride = stride.saturating_mul(held.len() as u64);
            if stride > MAX_RANKS.max(rows.len() as u64) {
                return RowPlan::Scan;
            }
        }
        let mut positions = vec![i128::from(NONE); stride as usize];
        for (at, row) in at.iter().zip(rows) {
            let mut rank = 0;
            for (d, code) in digits.iter().zip(*row) {
                let code = code - i128::from(d.lo);
                let digit = d.table.map_or(code, |t| self.list[t].1[code as usize]);
                rank += digit as u64 * d.stride;
            }
            positions[rank as usize] = *at as i128;
        }
        RowPlan::Ranked {
            positions: self.add(Int::U32, positions),
            digits,
        }
    }
}

impl Universe {
    /// The universe of members `values`, in TLC's order, or none where a member's form is
    /// wider than its columns may be or holds a handle
    pub(super) fn new(
        id: UniverseId,
        sort: Sort,
        rep: Rep,
        values: Vec<CanonValue>,
        u: &Universes,
    ) -> BuildResult<Option<Self>> {
        if rep.width(u) > MAX_LEAVES || holds_handle(&rep) {
            return Ok(None);
        }
        let mut leaves = Vec::new();
        rep.leaves(u, &mut leaves);
        let mut codes = Vec::with_capacity(values.len());
        for v in &values {
            let mut row = Vec::with_capacity(leaves.len());
            if !rep.codes(v, u, &mut row)? {
                return Ok(None);
            }
            codes.push(row);
        }
        let mut tables = Tables::default();
        let columns = (leaves.iter().enumerate())
            .map(|(j, leaf)| {
                let xs = codes.iter().map(|row| row[j]).collect();
                (*leaf, tables.column(*leaf, xs))
            })
            .collect();
        let (rows, fields) = match &rep {
            Rep::Variants(forms) => {
                let mut plans = Vec::with_capacity(forms.len());
                let mut from = 1;
                let mut starts = Vec::with_capacity(forms.len());
                for (tag, form) in forms.iter().enumerate() {
                    let to = from + form.width(u);
                    let at: Vec<usize> = (0..codes.len())
                        .filter(|&i| codes[i][0] == tag as i128)
                        .collect();
                    let part: Vec<&[i128]> = at.iter().map(|&i| &codes[i][from..to]).collect();
                    plans.push(match form.splits() {
                        true => tables.find(id, (&leaves[from..to], from), &at, &part),
                        false => RowPlan::Scan,
                    });
                    starts.push(from);
                    from = to;
                }
                (plans, shared(forms, &starts, &codes, u, &mut tables))
            }
            form => {
                let at: Vec<usize> = (0..codes.len()).collect();
                let part: Vec<&[i128]> = codes.iter().map(Vec::as_slice).collect();
                let plan = match form.splits() {
                    true => tables.find(id, (&leaves, 0), &at, &part),
                    false => RowPlan::Scan,
                };
                let one = std::slice::from_ref(form);
                (vec![plan], shared(one, &[0], &codes, u, &mut tables))
            }
        };
        Ok(Some(Universe {
            id,
            sort,
            rep,
            places: values.iter().cloned().zip(0..).collect(),
            values: values.into(),
            columns,
            fields,
            rows,
            tables: tables.list,
        }))
    }

    /// The sort of a member
    pub fn sort(&self) -> &Sort {
        &self.sort
    }

    /// The register form of a member
    pub fn rep(&self) -> &Rep {
        &self.rep
    }

    /// Every member, in TLC's order
    pub fn values(&self) -> &[CanonValue] {
        &self.values
    }

    /// How many members there are
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// The position of `v`, none for no member
    pub fn position(&self, v: &CanonValue) -> Option<usize> {
        self.places.get(v).copied()
    }

    fn table(&self, i: usize) -> String {
        match self.id.0.checked_sub(TABLES) {
            Some(id) => format!("t{id}_{i}"),
            None => format!("u{}_{i}", self.id.0),
        }
    }

    /// Adds the universe's tables to the module that reads them
    pub fn declare(&self, out: &mut ModuleBuilder) -> BuildResult<()> {
        for (i, (ty, xs)) in self.tables.iter().enumerate() {
            let ty = Ty::Array(Box::new(Ty::Int(*ty)), xs.len() as u64);
            let xs = ConstVal::Array(xs.iter().map(|x| ConstVal::Int(*x)).collect());
            out.add_const(self.table(i), ty, xs)?;
        }
        Ok(())
    }

    fn part(
        &self,
        b: &BlockBuilder<'_, '_>,
        (leaf, column): (Leaf, Column),
        at: &StagedVal,
    ) -> BuildResult<StagedVal> {
        match column {
            Column::Same(code) => leaf.literal(code),
            Column::Counted(_) | Column::Table(_) => leaf.held(self.word(b, (leaf, column), at)?),
        }
    }

    /// A part of the member at position `at` as the word a table holds
    fn word(
        &self,
        b: &BlockBuilder<'_, '_>,
        (leaf, column): (Leaf, Column),
        at: &StagedVal,
    ) -> BuildResult<StagedVal> {
        match column {
            Column::Same(code) => leaf.raw(code),
            Column::Counted(first) => (at.clone().cast(leaf.int())?).wrapping_add(leaf.raw(first)?),
            Column::Table(t) => b.const_val(&self.table(t))?.index(at.clone()),
        }
    }

    /// The member at position `at`, read from the tables where it is used
    pub fn member(
        &self,
        b: &BlockBuilder<'_, '_>,
        at: &StagedVal,
        u: &Universes,
    ) -> BuildResult<StagedVal> {
        let mut columns = self.columns.iter();
        self.rep.assemble(u, &mut |_| match columns.next() {
            Some(c) => self.part(b, *c, at),
            None => Err(BuildError::InvalidLayout(
                "a member of too few parts".into(),
            )),
        })
    }

    /// Which alternative of a variant record the member at `at` is
    pub fn tag(&self, b: &BlockBuilder<'_, '_>, at: &StagedVal) -> BuildResult<StagedVal> {
        match self.columns.first() {
            Some(c) => self.part(b, *c, at),
            None => Err(BuildError::InvalidLayout("a variant without a tag".into())),
        }
    }

    /// The field `name` of the member at `at` in the form `rep`, which the program checked it
    /// has, or none where the members that have it hold it in several forms
    pub fn field(
        &self,
        b: &BlockBuilder<'_, '_>,
        name: &str,
        rep: &Rep,
        at: &StagedVal,
        u: &Universes,
    ) -> BuildResult<Option<StagedVal>> {
        let Some(field) = self.fields.get(name).filter(|f| f.rep == *rep) else {
            return Ok(None);
        };
        let mut columns = field.columns.iter();
        rep.assemble(u, &mut |_| match columns.next() {
            Some(c) => self.part(b, *c, at),
            None => Err(BuildError::InvalidLayout("a field of too few parts".into())),
        })
        .map(Some)
    }

    /// Whether some member equals the register value `x` of form `rep`, and its position (0
    /// where none does); none where `rep` is no form of a member
    pub fn find(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: StagedVal,
        u: &Universes,
    ) -> BuildResult<Option<(StagedVal, StagedVal)>> {
        let x = b.share("sought", x)?;
        if let Some(cmp) = super::compare::PackedTuple::new(&self.rep, rep, u) {
            return self
                .scan(b, u, |b, member| cmp.equal(b, member, &x, u))
                .map(Some);
        }
        let Rep::Variants(forms) = &self.rep else {
            return match *rep == self.rep {
                true => self.find_row(b, 0, rep, x, u).map(Some),
                false => Ok(None),
            };
        };
        if let Some(tag) = forms.iter().position(|f| f == rep) {
            return self.find_row(b, tag, rep, x, u).map(Some);
        }
        if *rep != self.rep {
            return Ok(None);
        }
        let found = b.let_val("found", StagedVal::bool(false))?;
        let at = b.let_val("at", u64v(0))?;
        for (tag, form) in forms.iter().enumerate() {
            let here = x.clone().field(0)?.eq(StagedVal::u32(index(tag)?))?;
            let payload = x.clone().field(index(tag + 1)?)?;
            b.if_then(here, |b| {
                let (hit, position) = self.find_row(b, tag, form, payload, u)?;
                b.assign_local(&found, hit)?;
                b.assign_local(&at, position)
            })?;
        }
        Ok(Some((found.get(), at.get())))
    }

    fn find_row(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        tag: usize,
        form: &Rep,
        x: StagedVal,
        u: &Universes,
    ) -> BuildResult<(StagedVal, StagedVal)> {
        let mut parts = Vec::new();
        if let RowPlan::Sorted { from, rows } = &self.rows[tag] {
            if !form.split(x, &mut parts)? {
                return Err(BuildError::InvalidLayout(
                    "a sorted form with an array".into(),
                ));
            }
            return self.search(b, *from, *rows, parts);
        }
        let RowPlan::Ranked { digits, positions } = &self.rows[tag] else {
            let x = match &self.rep {
                Rep::Variants(rows) if rows.get(tag) == Some(form) => {
                    Rep::variant(rows, tag, x, u)?
                }
                _ => x,
            };
            let x = b.share("sought", x)?;
            return self.scan(b, u, |b, member| {
                super::compare::eq(b, &self.rep, member, &x, u)
            });
        };
        if !form.split(x, &mut parts)? {
            return Err(BuildError::InvalidLayout(
                "a ranked form with an array".into(),
            ));
        }
        let mut found = StagedVal::bool(true);
        let mut rank = u64v(0);
        for (d, part) in digits.iter().zip(parts) {
            if d.span == 1 {
                let matches = b.share("inside", part.cast(Int::I64)?.eq(StagedVal::i64(d.lo))?)?;
                found = found.and(matches)?;
                continue;
            }
            let raw = part.cast(Int::I64)?;
            let shifted = if d.lo == 0 {
                raw
            } else {
                raw.wrapping_sub(StagedVal::i64(d.lo))?
            };
            let code = b.share("code", shifted.cast(Int::U64)?)?;
            let inside = b.share("inside", code.clone().lt(u64v(d.span))?)?;
            let code = StagedVal::select(inside.clone(), code, u64v(0))?;
            found = found.and(inside)?;
            let digit = match d.table {
                None => code,
                Some(t) => {
                    let digit = b.const_val(&self.table(t))?.index(code)?;
                    let digit = b.share("digit", digit)?;
                    let named = b.share("named", digit.clone().ne(StagedVal::u32(NONE))?)?;
                    found = found.and(named.clone())?;
                    StagedVal::select(named, digit.cast(Int::U64)?, u64v(0))?
                }
            };
            let term = if d.stride == 1 {
                digit
            } else {
                digit.wrapping_mul(u64v(d.stride))?
            };
            rank = rank.wrapping_add(term)?;
        }
        let at = b.const_val(&self.table(*positions))?.index(rank)?;
        let at = b.share("position", at)?;
        let found = b.share("found", found.and(at.clone().ne(StagedVal::u32(NONE))?)?)?;
        let at = StagedVal::select(found.clone(), at.cast(Int::U64)?, u64v(0))?;
        Ok((found, b.share("at", at)?))
    }

    /// Whether a row of `rows` has the scalar parts `parts` from column `from` on, and its
    /// position
    fn search(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        from: usize,
        rows: Rows,
        parts: Vec<StagedVal>,
    ) -> BuildResult<(StagedVal, StagedVal)> {
        let columns = &self.columns[from..from + parts.len()];
        let mut sought = Vec::with_capacity(parts.len());
        for ((leaf, _), part) in columns.iter().zip(parts) {
            let part = match leaf {
                Leaf::Bool => StagedVal::select(part, StagedVal::u32(1), StagedVal::u32(0))?,
                Leaf::Int | Leaf::Index | Leaf::Bits => part,
            };
            sought.push((*leaf, b.share("part", part)?));
        }
        let found = b.let_val("found", StagedVal::bool(false))?;
        let at = b.let_val("at", u64v(0))?;
        let lo = b.let_val("lo", u64v(0))?;
        let hi = b.let_val("hi", u64v(rows.len as u64))?;
        b.while_loop(lo.get().lt(hi.get())?, |b| {
            let sum = lo.get().wrapping_add(hi.get())?;
            let mid = b.let_val("mid", sum.shift_right(u64v(1))?)?;
            let here = match rows.table {
                Some(t) => b
                    .const_val(&self.table(t))?
                    .index(mid.get())?
                    .cast(Int::U64)?,
                None => mid.get(),
            };
            let here = b.let_val("row", here)?;
            let (mut less, mut equal) = (StagedVal::bool(false), StagedVal::bool(true));
            for ((_, column), (leaf, part)) in columns.iter().zip(&sought).rev() {
                let held = b.share("held", self.word(b, (*leaf, *column), &here.get())?)?;
                let same = b.share("same", held.clone().eq(part.clone())?)?;
                less = held.lt(part.clone())?.or(same.clone().and(less)?)?;
                equal = same.and(equal)?;
            }
            b.if_then(equal, |b| {
                b.assign_local(&found, StagedVal::bool(true))?;
                b.assign_local(&at, here.get())?;
                b.break_loop()
            })?;
            let less = b.share("less", less)?;
            let above = mid.get().wrapping_add(u64v(1))?;
            b.assign_local(&lo, StagedVal::select(less.clone(), above, lo.get())?)?;
            b.assign_local(&hi, StagedVal::select(less, hi.get(), mid.get())?)
        })?;
        Ok((found.get(), at.get()))
    }

    fn scan(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        u: &Universes,
        matches: impl Fn(&mut BlockBuilder<'_, '_>, &StagedVal) -> BuildResult<StagedVal>,
    ) -> BuildResult<(StagedVal, StagedVal)> {
        let found = b.let_val("found", StagedVal::bool(false))?;
        let at = b.let_val("at", u64v(0))?;
        b.for_range_val("i", u64v(0), u64v(self.len() as u64), |b, i| {
            let member = self.member(b, &i, u)?;
            let same = matches(b, &member)?;
            b.if_then(same, |b| {
                b.assign_local(&found, StagedVal::bool(true))?;
                b.assign_local(&at, i)?;
                b.break_loop()
            })
        })?;
        Ok((found.get(), at.get()))
    }
}

impl Rep {
    /// Whether [`Self::split`] lists the parts of the form
    fn splits(&self) -> bool {
        match self {
            Rep::Handle | Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => true,
            Rep::Tuple(xs) => xs.iter().all(Rep::splits),
            Rep::Record(fs) => fs.iter().all(|(_, r)| r.splits()),
            Rep::Mask(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Members(..)
            | Rep::Seq(..) => false,
        }
    }
}

/// The form a field has in every record that holds it, with each such record's tag and the
/// part the field starts at
type Places<'r> = (&'r Rep, Vec<(usize, usize)>);

fn holds_handle(r: &Rep) -> bool {
    match r {
        Rep::Handle => true,
        Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) | Rep::Mask(_) => false,
        Rep::Tuple(xs) | Rep::Variants(xs) => xs.iter().any(holds_handle),
        Rep::Record(fs) => fs.iter().any(|(_, x)| holds_handle(x)),
        Rep::Members(e, _) | Rep::Seq(e, _) | Rep::Fun(_, e) | Rep::Graph(_, e, _) => {
            holds_handle(e)
        }
    }
}

/// The columns of each field the record forms `forms`, whose parts start at `starts`, hold in
/// one form. A member without the field reads zero there
fn shared(
    forms: &[Rep],
    starts: &[usize],
    codes: &[Vec<i128>],
    u: &Universes,
    tables: &mut Tables,
) -> BTreeMap<String, Shared> {
    // where each form of a field starts, by the tag of its record form
    let mut found: BTreeMap<&str, Option<Places<'_>>> = BTreeMap::new();
    for (tag, (form, start)) in forms.iter().zip(starts).enumerate() {
        let Rep::Record(fs) = form else {
            continue;
        };
        let mut at = *start;
        for (name, rep) in fs {
            let here = (tag, at);
            at += rep.width(u);
            match found.entry(name).or_insert_with(|| Some((rep, Vec::new()))) {
                Some((held, places)) if *held == rep => places.push(here),
                several => *several = None,
            }
        }
    }
    let tagged = forms.len() > 1;
    (found.into_iter())
        .filter_map(|(name, held)| {
            let (rep, places) = held?;
            let mut leaves = Vec::new();
            rep.leaves(u, &mut leaves);
            let columns = (leaves.into_iter().enumerate())
                .map(|(j, leaf)| {
                    let code = |row: &Vec<i128>| {
                        let tag = if tagged { row[0] } else { 0 };
                        let place = places.iter().find(|(t, _)| *t as i128 == tag);
                        place.map_or(0, |(_, at)| row[at + j])
                    };
                    (leaf, tables.column(leaf, codes.iter().map(code).collect()))
                })
                .collect();
            let rep = rep.clone();
            Some((name.to_owned(), Shared { rep, columns }))
        })
        .collect()
}

/// A register set of bits: its form is [`Rep::Set`], one word, or [`Rep::Mask`]
#[derive(Clone)]
pub struct Bits {
    words: Vec<StagedVal>,
    wide: bool,
}

impl Bits {
    /// The words of `x`, none where `rep` holds no bits. Each word reads `x` again, so share
    /// it first
    pub fn of(rep: &Rep, x: &StagedVal, u: &Universes) -> BuildResult<Option<Self>> {
        Ok(match rep {
            Rep::Set(_) => Some(Bits {
                words: vec![x.clone()],
                wide: false,
            }),
            Rep::Mask(id) => Some(Bits {
                words: (0..words(u.universe(*id).len()))
                    .map(|i| x.clone().index(u64v(i as u64)))
                    .collect::<BuildResult<_>>()?,
                wide: true,
            }),
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Seq(..) => None,
        })
    }

    /// The words, the least members' first
    pub fn words(&self) -> &[StagedVal] {
        &self.words
    }

    /// A set of this one's form with the words `words`
    pub fn replaced(self, words: Vec<StagedVal>) -> Self {
        Bits { words, ..self }
    }

    /// The set as its register holds it
    pub fn held(self) -> BuildResult<StagedVal> {
        match (self.wide, self.words) {
            (false, words) => words
                .into_iter()
                .next()
                .ok_or_else(|| BuildError::InvalidLayout("a set of no word".into())),
            (true, words) => StagedVal::array(Ty::Int(Int::U64), words),
        }
    }

    /// The words of `self` and `other` joined by `f`
    pub fn zip(
        self,
        other: Self,
        f: impl Fn(StagedVal, StagedVal) -> BuildResult<StagedVal>,
    ) -> BuildResult<Self> {
        let words = (self.words.into_iter().zip(other.words))
            .map(|(x, y)| f(x, y))
            .collect::<BuildResult<_>>()?;
        Ok(Bits {
            words,
            wide: self.wide,
        })
    }

    /// Whether every word is zero
    pub fn none(self) -> BuildResult<StagedVal> {
        let mut all = u64v(0);
        for w in self.words {
            all = all.bit_or(w)?;
        }
        all.eq(u64v(0))
    }

    /// How many members the set has
    pub fn count(self) -> BuildResult<StagedVal> {
        let mut n = StagedVal::i64(0);
        for w in self.words {
            let ones = TypedVal::<u64>::from_val(w)?.count_ones();
            n = n.wrapping_add(ones.cast::<i64>().into_val())?;
        }
        Ok(n)
    }

    /// The position of the least member, 0 for the empty set
    pub fn first(self) -> BuildResult<StagedVal> {
        let mut at = u64v(0);
        for (i, w) in self.words.into_iter().enumerate().rev() {
            let zeros = TypedVal::<u64>::from_val(w.clone())?.trailing_zeros();
            let here = zeros
                .into_val()
                .cast(Int::U64)?
                .wrapping_add(u64v((i * WORD) as u64))?;
            at = StagedVal::select(w.ne(u64v(0))?, here, at)?;
        }
        Ok(at)
    }

    /// TLC's order on two sets of one universe: the smaller first, then the one with the least
    /// member the other lacks
    pub fn less(self, other: Self) -> BuildResult<StagedVal> {
        let (m, n) = (self.clone().count()?, other.clone().count()?);
        let mut lower = StagedVal::bool(false);
        for (x, y) in self.words.into_iter().zip(other.words).rev() {
            let differ = x.clone().bit_xor(y)?;
            let least = differ
                .clone()
                .bit_and(u64v(0).wrapping_sub(differ.clone())?)?;
            let here = x.bit_and(least)?.ne(u64v(0))?;
            lower = StagedVal::select(differ.ne(u64v(0))?, here, lower)?;
        }
        StagedVal::select(m.clone().eq(n.clone())?, lower, m.lt(n)?)
    }
}

/// Which of a list of keys a function register has: a bit each, in one word up to 64 keys and in
/// an array of words past them. Only this type reads or writes those words
#[derive(Clone, Copy, Debug)]
pub struct Present {
    keys: usize,
}

impl Present {
    pub(super) fn of(keys: usize) -> Self {
        Self { keys }
    }

    fn wide(self) -> bool {
        self.keys > WORD
    }

    pub fn words(self) -> usize {
        words(self.keys)
    }

    pub fn ty(self) -> Ty {
        match self.wide() {
            true => Ty::Array(Box::new(Ty::Int(Int::U64)), self.words() as u64),
            false => Ty::Int(Int::U64),
        }
    }

    /// The register of `words`, the first keys' first
    pub fn held(self, words: Vec<StagedVal>) -> BuildResult<StagedVal> {
        Bits {
            words,
            wide: self.wide(),
        }
        .held()
    }

    /// The register with the keys at `positions` and no other
    pub fn only(self, positions: impl Iterator<Item = usize>) -> BuildResult<StagedVal> {
        self.held(self.listed(positions).into_iter().map(u64v).collect())
    }

    fn listed(self, at: impl Iterator<Item = usize>) -> Vec<u64> {
        positions(at, self.words())
    }

    /// The words of the register `x`. Each reads `x` again, so share it first
    pub fn bits(self, x: &StagedVal) -> BuildResult<Bits> {
        let words = match self.wide() {
            true => (0..self.words())
                .map(|i| x.clone().index(u64v(i as u64)))
                .collect::<BuildResult<_>>()?,
            false => vec![x.clone()],
        };
        Ok(Bits {
            words,
            wide: self.wide(),
        })
    }

    /// Whether the register `x` has the key at `at`
    pub fn has(self, x: StagedVal, at: &StagedVal) -> BuildResult<StagedVal> {
        bit_at(self.wide(), x, at)
    }

    /// Gives the register at `place`, which holds `x`, the key at `at`
    pub fn add(
        self,
        b: &mut BlockBuilder<'_, '_>,
        place: StagedPlace,
        x: StagedVal,
        at: &StagedVal,
    ) -> BuildResult<()> {
        let (word, bit) = word_of(self.wide(), x, at)?;
        let word = word.bit_or(u64v(1).shift_left(bit)?)?;
        let place = match self.wide() {
            true => place.index(at.clone().shift_right(u64v(6))?)?,
            false => place,
        };
        b.assign(place, word)
    }

    /// Whether the registers `x` and `y` have the same keys
    pub fn same(self, x: &StagedVal, y: &StagedVal) -> BuildResult<StagedVal> {
        let pairs = self.bits(x)?.words.into_iter().zip(self.bits(y)?.words);
        let mut all: Option<StagedVal> = None;
        for (x, y) in pairs {
            let same = x.eq(y)?;
            all = Some(match all {
                Some(all) => all.and(same)?,
                None => same,
            });
        }
        Ok(all.unwrap_or_else(|| StagedVal::bool(true)))
    }

    /// Whether the register `x` has exactly the keys at `positions`
    pub fn is(
        self,
        x: &StagedVal,
        positions: impl Iterator<Item = usize>,
    ) -> BuildResult<StagedVal> {
        self.same(x, &self.only(positions)?)
    }

    /// Whether the register `x` has no key but those at `positions`
    pub fn within(
        self,
        x: &StagedVal,
        positions: impl Iterator<Item = usize>,
    ) -> BuildResult<StagedVal> {
        let mut outside: Option<StagedVal> = None;
        for (w, allowed) in (self.bits(x)?.words.into_iter()).zip(self.listed(positions)) {
            let more = w.bit_and(u64v(!allowed))?;
            outside = Some(match outside {
                Some(seen) => seen.bit_or(more)?,
                None => more,
            });
        }
        outside.unwrap_or_else(|| u64v(0)).eq(u64v(0))
    }
}

/// The word holding position `at` of the bits `x`, one word or a `wide` array of them, and the
/// place of its bit there
fn word_of(wide: bool, x: StagedVal, at: &StagedVal) -> BuildResult<(StagedVal, StagedVal)> {
    match wide {
        true => Ok((
            x.index(at.clone().shift_right(u64v(6))?)?,
            at.clone().bit_and(u64v(63))?,
        )),
        false => Ok((x, at.clone())),
    }
}

fn bit_at(wide: bool, x: StagedVal, at: &StagedVal) -> BuildResult<StagedVal> {
    let (word, bit) = word_of(wide, x, at)?;
    word.shift_right(bit)?.bit_and(u64v(1))?.ne(u64v(0))
}

/// Whether the set of bits `x` holds the member at `at`
pub fn has(rep: &Rep, x: StagedVal, at: &StagedVal) -> BuildResult<StagedVal> {
    bit_at(matches!(rep, Rep::Mask(_)), x, at)
}

/// Adds the member at `at` to the set of bits `set`
pub fn add(
    b: &mut BlockBuilder<'_, '_>,
    rep: &Rep,
    set: &StagedLocal,
    at: &StagedVal,
) -> BuildResult<()> {
    let (word, bit) = word_of(matches!(rep, Rep::Mask(_)), set.get(), at)?;
    let word = word.bit_or(u64v(1).shift_left(bit)?)?;
    match rep {
        Rep::Mask(_) => {
            let place = set.place().index(at.clone().shift_right(u64v(6))?)?;
            b.assign(place, word)
        }
        _ => b.assign_local(set, word),
    }
}

/// Which way [`each`] goes over the members, and how far
pub enum Way {
    /// From the lowest to the highest
    Up,
    /// Up until the condition no longer holds
    While(StagedVal),
    /// From the highest to the lowest
    Down,
}

/// Runs `body` with the position of each member of the bits `x`, in the order of `way`
pub fn each(
    b: &mut BlockBuilder<'_, '_>,
    bits: &Bits,
    way: &Way,
    x: &StagedVal,
    body: &mut dyn FnMut(&mut BlockBuilder<'_, '_>, StagedVal) -> BuildResult<()>,
) -> BuildResult<()> {
    let mut word = |b: &mut BlockBuilder<'_, '_>, w: StagedVal, from: Option<StagedVal>| {
        let rest = b.let_val("rest", w)?;
        let more = rest.get().ne(u64v(0))?;
        let more = match way {
            Way::While(go) => more.and(go.clone())?,
            Way::Up | Way::Down => more,
        };
        b.while_loop(more, |b| {
            let left = TypedVal::<u64>::from_val(rest.get())?;
            let pos = match way {
                Way::Up | Way::While(_) => left.trailing_zeros().into_val().cast(Int::U64)?,
                Way::Down => {
                    u64v(63).wrapping_sub(left.leading_zeros().into_val().cast(Int::U64)?)?
                }
            };
            let at = match &from {
                Some(from) => pos.wrapping_add(from.clone())?,
                None => pos,
            };
            let at = b.let_val("at", at)?;
            let next = match way {
                Way::Up | Way::While(_) => rest.get().bit_and(rest.get().wrapping_sub(u64v(1))?)?,
                Way::Down => {
                    let place = at.get().bit_and(u64v(63))?;
                    rest.get().bit_xor(u64v(1).shift_left(place)?)?
                }
            };
            b.assign_local(&rest, next)?;
            body(b, at.get())
        })
    };
    match (bits.wide, bits.words.as_slice()) {
        (true, words) if words.len() > 1 => {
            let any = bits.clone().none()?.logical_not()?;
            b.if_then(any, |b| {
                let idx = b.let_val("w", u64v(0))?;
                let cont = idx.get().lt(u64v(words.len() as u64))?;
                let cont = match way {
                    Way::While(go) => cont.and(go.clone())?,
                    Way::Up | Way::Down => cont,
                };
                b.while_loop(cont, |b| {
                    let i = match way {
                        Way::Up | Way::While(_) => idx.get(),
                        Way::Down => u64v(words.len() as u64 - 1).wrapping_sub(idx.get())?,
                    };
                    let from = b.share("base", i.clone().shift_left(u64v(6))?)?;
                    word(b, x.clone().index(i)?, Some(from))?;
                    b.assign_local(&idx, idx.get().wrapping_add(u64v(1))?)
                })
            })
        }
        (_, words) => words.iter().try_for_each(|w| word(b, w.clone(), None)),
    }
}

/// A run of bits kept in order from one set of words to another, inside one word of each
struct Move {
    from: usize,
    to: usize,
    len: usize,
}

/// The words, `count` of them, that hold bit `from` of `source` at `to` for each pair, every
/// other bit zero. The pairs are grouped into runs, so two universes with one order copy words
pub fn moved(
    source: &[StagedVal],
    pairs: impl Iterator<Item = (usize, usize)>,
    count: usize,
) -> BuildResult<Vec<StagedVal>> {
    let mut runs: Vec<Move> = Vec::new();
    for (from, to) in pairs {
        match runs.last_mut() {
            Some(r)
                if r.from + r.len == from
                    && r.to + r.len == to
                    && from % WORD != 0
                    && to % WORD != 0 =>
            {
                r.len += 1;
            }
            _ => runs.push(Move { from, to, len: 1 }),
        }
    }
    let mut out = vec![None; count];
    for r in runs {
        let (Some(word), Some(slot)) = (source.get(r.from / WORD), out.get_mut(r.to / WORD)) else {
            return Err(BuildError::InvalidLayout("a set bit past its words".into()));
        };
        let mut x = word.clone();
        if r.from % WORD != 0 {
            x = x.shift_right(u64v((r.from % WORD) as u64))?;
        }
        if r.len < WORD {
            x = x.bit_and(u64v((1 << r.len) - 1))?;
        }
        if r.to % WORD != 0 {
            x = x.shift_left(u64v((r.to % WORD) as u64))?;
        }
        *slot = Some(match slot.take() {
            None => x,
            Some(y) => StagedVal::bit_or(y, x)?,
        });
    }
    Ok(out
        .into_iter()
        .map(|w| w.unwrap_or_else(|| u64v(0)))
        .collect())
}

/// The words with the bits at `positions` set
pub fn positions(positions: impl Iterator<Item = usize>, count: usize) -> Vec<u64> {
    let mut out = vec![0u64; count];
    for i in positions {
        if let Some(w) = out.get_mut(i / WORD) {
            *w |= 1 << (i % WORD);
        }
    }
    out
}
