//! Values held by their parts, so a step that replaces one part of a variable neither decodes
//! nor encodes the others
//!
//! A read of a variable, the value it gives at a constant key, and an `EXCEPT` at one are kept
//! as where each part comes from until something needs the value in a register. The successor's
//! words then start as the state's own bits under a mask, and only the replaced parts are
//! checked and written

use std::borrow::Cow;
use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;

use warpspec_lir::build::state::{Leaf, read, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedVal};
use warpspec_lir::ir::Int;
use warpspec_value::canon::{CanonValue, Node};

use super::{Ctx, Held, checked_form, empty, field_index, u32v, u64v};
use crate::pipeline::core_ir::{CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, TempId};
use crate::pipeline::lower::rep::{Rep, Seen, Universes, graph, visit_program};
use crate::pipeline::lower::state::Field;
use crate::pipeline::lower::stop::{LR, bug};
use crate::pipeline::types::{SetOp, SetSource};

/// Where a value's bits come from
#[derive(Clone, Debug)]
pub(super) enum Part<'m> {
    /// The bits the current state holds at this field
    Packed(&'m Field),
    /// A constant
    Const(CanonValue),
    /// A register value in the form its place has
    Value(StagedVal),
    /// The parts of a tuple, record or function in its register form's order, none where a
    /// function lacks the key
    Split(Rc<[Option<Part<'m>>]>),
    /// The sequence the current state holds at this field without its first element
    Tail(&'m Field),
    /// The sequence the current state holds at this field with one more element
    Append(&'m Field, Rc<Part<'m>>),
    /// The set the current state holds at this field after constant members come and go
    Members(&'m Field, Members),
}

/// The bits of a set's place that still tell a member, and those of the members always in it
#[derive(Clone, Copy, Debug)]
pub(super) struct Members {
    kept: u64,
    held: u64,
}

impl Members {
    /// The set as its place holds it
    const STATE: Members = Members {
        kept: u64::MAX,
        held: 0,
    };

    /// The set with one constant operand of `op` applied, none when its place has no bit for a
    /// member it gains
    fn then(self, op: SetOp, universe: &[CanonValue], c: &[CanonValue]) -> Option<Members> {
        let known = || {
            let c: Vec<_> = c.iter().filter(|x| universe.contains(x)).cloned().collect();
            mask(universe, &c)
        };
        let Members { kept, held } = self;
        Some(match op {
            SetOp::Union => Members {
                kept,
                held: held | mask(universe, c)?,
            },
            SetOp::Intersect => {
                let m = known()?;
                Members {
                    kept: kept & m,
                    held: held & m,
                }
            }
            SetOp::Difference => {
                let m = !known()?;
                Members {
                    kept: kept & m,
                    held: held & m,
                }
            }
        })
    }

    /// The bits of the set whose place holds `bits`
    fn of(self, bits: StagedVal) -> BuildResult<StagedVal> {
        let bits = match self.kept {
            u64::MAX => bits,
            kept => bits.bit_and(u64v(kept))?,
        };
        match self.held {
            0 => Ok(bits),
            held => bits.bit_or(u64v(held)),
        }
    }
}

/// The temporaries some use needs in a register, and those a constant key selects from
#[derive(Debug, Default)]
pub struct Uses {
    whole: HashSet<TempId>,
    indexed: HashSet<TempId>,
}

impl Uses {
    /// How each temporary of `p` is used
    pub fn of(p: &CoreProgram) -> Uses {
        let mut lets = Vec::new();
        let mut reads: BTreeMap<TempId, usize> = BTreeMap::new();
        let mut parted: BTreeMap<TempId, usize> = BTreeMap::new();
        let mut uses = Uses::default();
        visit_program(p, &mut |seen| match seen {
            Seen::Let(dst, expr) => {
                part_operands(expr, &mut |t| *parted.entry(t).or_default() += 1);
                if let Some(base) = selected_from(expr) {
                    uses.indexed.insert(base);
                }
                lets.push((dst, expr));
            }
            Seen::Stored(CoreVal::Dynamic(t, _)) => *parted.entry(*t).or_default() += 1,
            Seen::Val(CoreVal::Dynamic(t, _), _) => *reads.entry(*t).or_default() += 1,
            Seen::Stored(CoreVal::Static(_))
            | Seen::Val(CoreVal::Static(_), _)
            | Seen::Producer(..)
            | Seen::Key(_) => {}
        });
        // a use that is no part of another value needs the register
        for (t, n) in reads {
            if parted.get(&t).is_none_or(|parts| *parts < n) {
                uses.whole.insert(t);
            }
        }
        // a value built in a register reads each of its parts there, and every use follows the
        // definition it reads
        for (dst, expr) in lets.into_iter().rev() {
            if uses.whole.contains(&dst) && !selects(expr) {
                part_operands(expr, &mut |t| {
                    uses.whole.insert(t);
                });
            }
        }
        uses
    }
}

/// Whether `e` reads one place in its operand, whatever becomes of the value
fn selects(e: &CoreExpr) -> bool {
    match e {
        CoreExpr::Binary(CoreBinOp::Apply | CoreBinOp::Eq | CoreBinOp::Ne | CoreBinOp::In, ..)
        | CoreExpr::Unary(CoreUnOp::Len | CoreUnOp::Head, _) => true,
        CoreExpr::Val(_)
        | CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Unary(..)
        | CoreExpr::Binary(..)
        | CoreExpr::Select { .. }
        | CoreExpr::Set(_)
        | CoreExpr::First(_)
        | CoreExpr::MakeSeq(_)
        | CoreExpr::MakeRecord(_)
        | CoreExpr::Except { .. }
        | CoreExpr::Insert { .. }
        | CoreExpr::InternOp { .. } => false,
    }
}

/// The set or sequence `e` compares with a constant, or the set it tests a constant's
/// membership in
fn tested(e: &CoreExpr) -> Option<&CoreVal> {
    match e {
        CoreExpr::Binary(CoreBinOp::Eq | CoreBinOp::Ne, a, b) => match (a, b) {
            (v, CoreVal::Static(c)) | (CoreVal::Static(c), v)
                if empty(c) || matches!(c.node(), Node::Set(_)) =>
            {
                Some(v)
            }
            _ => None,
        },
        CoreExpr::Binary(CoreBinOp::In, CoreVal::Static(_), set) => Some(set),
        CoreExpr::Val(_)
        | CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Unary(..)
        | CoreExpr::Binary(..)
        | CoreExpr::Select { .. }
        | CoreExpr::Set(_)
        | CoreExpr::First(_)
        | CoreExpr::MakeSeq(_)
        | CoreExpr::MakeRecord(_)
        | CoreExpr::Except { .. }
        | CoreExpr::Insert { .. }
        | CoreExpr::InternOp { .. } => None,
    }
}

/// The set `e` puts constant members into or takes them out of, with those members
fn adjusted(e: &CoreExpr) -> Option<(SetOp, &CoreVal, &CanonValue)> {
    let CoreExpr::Set(set) = e else {
        return None;
    };
    let SetSource::Combine(op, a, b) = &set.source else {
        return None;
    };
    match (op, a, b) {
        (_, v @ CoreVal::Dynamic(..), CoreVal::Static(c))
        | (SetOp::Union | SetOp::Intersect, CoreVal::Static(c), v @ CoreVal::Dynamic(..)) => {
            Some((*op, v, c))
        }
        _ => None,
    }
}

/// The temporary `e` takes a place known before the search from: a constant key, a length, an
/// end of a sequence, or the bits of a set
fn selected_from(e: &CoreExpr) -> Option<TempId> {
    let v = match e {
        CoreExpr::Binary(CoreBinOp::Apply, v, CoreVal::Static(_))
        | CoreExpr::Except {
            base: v,
            key: CoreVal::Static(_),
            ..
        }
        | CoreExpr::Unary(CoreUnOp::Len | CoreUnOp::Head | CoreUnOp::Tail, v)
        | CoreExpr::Binary(CoreBinOp::Append, v, _) => v,
        CoreExpr::Binary(CoreBinOp::Eq | CoreBinOp::Ne | CoreBinOp::In, ..) => tested(e)?,
        CoreExpr::Set(_) => adjusted(e)?.1,
        CoreExpr::Val(_)
        | CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Unary(..)
        | CoreExpr::Binary(..)
        | CoreExpr::Select { .. }
        | CoreExpr::First(_)
        | CoreExpr::MakeSeq(_)
        | CoreExpr::MakeRecord(_)
        | CoreExpr::Except { .. }
        | CoreExpr::Insert { .. }
        | CoreExpr::InternOp { .. } => return None,
    };
    match v {
        CoreVal::Dynamic(t, _) => Some(*t),
        CoreVal::Static(_) => None,
    }
}

/// Calls `f` on each operand `e` reads only as parts of a value
fn part_operands(e: &CoreExpr, f: &mut impl FnMut(TempId)) {
    let mut operand = |v: &CoreVal| {
        if let CoreVal::Dynamic(t, _) = v {
            f(*t);
        }
    };
    match e {
        CoreExpr::Binary(CoreBinOp::Apply, base, CoreVal::Static(_))
        | CoreExpr::Unary(CoreUnOp::Len | CoreUnOp::Head | CoreUnOp::Tail, base) => operand(base),
        CoreExpr::Binary(CoreBinOp::Eq | CoreBinOp::Ne | CoreBinOp::In, ..) => {
            if let Some(v) = tested(e) {
                operand(v);
            }
        }
        CoreExpr::Binary(CoreBinOp::Append, base, value) => {
            operand(base);
            operand(value);
        }
        CoreExpr::Except {
            base,
            key: CoreVal::Static(_),
            value,
        } => {
            operand(base);
            operand(value);
        }
        CoreExpr::Insert { base, value, .. } => {
            operand(base);
            operand(value);
        }
        CoreExpr::MakeSeq(vs) => vs.iter().for_each(operand),
        CoreExpr::MakeRecord(fs) => fs.iter().for_each(|(_, v)| operand(v)),
        CoreExpr::Set(_) => {
            if let Some((_, v, _)) = adjusted(e) {
                operand(v);
            }
        }
        CoreExpr::Val(_)
        | CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Unary(..)
        | CoreExpr::Binary(..)
        | CoreExpr::Select { .. }
        | CoreExpr::First(_)
        | CoreExpr::Except { .. }
        | CoreExpr::InternOp { .. } => {}
    }
}

/// The bits of `members` in a set's place, none when it has no bit for one of them
fn mask(universe: &[CanonValue], members: &[CanonValue]) -> Option<u64> {
    members.iter().try_fold(0, |bits, m| {
        let at = universe.iter().position(|x| x == m)?;
        Some(bits | 1 << at)
    })
}

/// Whether `x` is, or for `Ne` is not, the constant `c`
fn equal(op: CoreBinOp, x: StagedVal, c: u64) -> BuildResult<StagedVal> {
    if op == CoreBinOp::Ne {
        x.ne(u64v(c))
    } else {
        x.eq(u64v(c))
    }
}

/// The position in `rep`'s order of the part at the constant `key`, none when it has none
fn position(rep: &Rep, key: &CanonValue, u: &Universes) -> Option<usize> {
    match (rep, key.node()) {
        (Rep::Fun(k, _), _) => u.key_index(*k, key),
        (Rep::Tuple(rs), Node::Int(i)) => {
            let at = usize::try_from(i).ok()?.checked_sub(1)?;
            (at < rs.len()).then_some(at)
        }
        (Rep::Record(fs), _) => field_index(fs, key),
        _ => None,
    }
}

/// The form of the part at position `i` of a value of form `rep`
fn part_rep(rep: &Rep, i: usize) -> Option<&Rep> {
    match rep {
        Rep::Fun(_, r) => Some(r),
        Rep::Tuple(rs) => rs.get(i),
        Rep::Record(fs) => fs.get(i).map(|(_, r)| r),
        Rep::Handle
        | Rep::Bool
        | Rep::Int
        | Rep::Atom(_)
        | Rep::Set(_)
        | Rep::Members(..)
        | Rep::Variants(_)
        | Rep::Seq(..) => None,
    }
}

impl<'m> Part<'m> {
    /// Every part of the value in `rep`'s order, none for a value with no parts to tell apart
    /// before the search runs
    fn split(&self, rep: &Rep, u: &Universes) -> Option<Rc<[Option<Part<'m>>]>> {
        match (self, rep) {
            (Part::Split(xs), _) => Some(xs.clone()),
            (Part::Packed(f), _) => Some(
                f.parts(rep, u)?
                    .into_iter()
                    .map(|f| f.map(Part::Packed))
                    .collect(),
            ),
            (
                Part::Const(_)
                | Part::Value(_)
                | Part::Tail(_)
                | Part::Append(..)
                | Part::Members(..),
                _,
            ) => None,
        }
    }

    /// The set the current state holds at a place with one bit per member it may have
    fn members(&self) -> Option<(&'m Field, &'m Option<Leaf>, &'m [CanonValue], Members)> {
        let (field, members) = match self {
            Part::Packed(f) => (*f, Members::STATE),
            Part::Members(f, m) => (*f, *m),
            Part::Const(_) | Part::Value(_) | Part::Split(_) | Part::Tail(_) | Part::Append(..) => {
                return None;
            }
        };
        match field {
            Field::BitSet { leaf, universe } => Some((field, leaf, universe, members)),
            Field::Handle(_)
            | Field::Bool(_)
            | Field::Int { .. }
            | Field::Enum { .. }
            | Field::Tuple(_)
            | Field::Record(_)
            | Field::Fun { .. }
            | Field::Map { .. }
            | Field::Seq { .. }
            | Field::Sparse { .. } => None,
        }
    }

    /// The element slots of a sequence the current state holds as its packed bits
    fn elements(&self) -> Option<&'m [Field]> {
        match self {
            Part::Packed(Field::Seq { elems, .. }) => Some(elems),
            Part::Packed(_)
            | Part::Const(_)
            | Part::Value(_)
            | Part::Split(_)
            | Part::Tail(_)
            | Part::Append(..)
            | Part::Members(..) => None,
        }
    }
}

/// How the successor's words are put together: the current state's bits they keep, the
/// constant bits, the leaves copied from another place, and the values left to encode
struct Assembly<'m> {
    kept: Vec<u64>,
    fixed: Vec<u64>,
    moved: Vec<Shift>,
    /// The length leaves of the sequences that lose an element
    shortened: Vec<(Leaf, Leaf)>,
    appended: Vec<Appended<'m>>,
    encoded: Vec<(&'m Field, StagedVal, Rep)>,
}

/// An element written past the end of a sequence whose other elements are placed already
struct Appended<'m> {
    /// The length in the current state, and where the successor's goes
    len: (Leaf, Leaf),
    elems: &'m [Field],
    value: Element,
}

/// Bits of one word that land in another, all moved by the same amount
#[derive(Clone, Copy, Debug)]
struct Shift {
    to: u64,
    from: u64,
    /// How far left, negative for right
    by: i32,
    /// The bits read, where they are in `from`
    mask: u64,
}

impl Shift {
    /// The copy of the bits of `kept`, counted from the leaf's first, between leaves of one width
    fn of(from: Leaf, to: Leaf, kept: u64) -> Shift {
        Shift {
            to: to.word(),
            from: from.word(),
            by: to.off() as i32 - from.off() as i32,
            mask: (kept << from.off()) & from.bits(),
        }
    }

    /// The copies `moves` ask for in the order of the words they land in, as few as move them
    fn merged(moves: impl IntoIterator<Item = Shift>) -> Vec<Shift> {
        let mut out: BTreeMap<(u64, u64, i32), u64> = BTreeMap::new();
        for Shift { to, from, by, mask } in moves {
            *out.entry((to, from, by)).or_default() |= mask;
        }
        out.into_iter()
            .map(|((to, from, by), mask)| Shift { to, from, by, mask })
            .collect()
    }

    /// The masked bits `x` in their new place
    fn apply(&self, x: StagedVal) -> BuildResult<StagedVal> {
        match self.by {
            0 => Ok(x),
            by if by > 0 => x.shift_left(u32v(by.unsigned_abs())),
            by => x.shift_right(u32v(by.unsigned_abs())),
        }
    }
}

/// `x`, with the bits gathered so far
fn joined(bits: Option<StagedVal>, x: StagedVal) -> BuildResult<StagedVal> {
    match bits {
        Some(bits) => bits.bit_or(x),
        None => Ok(x),
    }
}

/// Slots of a sequence, each the same distance after the one before it in one word
struct Run {
    /// The position of the first slot
    at: u64,
    count: u64,
    stride: u32,
    /// How bits of the first element slot move to the run's first slot
    shift: Shift,
}

/// Where the bits of an element packed in the first slot go for each slot of `elems`
fn runs(elems: &[Field]) -> LR<Vec<Run>> {
    let mut out: Vec<Run> = Vec::new();
    for (j, slot) in elems.iter().enumerate() {
        let mut leaves = Vec::new();
        if !elems[0].pairs(slot, &mut leaves) {
            return bug("a sequence whose elements are packed in different forms");
        }
        let copies = leaves.into_iter();
        let shifts = Shift::merged(copies.map(|(from, to)| Shift::of(from, to, u64::MAX)));
        for shift in &shifts {
            // a slot split over words starts runs of its own
            if let [_] = shifts[..]
                && let Some(run) = out.last_mut()
                && run.at + run.count == j as u64
                && (run.shift.to, run.shift.from, run.shift.mask)
                    == (shift.to, shift.from, shift.mask)
                && let Ok(past) = u32::try_from(shift.by - run.shift.by)
                && (run.count == 1 || u64::from(run.stride) * run.count == u64::from(past))
            {
                run.stride = if run.count == 1 { past } else { run.stride };
                run.count += 1;
                continue;
            }
            out.push(Run {
                at: j as u64,
                count: 1,
                stride: 0,
                shift: *shift,
            });
        }
    }
    Ok(out)
}

enum Element {
    /// The packed bits of a constant in the first element slot
    Const(Vec<u64>),
    Value(StagedVal, Rep),
}

impl Assembly<'_> {
    /// Copies the state's bits between leaves that encode alike
    fn copy(&mut self, leaves: Vec<(Leaf, Leaf)>) {
        for (from, to) in leaves {
            self.copy_some(from, to, u64::MAX);
        }
    }

    /// Copies the bits of `kept`, counted from the leaf's first, between leaves of one width
    fn copy_some(&mut self, from: Leaf, to: Leaf, kept: u64) {
        if from == to {
            self.kept[to.word() as usize] |= (kept << to.off()) & to.bits();
        } else {
            self.moved.push(Shift::of(from, to, kept));
        }
    }
}

impl<'m> Ctx<'m> {
    /// The parts of the value `e` defines in form `rep`, none for one only a register holds
    pub(super) fn parted(&self, e: &CoreExpr, rep: &Rep) -> LR<Option<Part<'m>>> {
        let u = self.u();
        Ok(match e {
            CoreExpr::ReadVar(x) => {
                match (self.l.fields.get(x.index()), self.l.var_reps.get(x.index())) {
                    (Some(f), Some(r)) if r == rep => Some(Part::Packed(f)),
                    _ => None,
                }
            }
            CoreExpr::Binary(CoreBinOp::Apply, CoreVal::Dynamic(base, _), CoreVal::Static(key)) => {
                let Some((part, base)) = self.held(*base) else {
                    return Ok(None);
                };
                if let (Some(elems), Rep::Seq(e, _), Node::Int(i)) =
                    (part.elements(), base, key.node())
                {
                    // the check before it rules out a position past the length
                    let at = usize::try_from(i).ok().and_then(|i| i.checked_sub(1));
                    return Ok(at
                        .and_then(|i| elems.get(i))
                        .filter(|_| **e == *rep)
                        .map(Part::Packed));
                }
                let Some(i) = position(base, key, u) else {
                    return Ok(None);
                };
                match part.split(base, u) {
                    Some(xs) if part_rep(base, i) == Some(rep) => xs.get(i).cloned().flatten(),
                    _ => None,
                }
            }
            CoreExpr::Except {
                base: CoreVal::Dynamic(base, _),
                key: CoreVal::Static(key),
                value,
            } => {
                let Some((part, form)) = self.held(*base) else {
                    return Ok(None);
                };
                if form != rep {
                    return Ok(None);
                }
                let Some(xs) = part.split(rep, u) else {
                    return Ok(None);
                };
                let Some(i) = position(rep, key, u) else {
                    // a key outside the domain leaves the function as it is
                    return Ok(Some(part.clone()));
                };
                let (Some(Some(_)), Some(r)) = (xs.get(i), part_rep(rep, i)) else {
                    return Ok(Some(part.clone()));
                };
                let Some(value) = self.part_of(value, r)? else {
                    return Ok(None);
                };
                let mut xs = xs.to_vec();
                xs[i] = Some(value);
                Some(Part::Split(xs.into()))
            }
            CoreExpr::Unary(op @ (CoreUnOp::Head | CoreUnOp::Tail), CoreVal::Dynamic(t, _)) => {
                let Some((part, Rep::Seq(e, _))) = self.held(*t) else {
                    return Ok(None);
                };
                let (Part::Packed(field), Some([first, ..])) = (part, part.elements()) else {
                    return Ok(None);
                };
                // the check before it rules out the empty sequence
                if *op == CoreUnOp::Head {
                    (**e == *rep).then_some(Part::Packed(first))
                } else {
                    (self.temps[t].rep == *rep).then_some(Part::Tail(field))
                }
            }
            CoreExpr::Binary(CoreBinOp::Append, CoreVal::Dynamic(t, _), x) => {
                let Some((part, Rep::Seq(e, _))) = self.held(*t) else {
                    return Ok(None);
                };
                let (Part::Packed(field), Some([_, ..])) = (part, part.elements()) else {
                    return Ok(None);
                };
                if self.temps[t].rep != *rep {
                    return Ok(None);
                }
                self.part_of(x, e)?.map(|x| Part::Append(field, Rc::new(x)))
            }
            CoreExpr::Insert { base, key, value } => {
                let Rep::Fun(k, r) = rep else {
                    return Ok(None);
                };
                let xs = match base {
                    CoreVal::Static(c) if graph(c, u).is_some_and(|g| g.is_empty()) => {
                        Some(vec![None; u.keys(*k).len()])
                    }
                    CoreVal::Static(_) => None,
                    CoreVal::Dynamic(t, _) => self
                        .held(*t)
                        .filter(|(_, form)| *form == rep)
                        .and_then(|(part, _)| Some(part.split(rep, u)?.to_vec())),
                };
                let (Some(mut xs), Some(i)) = (xs, u.key_index(*k, key)) else {
                    return Ok(None);
                };
                let Some(value) = self.part_of(value, r)? else {
                    return Ok(None);
                };
                xs[i] = Some(value);
                Some(Part::Split(xs.into()))
            }
            CoreExpr::MakeSeq(vs) => match rep {
                Rep::Tuple(rs) if rs.len() == vs.len() => self.split_of(vs.iter().zip(rs))?,
                Rep::Handle
                | Rep::Bool
                | Rep::Int
                | Rep::Atom(_)
                | Rep::Set(_)
                | Rep::Members(..)
                | Rep::Tuple(_)
                | Rep::Record(_)
                | Rep::Variants(_)
                | Rep::Fun(..)
                | Rep::Seq(..) => None,
            },
            CoreExpr::MakeRecord(fs) => match rep {
                Rep::Record(rs) if rs.len() == fs.len() => {
                    let mut values = Vec::with_capacity(rs.len());
                    for (n, r) in rs {
                        let Some((_, v)) = fs.iter().find(|(m, _)| m == n) else {
                            return Ok(None);
                        };
                        values.push((v, r));
                    }
                    self.split_of(values.into_iter())?
                }
                Rep::Handle
                | Rep::Bool
                | Rep::Int
                | Rep::Atom(_)
                | Rep::Set(_)
                | Rep::Members(..)
                | Rep::Tuple(_)
                | Rep::Record(_)
                | Rep::Variants(_)
                | Rep::Fun(..)
                | Rep::Seq(..) => None,
            },
            CoreExpr::Set(_) => {
                let Some((op, CoreVal::Dynamic(t, _), c)) = adjusted(e) else {
                    return Ok(None);
                };
                let (Some((part, form)), Node::Set(c)) = (self.held(*t), c.node()) else {
                    return Ok(None);
                };
                let Some((field, _, universe, m)) = part.members().filter(|_| form == rep) else {
                    return Ok(None);
                };
                m.then(op, universe, c).map(|m| Part::Members(field, m))
            }
            CoreExpr::Val(_)
            | CoreExpr::ReadPrime(_)
            | CoreExpr::Unary(..)
            | CoreExpr::Binary(..)
            | CoreExpr::Select { .. }
            | CoreExpr::First(_)
            | CoreExpr::Except { .. }
            | CoreExpr::InternOp { .. } => None,
        })
    }

    /// A walk whose registers hold every operand `e` reads as part of another value, for a form
    /// its parts cannot give
    pub(super) fn loaded(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        e: &CoreExpr,
    ) -> LR<Cow<'_, Ctx<'m>>> {
        let mut parted = Vec::new();
        part_operands(e, &mut |t| {
            if self.temps.get(&t).is_some_and(|x| x.local.is_none()) {
                parted.push(t);
            }
        });
        if parted.is_empty() {
            return Ok(Cow::Borrowed(self));
        }
        let mut cx = self.clone();
        for t in parted {
            cx.load(b, t)?;
        }
        Ok(Cow::Owned(cx))
    }

    fn load(&mut self, b: &mut BlockBuilder<'_, '_>, t: TempId) -> LR<()> {
        let Some(held) = self.temps.get(&t).cloned() else {
            return bug("a temporary read before it is bound");
        };
        let (None, Some(part)) = (&held.local, &held.part) else {
            return Ok(());
        };
        let value = self.register(b, part, &held.rep)?;
        let local = b.let_val("loaded", value)?;
        self.temps.insert(
            t,
            Rc::new(Held {
                rep: held.rep.clone(),
                local: Some(local),
                part: held.part.clone(),
            }),
        );
        Ok(())
    }

    /// Whether the temporary `t` of form `rep` can stay as the parts `part` until each is
    /// used. A constant key selects from parts told apart before the search runs, never by
    /// decoding a value again at each use
    pub(super) fn stays_parted(&self, t: TempId, part: &Part<'m>, rep: &Rep) -> bool {
        let uses = self.l.uses;
        !uses.whole.contains(&t)
            && (!uses.indexed.contains(&t)
                || part.elements().is_some()
                || part.members().is_some()
                || part.split(rep, self.u()).is_some())
    }

    /// What `e` asks of the length of a sequence, or of the members of a set, no register holds
    pub(super) fn asked(&self, e: &CoreExpr) -> LR<Option<StagedVal>> {
        let Some(t) = selected_from(e) else {
            return Ok(None);
        };
        // a domain only tested for a member is never bound, and its test reads the function
        let Some(held) = self.temps.get(&t) else {
            return Ok(None);
        };
        let (None, Some(part)) = (&held.local, &held.part) else {
            return Ok(None);
        };
        let raw = |leaf: &Option<Leaf>| match leaf {
            Some(leaf) => read(self.s.get(), *leaf),
            None => Ok(u64v(0)),
        };
        if let Part::Packed(Field::Seq { len, .. }) = part {
            return Ok(match e {
                CoreExpr::Unary(CoreUnOp::Len, _) => Some(raw(len)?.cast(Int::I64)?),
                // a longer constant is compared with the elements
                CoreExpr::Binary(op @ (CoreBinOp::Eq | CoreBinOp::Ne), a, b)
                    if [a, b]
                        .iter()
                        .any(|v| matches!(v, CoreVal::Static(c) if empty(c))) =>
                {
                    Some(equal(*op, raw(len)?, 0)?)
                }
                CoreExpr::Val(_)
                | CoreExpr::ReadVar(_)
                | CoreExpr::ReadPrime(_)
                | CoreExpr::Unary(..)
                | CoreExpr::Binary(..)
                | CoreExpr::Select { .. }
                | CoreExpr::Set(_)
                | CoreExpr::First(_)
                | CoreExpr::MakeSeq(_)
                | CoreExpr::MakeRecord(_)
                | CoreExpr::Except { .. }
                | CoreExpr::Insert { .. }
                | CoreExpr::InternOp { .. } => None,
            });
        }
        let Some((_, leaf, universe, members)) = part.members() else {
            return Ok(None);
        };
        Ok(match e {
            CoreExpr::Binary(CoreBinOp::In, CoreVal::Static(x), _) => {
                Some(match mask(universe, std::slice::from_ref(x)) {
                    Some(m) => members.of(raw(leaf)?)?.bit_and(u64v(m))?.ne(u64v(0))?,
                    // the set never holds a member its place has no bit for
                    None => StagedVal::bool(false),
                })
            }
            CoreExpr::Binary(op @ (CoreBinOp::Eq | CoreBinOp::Ne), a, b) => {
                let ((CoreVal::Static(c), _) | (_, CoreVal::Static(c))) = (a, b) else {
                    return Ok(None);
                };
                let Node::Set(c) = c.node() else {
                    return Ok(None);
                };
                Some(match mask(universe, c) {
                    Some(m) => equal(*op, members.of(raw(leaf)?)?, m)?,
                    None => StagedVal::bool(matches!(op, CoreBinOp::Ne)),
                })
            }
            CoreExpr::Val(_)
            | CoreExpr::ReadVar(_)
            | CoreExpr::ReadPrime(_)
            | CoreExpr::Unary(..)
            | CoreExpr::Binary(..)
            | CoreExpr::Select { .. }
            | CoreExpr::Set(_)
            | CoreExpr::First(_)
            | CoreExpr::MakeSeq(_)
            | CoreExpr::MakeRecord(_)
            | CoreExpr::Except { .. }
            | CoreExpr::Insert { .. }
            | CoreExpr::InternOp { .. } => None,
        })
    }

    /// The parts of temporary `t` and its form
    fn held(&self, t: TempId) -> Option<(&Part<'m>, &Rep)> {
        let bound = self.temps.get(&t)?;
        Some((bound.part.as_ref()?, &bound.rep))
    }

    fn split_of<'v>(
        &self,
        values: impl Iterator<Item = (&'v CoreVal, &'v Rep)>,
    ) -> LR<Option<Part<'m>>> {
        let parts = values
            .map(|(v, r)| Ok(self.part_of(v, r)?.map(Some)))
            .collect::<LR<Option<Vec<_>>>>()?;
        Ok(parts.map(|xs| Part::Split(xs.into())))
    }

    /// `v` as a part of form `rep`, none for one held by its parts in another form or whose
    /// change of form is checked where it is stored
    fn part_of(&self, v: &CoreVal, rep: &Rep) -> LR<Option<Part<'m>>> {
        Ok(match v {
            CoreVal::Static(c) => Some(Part::Const(c.clone())),
            CoreVal::Dynamic(t, _) => match self.temps.get(t) {
                Some(x) if x.rep == *rep && x.part.is_some() => x.part.clone(),
                Some(x) if checked_form(&x.rep, rep) => None,
                Some(x) if x.local.is_some() => Some(Part::Value(self.operand(v, rep)?)),
                Some(_) => None,
                None => return bug("a temporary read before it is bound"),
            },
        })
    }

    /// The register value of form `rep` whose parts are `part`
    pub(super) fn register(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        part: &Part<'m>,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        match part {
            Part::Packed(f) => f.read(b, &self.s.get(), rep, u),
            Part::Const(c) => self.operand(&CoreVal::Static(c.clone()), rep),
            Part::Value(v) => Ok(v.clone()),
            Part::Members(f, m) => f.read_set(b, &self.s.get(), rep, u, |x| m.of(x)),
            Part::Tail(f) => {
                let s = f.read(b, &self.s.get(), rep, u)?;
                self.tail(b, s, rep)
            }
            Part::Append(f, x) => {
                let Rep::Seq(e, _) = rep else {
                    return bug("a sequence held in another form");
                };
                let s = f.read(b, &self.s.get(), rep, u)?;
                let x = self.register(b, x, e)?;
                self.append_to(b, s, x, rep)
            }
            Part::Split(xs) => {
                let mut mask = 0u64;
                let mut parts = Vec::with_capacity(xs.len());
                for (i, x) in xs.iter().enumerate() {
                    let Some(r) = part_rep(rep, i) else {
                        return bug("a value split in a form without parts");
                    };
                    parts.push(match x {
                        Some(x) => {
                            mask |= 1 << i;
                            self.register(b, x, r)?
                        }
                        None => r.zero(u)?,
                    });
                }
                Ok(match rep {
                    Rep::Fun(_, r) => {
                        StagedVal::tuple(vec![u64v(mask), StagedVal::array(r.ty(u), parts)?])
                    }
                    Rep::Handle
                    | Rep::Bool
                    | Rep::Int
                    | Rep::Atom(_)
                    | Rep::Set(_)
                    | Rep::Members(..)
                    | Rep::Tuple(_)
                    | Rep::Record(_)
                    | Rep::Variants(_)
                    | Rep::Seq(..) => StagedVal::tuple(parts),
                })
            }
        }
    }

    /// Writes the successor `state` into `t`: the bits it keeps and its constants first, a word
    /// at a time, then each value computed for it, once all of them are checked to fit
    pub(super) fn assemble(&self, b: &mut BlockBuilder<'_, '_>, state: &[CoreVal]) -> LR<()> {
        let Some(t) = &self.t else {
            return bug("a successor outside a slot walk");
        };
        let words = self.l.words;
        let mut out = Assembly {
            kept: vec![0; words],
            fixed: vec![0; words],
            moved: Vec::new(),
            shortened: Vec::new(),
            appended: Vec::new(),
            encoded: Vec::new(),
        };
        for ((v, field), rep) in state.iter().zip(self.l.fields).zip(self.l.var_reps) {
            let part = match (self.part_of(v, rep)?, v) {
                (Some(part), _) => part,
                (None, CoreVal::Dynamic(t, _)) => {
                    let mut cx = self.clone();
                    cx.load(b, *t)?;
                    Part::Value(cx.kept(b, v, rep)?)
                }
                (None, CoreVal::Static(_)) => return bug("a constant without a part"),
            };
            self.place(b, field, &part, rep, &mut out)?;
        }
        let u = self.u();
        let mut checked = Vec::with_capacity(out.encoded.len());
        for (i, (field, x, rep)) in out.encoded.into_iter().enumerate() {
            let x = b.let_val(&format!("x{i}"), x)?;
            let fits = field.fits(b, &x.get(), &rep, u)?;
            self.guard_fail(b, fits, None)?;
            checked.push((field, x, rep));
        }
        let mut appended = Vec::with_capacity(out.appended.len());
        for Appended { len, elems, value } in out.appended {
            let n = b.share("len", read(self.s.get(), len.0)?)?;
            self.guard_fail(b, n.clone().lt(u64v(elems.len() as u64))?, None)?;
            let value = match value {
                Element::Const(bits) => Element::Const(bits),
                Element::Value(x, rep) => {
                    let x = b.let_val("element", x)?;
                    let fits = elems[0].fits(b, &x.get(), &rep, u)?;
                    self.guard_fail(b, fits, None)?;
                    // encoded once, then copied to the slot the length names
                    let bits = b.let_val("bits", StagedVal::fill(u64v(0), self.l.words as u64))?;
                    elems[0].store(b, &bits.place(), x.get(), &rep, u)?;
                    Element::Value(bits.get(), rep)
                }
            };
            appended.push((n, len.1, elems, value));
        }
        let mut moved = Shift::merged(out.moved).into_iter().peekable();
        for (w, (kept, fixed)) in out.kept.into_iter().zip(out.fixed).enumerate() {
            let at = u64v(w as u64);
            let mut bits = None;
            if kept != 0 {
                let old = self.s.get().index(at.clone())?;
                bits = Some(match kept {
                    u64::MAX => old,
                    kept => old.bit_and(u64v(kept))?,
                });
            }
            if fixed != 0 {
                bits = Some(joined(bits, u64v(fixed))?);
            }
            while let Some(m) = moved.next_if(|m| m.to == w as u64) {
                let from = self.s.get().index(u64v(m.from))?.bit_and(u64v(m.mask))?;
                bits = Some(joined(bits, m.apply(from)?)?);
            }
            b.assign(t.place().index(at)?, bits.unwrap_or(u64v(0)))?;
        }
        for (from, to) in out.shortened {
            let n = b.share("len", read(self.s.get(), from)?)?;
            // the check before it rules out the empty sequence, and the length never wraps
            // whatever it proved
            let one = n.clone().ne(u64v(0))?.cast(Int::U64)?;
            write(b, t.place(), to, n.wrapping_sub(one)?)?;
        }
        for (n, len, elems, value) in appended {
            write(b, t.place(), len, n.clone().wrapping_add(u64v(1))?)?;
            for run in runs(elems)? {
                let Shift { from, to, mask, by } = run.shift;
                let low = mask.trailing_zeros();
                let bits = match &value {
                    Element::Const(bits) => u64v((bits[from as usize] & mask) >> low),
                    Element::Value(bits, _) => bits
                        .clone()
                        .index(u64v(from))?
                        .bit_and(u64v(mask))?
                        .shift_right(u32v(low))?,
                };
                // the slot's place is a multiple of the element's width past the run's first
                let place = t.place().index(u64v(to))?;
                let first = low.wrapping_add_signed(by);
                let put = |b: &mut BlockBuilder<'_, '_>, bits: StagedVal| {
                    b.assign(place.clone(), place.get().bit_or(bits)?)
                };
                if run.count == 1 {
                    b.if_then(n.clone().eq(u64v(run.at))?, |b| {
                        put(b, bits.shift_left(u32v(first))?)
                    })?;
                    continue;
                }
                let past = b.share("past", n.clone().wrapping_sub(u64v(run.at))?)?;
                b.if_then(past.clone().lt(u64v(run.count))?, |b| {
                    let by = past
                        .wrapping_mul(u64v(u64::from(run.stride)))?
                        .cast(Int::U32)?
                        .wrapping_add(u32v(first))?;
                    put(b, bits.shift_left(by)?)
                })?;
            }
        }
        for (field, x, rep) in checked {
            field.store(b, &t.place(), x.get(), &rep, u)?;
        }
        Ok(())
    }

    /// Finds how `field` gets the bits of `part`
    fn place(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        field: &'m Field,
        part: &Part<'m>,
        rep: &Rep,
        out: &mut Assembly<'m>,
    ) -> LR<()> {
        let u = self.u();
        match part {
            // a value the state holds at the same place, or at one that encodes it alike, fits
            Part::Packed(from) => {
                let mut leaves = Vec::new();
                if from.pairs(field, &mut leaves) {
                    out.copy(leaves);
                    return Ok(());
                }
            }
            Part::Tail(from) => {
                if let (
                    Field::Seq {
                        len: Some(len),
                        elems: xs,
                    },
                    Field::Seq {
                        len: Some(to),
                        elems: ys,
                    },
                ) = (from, field)
                    && len.width() == to.width()
                    && xs.len() == ys.len()
                {
                    let mut leaves = Vec::new();
                    // a slot past the length holds zero bits, and so does the last one here,
                    // which nothing writes
                    if (xs.iter().skip(1).zip(ys)).all(|(x, y)| x.pairs(y, &mut leaves)) {
                        out.copy(leaves);
                        out.shortened.push((*len, *to));
                        return Ok(());
                    }
                }
            }
            Part::Append(from, x) => {
                if let (
                    Field::Seq {
                        len: Some(len),
                        elems: xs,
                    },
                    Field::Seq {
                        len: Some(to),
                        elems: ys,
                    },
                    Rep::Seq(e, _),
                ) = (from, field, rep)
                    && len.width() == to.width()
                    && xs.len() == ys.len()
                    && let Some(first) = ys.first()
                {
                    let mut leaves = Vec::new();
                    let value = match &**x {
                        Part::Const(c) => {
                            let mut bits = vec![0; out.fixed.len()];
                            (first.pack(c, u, &mut bits).is_ok()).then_some(Element::Const(bits))
                        }
                        Part::Packed(_)
                        | Part::Value(_)
                        | Part::Split(_)
                        | Part::Tail(_)
                        | Part::Append(..)
                        | Part::Members(..) => {
                            Some(Element::Value(self.register(b, x, e)?, (**e).clone()))
                        }
                    };
                    if let Some(value) = value
                        && (xs.iter().zip(ys)).all(|(x, y)| x.pairs(y, &mut leaves))
                    {
                        out.copy(leaves);
                        out.appended.push(Appended {
                            len: (*len, *to),
                            elems: ys,
                            value,
                        });
                        return Ok(());
                    }
                }
            }
            Part::Const(c) => {
                let mut bits = vec![0; out.fixed.len()];
                // a constant with no packed form here stops the search where it is met
                if field.pack(c, u, &mut bits).is_ok() {
                    out.fixed.iter_mut().zip(bits).for_each(|(w, x)| *w |= x);
                    return Ok(());
                }
            }
            Part::Value(_) => {}
            Part::Members(from, m) => {
                let mut leaves = Vec::new();
                if from.pairs(field, &mut leaves) {
                    for (from, to) in leaves {
                        out.fixed[to.word() as usize] |= (m.held << to.off()) & to.bits();
                        out.copy_some(from, to, m.kept);
                    }
                    return Ok(());
                }
            }
            Part::Split(xs) => {
                if let Some(fields) = field.parts(rep, u)
                    && fields.len() == xs.len()
                    && fields
                        .iter()
                        .zip(xs.iter())
                        .all(|(f, x)| f.is_some() == x.is_some())
                {
                    for (i, (f, x)) in fields.into_iter().zip(xs.iter()).enumerate() {
                        let (Some(f), Some(x)) = (f, x) else { continue };
                        let Some(r) = part_rep(rep, i) else {
                            return bug("a value split in a form without parts");
                        };
                        self.place(b, f, x, r, out)?;
                    }
                    return Ok(());
                }
            }
        }
        let x = self.register(b, part, rep)?;
        out.encoded.push((field, x, rep.clone()));
        Ok(())
    }
}
