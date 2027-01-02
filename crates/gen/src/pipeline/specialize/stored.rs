//! What the stored forms prove of the values a walk computes
//!
//! Each temporary has a [`ProvenShape`] that every value it may take belongs to, read from the
//! layout where it reads the state and carried through each node bound by operators that keep
//! every result. A store checks its value against the layout, so these shapes hold of every run
//! and may size a register, bound an unrolled walk or answer a test. The guesses a layout is
//! chosen from are shapes of another type, which nothing here takes

use std::collections::{BTreeSet, HashMap, HashSet};

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, VarId};
use warpspec_value::canon::{self, CanonValue, Node, OpError, Told, Tree, ops};

use super::value::comparable;
use super::{Spec, St, sorts};
use crate::pipeline::analysis::{
    BitCall, MAX_SET_BITS, ProvenShape, ProvenShapes, RecursionPlan, Row, Shape, Span, joined,
};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, CoreBinOp, CoreBuilder, CoreExpr, CoreUnOp, CoreVal, Domain, End, EntryKeys,
    SetOp, SetSource, Sort, TempId,
};
use crate::pipeline::types::{INT_SET, SeqLength, VarRepr};

/// Most values a shape is listed for to compare two of them
const COMPARED: usize = 64;

/// What comparing any value of one shape with any of another gives
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Compared {
    /// The stored forms list too many values, or some pair TLC fails to compare
    Unknown,
    /// No two are equal
    Never,
    /// TLC compares every pair without an error
    Sometimes,
}

/// What the stored forms say of a program's temporaries, which the verifier proves each
/// unchecked operation total with
pub(crate) struct Stored<'a> {
    shapes: ProvenShapes<'a>,
    held: HashMap<TempId, ProvenShape>,
    joined: u32,
}

/// What the registers of a program hold, as far as the stored forms tell
pub(crate) struct Registers {
    /// The integers some set may hold, where the stored forms bound them all
    pub set_integers: Option<SetIntegers>,
    /// For each compound sort some set has members of, the members the stored forms list. A
    /// set computed on the way may hold one no state variable does
    pub set_members: Vec<(Sort, Vec<CanonValue>)>,
    /// The most elements a `\o` of the program gives, among those the stored forms bound by no
    /// more than the sequences built at run time have room for
    pub joined: u32,
}

/// The integers the sets of a program may hold, at least one
pub(crate) struct SetIntegers {
    pub least: i32,
    pub most: i32,
    /// Each of them, where they are few
    pub listed: Option<BTreeSet<i32>>,
}

impl SetIntegers {
    /// These with every integer from `least` to `most`
    fn with(known: Option<Self>, least: i32, most: i32) -> Self {
        let known = known.unwrap_or_else(|| Self {
            least,
            most,
            listed: Some(BTreeSet::new()),
        });
        let few = most.checked_sub(least).is_some_and(|n| n < INT_SET as i32);
        let listed = known.listed.filter(|_| few).map(|mut listed| {
            listed.extend(least..=most);
            listed
        });
        Self {
            least: known.least.min(least),
            most: known.most.max(most),
            listed: listed.filter(|listed| listed.len() <= INT_SET),
        }
    }
}

impl Stored<'_> {
    fn shape(&mut self, v: &CoreVal) -> Option<ProvenShape> {
        match v {
            CoreVal::Static(c) => Some(self.shapes.value(c.clone())),
            CoreVal::Dynamic(t, _) => self.held.get(t).copied(),
        }
    }

    /// Whether no values the operands of the partial `e` may take make it fail, where a test
    /// just before found an application's key in `tested`
    pub fn total(&mut self, e: &CoreExpr, tested: Option<&CanonValue>) -> bool {
        self.totals(e, tested).unwrap_or(false)
    }

    /// What the registers of a program with the temporaries `temps` hold
    pub fn registers(&mut self, temps: &[Sort]) -> Registers {
        Registers {
            set_integers: self.set_integers(temps),
            set_members: self.set_members(temps),
            joined: self.joined,
        }
    }

    /// The integers a set in a temporary of `temps` may hold, none where the stored forms leave
    /// one open or there are none
    fn set_integers(&mut self, temps: &[Sort]) -> Option<SetIntegers> {
        let mut out = None;
        let mut seen = HashSet::new();
        for (t, _) in (0..).zip(temps).filter(|(_, s)| holds_integers(s)) {
            let shape = *self.held.get(&TempId(t))?;
            self.integers(shape, &mut out, &mut seen)?;
        }
        out
    }

    fn integers(
        &self,
        shape: ProvenShape,
        out: &mut Option<SetIntegers>,
        seen: &mut HashSet<ProvenShape>,
    ) -> Option<()> {
        if !seen.insert(shape) {
            return Some(());
        }
        match self.shapes.get(shape) {
            Shape::Bottom | Shape::Atoms(_) | Shape::Int(_) => Some(()),
            Shape::Value(v) => {
                set_members_of(v, out);
                Some(())
            }
            Shape::Set { elem, .. } => match self.shapes.span(*elem) {
                Some(span) => {
                    let (lo, hi) = (i32::try_from(span.lo?).ok()?, i32::try_from(span.hi?).ok()?);
                    if lo <= hi {
                        *out = Some(SetIntegers::with(out.take(), lo, hi));
                    }
                    Some(())
                }
                None => self.integers(*elem, out, seen),
            },
            Shape::Seq { elem, .. } => self.integers(*elem, out, seen),
            Shape::Tuple(xs) => xs.iter().try_for_each(|x| self.integers(*x, out, seen)),
            Shape::Records(rows) => rows
                .iter()
                .flat_map(|row| row.0.iter())
                .try_for_each(|(_, x)| self.integers(*x, out, seen)),
            Shape::Fun { keys, range, .. } | Shape::Map { keys, range } => {
                keys.iter().for_each(|k| set_members_of(k, out));
                self.integers(*range, out, seen)
            }
            Shape::Dynamic => None,
        }
    }

    /// The compound members the sets in the temporaries `temps` may hold, by their sort, each
    /// shape that lists more than a set of bits has room for left out
    fn set_members(&self, temps: &[Sort]) -> Vec<(Sort, Vec<CanonValue>)> {
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        for (t, sort) in (0..).zip(temps) {
            if let Some(shape) = self.held.get(&TempId(t)) {
                self.compounds(sort, *shape, &mut out, &mut seen);
            }
        }
        out.into_iter()
            .map(|(sort, members): (Sort, HashSet<_>)| (sort, members.into_iter().collect()))
            .collect()
    }

    fn compounds<'s>(
        &self,
        sort: &'s Sort,
        shape: ProvenShape,
        out: &mut Vec<(Sort, HashSet<CanonValue>)>,
        seen: &mut HashSet<(&'s Sort, ProvenShape)>,
    ) {
        if !seen.insert((sort, shape)) {
            return;
        }
        match (sort, self.shapes.get(shape)) {
            (Sort::Set(of), Shape::Set { elem, .. }) => {
                if !is_scalar(of)
                    && let Some(members) = self.shapes.list(*elem, MAX_SET_BITS)
                {
                    let at = out.iter().position(|(s, _)| s == &**of).unwrap_or_else(|| {
                        out.push(((**of).clone(), HashSet::new()));
                        out.len() - 1
                    });
                    out[at].1.extend(members);
                }
                self.compounds(of, *elem, out, seen);
            }
            (Sort::Seq(of), Shape::Seq { elem, .. })
            | (
                Sort::Function { range: of, .. },
                Shape::Fun { range: elem, .. }
                | Shape::Map { range: elem, .. }
                | Shape::Seq { elem, .. },
            ) => self.compounds(of, *elem, out, seen),
            (Sort::Tuple(of), Shape::Tuple(xs)) => {
                (of.iter().zip(xs.iter())).for_each(|(s, x)| self.compounds(s, *x, out, seen));
            }
            (Sort::Seq(of) | Sort::Function { range: of, .. }, Shape::Tuple(xs)) => {
                xs.iter().for_each(|x| self.compounds(of, *x, out, seen));
            }
            (Sort::Record(fields), Shape::Records(rows)) => {
                for (name, x) in rows.iter().flat_map(|row| row.0.iter()) {
                    if let Some(s) = fields.get(&**name) {
                        self.compounds(s, *x, out, seen);
                    }
                }
            }
            (Sort::Variants(forms), Shape::Records(rows)) => {
                for (name, x) in rows.iter().flat_map(|row| row.0.iter()) {
                    for s in forms.iter().filter_map(|form| form.get(&**name)) {
                        self.compounds(s, *x, out, seen);
                    }
                }
            }
            // a listed value is a constant, whose sets lowering reads from the program itself
            _ => {}
        }
    }

    fn totals(&mut self, e: &CoreExpr, tested: Option<&CanonValue>) -> Option<bool> {
        let excludes =
            |s: Span, i: i64| s.hi.is_some_and(|hi| hi < i) || s.lo.is_some_and(|lo| lo > i);
        match e {
            CoreExpr::Binary(CoreBinOp::Apply, f, k) => {
                let f = self.shape(f)?;
                let keys = self.shapes.builtin(BuiltinId::Domain, &[f]);
                let keys = self.shapes.known(keys).cloned();
                if let Some(tested) = tested {
                    return ops::is_subseteq::<_, OpError>(self.shapes.tree, tested, &keys?).ok();
                }
                let k = self.shape(k)?;
                if let Some(key) = self.shapes.known(k)
                    && self.shapes.every_row_has(f, key)
                {
                    return Some(true);
                }
                let keys = keys?;
                Some(all_in(&self.shapes, k, &keys) == Some(true))
            }
            CoreExpr::Binary(CoreBinOp::Div, _, q) => {
                let q = self.shape(q)?;
                let q = self.shapes.span(q)?;
                Some(excludes(q, 0) && excludes(q, -1))
            }
            CoreExpr::Binary(CoreBinOp::Mod, _, q) => {
                let q = self.shape(q)?;
                Some(self.shapes.span(q)?.lo? > 0)
            }
            CoreExpr::Unary(CoreUnOp::Head | CoreUnOp::Tail, s) => {
                let s = self.shape(s)?;
                let len = self.shapes.builtin(BuiltinId::Len, &[s]);
                Some(self.shapes.span(len)?.lo? > 0)
            }
            CoreExpr::First(s) => {
                let s = self.shape(s)?;
                let card = self.shapes.builtin(BuiltinId::Cardinality, &[s]);
                Some(self.shapes.span(card)?.lo? > 0)
            }
            _ => None,
        }
    }
}

/// Whether a value of `sort` may hold a set of integers
fn holds_integers(sort: &Sort) -> bool {
    match sort {
        Sort::Set(e) => **e == Sort::Int || holds_integers(e),
        Sort::Seq(e) => holds_integers(e),
        Sort::Tuple(xs) => xs.iter().any(holds_integers),
        Sort::Record(fs) => fs.values().any(holds_integers),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(holds_integers)),
        Sort::Function { dom, range } => holds_integers(dom) || holds_integers(range),
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => false,
    }
}

/// Adds the integers in every set inside `v`
fn set_members_of(v: &CanonValue, out: &mut Option<SetIntegers>) {
    match v.node() {
        Node::Set(xs) | Node::Unsorted(xs) => xs.iter().for_each(|x| match x.node() {
            Node::Int(i) => *out = Some(SetIntegers::with(out.take(), i, i)),
            _ => set_members_of(x, out),
        }),
        Node::Seq(xs) => xs.iter().for_each(|x| set_members_of(x, out)),
        Node::Rec(fs) => fs.iter().for_each(|(_, x)| set_members_of(x, out)),
        Node::Fun(kv) => kv.iter().for_each(|(k, x)| {
            set_members_of(k, out);
            set_members_of(x, out);
        }),
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => {}
    }
}

/// What comparing any value of `a` with any value of `b` gives
fn compared(shapes: &ProvenShapes<'_>, a: ProvenShape, b: ProvenShape) -> Compared {
    let (Some(xs), Some(ys)) = (shapes.list(a, COMPARED), shapes.list(b, COMPARED)) else {
        return Compared::Unknown;
    };
    let mut equal = false;
    for (x, y) in xs.iter().flat_map(|x| ys.iter().map(move |y| (x, y))) {
        match shapes.tree.eq(x, y) {
            Ok(same) => equal |= same,
            Err(_) => return Compared::Unknown,
        }
    }
    match equal {
        true => Compared::Sometimes,
        false => Compared::Never,
    }
}

/// Whether TLC compares any value of `a` with any of `b` without an error, proven part by part,
/// so the answer is no more than whether the two are one value
fn always_compares(shapes: &ProvenShapes<'_>, a: ProvenShape, b: ProvenShape) -> bool {
    match (shapes.get(a), shapes.get(b)) {
        (Shape::Int(_), Shape::Int(_)) => true,
        (Shape::Tuple(xs), Shape::Tuple(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| always_compares(shapes, *x, *y))
        }
        (Shape::Records(xs), Shape::Records(ys)) => match (&**xs, &**ys) {
            ([x], [y]) => {
                x.0.len() == y.0.len()
                    && (x.0.iter().zip(y.0.iter()))
                        .all(|((n, x), (m, y))| n == m && always_compares(shapes, *x, *y))
            }
            _ => false,
        },
        (
            Shape::Fun { keys, range: x, .. },
            Shape::Fun {
                keys: same,
                range: y,
                ..
            },
        ) => keys == same && always_compares(shapes, *x, *y),
        // TLC also compares the members of one set with each other
        (Shape::Set { elem: x, .. }, Shape::Set { elem: y, .. }) => {
            always_compares(shapes, *x, *y)
                && always_compares(shapes, *x, *x)
                && always_compares(shapes, *y, *y)
        }
        (Shape::Seq { elem: x, .. }, Shape::Seq { elem: y, .. }) => always_compares(shapes, *x, *y),
        (
            Shape::Bottom
            | Shape::Value(_)
            | Shape::Atoms(_)
            | Shape::Int(_)
            | Shape::Set { .. }
            | Shape::Seq { .. }
            | Shape::Tuple(_)
            | Shape::Records(_)
            | Shape::Fun { .. }
            | Shape::Map { .. }
            | Shape::Dynamic,
            _,
        ) => match compared(shapes, a, b) {
            Compared::Never | Compared::Sometimes => true,
            Compared::Unknown => false,
        },
    }
}

/// Whether no value of `a` is or holds a set TLC fails to sort
fn always_sorts(shapes: &ProvenShapes<'_>, a: ProvenShape) -> bool {
    match shapes.get(a) {
        Shape::Bottom | Shape::Int(_) => true,
        Shape::Atoms(vs) => vs.iter().all(|v| shapes.tree.eq(v, v) == Ok(true)),
        Shape::Value(v) => shapes.tree.eq(v, v) == Ok(true),
        Shape::Set { elem, .. } => always_compares(shapes, *elem, *elem),
        Shape::Seq { elem, .. } => always_sorts(shapes, *elem),
        Shape::Tuple(xs) => xs.iter().all(|x| always_sorts(shapes, *x)),
        Shape::Records(rows) => rows
            .iter()
            .all(|row| row.0.iter().all(|(_, x)| always_sorts(shapes, *x))),
        Shape::Fun { range, .. } | Shape::Map { range, .. } => always_sorts(shapes, *range),
        Shape::Dynamic => false,
    }
}

/// Whether every value of `a` is or holds a set TLC fails to sort
fn never_sorts(shapes: &ProvenShapes<'_>, a: ProvenShape) -> bool {
    let fails = |v: &CanonValue| {
        let sorting = canon::eq(shapes.tree, v, v);
        matches!(sorting.map_err(Into::into), Err(OpError::Tlc(_)))
    };
    match shapes.get(a) {
        Shape::Value(v) => fails(v),
        Shape::Atoms(vs) => vs.iter().all(fails),
        Shape::Tuple(xs) => xs.iter().any(|x| never_sorts(shapes, *x)),
        Shape::Records(rows) => rows
            .iter()
            .all(|row| row.0.iter().any(|(_, x)| never_sorts(shapes, *x))),
        Shape::Fun { keys, range, own } => {
            let fails = |x: ProvenShape| never_sorts(shapes, x);
            !keys.is_empty()
                && (fails(*range)
                    || own
                        .as_deref()
                        .is_some_and(|own| own.iter().any(|x| fails(*x))))
        }
        Shape::Bottom
        | Shape::Int(_)
        | Shape::Set { .. }
        | Shape::Seq { .. }
        | Shape::Map { .. }
        | Shape::Dynamic => false,
    }
}

/// Whether every value of `elem` is in the known `set`, or none is
fn all_in(shapes: &ProvenShapes<'_>, elem: ProvenShape, set: &CanonValue) -> Option<bool> {
    let xs = shapes.list(elem, MAX_SET_BITS)?;
    let mut held = xs
        .iter()
        .map(|x| ops::mem::<_, OpError>(shapes.tree, x, set).ok());
    let first = held.next()??;
    held.all(|h| h == Some(first)).then_some(first)
}

impl Spec<'_> {
    /// The program built so far and the stored-form facts of its temporaries, once the walk
    /// is over. `tree` is the one the walk read, borrowed for as long as the facts are kept
    pub(super) fn into_stored(self, tree: &Tree) -> (CoreBuilder, Stored<'_>) {
        let stored = Stored {
            shapes: self.shapes.over(tree),
            held: self.held,
            joined: self.joined,
        };
        (self.b, stored)
    }

    /// The shape of the values a variable stored as `repr` holds
    pub(super) fn stored(&mut self, repr: &VarRepr) -> ProvenShape {
        let values = |s: &mut Self, vs: &[CanonValue]| {
            let ids: Vec<ProvenShape> = vs.iter().map(|v| s.shapes.value(v.clone())).collect();
            s.shapes.join_all(ids)
        };
        let size = |n: usize| u32::try_from(n).ok();
        match repr {
            VarRepr::Bool => self.shapes.booleans(),
            VarRepr::Int { min, max, .. } => self.shapes.int(Span::new(*min, *max)),
            VarRepr::Enum { values: vs, .. } => values(self, vs),
            VarRepr::BitSet { universe, .. } => {
                let elem = values(self, universe);
                self.shapes.set(elem, size(universe.len()))
            }
            VarRepr::SparseSet { cap, elem } => {
                let elem = self.stored(elem);
                self.shapes.set(elem, Some(*cap))
            }
            VarRepr::Seq {
                len: SeqLength::Exactly(n),
                elem,
                ..
            } => {
                let elem = self.stored(elem);
                self.shapes
                    .add(Shape::Tuple(vec![elem; *n as usize].into()))
            }
            VarRepr::Seq {
                len: SeqLength::AtMost(most),
                elem,
                ..
            } => {
                let elem = self.stored(elem);
                self.shapes.add(Shape::Seq {
                    elem,
                    len: Some(*most),
                })
            }
            VarRepr::Tuple(xs) => {
                let xs = xs.iter().map(|x| self.stored(x)).collect();
                self.shapes.add(Shape::Tuple(xs))
            }
            VarRepr::Record(fs) => {
                let fs = fs.iter().map(|(n, x)| (n.as_str().into(), self.stored(x)));
                let fs = fs.collect();
                self.shapes.record(fs)
            }
            VarRepr::Function { keys, range } => {
                let range = self.stored(range);
                self.shapes.function(keys.clone(), vec![range; keys.len()])
            }
            VarRepr::Map { universe, range } => {
                let range = self.stored(range);
                self.shapes.map(universe.clone(), range)
            }
            VarRepr::Interned => ProvenShapes::DYNAMIC,
        }
    }

    /// The shape of every value of `sort`
    pub(super) fn sorted(&mut self, sort: &Sort) -> ProvenShape {
        let shape = match sort {
            Sort::Bool => return self.shapes.booleans(),
            Sort::Int => Shape::Int(Span::OPEN),
            Sort::Bottom => Shape::Bottom,
            Sort::Set(e) => Shape::Set {
                elem: self.sorted(e),
                card: None,
            },
            Sort::Seq(e) => Shape::Seq {
                elem: self.sorted(e),
                len: None,
            },
            Sort::Tuple(xs) => Shape::Tuple(xs.iter().map(|x| self.sorted(x)).collect()),
            Sort::Record(fs) => {
                let fs = fs.iter().map(|(n, x)| (n.as_str().into(), self.sorted(x)));
                Shape::Records([Row(fs.collect())].into())
            }
            Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => Shape::Dynamic,
        };
        self.shapes.add(shape)
    }

    /// The shape of the values `v` may take
    pub(super) fn shape(&mut self, v: &CoreVal) -> ProvenShape {
        match v {
            CoreVal::Static(c) => self.shapes.value(c.clone()),
            CoreVal::Dynamic(t, sort) => match self.held.get(t) {
                Some(id) => *id,
                None => self.sorted(sort),
            },
        }
    }

    /// Records that every value of the temporary `t` belongs to `shape`
    pub(super) fn holds(&mut self, t: TempId, shape: ProvenShape) {
        if shape != ProvenShapes::DYNAMIC {
            let previous = self.held.insert(t, shape);
            if previous != Some(shape)
                && let Some(log) = &mut self.changes
            {
                log.held.push((t, previous));
            }
        }
    }

    /// Binds the node `expr` of `sort` with the shape its operands give it, or folds a pure
    /// non-failing node to the single value its shape has
    pub(super) fn bind(&mut self, expr: CoreExpr, sort: Sort) -> CoreVal {
        let cheap = self.b.lifting() && self.is_cheap(&expr, &sort);
        self.bind_at(expr, sort, cheap)
    }

    /// [`Self::bind`] for a cheap node whose operands were proven to give it a value
    pub(super) fn bind_total(&mut self, expr: CoreExpr, sort: Sort) -> CoreVal {
        self.bind_at(expr, sort, true)
    }

    fn bind_at(&mut self, expr: CoreExpr, sort: Sort, cheap: bool) -> CoreVal {
        let shape = self.computed_shape(&expr, &sort);
        if !may_fail_or_run(&expr)
            && let Some(v) = self.shapes.known(shape)
        {
            return CoreVal::Static(v.clone());
        }
        let v = self.b.bind(expr, sort, cheap);
        if let CoreVal::Dynamic(t, _) = v {
            self.holds(t, shape);
        }
        v
    }

    /// Whether `expr` is a few machine operations and gives a value whatever its operands are
    fn is_cheap(&mut self, expr: &CoreExpr, sort: &Sort) -> bool {
        match expr {
            CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_) => true,
            CoreExpr::Set(set) => match &set.source {
                SetSource::Combine(_, x, y) => [x, y].into_iter().all(|v| {
                    matches!(v, CoreVal::Static(_)) || sorts::of(v) == *sort && self.is_mask(v)
                }),
                SetSource::Image { .. } => true,
                SetSource::Listed(_)
                | SetSource::Flatten(_)
                | SetSource::Power(_)
                | SetSource::Comprehension { .. } => false,
            },
            CoreExpr::Put { .. } => false,
            CoreExpr::Insert { base, value, .. } => {
                let known = matches!(base, CoreVal::Static(_));
                matches!(
                    sort,
                    Sort::Function { range, .. }
                        if (known || sorts::of(base) == *sort) && sorts::of(value) == **range
                )
            }
            CoreExpr::Unary(CoreUnOp::Not, _)
            | CoreExpr::Binary(CoreBinOp::And | CoreBinOp::Or, ..) => true,
            CoreExpr::Unary(CoreUnOp::Card, x) => self.is_mask(x),
            CoreExpr::Binary(CoreBinOp::Eq | CoreBinOp::Ne, x, y) => {
                let sort = sorts::of(x);
                sort == sorts::of(y)
                    && (is_scalar(&sort)
                        || [x, y].into_iter().all(|v| {
                            matches!((v, &sort), (CoreVal::Static(_), Sort::Set(_)))
                                || self.is_mask(v)
                        }))
            }
            CoreExpr::Binary(CoreBinOp::Lt | CoreBinOp::Le | CoreBinOp::Gt | CoreBinOp::Ge, ..) => {
                true
            }
            CoreExpr::Val(_)
            | CoreExpr::Unary(..)
            | CoreExpr::Binary(..)
            | CoreExpr::Select { .. }
            | CoreExpr::First(_)
            | CoreExpr::MakeSeq(_)
            | CoreExpr::MakeRecord(_)
            | CoreExpr::Except { .. }
            | CoreExpr::Convert { .. }
            | CoreExpr::Arena { .. } => false,
        }
    }

    /// Whether lowering is expected to hold `v` as a mask of a set: the layout gives its sort
    /// one, or every member it may have is one of a few compound values
    pub(super) fn is_mask(&mut self, v: &CoreVal) -> bool {
        let Sort::Set(elem) = sorts::of(v) else {
            return false;
        };
        if is_scalar(&elem) {
            return *elem != Sort::Int && self.is_bitmask_set(&Sort::Set(elem));
        }
        let shape = self.shape(v);
        let members = self.shapes.elem(shape);
        self.shapes.list(members, MASKED).is_some() || self.is_bitmask_set(&Sort::Set(elem))
    }

    /// Whether every value described by `shape` is representable in `sort`
    fn shape_matches_sort(&self, shape: ProvenShape, sort: &Sort) -> bool {
        if matches!(sort, Sort::Dynamic) {
            return true;
        }
        match self.shapes.get(shape) {
            Shape::Bottom => true,
            Shape::Dynamic => false,
            Shape::Value(v) => super::sorts::join(&super::sorts::of_value(v), sort) == *sort,
            Shape::Atoms(vs) => vs
                .iter()
                .all(|v| super::sorts::join(&super::sorts::of_value(v), sort) == *sort),
            Shape::Int(_) => matches!(sort, Sort::Int),
            Shape::Set { elem, .. } => {
                matches!(sort, Sort::Set(e) if self.shape_matches_sort(*elem, e))
            }
            Shape::Seq { elem, .. } => {
                matches!(sort, Sort::Seq(e) if self.shape_matches_sort(*elem, e))
            }
            Shape::Tuple(xs) => match sort {
                Sort::Tuple(ys) => {
                    xs.len() == ys.len()
                        && xs
                            .iter()
                            .zip(ys)
                            .all(|(x, y)| self.shape_matches_sort(*x, y))
                }
                Sort::Seq(e) => xs.iter().all(|x| self.shape_matches_sort(*x, e)),
                _ => false,
            },
            Shape::Records(rows) => match sort {
                Sort::Record(fs) => rows.iter().all(|row| {
                    row.0.len() == fs.len()
                        && row.0.iter().zip(fs).all(|((rn, rs), (fn_, fs_))| {
                            rn.as_ref() == fn_.as_str() && self.shape_matches_sort(*rs, fs_)
                        })
                }),
                Sort::Variants(cases) => rows.iter().all(|row| {
                    cases.iter().any(|fs| {
                        row.0.len() == fs.len()
                            && row.0.iter().zip(fs).all(|((rn, rs), (fn_, fs_))| {
                                rn.as_ref() == fn_.as_str() && self.shape_matches_sort(*rs, fs_)
                            })
                    })
                }),
                _ => false,
            },
            Shape::Fun { keys, range, .. } | Shape::Map { keys, range } => match sort {
                Sort::Function { dom, range: r } => {
                    keys.iter()
                        .all(|k| super::sorts::join(&super::sorts::of_value(k), dom) == **dom)
                        && self.shape_matches_sort(*range, r)
                }
                _ => false,
            },
        }
    }

    /// A temporary of `sort` some statement will give values of `shape`
    pub(super) fn temp(&mut self, sort: Sort, shape: ProvenShape) -> TempId {
        let t = self.b.fresh_temp(sort);
        self.holds(t, shape);
        t
    }

    /// The shape of a function with a value of the shape `elem` at each of `keys`
    pub(super) fn entries_shape(&mut self, keys: &EntryKeys, elem: ProvenShape) -> ProvenShape {
        let each = vec![elem; keys.count()];
        match keys {
            EntryKeys::Positions(_) => self.shapes.add(Shape::Tuple(each.into())),
            EntryKeys::Listed(keys) => self.shapes.function(keys.clone(), each),
        }
    }

    /// The shape of the members a loop over `domain` visits
    pub(super) fn member_shape(&mut self, domain: &Domain) -> ProvenShape {
        match domain {
            Domain::Set(set) => {
                let set = self.shape(set);
                self.shapes.elem(set)
            }
            Domain::Interval { lo, hi } => {
                let (lo, hi) = (self.shape(lo), self.shape(hi));
                let set = self.shapes.builtin(BuiltinId::Range, &[lo, hi]);
                self.shapes.elem(set)
            }
        }
    }

    /// The most members a set of `shape` has
    pub(super) fn capacity(&mut self, shape: ProvenShape) -> Option<u32> {
        self.shapes.most(shape)
    }

    /// The most members the set `v` has
    pub(super) fn most(&mut self, v: &CoreVal) -> Option<u32> {
        if let CoreVal::Static(set) = v
            && let Node::Set(xs) = set.node()
        {
            return u32::try_from(xs.len()).ok();
        }
        let shape = self.shape(v);
        self.capacity(shape)
    }

    /// Whether the set `v` has one member at most, which TLC can walk in one order only
    pub(super) fn one_at_most(&mut self, v: &CoreVal) -> bool {
        self.most(v).is_some_and(|n| n <= 1)
    }

    /// The integers `v` may be
    pub(super) fn range_of(&mut self, v: &CoreVal) -> Span {
        let shape = self.shape(v);
        self.shapes.span(shape).unwrap_or(Span::OPEN)
    }

    /// What comparing any value of `a` with any value of `b` gives
    pub(super) fn compares(&mut self, a: &CoreVal, b: &CoreVal) -> Compared {
        let (a, b) = (self.shape(a), self.shape(b));
        compared(&self.shapes, a, b)
    }

    /// The tree, for operations on the values compared now
    pub(super) fn told(&self) -> Told<'_, Tree> {
        Told::new(self.tree, self.functions)
    }

    /// The value of `v` in the state the walk starts from, in `mode`
    pub(super) fn read_state(&mut self, v: VarId, st: &St<'_>) -> CoreVal {
        let sort = self.var_sort(v);
        let value = self.bind(CoreExpr::ReadVar(v), sort);
        if let CoreVal::Dynamic(t, _) = value
            && self.reads_fingerprinted(st)
            && self.fingerprinted.insert(t)
            && let Some(log) = &mut self.changes
        {
            log.fingerprinted.push(t);
        }
        value
    }

    /// Whether `v` is and holds no set TLC fails to sort
    pub(super) fn always_sorted(&mut self, v: &CoreVal) -> bool {
        let sort = sorts::of(v);
        if comparable(&sort, &sort, self.types) {
            return true;
        }
        if matches!(v, CoreVal::Dynamic(t, _) if self.fingerprinted.contains(t)) {
            return true;
        }
        let v = self.shape(v);
        always_sorts(&self.shapes, v)
    }

    /// Sorts every set in `v` as TLC does, raising its error for one it cannot
    pub(super) fn sort_whole(&mut self, v: &CoreVal) -> super::R<()> {
        if self.always_sorted(v) {
            return Ok(());
        }
        let shape = self.shape(v);
        if never_sorts(&self.shapes, shape) {
            let why = "a set of members TLC cannot compare".into();
            return self.fail(FaultCause::EvalError, why, None);
        }
        self.whole_eq([v.clone(), v.clone()], None).map(drop)
    }

    /// Whether `v` is a set, of whatever members
    pub(super) fn always_a_set(&mut self, v: &CoreVal) -> bool {
        let set = |v: &CanonValue| matches!(v.node(), Node::Set(_) | Node::Unsorted(_));
        if matches!(sorts::of(v), Sort::Set(_)) {
            return true;
        }
        let v = self.shape(v);
        match self.shapes.get(v) {
            Shape::Bottom | Shape::Set { .. } => true,
            Shape::Value(v) => set(v),
            Shape::Atoms(vs) => vs.iter().all(set),
            Shape::Int(_)
            | Shape::Seq { .. }
            | Shape::Tuple(_)
            | Shape::Records(_)
            | Shape::Fun { .. }
            | Shape::Map { .. }
            | Shape::Dynamic => false,
        }
    }

    /// TLC's equality of two values, one of them held whole
    pub(super) fn whole_eq(
        &mut self,
        xs: [CoreVal; 2],
        id: Option<warpspec_sema::hir::ExprId>,
    ) -> super::R<CoreVal> {
        if let [CoreVal::Static(a), CoreVal::Static(b)] = &xs {
            let equal = self.op(canon::eq(&self.told(), a, b), id)?;
            return Ok(self.bool(equal));
        }
        let reflexive = xs.iter().any(|x| self.always_sorted(x));
        self.on_arena(ArenaOp::Eq { reflexive }, xs, id)
    }

    /// Whether two temporaries are equal exactly where their registers are: they have one form,
    /// and TLC fails to compare no two values they may hold
    pub(super) fn same_register(&mut self, a: &CoreVal, b: &CoreVal) -> bool {
        let (CoreVal::Dynamic(_, x), CoreVal::Dynamic(_, y)) = (a, b) else {
            return false;
        };
        if x != y {
            return false;
        }
        let (a, b) = (self.shape(a), self.shape(b));
        always_compares(&self.shapes, a, b)
    }

    /// Whether every value `x` may take is in `set`, or none is
    pub(super) fn contains_all(&mut self, x: &CoreVal, set: &CoreVal) -> Option<bool> {
        let x = self.shape(x);
        if let CoreVal::Static(set) = set {
            return all_in(&self.shapes, x, set);
        }
        let set = self.shape(set);
        self.apart(x, set).then_some(false)
    }

    /// Whether `x` is an integer outside the range of every member the set `set` may have
    fn apart(&mut self, x: ProvenShape, set: ProvenShape) -> bool {
        let elem = self.shapes.elem(set);
        let (x, elem) = (self.shapes.span(x), self.shapes.span(elem));
        x.zip(elem).is_some_and(|(x, elem)| x.meet(elem).is_none())
    }

    /// Whether no value `f` may take has a key `k` may be, which needs no run to build the
    /// domain it would test
    pub(super) fn never_applies(&mut self, f: &CoreVal, k: &CoreVal) -> bool {
        let (f, k) = (self.shape(f), self.shape(k));
        let keys = self.shapes.builtin(BuiltinId::Domain, &[f]);
        // what is always empty has entries of no value
        self.shapes.apply(f, k) == ProvenShapes::BOTTOM || self.apart(k, keys)
    }

    /// Whether every member the set `a` may have is in the known set `b`
    pub(super) fn within(&mut self, a: &CoreVal, b: &CoreVal) -> bool {
        let CoreVal::Static(b) = b else {
            return false;
        };
        let a = self.shape(a);
        let elem = self.shapes.elem(a);
        all_in(&self.shapes, elem, b) == Some(true)
    }

    /// How deep the definition `plan` belongs to may call itself where its shrinking argument
    /// is `v`, none where no stored form bounds that
    pub(super) fn levels(&mut self, plan: RecursionPlan, v: &CoreVal) -> Option<u32> {
        use crate::pipeline::analysis::Shrink;
        let (_, by) = plan.measure()?;
        let shape = self.shape(v);
        match by {
            Shrink::Set => self.capacity(shape),
            Shrink::Sequence => self.shapes.run(shape).1,
            // a definition stops where its count reaches 0 or some smaller literal
            Shrink::Integer => {
                let hi = self.shapes.span(shape)?.hi?;
                u32::try_from(hi.max(0).checked_add(2)?).ok()
            }
        }
    }

    /// The shape of what the arena computes, which follows its operands' as a register's does
    fn arena_shape(&mut self, op: ArenaOp, args: &[CoreVal]) -> ProvenShape {
        use BuiltinId as B;
        let xs: Vec<ProvenShape> = args.iter().map(|x| self.shape(x)).collect();
        let b = match op {
            ArenaOp::Eq { .. }
            | ArenaOp::In
            | ArenaOp::SubsetEq
            | ArenaOp::IsInjective
            | ArenaOp::IsEmptySet
            | ArenaOp::IsSet
            | ArenaOp::InNatSeq
            | ArenaOp::ProductArity(_)
            | ArenaOp::RecordKey
            | ArenaOp::IsABag => {
                return self.shapes.booleans();
            }
            ArenaOp::First => return self.shapes.elem(xs[0]),
            ArenaOp::Apply => return self.shapes.apply(xs[0], xs[1]),
            ArenaOp::Except => return self.shapes.updated(xs[0], xs[1], xs[2]),
            ArenaOp::Single | ArenaOp::Merge => return ProvenShapes::DYNAMIC,
            ArenaOp::Combine(SetOp::Union) => B::Union,
            ArenaOp::Combine(SetOp::Intersect) => B::Intersect,
            ArenaOp::Combine(SetOp::Difference) => B::SetMinus,
            ArenaOp::Interval => B::Range,
            ArenaOp::Flatten => B::BigUnion,
            ArenaOp::Power => B::Subset,
            ArenaOp::SetSize | ArenaOp::Card => B::Cardinality,
            ArenaOp::Domain | ArenaOp::ModuleDomain => B::Domain,
            ArenaOp::TupleLen | ArenaOp::Len => B::Len,
            ArenaOp::Head => B::Head,
            ArenaOp::Tail => B::Tail,
            ArenaOp::Append => B::Append,
            ArenaOp::Concat => B::Concat,
            ArenaOp::SubSeq => B::SubSeq,
        };
        self.shapes.builtin(b, &xs)
    }

    fn computed_shape(&mut self, expr: &CoreExpr, sort: &Sort) -> ProvenShape {
        use BuiltinId as B;
        match expr {
            CoreExpr::Val(v) => self.shape(v),
            CoreExpr::ReadVar(v) | CoreExpr::ReadPrime(v) => self.var_shape(*v),
            CoreExpr::Unary(op, v) => {
                let b = match op {
                    CoreUnOp::Not => return self.shapes.booleans(),
                    CoreUnOp::Neg => B::Neg,
                    CoreUnOp::BitNot => {
                        let x = self.shape(v);
                        return self.shapes.bitwise(BitCall::Not(&x));
                    }
                    CoreUnOp::Card => B::Cardinality,
                    CoreUnOp::Domain => B::Domain,
                    CoreUnOp::Len => B::Len,
                    CoreUnOp::Head => B::Head,
                    CoreUnOp::Tail => B::Tail,
                };
                let v = self.shape(v);
                self.shapes.builtin(b, &[v])
            }
            CoreExpr::Binary(op, x, y) => {
                let b = match op {
                    CoreBinOp::Lt | CoreBinOp::Le | CoreBinOp::Gt | CoreBinOp::Ge => {
                        return self.ordered_shape(*op, x, y);
                    }
                    CoreBinOp::Eq
                    | CoreBinOp::Ne
                    | CoreBinOp::In
                    | CoreBinOp::SubsetEq
                    | CoreBinOp::And
                    | CoreBinOp::Or => return self.shapes.booleans(),
                    CoreBinOp::Add => B::Plus,
                    CoreBinOp::Sub => B::Minus,
                    CoreBinOp::Mul => B::Times,
                    CoreBinOp::Bit(op) => {
                        let (x, y) = (self.shape(x), self.shape(y));
                        return self.shapes.bitwise(BitCall::Binary(*op, &x, &y));
                    }
                    CoreBinOp::Div => B::Div,
                    CoreBinOp::Mod => B::Mod,
                    CoreBinOp::Pow => B::Pow,
                    CoreBinOp::Range => B::Range,
                    CoreBinOp::Append => B::Append,
                    CoreBinOp::Concat => B::Concat,
                    CoreBinOp::Apply => {
                        let (f, k) = (self.shape(x), self.shape(y));
                        return self.shapes.apply(f, k);
                    }
                };
                let xs = [self.shape(x), self.shape(y)];
                self.shapes.builtin(b, &xs)
            }
            CoreExpr::Select {
                then_val, else_val, ..
            } => {
                let (x, y) = (self.shape(then_val), self.shape(else_val));
                self.shapes.join(x, y)
            }
            CoreExpr::Set(set) => self.set_shape(&set.source),
            CoreExpr::First(set) => {
                let set = self.shape(set);
                self.shapes.elem(set)
            }
            CoreExpr::MakeSeq(xs) => {
                let xs = xs.iter().map(|x| self.shape(x)).collect();
                self.shapes.add(Shape::Tuple(xs))
            }
            CoreExpr::MakeRecord(fs) => {
                let fs = fs.iter().map(|(n, x)| (n.as_str().into(), self.shape(x)));
                let fs = fs.collect();
                self.shapes.record(fs)
            }
            CoreExpr::Except { base, key, value } => {
                let (f, k, v) = (self.shape(base), self.shape(key), self.shape(value));
                self.shapes.updated(f, k, v)
            }
            CoreExpr::Insert { base, key, value } => {
                let (f, v) = (self.shape(base), self.shape(value));
                self.inserted(f, std::slice::from_ref(key), v)
            }
            CoreExpr::Put {
                base,
                value,
                domain,
                ..
            } => {
                let (f, v) = (self.shape(base), self.shape(value));
                let shape = self.inserted(f, &domain.listed, v);
                // the loop may give it some of them alone
                let Shape::Fun { keys, range, .. } = self.shapes.get(shape) else {
                    return shape;
                };
                let (keys, range) = (keys.to_vec(), *range);
                self.shapes.map(keys, range)
            }
            CoreExpr::Convert { value, .. } => match self.shape(value) {
                ProvenShapes::DYNAMIC => self.sorted(sort),
                shape if self.shape_matches_sort(shape, sort) => shape,
                _ => self.sorted(sort),
            },
            CoreExpr::Arena { op, args, .. } => self.arena_shape(*op, args),
        }
    }

    /// The outcomes of the integer comparison `x op y`, one where the operands' stored forms
    /// already decide it
    fn ordered_shape(&mut self, op: CoreBinOp, x: &CoreVal, y: &CoreVal) -> ProvenShape {
        let (x, y) = (self.shape(x), self.shape(y));
        let (Some(x), Some(y)) = (self.shapes.span(x), self.shapes.span(y)) else {
            return self.shapes.booleans();
        };
        let below = |a: Option<i64>, b: Option<i64>| a.zip(b).is_some_and(|(a, b)| a < b);
        let up_to = |a: Option<i64>, b: Option<i64>| a.zip(b).is_some_and(|(a, b)| a <= b);
        let (holds, fails) = match op {
            CoreBinOp::Lt => (below(x.hi, y.lo), up_to(y.hi, x.lo)),
            CoreBinOp::Le => (up_to(x.hi, y.lo), below(y.hi, x.lo)),
            CoreBinOp::Gt => (below(y.hi, x.lo), up_to(x.hi, y.lo)),
            CoreBinOp::Ge => (up_to(y.hi, x.lo), below(x.hi, y.lo)),
            _ => return self.shapes.booleans(),
        };
        match (holds, fails) {
            (true, _) | (_, true) => self.shapes.value(self.tree.bool(holds)),
            (false, false) => self.shapes.booleans(),
        }
    }

    /// The functions of `f` with `key` added, which `f` is known not to hold
    fn inserted(&mut self, f: ProvenShape, given: &[CanonValue], v: ProvenShape) -> ProvenShape {
        let f = self.shapes.open(f);
        let (mut keys, range) = match self.shapes.get(f) {
            Shape::Fun { keys, range, .. } => (keys.to_vec(), *range),
            Shape::Map { keys, range } => {
                let (keys, range) = (keys.to_vec(), *range);
                let range = self.shapes.join(range, v);
                return self.shapes.map(joined(keys, given), range);
            }
            Shape::Seq { len: Some(0), .. } => (Vec::new(), ProvenShapes::BOTTOM),
            _ => return ProvenShapes::DYNAMIC,
        };
        keys.extend_from_slice(given);
        let Some(keys) = self.shapes.sorted(keys) else {
            return ProvenShapes::DYNAMIC;
        };
        let range = self.shapes.join(range, v);
        self.shapes.add(Shape::Fun {
            keys: keys.into(),
            range,
            own: None,
        })
    }

    pub(super) fn set_shape(&mut self, source: &SetSource) -> ProvenShape {
        use BuiltinId as B;
        match source {
            SetSource::Listed(xs) => {
                let ids: Vec<ProvenShape> = xs.iter().map(|x| self.shape(x)).collect();
                let elem = self.shapes.join_all(ids);
                self.shapes.set(elem, u32::try_from(xs.len()).ok())
            }
            SetSource::Power(x) => {
                let x = self.shape(x);
                self.shapes.builtin(B::Subset, &[x])
            }
            SetSource::Flatten(x) => {
                let x = self.shape(x);
                self.shapes.builtin(B::BigUnion, &[x])
            }
            SetSource::Image { base, graph } => {
                let images: HashSet<&CanonValue> = graph.iter().map(|(_, y)| y).collect();
                let distinct = u32::try_from(images.len()).ok();
                let ids: Vec<ProvenShape> = (images.into_iter())
                    .map(|y| self.shapes.value(y.clone()))
                    .collect();
                let elem = self.shapes.join_all(ids);
                let most = self.most(base).into_iter().chain(distinct).min();
                self.shapes.set(elem, most)
            }
            SetSource::Combine(op, x, y) => {
                let xs = [self.shape(x), self.shape(y)];
                let op = match op {
                    SetOp::Union => B::Union,
                    SetOp::Intersect => B::Intersect,
                    SetOp::Difference => B::SetMinus,
                };
                self.shapes.builtin(op, &xs)
            }
            SetSource::Comprehension { kind, plan, body } => {
                let contexts = plan.bounds.iter().try_fold(1u32, |n, b| {
                    let most = match &b.domain {
                        Domain::Set(set) => self.most(set)?,
                        Domain::Interval { .. } => return None,
                    };
                    n.checked_mul(most)
                });
                let elem = match (kind, &body.end) {
                    (Collect::Filter, _) => match plan.bounds.as_slice() {
                        [b] => self.member_shape(&b.domain),
                        _ => ProvenShapes::DYNAMIC,
                    },
                    (Collect::Map, End::Yield(v)) => self.shape(v),
                    (Collect::Map, End::If { .. } | End::Raise(_)) => ProvenShapes::DYNAMIC,
                };
                self.shapes.set(elem, contexts)
            }
        }
    }

    /// The shape of the values the layout stores for `v`
    pub(super) fn var_shape(&self, v: VarId) -> ProvenShape {
        self.vars
            .get(v.index())
            .copied()
            .unwrap_or(ProvenShapes::DYNAMIC)
    }
}

/// The most compound members a set may have that is held as a mask though no layout lists them
const MASKED: usize = 64;

fn is_scalar(sort: &Sort) -> bool {
    match sort {
        Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model => true,
        Sort::Bottom
        | Sort::Set(_)
        | Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. }
        | Sort::Dynamic => false,
    }
}

/// Whether `expr` may raise, trap, or run side effects at run time without a preceding
/// `Stmt::Check` having already proved it succeeds
fn may_fail_or_run(expr: &CoreExpr) -> bool {
    match expr {
        CoreExpr::Arena { .. } | CoreExpr::Convert { .. } | CoreExpr::Put { .. } => true,
        CoreExpr::Set(set) => match set.source {
            SetSource::Comprehension { .. }
            | SetSource::Power(_)
            | SetSource::Flatten(_)
            | SetSource::Combine(..)
            | SetSource::Image { .. }
            | SetSource::Listed(_) => true,
        },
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
        | CoreExpr::Insert { .. } => false,
    }
}
