//! The room each collection sort needs, grown to a fixed point over what the program writes
//! where. A room lost here stops a run at a capacity trap, never with a wrong value

use std::collections::BTreeMap;

use warpspec_value::canon::{CanonValue, Node};

use super::bounds::ValInfo;
use super::collect::held_parts;
use super::sequence::ElemBounds;
use crate::pipeline::core_ir::{CoreVal, SLOTS, Sort};
use crate::pipeline::schema::{Stored, StoredForm};
use crate::pipeline::specialize::sorts;

/// All values of one sort share a register form. Layouts, constants and
/// producers contribute lower bounds that can only grow along coercions.
#[derive(Default)]
struct Capacities {
    caps: Vec<(Sort, u32)>,
    flows: Vec<(Sort, Sort)>,
}

impl Capacities {
    pub(super) fn get(&self, sort: &Sort) -> u32 {
        self.caps
            .iter()
            .find(|(s, _)| s == sort)
            .map_or(0, |(_, n)| *n)
    }

    pub(super) fn reserve(&mut self, sort: &Sort, cap: u32) {
        if cap == 0 {
            return;
        }
        match self.caps.iter_mut().find(|(s, _)| s == sort) {
            Some((_, n)) => *n = (*n).max(cap),
            None => self.caps.push((sort.clone(), cap)),
        }
    }

    pub(super) fn edge(&mut self, from: &Sort, to: &Sort) {
        if !self.flows.iter().any(|(x, y)| x == from && y == to) {
            self.flows.push((from.clone(), to.clone()));
        }
    }

    pub(super) fn propagate(&mut self, mut widen: impl FnMut(&Sort, &Sort) -> bool) {
        let flows = std::mem::take(&mut self.flows);
        loop {
            let mut changed = false;
            for (from, to) in &flows {
                let cap = self.get(from);
                if cap > self.get(to) {
                    self.reserve(to, cap);
                    changed = true;
                }
                changed |= widen(from, to);
            }
            if !changed {
                break;
            }
        }
    }
}

#[derive(Default)]
struct ElementBounds(Vec<(Sort, ElemBounds)>);

impl ElementBounds {
    pub(super) fn bounds(&self, sort: &Sort) -> Option<&ElemBounds> {
        self.0.iter().find(|(s, _)| s == sort).map(|(_, b)| b)
    }

    pub(super) fn record_bounds(&mut self, sort: &Sort, bounds: ElemBounds) -> bool {
        if matches!(sort, Sort::Seq(e) if **e == Sort::Bottom) {
            return false;
        }
        match self.0.iter_mut().find(|(s, _)| s == sort) {
            Some((_, existing)) => existing.union(&bounds),
            None => {
                self.0.push((sort.clone(), bounds));
                true
            }
        }
    }
}

/// Most coercions transfer both kinds of capacity. A projection may only
/// contribute sequence bounds, and Tail drops the first sequence element
/// while retaining the set capacities of the full source.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Transfer {
    Both,
    Sets,
    Sequences,
}

#[derive(Default)]
pub(super) struct Rooms {
    sets: Capacities,
    seqs: Capacities,
    /// The most keys one function of a sort has
    funs: Capacities,
    elements: ElementBounds,
}

impl Rooms {
    pub(super) fn reserve_set(&mut self, sort: &Sort, cap: u32) {
        self.sets.reserve(sort, cap);
    }

    pub(super) fn reserve_seq(&mut self, sort: &Sort, cap: u32) {
        self.seqs.reserve(sort, cap);
    }

    /// One function of `sort` may have `keys` keys
    pub(super) fn reserve_fun(&mut self, sort: &Sort, keys: usize) {
        self.funs
            .reserve(sort, u32::try_from(keys).unwrap_or(u32::MAX));
    }

    /// A function of each sort in `sort` may have every key of its sort
    pub(super) fn every_key(&mut self, sort: &Sort) {
        if let Sort::Function { .. } = sort {
            self.funs.reserve(sort, u32::MAX);
        }
        sorts::each_part(sort, &mut |part| self.every_key(part));
    }

    /// The most keys a function of `sort` has, out of the `keys` its sort has. One with a slot
    /// for each key may have them all, and so may one no producer names
    pub(super) fn fun_cap(&self, sort: &Sort, keys: usize) -> u32 {
        let all = u32::try_from(keys).unwrap_or(u32::MAX);
        match self.funs.get(sort) {
            _ if keys <= SLOTS => all,
            0 => all,
            n => n.min(all),
        }
    }

    pub(super) fn propagate_functions(&mut self) {
        self.funs.propagate(|_, _| false);
    }

    pub(super) fn seq_cap(&self, sort: &Sort) -> u32 {
        self.seqs.get(sort)
    }

    pub(super) fn set_cap(&self, sort: &Sort) -> u32 {
        self.sets.get(sort)
    }

    /// What the elements of the sequences of `sort` are known to be
    pub(super) fn bounds(&self, sort: &Sort) -> Option<&ElemBounds> {
        self.elements.bounds(sort)
    }

    /// Every sequence sort with room or element bounds of its own
    pub(super) fn sequences(&self) -> impl Iterator<Item = &Sort> {
        let sized = self.seqs.caps.iter().map(|(s, _)| s);
        sized.chain(self.elements.0.iter().map(|(s, _)| s))
    }

    pub(super) fn propagate_sets(&mut self) {
        self.sets.propagate(|_, _| false);
    }

    pub(super) fn propagate_sequences(&mut self) {
        self.seqs.propagate(|from, to| {
            self.elements
                .bounds(from)
                .cloned()
                .is_some_and(|b| self.elements.record_bounds(to, b))
        });
    }

    pub(super) fn widen_elem_const(&mut self, sort: &Sort, c: &CanonValue) {
        if let Sort::Seq(elem) = sort {
            let info = ValInfo::from_const_as(elem, c);
            if info != ValInfo::Bottom {
                self.elements
                    .record_bounds(sort, ElemBounds::from_val_info(elem, &info));
            }
        }
    }

    pub(super) fn widen_from_info(&mut self, sort: &Sort, info: &ValInfo) {
        if *info == ValInfo::Bottom {
            return;
        }
        match (sort, info) {
            (Sort::Seq(elem), ValInfo::Seq { elem: ve, .. }) => {
                if **ve != ValInfo::Bottom {
                    self.elements
                        .record_bounds(sort, ElemBounds::from_val_info(elem, ve));
                    self.widen_from_info(elem, ve);
                }
            }
            (Sort::Seq(elem), ValInfo::Tuple(xs)) => {
                for x in xs {
                    if *x != ValInfo::Bottom {
                        self.elements
                            .record_bounds(sort, ElemBounds::from_val_info(elem, x));
                        self.widen_from_info(elem, x);
                    }
                }
            }
            (Sort::Seq(elem), ValInfo::Fun(vr)) => {
                if **vr != ValInfo::Bottom {
                    self.elements
                        .record_bounds(sort, ElemBounds::from_val_info(elem, vr));
                    self.widen_from_info(elem, vr);
                }
            }
            (Sort::Seq(elem), _) => {
                self.elements
                    .record_bounds(sort, ElemBounds::from_val_info(elem, &ValInfo::Unknown));
                self.widen_from_info(elem, &ValInfo::Unknown);
            }
            (Sort::Tuple(ss), ValInfo::Tuple(vs)) if ss.len() == vs.len() => {
                ss.iter()
                    .zip(vs)
                    .for_each(|(s, v)| self.widen_from_info(s, v));
            }
            (Sort::Tuple(ss), ValInfo::Fun(vr)) => {
                ss.iter().for_each(|s| self.widen_from_info(s, vr));
            }
            (Sort::Tuple(ss), ValInfo::Seq { elem, .. }) => {
                ss.iter().for_each(|s| self.widen_from_info(s, elem));
            }
            (Sort::Record(fs), ValInfo::Record(vs)) => {
                for (name, s) in fs {
                    let v = vs.get(name).unwrap_or(&ValInfo::Unknown);
                    self.widen_from_info(s, v);
                }
            }
            (Sort::Variants(rows), ValInfo::Record(vs)) => {
                if let Some(fs) = rows
                    .iter()
                    .find(|fs| fs.len() == vs.len() && fs.keys().all(|k| vs.contains_key(k)))
                {
                    for (name, s) in fs {
                        if let Some(v) = vs.get(name) {
                            self.widen_from_info(s, v);
                        }
                    }
                } else {
                    for fs in rows {
                        fs.values()
                            .for_each(|s| self.widen_from_info(s, &ValInfo::Unknown));
                    }
                }
            }
            (Sort::Set(elem), ValInfo::Set(ve)) => self.widen_from_info(elem, ve),
            (Sort::Function { range, .. }, ValInfo::Fun(vr)) => self.widen_from_info(range, vr),
            (Sort::Function { range, .. }, ValInfo::Tuple(vs)) => {
                vs.iter().for_each(|v| self.widen_from_info(range, v));
            }
            (Sort::Function { range, .. }, ValInfo::Seq { elem, .. }) => {
                self.widen_from_info(range, elem);
            }
            (Sort::Function { range, .. }, ValInfo::Record(vs)) => {
                vs.values().for_each(|v| self.widen_from_info(range, v));
            }
            (Sort::Tuple(ss), _) => {
                ss.iter()
                    .for_each(|s| self.widen_from_info(s, &ValInfo::Unknown));
            }
            (Sort::Record(fs), _) => {
                fs.values()
                    .for_each(|s| self.widen_from_info(s, &ValInfo::Unknown));
            }
            (Sort::Variants(rows), _) => {
                for fs in rows {
                    fs.values()
                        .for_each(|s| self.widen_from_info(s, &ValInfo::Unknown));
                }
            }
            (Sort::Set(elem), _) => self.widen_from_info(elem, &ValInfo::Unknown),
            (Sort::Function { range, .. }, _) => self.widen_from_info(range, &ValInfo::Unknown),
            (
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Dynamic,
                _,
            ) => {}
        }
    }

    pub(super) fn flow_tail(&mut self, from: &Sort, to: &Sort) {
        if let (Sort::Tuple(xs), Sort::Seq(te)) = (from, to) {
            self.seqs.reserve(
                to,
                u32::try_from(xs.len().saturating_sub(1)).unwrap_or(u32::MAX),
            );
            if let Some((first, rest)) = xs.split_first() {
                self.transfer(first, te, Transfer::Sets);
                rest.iter().for_each(|x| self.flow(x, te));
            }
        } else {
            self.flow(from, to);
        }
    }

    pub(super) fn flow(&mut self, from: &Sort, to: &Sort) {
        self.transfer(from, to, Transfer::Both);
    }

    pub(super) fn transfer(&mut self, from: &Sort, to: &Sort, kind: Transfer) {
        if from == to || matches!(from, Sort::Bottom) || matches!(to, Sort::Dynamic) {
            return;
        }
        match (from, to) {
            (Sort::Seq(fe), Sort::Seq(te)) => {
                if kind != Transfer::Sets {
                    self.seqs.edge(from, to);
                }
                self.transfer(fe, te, kind);
            }
            (Sort::Set(fe), Sort::Set(te)) => {
                if kind != Transfer::Sequences {
                    self.sets.edge(from, to);
                }
                self.transfer(fe, te, kind);
            }
            (Sort::Tuple(xs), Sort::Seq(te)) => {
                if kind != Transfer::Sets {
                    self.seqs
                        .reserve(to, u32::try_from(xs.len()).unwrap_or(u32::MAX));
                }
                xs.iter().for_each(|x| self.transfer(x, te, kind));
            }
            (Sort::Seq(fe) | Sort::Function { range: fe, .. }, Sort::Tuple(ys)) => {
                ys.iter().for_each(|y| self.transfer(fe, y, kind));
            }
            (Sort::Tuple(xs), Sort::Tuple(ys)) if xs.len() == ys.len() => {
                xs.iter()
                    .zip(ys)
                    .for_each(|(x, y)| self.transfer(x, y, kind));
            }
            (Sort::Record(fs), Sort::Record(gs)) if fs.keys().eq(gs.keys()) => {
                fs.values()
                    .zip(gs.values())
                    .for_each(|(x, y)| self.transfer(x, y, kind));
            }
            (Sort::Record(fs), Sort::Variants(rows)) => {
                self.transfer_row(fs, rows, kind);
            }
            (Sort::Variants(fs), Sort::Variants(rows)) => {
                for row in fs {
                    self.transfer_row(row, rows, kind);
                }
            }
            // a value of no known shape may be any function of the sort it is read at
            (Sort::Dynamic, _) => self.every_key(to),
            (Sort::Tuple(xs), Sort::Function { range, .. }) => {
                self.reserve_fun(to, xs.len());
                xs.iter().for_each(|x| self.transfer(x, range, kind));
            }
            (Sort::Record(fs), Sort::Function { range, .. }) => {
                self.reserve_fun(to, fs.len());
                fs.values().for_each(|x| self.transfer(x, range, kind));
            }
            (
                Sort::Function { range: fr, .. },
                Sort::Function { range: tr, .. } | Sort::Seq(tr),
            ) => {
                if let Sort::Function { .. } = to {
                    self.funs.edge(from, to);
                }
                self.transfer(fr, tr, kind);
            }
            _ => {}
        }
    }

    fn transfer_row(
        &mut self,
        row: &BTreeMap<String, Sort>,
        rows: &[BTreeMap<String, Sort>],
        kind: Transfer,
    ) {
        if let Some(target) = rows.iter().find(|r| r.keys().eq(row.keys())) {
            for (x, y) in row.values().zip(target.values()) {
                self.transfer(x, y, kind);
            }
        }
    }

    pub(super) fn coerce(&mut self, v: &CoreVal, target: &Sort) {
        self.flow(&sorts::of(v), target);
        if let CoreVal::Static(c) = v {
            self.constant_as(target, c, Transfer::Sequences);
        }
    }

    pub(super) fn constant(&mut self, c: &CanonValue) {
        self.constant_as(&sorts::of_value(c), c, Transfer::Both);
    }

    pub(super) fn constant_as(&mut self, sort: &Sort, c: &CanonValue, kind: Transfer) {
        held_parts(sort, c, &mut |sort, v| match (sort, v.node()) {
            (Sort::Function { .. }, Node::Fun(graph)) => self.reserve_fun(sort, graph.len()),
            (Sort::Function { .. }, Node::Seq(xs)) => self.reserve_fun(sort, xs.len()),
            (Sort::Function { .. }, Node::Rec(fs)) => self.reserve_fun(sort, fs.len()),
            (Sort::Seq(_), Node::Seq(xs)) if kind != Transfer::Sets => {
                self.seqs
                    .reserve(sort, u32::try_from(xs.len()).unwrap_or(u32::MAX));
                xs.iter().for_each(|x| self.widen_elem_const(sort, x));
            }
            (Sort::Set(_), Node::Set(xs)) if kind != Transfer::Sequences => {
                self.sets
                    .reserve(sort, u32::try_from(xs.len()).unwrap_or(u32::MAX));
            }
            _ => {}
        });
    }

    /// Room for everything the layout stores in `slot`, at the sort of its place, which
    /// [`super::super::state::Field::loaded`] requires of the register
    pub(super) fn layout(&mut self, slot: &Stored<'_>) {
        slot.each_part(&mut |part| {
            // a stored function has a place for each key, which its register follows
            self.every_key(part.sort());
            let (place, values) = part.listed();
            for v in values {
                self.constant_as(place, v, Transfer::Both);
            }
            match part.form() {
                StoredForm::Bits { universe, .. } => {
                    let members = u32::try_from(universe.len()).unwrap_or(u32::MAX);
                    self.sets.reserve(part.sort(), members);
                }
                StoredForm::Members { cap, .. } => self.sets.reserve(part.sort(), *cap),
                StoredForm::Seq { max_len, elem } => {
                    self.seqs.reserve(part.sort(), *max_len);
                    if *max_len > 0 {
                        self.elements
                            .record_bounds(part.sort(), ElemBounds::from_stored(elem));
                    }
                }
                StoredForm::Empty
                | StoredForm::Handle
                | StoredForm::Bool
                | StoredForm::Int { .. }
                | StoredForm::Listed(_)
                | StoredForm::Tuple(_)
                | StoredForm::Record(_)
                | StoredForm::Function { .. } => {}
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::types::{SeqLength, Slots, VarRepr, Width};
    use std::collections::BTreeMap;
    use warpspec_value::canon::{NameTable, Tree};

    #[test]
    fn set_rooms_propagates_across_converted_target_sorts() {
        let rec_a = BTreeMap::from([("a".to_owned(), Sort::Int)]);
        let rec_b = BTreeMap::from([("b".to_owned(), Sort::Int)]);
        let set_a = Sort::Set(Box::new(Sort::Record(rec_a.clone())));
        let set_b = Sort::Set(Box::new(Sort::Record(rec_b.clone())));
        let set_variants = Sort::Set(Box::new(Sort::Variants(vec![rec_a, rec_b])));
        let set_pair = Sort::Set(Box::new(Sort::Tuple(vec![Sort::Int, Sort::Int])));
        let set_seq = Sort::Set(Box::new(Sort::Seq(Box::new(Sort::Int))));
        let set_dyn = Sort::Set(Box::new(Sort::Dynamic));
        let unrelated = Sort::Set(Box::new(Sort::Str));

        let mut rooms = Rooms::default();
        rooms.sets.reserve(&set_a, 5);
        rooms.sets.reserve(&set_b, 2);
        rooms.sets.reserve(&set_pair, 7);

        // direct IF / set-combine conversion from record set to variant-record set
        rooms.flow(&set_a, &set_variants);
        rooms.flow(&set_b, &set_variants);
        // chained conversion from tuple set -> seq set -> dynamic set
        rooms.flow(&set_pair, &set_seq);
        rooms.flow(&set_seq, &set_dyn);
        // nested conversion inside a tuple
        let nested_src = Sort::Tuple(vec![set_a.clone(), Sort::Int]);
        let nested_dst = Sort::Tuple(vec![set_dyn.clone(), Sort::Int]);
        rooms.flow(&nested_src, &nested_dst);

        rooms.sets.propagate(|_, _| false);

        assert_eq!(rooms.sets.get(&set_variants), 5);
        assert_eq!(rooms.sets.get(&set_seq), 7);
        assert_eq!(rooms.sets.get(&set_dyn), 7);
        assert_eq!(rooms.sets.get(&unrelated), 0);
    }

    #[test]
    fn layout_rooms_follow_the_joined_sort_of_a_listed_value() {
        use crate::pipeline::types::Width;

        let tree = Tree::new(NameTable::new(["a", "b"]));
        let record = |name: &str, n: i32| {
            let name = tree.names().get(name).expect("a ranked name");
            tree.record(vec![(name, tree.int(n))]).expect("a record")
        };
        let seq = |xs: Vec<CanonValue>| tree.seq(xs).expect("a sequence");
        let set = |xs: Vec<CanonValue>| tree.set(xs).expect("a set");
        let layout = |elem: &Sort, universe: Vec<CanonValue>| {
            let sort = Sort::Set(Box::new(elem.clone()));
            let bits = Width::new(universe.len() as u32);
            let repr = VarRepr::BitSet { universe, bits };
            let mut rooms = Rooms::default();
            rooms.layout(&Stored::of(&sort, &repr).expect("bits hold a set"));
            (
                rooms.sets.get(&sort),
                rooms.sets.get(elem),
                rooms.seqs.get(elem),
            )
        };
        let row = |name: &str| BTreeMap::from([(name.to_owned(), Sort::Int)]);
        let joined = Box::new(Sort::Variants(vec![row("a"), row("b")]));

        let seqs = vec![
            seq(vec![record("a", 1)]),
            seq(vec![record("b", 1), record("b", 2)]),
        ];
        assert_eq!(layout(&Sort::Seq(joined.clone()), seqs), (2, 0, 2));

        let sets = vec![
            set(vec![record("a", 1)]),
            set(vec![record("b", 1), record("b", 2), record("b", 3)]),
        ];
        assert_eq!(layout(&Sort::Set(joined), sets), (2, 3, 0));
    }

    #[test]
    fn seq_rooms_keeps_distinct_sequence_sorts_tight() {
        let small = Sort::Seq(Box::new(Sort::Bool));
        let large = Sort::Seq(Box::new(Sort::Int));
        let tuple_src = Sort::Tuple(vec![Sort::Bool, Sort::Bool]);
        let mut rooms = Rooms::default();
        rooms.reserve_seq(&small, 4);
        rooms.reserve_seq(&large, 30);
        rooms.flow(&tuple_src, &small);
        rooms.propagate_sequences();
        assert_eq!(rooms.seqs.get(&small), 4);
        assert_eq!(rooms.seqs.get(&large), 30);
    }

    #[test]
    fn tail_skips_the_first_sequence_bound_but_keeps_nested_set_capacity() {
        let seq = |elem| Sort::Seq(Box::new(elem));
        let set = |elem| Sort::Set(Box::new(elem));
        let first = set(seq(Sort::Int));
        let rest = set(seq(Sort::Bool));
        let joined = set(seq(Sort::Dynamic));
        let mut rooms = Rooms::default();
        rooms.sets.reserve(&first, 7);
        rooms.sets.reserve(&rest, 2);
        rooms.reserve_seq(&seq(Sort::Int), 8);
        rooms.reserve_seq(&seq(Sort::Bool), 3);
        let tail = seq(joined.clone());
        rooms.flow_tail(&Sort::Tuple(vec![first, rest]), &tail);
        rooms.propagate_sequences();
        rooms.sets.propagate(|_, _| false);
        assert_eq!(rooms.seqs.get(&tail), 1);
        assert_eq!(rooms.seqs.get(&seq(Sort::Dynamic)), 3);
        assert_eq!(rooms.sets.get(&joined), 7);
    }

    #[test]
    fn seq_rooms_flow_tail_and_bounds_propagation() {
        let seq_int = Sort::Seq(Box::new(Sort::Int));
        let seq_dyn = Sort::Seq(Box::new(Sort::Dynamic));
        let triple = Sort::Tuple(vec![Sort::Int, Sort::Int, Sort::Int]);
        let mut rooms = Rooms::default();
        rooms.flow_tail(&triple, &seq_int);
        rooms
            .elements
            .record_bounds(&seq_int, ElemBounds::Int { min: 0, max: 2 });
        rooms.flow(&seq_int, &seq_dyn);
        rooms.propagate_sequences();
        assert_eq!(rooms.seqs.get(&seq_int), 2);
        assert_eq!(rooms.seqs.get(&seq_dyn), 2);
        assert_eq!(
            rooms.elements.bounds(&seq_int),
            Some(&ElemBounds::Int { min: 0, max: 2 })
        );
        assert_eq!(
            rooms.elements.bounds(&seq_dyn),
            Some(&ElemBounds::Int { min: 0, max: 2 })
        );

        // An unknown-range integer flowing into Sort::Seq(Int) widens it to Unsupported (unpacked),
        // while Bool/Str stay packable across unknown values.
        rooms.widen_from_info(&seq_int, &ValInfo::Unknown);
        assert_eq!(
            rooms.elements.bounds(&seq_int),
            Some(&ElemBounds::Unsupported)
        );

        let seq_str = Sort::Seq(Box::new(Sort::Str));
        rooms.widen_from_info(&seq_str, &ValInfo::Unknown);
        assert_eq!(
            rooms.elements.bounds(&seq_str),
            Some(&ElemBounds::Atom(None))
        );
    }

    #[test]
    fn layouts_bound_each_sequence_at_the_sort_of_its_place() {
        let ints = |max_len, min, max| VarRepr::Seq {
            len: SeqLength::AtMost(max_len),
            word_bits: Width::new(3),
            elem: Slots::alike(VarRepr::Int {
                min,
                max,
                bits: Width::new(3),
            }),
        };
        let seq_sort = Sort::Seq(Box::new(Sort::Int));
        let pair_sort = Sort::Tuple(vec![seq_sort.clone(), seq_sort.clone()]);
        let pair_repr = VarRepr::Tuple(vec![ints(5, 1, 4), ints(2, 0, 6)]);
        let pair = Stored::of(&pair_sort, &pair_repr).unwrap();

        let mut rooms = Rooms::default();
        rooms.layout(&pair);
        assert_eq!(rooms.seqs.get(&seq_sort), 5);
        assert_eq!(
            rooms.elements.bounds(&seq_sort),
            Some(&ElemBounds::Int { min: 0, max: 6 })
        );

        let of_nothing = Sort::Seq(Box::new(Sort::Bottom));
        let empty_repr = ints(0, 0, 0);
        let empty = ValInfo::from_stored(&Stored::of(&of_nothing, &empty_repr).unwrap());
        let some_repr = ints(4, 0, 6);
        let some = ValInfo::from_stored(&Stored::of(&seq_sort, &some_repr).unwrap());
        assert_eq!(empty.join(&some), some);
        assert_eq!(some.seq_len(), Some(4));
    }
}
