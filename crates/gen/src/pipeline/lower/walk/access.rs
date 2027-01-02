//! Reading and replacing a part of a function, record, tuple or sequence

use crate::pipeline::DeclineRule;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap};

use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal, StagedVal};
use warpspec_lir::ir::Int;
use warpspec_value::canon::{CanonValue, Node};

use super::super::compare::eq;
use super::super::parts::Part;
use super::super::rep::{Keys, Kind, Rep, contiguous, ints};
use super::super::state::Field;
use super::super::stop::{LR, bug, carry};
use super::graph::Graph;
use super::{Ctx, u64v};
use crate::pipeline::core_ir::{Block, CoreVal, End, Stmt, TempId};
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::Sort;

/// A false first test must short-circuit every subsequent statement and yield false
pub(super) fn leading_conjunct(body: &Block) -> Option<(&[Stmt], TempId)> {
    let [_, test, rest @ ..] = body.stmts.as_slice() else {
        return None;
    };
    let Stmt::Let { dst, .. } = test else {
        return None;
    };
    let mut result = *dst;
    for stmt in rest {
        let Stmt::If {
            cond: CoreVal::Dynamic(t, Sort::Bool),
            join,
            els,
            ..
        } = stmt
        else {
            return None;
        };
        if *t != result || !super::super::parts::is_false(els) {
            return None;
        }
        result = *join;
    }
    matches!(&body.end, End::Yield(CoreVal::Dynamic(t, Sort::Bool)) if *t == result)
        .then_some((&body.stmts[..2], *dst))
}

impl<'m> Ctx<'m> {
    /// Whether `x` is one of the keys `keys`, and its position there (0 when not). Only a
    /// search that compared `x` with them answers absence: a value TLC cannot compare with
    /// them is declined
    pub(super) fn key_position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        keys: Keys,
    ) -> LR<(StagedVal, StagedVal)> {
        if !self.u().comparable_key(keys, &sorts::of(x)) {
            return self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "a key of another shape than its function's keys",
            );
        }
        if let CoreVal::Static(c) = x {
            return Ok(match self.u().key_index(keys, c) {
                Some(i) => (StagedVal::bool(true), u64v(i as u64)),
                None => (StagedVal::bool(false), u64v(0)),
            });
        }
        let rep = self.rep_of(x)?;
        let v = self.operand(x, &rep)?;
        self.value_position(b, (&rep, &sorts::of(x)), v, keys)
    }

    /// [`Self::key_position`] of the value `v` of form `rep` and sort `sort`
    pub(super) fn value_position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        (rep, sort): (&Rep, &Sort),
        v: StagedVal,
        keys: Keys,
    ) -> LR<(StagedVal, StagedVal)> {
        if let Some(table) = self.u().key_table(keys) {
            let (found, at) = self.place_form(b, table, rep, sort, v, &Rep::Mask(table))?;
            return Ok((found.unwrap_or_else(|| StagedVal::bool(true)), at));
        }
        if let Keys::Scalar(k) = keys {
            return self.scalar_position(b, rep, v, k);
        }
        if *rep == Rep::Handle {
            return self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "a key held behind a handle",
            );
        }
        let v = b.let_val("key", v)?;
        if let Some(place) = self.product_position(b, rep, &v.get(), self.u().keys(keys))? {
            return Ok(place);
        }
        let found = b.let_val("found", StagedVal::bool(false))?;
        let at = b.let_val("at", u64v(0))?;
        for (j, key) in self.u().keys(keys).iter().enumerate() {
            // a key with no value in the form of `x` is one `x` never holds
            let Some(key) = rep.konst(key, self.u())? else {
                continue;
            };
            let hit = eq(b, rep, &v.get(), &key, self.u())?;
            b.if_then(hit, |b| {
                b.assign_local(&found, StagedVal::bool(true))?;
                b.assign_local(&at, u64v(j as u64))
            })?;
        }
        Ok((found.get(), at.get()))
    }

    /// Whether the scalar `x` of kind `k`, which no set of integers is asked of, is in its
    /// kind's universe, and its position there (0 when not). Only a search that compared `x`
    /// with the universe answers absence: a scalar of another kind, which TLC cannot compare,
    /// is declined
    pub(super) fn position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        k: Kind,
    ) -> LR<(StagedVal, StagedVal)> {
        if let CoreVal::Static(c) = x {
            if Kind::of_value(c) != Some(k) {
                return self.l.no(
                    DeclineRule::IncompatibleRegisterForm,
                    format!("the constant {c} as a key of another kind"),
                );
            }
            return Ok(match self.u().index(c) {
                Some(i) => (StagedVal::bool(true), u64v(i as u64)),
                None => (StagedVal::bool(false), u64v(0)),
            });
        }
        let rep = self.rep_of(x)?;
        let v = self.operand(x, &rep)?;
        self.scalar_position(b, &rep, v, k)
    }

    /// Whether the computed scalar `v` of form `rep` of kind `k` is in its kind's universe, for an integer
    /// one of the keys functions have, and its position there
    fn scalar_position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        v: StagedVal,
        k: Kind,
    ) -> LR<(StagedVal, StagedVal)> {
        match (k, rep) {
            (Kind::Bool, Rep::Bool) => Ok((StagedVal::bool(true), v.cast(Int::U64)?)),
            (Kind::Str | Kind::Model | Kind::Symbol, Rep::Atom(j)) if *j == k => {
                Ok((StagedVal::bool(true), v.cast(Int::U64)?))
            }
            (Kind::Model | Kind::Str, Rep::Atom(Kind::Symbol)) => {
                // a symbol of the other kind is absent even when the names match
                let at = v.cast(Int::U64)?;
                let first_string = u64v(self.u().values(Kind::Model).len() as u64);
                let (found, rank) = if k == Kind::Model {
                    (at.clone().lt(first_string)?, at)
                } else {
                    (
                        at.clone().ge(first_string.clone())?,
                        at.wrapping_sub(first_string)?,
                    )
                };
                Ok((found.clone(), StagedVal::select(found, rank, u64v(0))?))
            }
            (Kind::Int, Rep::Int) => {
                let ints = ints(self.u().keys(Keys::Scalar(Kind::Int)));
                match (ints.first(), ints.last()) {
                    (Some(&lo), Some(&hi)) if contiguous(&ints) => {
                        let found = v
                            .clone()
                            .ge(StagedVal::i64(lo))?
                            .and(v.clone().le(StagedVal::i64(hi))?)?;
                        let idx = v.wrapping_sub(StagedVal::i64(lo))?.cast(Int::U64)?;
                        let found = b.share("found", found)?;
                        Ok((found.clone(), StagedVal::select(found, idx, u64v(0))?))
                    }
                    _ => {
                        let mut found = StagedVal::bool(false);
                        let mut idx = u64v(0);
                        for (j, n) in ints.iter().enumerate() {
                            let hit = b.share("hit", v.clone().eq(StagedVal::i64(*n))?)?;
                            found = found.or(hit.clone())?;
                            idx = StagedVal::select(hit, u64v(j as u64), idx)?;
                        }
                        Ok((found, idx))
                    }
                }
            }
            _ => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "a key whose form is not its domain's kind",
            ),
        }
    }

    /// Whether the register of `f` tells a key of it at once, by its mask of scalar keys or its
    /// length, without a list of the keys
    pub(super) fn tests_keys(&self, f: &CoreVal) -> LR<bool> {
        Ok(self.rep_of(f)?.tests_keys())
    }

    /// The sequence domain needs only its length, even when no element is read
    pub(super) fn sequence_len(&self, f: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        if let Some((place, side)) = self.l.parts.part(f).and_then(Part::read)
            && let Some(Field::Seq { len, .. }) = self.l.vars().entry(place).map(|e| e.field)
        {
            let state = self.states.read(side)?;
            return Ok(len.read(&state.get())?);
        }
        let val = self.operand(f, rep)?;
        if let Rep::Seq(_, spec) = rep
            && let Some(id) = spec.pack
        {
            return Ok(self.u().seq_pack(id).len(&val)?);
        }
        Ok(val.field(0)?)
    }

    /// Whether `x` is a key of `f`, which [`Self::tests_keys`] allowed
    pub(super) fn has_key(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &CoreVal,
        x: &CoreVal,
    ) -> LR<StagedVal> {
        let rep = self.rep_of(f)?;
        if let Rep::Variants(rows) = &rep {
            return self.has_field(b, f, rows, x);
        }
        if let Rep::Seq(..) = rep {
            let i = self.int(x)?;
            let len = self.sequence_len(f, &rep)?.cast(Int::I64)?;
            return Ok(i.clone().ge(StagedVal::i64(1))?.and(i.le(len)?)?);
        }
        if let Rep::Tuple(xs) = &rep {
            let i = self.int(x)?;
            return Ok(i
                .clone()
                .ge(StagedVal::i64(1))?
                .and(i.le(StagedVal::i64(xs.len() as i64))?)?);
        }
        if let Some(graph) = Graph::of(&rep) {
            let held = b.share("base", self.operand(f, &rep)?)?;
            return Ok(self.graph_position(b, graph, &held, x)?.0);
        }
        let Rep::Fun(keys, _) = rep else {
            return bug("the keys of a value that is no represented function");
        };
        let held = self.operand(f, &rep)?.field(0)?;
        let (found, at) = self.key_position(b, x, keys)?;
        // without a key there is no word to look in
        if self.u().keys(keys).is_empty() {
            return Ok(StagedVal::bool(false));
        }
        Ok(found.and(self.u().present(keys).has(held, &at)?)?)
    }

    /// Whether the variant record `f` of forms `rows` has the field `x` names
    fn has_field(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &CoreVal,
        rows: &[Rep],
        x: &CoreVal,
    ) -> LR<StagedVal> {
        // the alternatives each name is a field of
        let mut names: BTreeMap<&str, u64> = BTreeMap::new();
        for (tag, row) in rows.iter().enumerate() {
            let Rep::Record(fields) = row else {
                return bug("a variant that is no record");
            };
            if tag >= 64 {
                return self.l.no(
                    DeclineRule::LoweringCapacityLimit,
                    "a record of more than 64 alternatives",
                );
            }
            for (name, _) in fields {
                *names.entry(name).or_default() |= 1 << tag;
            }
        }
        let tag = match self.member_of(f) {
            Some((id, at)) => self.u().universe(id).tag(b, &at)?,
            None => self.operand(f, &Rep::Variants(rows.to_vec()))?.field(0)?,
        };
        let tag = b.share("tag", tag.cast(Int::U64)?)?;
        let held = |tags: u64| match tags.count_ones() as usize == rows.len() {
            true => Ok(StagedVal::bool(true)),
            false => u64v(tags)
                .shift_right(tag.clone())?
                .bit_and(u64v(1))?
                .ne(u64v(0)),
        };
        if let CoreVal::Static(c) = x {
            let tags = match c.node() {
                Node::Str(s) => names.get(s.as_str()).copied(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Unsorted(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            };
            return Ok(tags.map_or(Ok(StagedVal::bool(false)), held)?);
        }
        let key = b.share("key", self.operand(x, &Rep::Atom(Kind::Str))?)?;
        let mut any = StagedVal::bool(false);
        for (name, tags) in names {
            let hit = key.clone().eq(self.field_rank(name)?)?.and(held(tags)?)?;
            any = b.share("held", any.or(hit)?)?;
        }
        Ok(any)
    }

    pub(super) fn selected_read(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &CoreVal,
        k: &CoreVal,
        rep: &Rep,
        column: Option<&CanonValue>,
    ) -> LR<StagedVal> {
        let Some(part) = self.l.parts.part(f) else {
            return bug("missing fixed source");
        };
        let (place, side) = match part {
            Part::Update { value, .. } => return self.operand_in(b, value, rep),
            Part::Read { place, side } => (place, *side),
        };
        let Some((keys, _)) = self.l.vars().fixed(place, k) else {
            return bug("missing fixed domain");
        };
        let state = self.states.read(side)?;
        let x = b.let_val("selected", rep.zero(self.u())?)?;
        self.selected(b, k, keys, |b, key| {
            let Some(entry) = self.l.vars().entry(&place.at(key)) else {
                return bug("missing fixed entry");
            };
            let entry = match column {
                Some(col) => match entry.field.entry(entry.rep, col) {
                    Some(cell) => cell,
                    None => return bug("missing fixed column"),
                },
                None => entry,
            };
            let v = entry.field.read(b, &state.get(), rep, self.u())?;
            Ok(b.assign_local(&x, v)?)
        })?;
        Ok(x.get())
    }

    pub(in crate::pipeline::lower) fn apply(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &CoreVal,
        k: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        if let CoreVal::Dynamic(id, _) = f
            && self.l.parts.column(*id).is_some()
        {
            return self.operand_in(b, f, rep);
        }
        if let Some(part) = self.l.parts.part(f)
            && let Some((_, range)) = self.l.vars().fixed(part.place(), k)
            && range == rep
            && (matches!(part, Part::Read { .. })
                || matches!(part, Part::Update { key, .. }
                if key == k && matches!(f, CoreVal::Dynamic(id, _) if self.l.parts.stays_packed(*id))))
        {
            return self.selected_read(b, f, k, rep, None);
        }
        if let CoreVal::Static(key) = k
            && !self.l.parts.in_register(f)
            && let Some((place, side)) = self.l.parts.entry_read(self.l.vars(), f, key, rep)
            && let Some(part) = self.l.vars().entry(&place)
        {
            let state = self.states.read(side)?;
            return self.l.codecs.read(b, state, &place, &part, u);
        }
        if let (Some((id, at)), CoreVal::Static(key)) = (self.member_of(f), k)
            && let Node::Str(name) = key.node()
            && let Some(x) = u.universe(id).field(b, name.as_str(), rep, &at, u)?
        {
            return Ok(x);
        }
        let fr = self.rep_of(f)?;
        let fv = b.share("base", self.operand(f, &fr)?)?;
        match &fr {
            Rep::Fun(kind, r) => {
                if **r != *rep {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "a function's value in another form",
                    );
                }
                if self.u().keys(*kind).is_empty() {
                    return self.no_part(b, rep);
                }
                let (_, idx) = self.key_position(b, k, *kind)?;
                Ok(fv.field(1)?.index(idx)?)
            }
            Rep::Graph(..) => {
                let Some(graph) = Graph::of(&fr) else {
                    return bug("a listed function without entries");
                };
                if *graph.range != *rep {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "a function's value in another form",
                    );
                }
                let (_, at) = self.graph_position(b, graph, &fv, k)?;
                Graph::value_at(&fv, at)
            }
            Rep::Tuple(rs) => match k {
                CoreVal::Static(c) => match c.node() {
                    Node::Int(i) if i >= 1 && (i as usize) <= rs.len() => {
                        if rs[i as usize - 1] != *rep {
                            return self.l.no(
                                DeclineRule::IncompatibleRegisterForm,
                                "a tuple part in another form",
                            );
                        }
                        Ok(fv.field(i as u32 - 1)?)
                    }
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Set(_)
                    | Node::Unsorted(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => self.l.no(
                        DeclineRule::CertainFailure,
                        format!("the tuple applied to {c}, outside its domain"),
                    ),
                },
                CoreVal::Dynamic(..) => {
                    let i = self.int(k)?;
                    let mut parts = Vec::with_capacity(rs.len());
                    for (j, r) in rs.iter().enumerate() {
                        let here = i.clone().eq(StagedVal::i64(j as i64 + 1))?;
                        parts.push((here, r, fv.clone().field(super::super::rep::index(j)?)?));
                    }
                    self.one_of(b, parts, rep)
                }
            },
            Rep::Seq(e, spec) => {
                if spec.cap == 0 {
                    return self.no_part(b, rep);
                }
                if **e != *rep {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "a sequence's element in another form",
                    );
                }
                // the check before the application rules out a position past the length, and
                // the index stays in bounds whatever the check proved
                let i = self.int(k)?;
                let inside = i
                    .clone()
                    .ge(StagedVal::i64(1))?
                    .and(i.clone().le(StagedVal::i64(i64::from(spec.cap)))?)?;
                let idx = StagedVal::select(
                    inside,
                    i.wrapping_sub(StagedVal::i64(1))?.cast(Int::U64)?,
                    u64v(0),
                )?;
                match spec.pack {
                    Some(id) => Ok(self.u().seq_pack(id).get(b, &fv, idx)?),
                    None => Ok(fv.field(1)?.index(idx)?),
                }
            }
            Rep::Variants(rows) => {
                let key = self.field_key(b, k)?;
                let mut fields = Vec::with_capacity(rows.len());
                for (tag, row) in rows.iter().enumerate() {
                    let Rep::Record(fs) = row else {
                        return bug("non-record variant");
                    };
                    let here = b.share("alternative", variant_is(&fv, tag)?)?;
                    let record = fv.clone().field(super::super::rep::index(tag + 1)?)?;
                    for (i, (name, r)) in fs.iter().enumerate() {
                        let here = match &key {
                            FieldKey::Named(key) if *key == Some(name.as_str()) => here.clone(),
                            FieldKey::Named(_) => continue,
                            FieldKey::Ranked(key) => {
                                (here.clone()).and(key.clone().eq(self.field_rank(name)?)?)?
                            }
                        };
                        let field = record.clone().field(super::super::rep::index(i)?)?;
                        fields.push((here, r, field));
                    }
                }
                self.one_of(b, fields, rep)
            }
            Rep::Record(fs) => {
                match k {
                    CoreVal::Static(c) => match (c.node(), field_index(fs, c)) {
                        (_, Some(j)) => {
                            if fs[j].1 != *rep {
                                return self.l.no(
                                    DeclineRule::IncompatibleRegisterForm,
                                    "a record field in another form",
                                );
                            }
                            Ok(fv.field(j as u32)?)
                        }
                        _ => self.l.no(
                            DeclineRule::CertainFailure,
                            format!("the record applied to {c}, outside its domain"),
                        ),
                    },
                    CoreVal::Dynamic(..) => {
                        // the domain check dominates this lookup. Match string ranks,
                        // not the lexical positions of the record's fields
                        let key = self.operand(k, &Rep::Atom(Kind::Str))?;
                        let mut fields = Vec::with_capacity(fs.len());
                        for (i, (name, r)) in fs.iter().enumerate() {
                            let here = key.clone().eq(self.field_rank(name)?)?;
                            fields.push((here, r, fv.clone().field(super::super::rep::index(i)?)?));
                        }
                        self.one_of(b, fields, rep)
                    }
                }
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..) => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "an application of a value that is no represented function",
            ),
        }
    }

    /// Reads a part of a function or sequence whose form holds none. The specializer checks
    /// the domain or the length before every such read, and that check always fails here, so
    /// this dead branch stops the walk rather than give a zero for a part that does not exist
    pub(super) fn no_part(&self, b: &mut BlockBuilder<'_, '_>, rep: &Rep) -> LR<StagedVal> {
        self.fail(b, None)?;
        Ok(rep.zero(self.u())?)
    }

    /// The string universe's rank of a record field's name, which a key held as a string
    /// compares with
    fn field_rank(&self, name: &str) -> LR<StagedVal> {
        let rank = self
            .u()
            .values(Kind::Str)
            .iter()
            .position(|x| matches!(x.node(), Node::Str(s) if s.as_str() == name));
        match rank {
            Some(rank) => Ok(StagedVal::u32(super::super::rep::index(rank)?)),
            None => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "a record field without a string rank",
            ),
        }
    }

    /// `key` as the key of a record
    fn field_key<'k>(&self, b: &mut BlockBuilder<'_, '_>, key: &'k CoreVal) -> LR<FieldKey<'k>> {
        Ok(match key {
            CoreVal::Static(c) => FieldKey::Named(match c.node() {
                Node::Str(s) => Some(s.as_str()),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Unsorted(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            }),
            CoreVal::Dynamic(..) => {
                let key = self.operand(key, &Rep::Atom(Kind::Str))?;
                FieldKey::Ranked(b.share("key", key)?)
            }
        })
    }

    /// The record `old` of the fields `fs` with `value` at `key`, where `here` holds if given. A
    /// key outside the domain names no field and leaves the record as it is
    fn record_except<'r>(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        (fs, old, here): (&'r [(String, Rep)], StagedVal, Option<StagedVal>),
        key: &FieldKey<'_>,
        value: &CoreVal,
        replacements: &mut HashMap<&'r Rep, StagedVal>,
    ) -> LR<StagedVal> {
        let mut parts = Vec::with_capacity(fs.len());
        for (i, (name, r)) in fs.iter().enumerate() {
            let old = old.clone().field(super::super::rep::index(i)?)?;
            let hit = match key {
                FieldKey::Named(key) if *key != Some(name.as_str()) => {
                    parts.push(old);
                    continue;
                }
                FieldKey::Named(_) => here.clone(),
                FieldKey::Ranked(key) => {
                    let hit = key.clone().eq(self.field_rank(name)?)?;
                    Some(match &here {
                        Some(here) => here.clone().and(hit)?,
                        None => hit,
                    })
                }
            };
            // the sort of every field the key may name joined the new value's, so each form
            // holds it
            let new = match replacements.entry(r) {
                Entry::Occupied(slot) => slot.into_mut(),
                Entry::Vacant(slot) => {
                    let val = self.operand_in(b, value, r)?;
                    slot.insert(b.share("replacement", val)?)
                }
            }
            .clone();
            parts.push(match hit {
                Some(hit) => StagedVal::select(hit, new, old)?,
                None => new,
            });
        }
        Ok(StagedVal::tuple(parts))
    }

    pub(super) fn except(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        base: &CoreVal,
        key: &CoreVal,
        value: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let base_val = self.operand_in(b, base, rep)?;
        let fv = b.share("base", base_val)?;
        match rep {
            Rep::Fun(kind, r) => {
                if self.u().keys(*kind).is_empty() {
                    // no key can be present in an empty domain
                    return Ok(fv);
                }
                let (found, idx) = self.key_position(b, key, *kind)?;
                let idx = b.share("index", idx)?;
                let f = b.let_val("ex", fv)?;
                let held = self.u().present(*kind).has(f.get().field(0)?, &idx)?;
                let present = found.and(held)?;
                let v = self.operand_in(b, value, r)?;
                b.if_then(present, |b| b.assign(f.place().field(1)?.index(idx)?, v))?;
                Ok(f.get())
            }
            Rep::Graph(..) => {
                let Some(graph) = Graph::of(rep) else {
                    return bug("a listed function without entries");
                };
                let (present, at) = self.graph_position(b, graph, &fv, key)?;
                let f = b.let_val("ex", fv)?;
                let v = self.operand_in(b, value, graph.range)?;
                b.if_then(present, |b| {
                    b.assign(f.place().field(1)?.index(at)?.field(1)?, v)
                })?;
                Ok(f.get())
            }
            Rep::Tuple(rs) => match key {
                CoreVal::Static(c) => match c.node() {
                    Node::Int(i) if i >= 1 && (i as usize) <= rs.len() => {
                        let j = i as usize - 1;
                        let v = self.operand_in(b, value, &rs[j])?;
                        let parts = (0..rs.len())
                            .map(|n| {
                                if n == j {
                                    Ok(v.clone())
                                } else {
                                    fv.clone().field(n as u32)
                                }
                            })
                            .collect::<BuildResult<_>>()?;
                        Ok(StagedVal::tuple(parts))
                    }
                    // a key outside the domain leaves the function as it is
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Set(_)
                    | Node::Unsorted(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => Ok(fv),
                },
                CoreVal::Dynamic(..) => {
                    let i = self.int(key)?;
                    let mut replacements = HashMap::new();
                    let mut parts = Vec::with_capacity(rs.len());
                    for (n, r) in rs.iter().enumerate() {
                        let v = match replacements.entry(r) {
                            Entry::Occupied(slot) => slot.into_mut(),
                            Entry::Vacant(slot) => {
                                let val = self.operand_in(b, value, r)?;
                                slot.insert(b.share("replacement", val)?)
                            }
                        };
                        parts.push(StagedVal::select(
                            i.clone().eq(StagedVal::i64(n as i64 + 1))?,
                            v.clone(),
                            fv.clone().field(n as u32)?,
                        )?);
                    }
                    Ok(StagedVal::tuple(parts))
                }
            },
            Rep::Seq(e, spec) => {
                // a position outside the domain leaves the sequence as it is
                let s = b.let_val("ex", fv)?;
                let i = self.int(key)?;
                if let Some(id) = spec.pack {
                    let pack = self.u().seq_pack(id);
                    let n = pack.len(&s.get())?.cast(Int::I64)?;
                    let inside = i.clone().ge(StagedVal::i64(1))?.and(i.clone().le(n)?)?;
                    let inside = b.share("inside", inside)?;
                    let v = self.operand_in(b, value, e)?;
                    let idx = StagedVal::select(
                        inside.clone(),
                        i.wrapping_sub(StagedVal::i64(1))?.cast(Int::U64)?,
                        u64v(0),
                    )?;
                    carry(|held| {
                        b.if_then(inside, |b| {
                            if !pack.elem.always_fits() {
                                let ok = pack.elem.fits(&v)?;
                                held.hold(self.guard_fail(b, ok, None))?;
                            }
                            let code = pack.elem.encode(&v)?;
                            let updated = pack.set_raw(b, &s.get(), idx, code)?;
                            b.assign_local(&s, updated)
                        })
                    })?;
                    return Ok(s.get());
                }
                let n = s.get().field(0)?.cast(Int::I64)?;
                let inside = i.clone().ge(StagedVal::i64(1))?.and(i.clone().le(n)?)?;
                let inside = b.share("inside", inside)?;
                let v = self.operand_in(b, value, e)?;
                if spec.cap > 0 {
                    let idx = StagedVal::select(
                        inside.clone(),
                        i.wrapping_sub(StagedVal::i64(1))?.cast(Int::U64)?,
                        u64v(0),
                    )?;
                    b.if_then(inside, |b| b.assign(s.place().field(1)?.index(idx)?, v))?;
                }
                Ok(s.get())
            }
            Rep::Variants(rows) => {
                // the other alternatives hold zeros, which the update leaves as they are
                let key = self.field_key(b, key)?;
                let mut replacements = HashMap::new();
                let mut parts = Vec::with_capacity(rows.len() + 1);
                parts.push(fv.clone().field(0)?);
                for (tag, row) in rows.iter().enumerate() {
                    let Rep::Record(fs) = row else {
                        return bug("non-record variant");
                    };
                    let here = b.share("alternative", variant_is(&fv, tag)?)?;
                    let record = fv.clone().field(super::super::rep::index(tag + 1)?)?;
                    let fields = (fs.as_slice(), record, Some(here));
                    parts.push(self.record_except(b, fields, &key, value, &mut replacements)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            Rep::Record(fs) => {
                let key = self.field_key(b, key)?;
                self.record_except(b, (fs, fv, None), &key, value, &mut HashMap::new())
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..) => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "EXCEPT on a value that is no represented function",
            ),
        }
    }
}

impl Ctx<'_> {
    /// `Append(x, y)`: a sequence one longer, which stops with an encoding error past the
    /// longest a register holds
    pub(super) fn append(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        y: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let Rep::Seq(e, spec) = rep else {
            return self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "Append in another form",
            );
        };
        let sv = self.operand_in(b, x, rep)?;
        if let Some(id) = spec.pack {
            let yv = self.operand_in(b, y, e)?;
            return self
                .u()
                .seq_pack(id)
                .append(b, &sv, &yv, &|b, ok| self.guard_fail(b, ok, None));
        }
        let s = b.let_val("app", sv)?;
        self.push(b, &s, y, rep)?;
        Ok(s.get())
    }

    /// Lengthens the sequence `s` of form `rep`, which holds one value an entry, by `y`
    pub(super) fn push(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        y: &CoreVal,
        rep: &Rep,
    ) -> LR<()> {
        let Rep::Seq(e, spec) = rep else {
            return self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "Append in another form",
            );
        };
        let n = b.share("len", s.get().field(0)?)?;
        self.guard_fail(b, n.clone().lt(u64v(u64::from(spec.cap)))?, None)?;
        if spec.cap > 0 {
            let yv = self.operand_in(b, y, e)?;
            b.assign(s.place().field(1)?.index(n.clone())?, yv)?;
        }
        Ok(b.assign(s.place().field(0)?, n.wrapping_add(u64v(1))?)?)
    }

    /// `x \o y`: both sequences' elements, which stop with an encoding error past the longest
    /// a register holds
    pub(super) fn concat(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        y: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let Rep::Seq(_, spec) = rep else {
            return self
                .l
                .no(DeclineRule::IncompatibleRegisterForm, "\\o in another form");
        };
        let lv = self.operand_in(b, x, rep)?;
        let rv = self.operand_in(b, y, rep)?;
        if let Some(id) = spec.pack {
            return self
                .u()
                .seq_pack(id)
                .concat(b, &lv, &rv, &|b, ok| self.guard_fail(b, ok, None));
        }
        let out = b.let_val("cat", lv)?;
        let right = b.let_val("cat_r", rv)?;
        let m = b.share("len", out.get().field(0)?)?;
        let n = b.share("more", right.get().field(0)?)?;
        let total = b.share("total", m.clone().wrapping_add(n.clone())?)?;
        self.guard_fail(b, total.clone().le(u64v(u64::from(spec.cap)))?, None)?;
        if spec.cap > 0 {
            b.for_range_val("i", u64v(0), n, |b, i| {
                let v = right.get().field(1)?.index(i.clone())?;
                b.assign(out.place().field(1)?.index(m.clone().wrapping_add(i)?)?, v)
            })?;
        }
        b.assign(out.place().field(0)?, total)?;
        Ok(out.get())
    }
}

/// What a record is read or updated at
enum FieldKey<'k> {
    /// The field of a name known here, none for a key that is no string
    Named(Option<&'k str>),
    /// A string by its rank, as a field's name has one
    Ranked(StagedVal),
}

/// Whether the variant record `v` holds its alternative `tag`
fn variant_is(v: &StagedVal, tag: usize) -> LR<StagedVal> {
    Ok(v.clone()
        .field(0)?
        .eq(StagedVal::u32(super::super::rep::index(tag)?))?)
}

/// The position of the field a static string names among `fs`
fn field_index(fs: &[(String, Rep)], c: &CanonValue) -> Option<usize> {
    match c.node() {
        Node::Str(s) => fs.iter().position(|(n, _)| n == s.as_str()),
        Node::Bool(_)
        | Node::Int(_)
        | Node::Model(_)
        | Node::Set(_)
        | Node::Unsorted(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => None,
    }
}
