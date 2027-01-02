//! The dataflow over a program that gives each temporary its [`ValInfo`]

use std::collections::HashMap;

use warpspec_sema::hir::VarId;
use warpspec_value::canon::{CanonValue, Node};

use super::bounds::ValInfo;
use super::capacity::Rooms;
use super::sequence::collection_sorts;
use crate::pipeline::core_ir::visit::{Seen, Use, Visit};
use crate::pipeline::core_ir::{
    Block, Collect, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, Def, Domain, End,
    EntryKeys, FoldPlan, FoldSource, Growth, IterPlan, SetSource, Sort, Stmt, TempId,
};
use crate::pipeline::schema::{Stored, StoredLayout};
use crate::pipeline::specialize::sorts;

/// Computes sequence capacities and joins the member bounds of all sets sharing a form.
pub(super) fn collect_bounds(
    p: &CoreProgram,
    layout: &StoredLayout<'_>,
    rooms: &mut Rooms,
    joined: u32,
) -> Vec<(Sort, ValInfo)> {
    let vars = (layout.vars().iter().enumerate())
        .map(|(i, v)| (VarId::from_index(i), ValInfo::from_stored(v)))
        .collect();
    let mut bounds = Bounds {
        vars,
        rooms,
        joined,
        infos: HashMap::new(),
        view: layout.view(),
    };
    bounds.search(p);
    let mut infos = bounds.infos;
    let mut stored = Vec::new();
    for slot in layout.slots() {
        collection_sorts(slot.sort(), &mut stored);
    }
    let mut sets: Vec<(Sort, ValInfo)> = Vec::new();
    for (id, sort) in (0..).zip(&p.temps) {
        let Sort::Set(elem) = sort else { continue };
        if sorts::has_dynamic(elem) || stored.contains(sort) {
            continue;
        }
        let info = infos
            .remove(&TempId(id))
            .unwrap_or(ValInfo::Unknown)
            .set_elem();
        if let Some((_, prev)) = sets.iter_mut().find(|(s, _)| s == elem.as_ref()) {
            *prev = prev.join(&info);
        } else {
            sets.push(((**elem).clone(), info));
        }
    }
    sets
}

pub(super) struct Bounds<'a> {
    vars: HashMap<VarId, ValInfo>,
    rooms: &'a mut Rooms,
    joined: u32,
    infos: HashMap<TempId, ValInfo>,
    view: &'a [Stored<'a>],
}

impl Visit<'_> for Bounds<'_> {
    fn view(&mut self, body: &Block) {
        let out = self.result(body);
        for slot in self.view {
            if matches!(slot.sort(), Sort::Seq(_))
                && let Some(n) = out.seq_len()
            {
                self.rooms.reserve_seq(slot.sort(), n);
            }
            self.rooms.widen_from_info(slot.sort(), &out);
        }
    }

    fn plan(&mut self, plan: &IterPlan) {
        for b in &plan.bounds {
            let value = match &b.domain {
                Domain::Interval { lo, hi } => self.interval(lo, hi),
                Domain::Set(s) => self.info(s).set_elem(),
            };
            self.infos.insert(b.elem, value);
        }
    }

    fn stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            let (id, sort, info) = match s {
                Stmt::Let { dst, sort, def } => {
                    let value = match def {
                        Def::Expr(expr) => self.evaluate(expr, sort),
                        Def::ReadRegister { .. } => ValInfo::Unknown,
                    };
                    (*dst, sort, value)
                }
                Stmt::If {
                    join,
                    sort,
                    then,
                    els,
                    ..
                } => (*join, sort, self.result(then).join(&self.result(els))),
                Stmt::Fold { acc, plan, body } => match plan {
                    FoldPlan::Quantifier { plan, .. } => {
                        self.plan(plan);
                        self.block(body);
                        continue;
                    }
                    FoldPlan::Value { seed, sort, source } => {
                        match source {
                            FoldSource::Members(plan) | FoldSource::Backward(plan) => {
                                self.plan(plan)
                            }
                            FoldSource::Copies { .. } | FoldSource::While { .. } => {}
                        }
                        let mut info = self.fold(*acc, sort, seed, body);
                        if matches!(sort, Sort::Seq(_)) {
                            let most = self.appended(*acc, seed, source, body);
                            self.rooms.reserve_seq(sort, most.unwrap_or(self.joined));
                            if let (ValInfo::Seq { max_len, .. }, Some(_)) = (&mut info, most) {
                                *max_len = most;
                            }
                        }
                        (*acc, sort, info)
                    }
                    FoldPlan::Entries { at, keys, .. } => {
                        let (sort, keys_sort) = (plan.sort(), keys.sort());
                        let key = match keys {
                            EntryKeys::Positions(len) => ValInfo::Int {
                                min: 1,
                                max: i64::from(*len),
                            },
                            EntryKeys::Listed(keys) => (keys.iter())
                                .map(|key| ValInfo::from_const_as(&keys_sort, key))
                                .fold(ValInfo::Bottom, |all, key| all.join(&key)),
                        };
                        self.infos.insert(*at, key);
                        let elem = Box::new(self.result(body));
                        let info = match keys {
                            EntryKeys::Positions(len) => {
                                self.rooms.reserve_seq(&sort, *len);
                                ValInfo::Seq {
                                    max_len: Some(*len),
                                    elem,
                                }
                            }
                            EntryKeys::Listed(_) => ValInfo::Fun(elem),
                        };
                        self.rooms.widen_from_info(&sort, &info);
                        self.infos.insert(*acc, info);
                        continue;
                    }
                },
                Stmt::Witness { dst, search } => {
                    self.action(&search.body);
                    self.infos.insert(*dst, ValInfo::Unknown);
                    continue;
                }
                Stmt::Check { .. } | Stmt::Effect { .. } => continue,
            };
            self.rooms.widen_from_info(sort, &info);
            self.infos.insert(id, info);
        }
    }
}

impl Bounds<'_> {
    pub(super) fn info(&self, v: &CoreVal) -> ValInfo {
        match v {
            CoreVal::Static(c) => ValInfo::from_const_as(&sorts::of_value(c), c),
            CoreVal::Dynamic(t, sort) => self.infos.get(t).cloned().unwrap_or_else(|| match sort {
                Sort::Bottom => ValInfo::Bottom,
                Sort::Seq(e) if **e == Sort::Bottom => ValInfo::Seq {
                    max_len: Some(0),
                    elem: Box::new(ValInfo::Bottom),
                },
                Sort::Bool => ValInfo::Bool,
                Sort::Str | Sort::Model | Sort::Symbol => ValInfo::Atom(None),
                Sort::Tuple(xs) => ValInfo::Tuple(vec![ValInfo::Unknown; xs.len()]),
                Sort::Int
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. }
                | Sort::Dynamic => ValInfo::Unknown,
            }),
        }
    }

    pub(in crate::pipeline::lower) fn result(&mut self, b: &Block) -> ValInfo {
        self.stmts(&b.stmts);
        match &b.end {
            End::Yield(v) => self.info(v),
            End::Raise(_) => ValInfo::Bottom,
            End::If { then, els, .. } => self.result(then).join(&self.result(els)),
        }
    }

    // A sequence accumulator can grow each iteration. Track only its element
    // bounds and reserve the full capacity after analyzing the body.
    pub(in crate::pipeline::lower) fn fold(
        &mut self,
        acc: TempId,
        sort: &Sort,
        seed: &CoreVal,
        body: &Block,
    ) -> ValInfo {
        let normalize = |v: ValInfo| {
            if matches!(sort, Sort::Seq(_)) {
                ValInfo::Seq {
                    max_len: None,
                    elem: Box::new(v.seq_elem()),
                }
            } else {
                v
            }
        };
        let mut info = normalize(self.info(seed));
        for _ in 0..2 {
            self.infos.insert(acc, info.clone());
            let next = info.join(&normalize(self.result(body)));
            if next == info {
                return info;
            }
            info = next;
        }
        // Widen the body temporaries too when the accumulator did not converge.
        let unknown = normalize(ValInfo::Unknown);
        self.infos.insert(acc, unknown.clone());
        self.block(body);
        unknown
    }

    /// The length of the sequence `acc` after a loop each turn of which appends one element to it
    fn appended(
        &self,
        acc: TempId,
        seed: &CoreVal,
        source: &FoldSource,
        body: &Block,
    ) -> Option<u32> {
        let FoldSource::Members(plan) = source else {
            return None;
        };
        let [bound] = plan.bounds.as_slice() else {
            return None;
        };
        let Domain::Interval { lo, hi } = &bound.domain else {
            return None;
        };
        let (.., Growth::Append(_)) = body.growth_of(acc)? else {
            return None;
        };
        let (ValInfo::Int { min, .. }, ValInfo::Int { max, .. }) = (self.info(lo), self.info(hi))
        else {
            return None;
        };
        let turns = u32::try_from(max.checked_sub(min)?.checked_add(1)?.max(0)).ok()?;
        Some(self.info(seed).seq_len()?.saturating_add(turns))
    }

    pub(in crate::pipeline::lower) fn interval(&self, lo: &CoreVal, hi: &CoreVal) -> ValInfo {
        match (self.info(lo), self.info(hi)) {
            (ValInfo::Int { min, .. }, ValInfo::Int { max, .. }) => {
                if min <= max {
                    ValInfo::Int { min, max }
                } else {
                    ValInfo::Bottom
                }
            }
            _ => ValInfo::Unknown,
        }
    }

    pub(super) fn arithmetic(
        &self,
        x: &CoreVal,
        y: &CoreVal,
        range: impl FnOnce(i64, i64, i64, i64) -> Option<(i64, i64)>,
    ) -> ValInfo {
        match (self.info(x), self.info(y)) {
            (ValInfo::Int { min: a, max: b }, ValInfo::Int { min: c, max: d }) => {
                range(a, b, c, d).map_or(ValInfo::Unknown, |(min, max)| ValInfo::Int { min, max })
            }
            (ValInfo::Bottom, _) | (_, ValInfo::Bottom) => ValInfo::Bottom,
            _ => ValInfo::Unknown,
        }
    }

    pub(in crate::pipeline::lower) fn extend(
        &mut self,
        sort: &Sort,
        left: ValInfo,
        len: Option<u32>,
        elem: ValInfo,
    ) -> ValInfo {
        // two known lengths give the length. An accumulator's is never known, since a loop may
        // lengthen it each time, so it has the room the stored forms tell
        let max_len = (left.seq_len().zip(len)).map(|(a, b)| a.saturating_add(b));
        let room = max_len.unwrap_or(self.joined.max(self.rooms.seq_cap(sort)));
        self.rooms.reserve_seq(sort, room);
        ValInfo::Seq {
            max_len,
            elem: Box::new(left.seq_elem().join(&elem)),
        }
    }

    pub(super) fn members(&mut self, source: &SetSource) -> ValInfo {
        use crate::pipeline::core_ir::SetOp;
        match source {
            SetSource::Listed(xs) => xs
                .iter()
                .fold(ValInfo::Bottom, |acc, x| acc.join(&self.info(x))),
            SetSource::Combine(op, x, y) => {
                let left = self.info(x).set_elem();
                match op {
                    SetOp::Union => left.join(&self.info(y).set_elem()),
                    SetOp::Intersect | SetOp::Difference => left,
                }
            }
            SetSource::Flatten(v) => self.info(v).set_elem().set_elem(),
            SetSource::Power(v) => self.info(v),
            SetSource::Image { graph, .. } => graph.iter().fold(ValInfo::Bottom, |acc, (_, y)| {
                acc.join(&ValInfo::from_const_as(&sorts::of_value(y), y))
            }),
            SetSource::Comprehension { kind, plan, body } => {
                self.plan(plan);
                let out = self.result(body);
                match kind {
                    Collect::Map => out,
                    Collect::Filter => match plan.bounds.as_slice() {
                        [b] => self.infos.get(&b.elem).cloned().unwrap_or(ValInfo::Unknown),
                        _ => ValInfo::Unknown,
                    },
                }
            }
        }
    }

    pub(super) fn evaluate(&mut self, expr: &CoreExpr, sort: &Sort) -> ValInfo {
        match expr {
            CoreExpr::ReadVar(var) | CoreExpr::ReadPrime(var) => {
                self.vars.get(var).cloned().unwrap_or(ValInfo::Unknown)
            }
            CoreExpr::Val(v) | CoreExpr::Convert { value: v, .. } => self.info(v),
            CoreExpr::MakeSeq(vs) => {
                let elem_infos: Vec<ValInfo> = vs.iter().map(|v| self.info(v)).collect();
                let len = u32::try_from(vs.len()).unwrap_or(u32::MAX);
                if matches!(sort, Sort::Seq(_)) {
                    self.rooms.reserve_seq(sort, len);
                    let joined_elem = elem_infos
                        .into_iter()
                        .fold(ValInfo::Bottom, |acc, x| acc.join(&x));
                    ValInfo::Seq {
                        max_len: Some(len),
                        elem: Box::new(joined_elem),
                    }
                } else {
                    ValInfo::Tuple(elem_infos)
                }
            }
            CoreExpr::MakeRecord(fs) => {
                ValInfo::Record(fs.iter().map(|(n, v)| (n.clone(), self.info(v))).collect())
            }
            CoreExpr::Unary(CoreUnOp::Tail, v) => {
                let vinfo = self.info(v);
                match vinfo {
                    ValInfo::Tuple(xs) => {
                        let len = u32::try_from(xs.len().saturating_sub(1)).unwrap_or(u32::MAX);
                        self.rooms.reserve_seq(sort, len);
                        let joined_elem = xs
                            .into_iter()
                            .skip(1)
                            .fold(ValInfo::Bottom, |acc, x| acc.join(&x));
                        ValInfo::Seq {
                            max_len: Some(len),
                            elem: Box::new(joined_elem),
                        }
                    }
                    ValInfo::Seq { max_len, elem } => {
                        let len = max_len.map(|n| n.saturating_sub(1));
                        if let Some(n) = len {
                            self.rooms.reserve_seq(sort, n);
                        }
                        ValInfo::Seq { max_len: len, elem }
                    }
                    ValInfo::Bottom => ValInfo::Seq {
                        max_len: Some(0),
                        elem: Box::new(ValInfo::Bottom),
                    },
                    ValInfo::Unknown
                    | ValInfo::Bool
                    | ValInfo::Int { .. }
                    | ValInfo::Atom(_)
                    | ValInfo::Record(_)
                    | ValInfo::Set(_)
                    | ValInfo::Fun(_) => ValInfo::Seq {
                        max_len: None,
                        elem: Box::new(ValInfo::Unknown),
                    },
                }
            }
            CoreExpr::Unary(CoreUnOp::Head, v) => match self.info(v) {
                ValInfo::Tuple(xs) if !xs.is_empty() => xs[0].clone(),
                ValInfo::Seq { elem, .. } => *elem,
                ValInfo::Bottom => ValInfo::Bottom,
                ValInfo::Unknown
                | ValInfo::Bool
                | ValInfo::Int { .. }
                | ValInfo::Atom(_)
                | ValInfo::Tuple(_)
                | ValInfo::Record(_)
                | ValInfo::Set(_)
                | ValInfo::Fun(_) => ValInfo::Unknown,
            },
            CoreExpr::Unary(CoreUnOp::Len, v) => match self.info(v) {
                ValInfo::Tuple(xs) => {
                    let n = i64::try_from(xs.len()).unwrap_or(i64::MAX);
                    ValInfo::Int { min: n, max: n }
                }
                ValInfo::Seq {
                    max_len: Some(m), ..
                } => ValInfo::Int {
                    min: 0,
                    max: i64::from(m),
                },
                ValInfo::Bottom => ValInfo::Int { min: 0, max: 0 },
                ValInfo::Unknown
                | ValInfo::Bool
                | ValInfo::Int { .. }
                | ValInfo::Atom(_)
                | ValInfo::Seq { max_len: None, .. }
                | ValInfo::Record(_)
                | ValInfo::Set(_)
                | ValInfo::Fun(_) => ValInfo::Unknown,
            },
            CoreExpr::Unary(CoreUnOp::Not, _) => ValInfo::Bool,
            CoreExpr::Unary(CoreUnOp::Neg, x) => match self.info(x) {
                ValInfo::Int { min, max } => match (max.checked_neg(), min.checked_neg()) {
                    (Some(lo), Some(hi)) => ValInfo::Int { min: lo, max: hi },
                    _ => ValInfo::Unknown,
                },
                ValInfo::Bottom => ValInfo::Bottom,
                ValInfo::Unknown
                | ValInfo::Bool
                | ValInfo::Atom(_)
                | ValInfo::Seq { .. }
                | ValInfo::Tuple(_)
                | ValInfo::Record(_)
                | ValInfo::Set(_)
                | ValInfo::Fun(_) => ValInfo::Unknown,
            },
            CoreExpr::Unary(CoreUnOp::BitNot | CoreUnOp::Card | CoreUnOp::Domain, _) => {
                ValInfo::Unknown
            }
            CoreExpr::Except { base, key, value } => {
                let binfo = self.info(base);
                let vinfo = self.info(value);
                match binfo {
                    ValInfo::Seq { max_len, elem } => ValInfo::Seq {
                        max_len,
                        elem: Box::new(elem.join(&vinfo)),
                    },
                    ValInfo::Tuple(mut xs) => {
                        if let CoreVal::Static(c) = key
                            && let Node::Int(i) = c.node()
                            && i >= 1
                            && (i as usize) <= xs.len()
                        {
                            xs[i as usize - 1] = vinfo;
                        } else {
                            for x in &mut xs {
                                *x = x.join(&vinfo);
                            }
                        }
                        ValInfo::Tuple(xs)
                    }
                    ValInfo::Record(mut fs) => {
                        if let CoreVal::Static(c) = key
                            && let Node::Str(n) = c.node()
                        {
                            if let Some(slot) = fs.get_mut(n.as_str()) {
                                *slot = vinfo;
                            }
                        } else {
                            for f in fs.values_mut() {
                                *f = f.join(&vinfo);
                            }
                        }
                        ValInfo::Record(fs)
                    }
                    ValInfo::Fun(r) => ValInfo::Fun(Box::new(r.join(&vinfo))),
                    ValInfo::Bottom
                    | ValInfo::Unknown
                    | ValInfo::Bool
                    | ValInfo::Int { .. }
                    | ValInfo::Atom(_)
                    | ValInfo::Set(_) => ValInfo::Unknown,
                }
            }
            CoreExpr::Insert { base, value, .. } | CoreExpr::Put { base, value, .. } => {
                let vinfo = self.info(value);
                match self.info(base) {
                    ValInfo::Bottom => ValInfo::Fun(Box::new(vinfo)),
                    ValInfo::Fun(r) => ValInfo::Fun(Box::new(r.join(&vinfo))),
                    ValInfo::Tuple(xs) => {
                        let r = xs.into_iter().fold(ValInfo::Bottom, |acc, x| acc.join(&x));
                        ValInfo::Fun(Box::new(r.join(&vinfo)))
                    }
                    ValInfo::Seq { elem, .. } => ValInfo::Fun(Box::new(elem.join(&vinfo))),
                    ValInfo::Unknown
                    | ValInfo::Bool
                    | ValInfo::Int { .. }
                    | ValInfo::Atom(_)
                    | ValInfo::Record(_)
                    | ValInfo::Set(_) => ValInfo::Unknown,
                }
            }
            CoreExpr::Select {
                then_val, else_val, ..
            } => self.info(then_val).join(&self.info(else_val)),
            CoreExpr::First(set) => self.info(set).set_elem(),
            CoreExpr::Binary(CoreBinOp::Apply, f, k) => match self.info(f) {
                ValInfo::Fun(r) => *r,
                ValInfo::Seq { elem, .. } => *elem,
                ValInfo::Tuple(xs) => {
                    if let CoreVal::Static(c) = k
                        && let Node::Int(i) = c.node()
                        && i >= 1
                        && (i as usize) <= xs.len()
                    {
                        xs[i as usize - 1].clone()
                    } else {
                        xs.into_iter().fold(ValInfo::Bottom, |acc, x| acc.join(&x))
                    }
                }
                ValInfo::Record(fs) => {
                    if let CoreVal::Static(c) = k
                        && let Node::Str(n) = c.node()
                    {
                        fs.get(n.as_str()).cloned().unwrap_or(ValInfo::Unknown)
                    } else {
                        fs.into_values()
                            .fold(ValInfo::Bottom, |acc, x| acc.join(&x))
                    }
                }
                ValInfo::Bottom
                | ValInfo::Unknown
                | ValInfo::Bool
                | ValInfo::Int { .. }
                | ValInfo::Atom(_)
                | ValInfo::Set(_) => ValInfo::Unknown,
            },
            CoreExpr::Binary(CoreBinOp::Append, x, y) => {
                self.extend(sort, self.info(x), Some(1), self.info(y))
            }
            CoreExpr::Binary(CoreBinOp::Concat, x, y) => {
                let right = self.info(y);
                self.extend(sort, self.info(x), right.seq_len(), right.seq_elem())
            }
            CoreExpr::Binary(CoreBinOp::Range, lo, hi) => {
                ValInfo::Set(Box::new(self.interval(lo, hi)))
            }
            CoreExpr::Binary(
                CoreBinOp::Eq
                | CoreBinOp::Ne
                | CoreBinOp::Lt
                | CoreBinOp::Le
                | CoreBinOp::Gt
                | CoreBinOp::Ge
                | CoreBinOp::In
                | CoreBinOp::SubsetEq
                | CoreBinOp::And
                | CoreBinOp::Or,
                _,
                _,
            ) => ValInfo::Bool,
            CoreExpr::Binary(CoreBinOp::Add, x, y) => self.arithmetic(x, y, |a, b, c, d| {
                Some((a.checked_add(c)?, b.checked_add(d)?))
            }),
            CoreExpr::Binary(CoreBinOp::Sub, x, y) => self.arithmetic(x, y, |a, b, c, d| {
                Some((a.checked_sub(d)?, b.checked_sub(c)?))
            }),
            CoreExpr::Binary(CoreBinOp::Mul, x, y) => self.arithmetic(x, y, |a, b, c, d| {
                let corners = [
                    a.checked_mul(c)?,
                    a.checked_mul(d)?,
                    b.checked_mul(c)?,
                    b.checked_mul(d)?,
                ];
                Some((*corners.iter().min()?, *corners.iter().max()?))
            }),
            CoreExpr::Binary(CoreBinOp::Mod, x, y) => {
                self.arithmetic(x, y, |_, _, c, d| (c > 0).then(|| (0, d - 1)))
            }
            CoreExpr::Binary(CoreBinOp::Bit(_) | CoreBinOp::Div | CoreBinOp::Pow, _, _) => {
                ValInfo::Unknown
            }
            CoreExpr::Set(set) => ValInfo::Set(Box::new(self.members(&set.source))),
            CoreExpr::Arena { .. } => ValInfo::Unknown,
        }
    }
}

/// Calls `f` on every bound expression and every operand a run evaluates, with whether an
/// operand stands where a set member or function key does. Init's states are packed as the
/// module is built, so no register holds a value of its walk
pub fn visit_program(p: &CoreProgram, f: &mut impl FnMut(Seen<'_>)) {
    struct Report<F>(F);
    impl<'a, F: FnMut(Seen<'_>)> Visit<'a> for Report<F> {
        fn seen(&mut self, event: Seen<'a>) {
            (self.0)(event);
        }

        fn image(&mut self, graph: &'a [(CanonValue, CanonValue)]) {
            for (x, y) in graph {
                (self.0)(Seen::Val(&CoreVal::Static(x.clone()), Use::Key));
                (self.0)(Seen::Val(&CoreVal::Static(y.clone()), Use::Value));
            }
        }

        // Reserve all yields before visiting the first branch, in layout order.
        fn yields(&mut self, b: &'a Block, sort: &'a Sort) {
            match &b.end {
                End::Yield(v) => self.seen(Seen::Coerce(v, sort)),
                End::Raise(_) => {}
                End::If { then, els, .. } => {
                    self.yields(then, sort);
                    self.yields(els, sort);
                }
            }
        }
    }
    Report(f).search(p);
}
