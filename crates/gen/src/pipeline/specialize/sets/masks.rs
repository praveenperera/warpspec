//! Filters, maps and quantifiers over a small set known at compile time, as constant masks. Each
//! probe spends an allowance of its own and leaves nothing behind when it gives up

use std::collections::HashSet;
use std::rc::Rc;

use warpspec_lir::budget::{NODE_LIMIT, NodeBudget};
use warpspec_sema::hir::{Bind, Expr, ExprId};
use warpspec_value::canon::{CanonValue, Node};

use super::super::env::Env;
use super::super::folds::Values;
use super::super::{Halt, MAX_NARROWED, R, Spec, St, sorts, static_bool};
use super::SetVal;
use super::binds::TupleWidth;
use crate::pipeline::analysis::{FuncKind, Shape, ShapeId};
use crate::pipeline::core_ir::{Collect, CoreVal, SetOp, SetSource, Sort, TempId};
use crate::pipeline::types::INT_SET;

/// Largest finite element universe probed to precompute a constant bitmask for a filter or
/// subset test
const MASK_UNIVERSE_LIMIT: usize = 512;

/// Isolated node budget for one speculative constant-mask probe so a complex or failing
/// predicate never burns the enclosing compilation's `NODE_LIMIT`
const FOLD_TRIAL_LIMIT: u64 = 8_192;

/// Cumulative node cap across the speculative constant-mask probes of Init, of Next, of the
/// invariants or of the properties
const FOLD_TOTAL_LIMIT: u64 = 65_536;

/// The most members a set may have for a map over it to become a relation between their bits
const IMAGE_LIMIT: usize = 64;

impl<'a> Spec<'a> {
    /// Runs a speculative constant-mask probe under an isolated per-probe and cumulative node
    /// budget so a declined or over-budget probe never consumes the enclosing compilation's
    /// `NODE_LIMIT` or inflates its unroll counter
    pub(super) fn fold_trial<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<Option<T>>,
    ) -> R<Option<T>> {
        if self.fold_spent >= FOLD_TOTAL_LIMIT {
            return Ok(None);
        }
        self.charge(1)?;
        let remaining = FOLD_TOTAL_LIMIT.saturating_sub(self.fold_spent);
        let limit = FOLD_TRIAL_LIMIT.min(remaining);
        let saved_budget = self.budget;
        let saved_unrolled = self.unrolled;
        let saved_in_fold = self.in_fold_trial;
        let mut local = NodeBudget::default();
        let precharge = NODE_LIMIT.get().saturating_sub(limit);
        let _ = local.charge(precharge);
        self.budget = local;
        self.in_fold_trial = true;
        let res = self.try_fold(f);
        self.in_fold_trial = saved_in_fold;
        self.budget = saved_budget;
        self.unrolled = saved_unrolled;
        match res {
            Ok(v) => Ok(v),
            Err(Halt::Halted(h)) => Err(Halt::Halted(h)),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
        }
    }

    /// What `body` gives each member of `universe`, none where one of them has no constant. A
    /// body that captures scalars alone and reads no state answers alike wherever it is met
    /// again
    fn values_at(
        &mut self,
        (kind, bind, width, body): (Collect, &'a Bind, TupleWidth, &'a Expr),
        universe: &[CanonValue],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Values> {
        // an intermediate state gives unprimed reads values of its own
        let probe = match self.intermediate {
            None => {
                let (stage, raising) = (self.stage, self.raising);
                self.probes
                    .probe((kind, width, body), env, st, stage, raising)
            }
            Some(_) => None,
        };
        if let Some(probe) = &probe
            && let Some(values) = self.answered(probe, universe, st)?
        {
            self.charge(1)?;
            return Ok(values);
        }
        let (values, reads) = self.track_primed_reads(|s| {
            s.fold_trial(|s| {
                let mut values = Vec::with_capacity(universe.len());
                for x in universe {
                    s.open();
                    let res = s
                        .bind_walked(
                            std::slice::from_ref(bind),
                            std::slice::from_ref(x),
                            width,
                            env,
                            id,
                        )
                        .and_then(|inner| match kind {
                            Collect::Filter => {
                                s.truth(body, &inner, st, "a set filter's predicate")
                            }
                            Collect::Map => s.value(body, &inner, st),
                        });
                    let stmts = s.close();
                    if !stmts.is_empty() {
                        return Ok(None);
                    }
                    match res {
                        Ok(CoreVal::Static(v)) => values.push(v),
                        Err(Halt::Halted(h)) => return Err(Halt::Halted(h)),
                        Ok(CoreVal::Dynamic(..)) | Err(Halt::Fails(_) | Halt::Decline(_)) => {
                            return Ok(None);
                        }
                    }
                }
                Ok(Some(values.into()))
            })
        });
        let values: Values = values?;
        if let Some(probe) = probe
            && reads.is_empty()
        {
            self.probes.record(probe, universe.to_vec(), values.clone());
        }
        Ok(values)
    }

    /// `{body : x \in base}` as a constant relation between bits, where `base` lowers to a
    /// bitmask over a small finite universe and `body` has a constant for each member of it
    pub(super) fn static_image(
        &mut self,
        base: &CoreVal,
        bind: &'a Bind,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let CoreVal::Dynamic(_, Sort::Set(_)) = base else {
            return Ok(None);
        };
        if !self.is_bitmask_set(&sorts::of(base)) {
            return Ok(None);
        }
        let shape = self.shape(base);
        let elem = self.shapes.elem(shape);
        let Some(universe) = self.shapes.list(elem, IMAGE_LIMIT) else {
            return Ok(None);
        };
        let map = (Collect::Map, bind, TupleWidth::Exact, body);
        let Some(values) = self.values_at(map, &universe, env, st, id)? else {
            return Ok(None);
        };
        let members: Vec<CoreVal> = values.iter().cloned().map(CoreVal::Static).collect();
        let Ok(member) = self.member_sort(&members, id) else {
            return Ok(None);
        };
        let graph = universe.into_iter().zip(values.iter().cloned()).collect();
        let base = base.clone();
        self.produce(SetSource::Image { base, graph }, sorts::set(member), id)
            .map(Some)
    }

    /// Precomputes a constant intersection mask for `{x \in base : body}` when `base` lowers to a
    /// bitmask over a small finite universe and `body` evaluates purely to a static Boolean for
    /// every possible member of `base`
    pub(super) fn try_static_filter_mask(
        &mut self,
        base: &CoreVal,
        (bind, width, body): (&'a Bind, TupleWidth, &'a Expr),
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let CoreVal::Dynamic(_, Sort::Set(_)) = base else {
            return Ok(None);
        };
        let base_shape = self.shape(base);
        let elem_shape = self.shapes.elem(base_shape);
        if !self.is_bitmask_set(&sorts::of(base)) {
            return Ok(None);
        }
        let Some(universe) = self.shapes.list(elem_shape, MASK_UNIVERSE_LIMIT) else {
            return Ok(None);
        };
        let filter = (Collect::Filter, bind, width, body);
        let Some(values) = self.values_at(filter, &universe, env, st, id)? else {
            return Ok(None);
        };
        let kept: Vec<CanonValue> = (universe.iter().zip(values.iter()))
            .filter(|(_, keep)| matches!(keep.node(), Node::Bool(true)))
            .map(|(x, _)| x.clone())
            .collect();
        if kept.len() == universe.len() {
            return Ok(Some(base.clone()));
        }
        self.among(base, kept, id).map(Some)
    }

    /// The members of the bitmask set `base` that are in `kept`
    fn among(&mut self, base: &CoreVal, kept: Vec<CanonValue>, id: Option<ExprId>) -> R<CoreVal> {
        let base_shape = self.shape(base);
        let mask_val = self.op(self.tree.set(kept.clone()), id)?;
        if kept.is_empty() {
            return Ok(CoreVal::Static(mask_val));
        }
        // a literal can forget the common symbol sort proved by the base
        let mask = if sorts::of_value(&mask_val) == Sort::Dynamic {
            self.produce(
                SetSource::Listed(kept.iter().cloned().map(CoreVal::Static).collect()),
                sorts::of(base),
                id,
            )?
        } else {
            CoreVal::Static(mask_val)
        };
        let sort = sorts::join(&sorts::of(base), &sorts::of(&mask));
        let set = self.produce(
            SetSource::Combine(SetOp::Intersect, base.clone(), mask),
            sort,
            id,
        )?;
        if let CoreVal::Dynamic(t, _) = &set {
            let ids: Vec<ShapeId> = kept.iter().map(|v| self.shapes.value(v.clone())).collect();
            let elem = self.shapes.join_all(ids);
            let kept_len = u32::try_from(kept.len()).ok();
            let card = match (self.capacity(base_shape), kept_len) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            };
            let shape = self.shapes.set(elem, card);
            self.holds(*t, shape);
            self.narrows(*t, kept);
        }
        Ok(set)
    }

    /// Records that `t` has no member outside `kept`, where those are few enough to test
    fn narrows(&mut self, t: TempId, kept: Vec<CanonValue>) {
        if kept.len() > MAX_NARROWED || self.narrowed.contains_key(&t) {
            return;
        }
        let Some(kept) = self.shapes.sorted(kept) else {
            return;
        };
        self.narrowed.insert(t, kept.into());
        if let Some(log) = &mut self.changes {
            log.narrowed.push(t);
        }
    }

    /// The only members `set` may have, where a filter narrowed it to few enough that a test of
    /// each replaces a loop over them
    pub(in crate::pipeline::specialize) fn narrowed_members(
        &mut self,
        set: &CoreVal,
    ) -> Option<Rc<[CanonValue]>> {
        let CoreVal::Dynamic(t, _) = set else {
            return None;
        };
        let members = self.narrowed.get(t)?.clone();
        if members.len() > self.unroll {
            return None;
        }
        self.unrolled = self.unrolled.max(members.len());
        Some(members)
    }

    /// A quantifier over a bitmask set as one test of its bits, where its body has a constant
    /// for each member the set may have
    pub(in crate::pipeline::specialize) fn static_quantifier(
        &mut self,
        forall: bool,
        (base, bind, body): (&CoreVal, &'a Bind, &'a Expr),
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        if self.regs.is_some()
            || !matches!(base, CoreVal::Dynamic(_, Sort::Set(_)))
            || !self.is_mask(base)
        {
            return Ok(None);
        }
        let shape = self.shape(base);
        let elem = self.shapes.elem(shape);
        let Some(universe) = self.shapes.list(elem, MASK_UNIVERSE_LIMIT) else {
            return Ok(None);
        };
        let filter = (Collect::Filter, bind, TupleWidth::Exact, body);
        let Some(values) = self.values_at(filter, &universe, env, st, id)? else {
            return Ok(None);
        };
        let deciding: Vec<CanonValue> = (universe.iter().zip(values.iter()))
            .filter(|(_, v)| matches!(v.node(), Node::Bool(b) if b != forall))
            .map(|(x, _)| x.clone())
            .collect();
        let hits = match deciding.len() == universe.len() {
            true => base.clone(),
            false => self.among(base, deciding, id)?,
        };
        let none = self.is_empty_set(&hits, id)?;
        Ok(Some(match forall {
            true => none,
            false => self.not(none),
        }))
    }

    /// Precomputes a constant membership decision for `left \subseteq target` when every
    /// possible member of `left`'s finite universe tests purely against `target` without
    /// runtime statements, effects, or faults
    pub(super) fn try_static_all_members(
        &mut self,
        left: &CoreVal,
        target: &SetVal<'a>,
        elem_kind: FuncKind,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let CoreVal::Dynamic(_, Sort::Set(_)) = left else {
            return Ok(None);
        };
        let base_shape = self.shape(left);
        let elem_shape = self.shapes.elem(base_shape);
        let Some(universe) = self.shapes.list(elem_shape, MASK_UNIVERSE_LIMIT) else {
            return Ok(None);
        };
        let bitmask = self.is_bitmask_set(&sorts::of(left));
        let decision = self.fold_trial(|s| {
            let mut kept = if bitmask {
                Vec::with_capacity(universe.len())
            } else {
                Vec::new()
            };
            let mut all_in = true;
            for x in &universe {
                s.open();
                let res = s.member(CoreVal::Static(x.clone()), target, elem_kind, st, id);
                let stmts = s.close();
                if !stmts.is_empty() {
                    return Ok(None);
                }
                match res {
                    Ok(v) => match static_bool(&v) {
                        Some(true) => {
                            if bitmask {
                                kept.push(x.clone());
                            }
                        }
                        Some(false) => {
                            if !bitmask {
                                return Ok(None);
                            }
                            all_in = false;
                        }
                        None => return Ok(None),
                    },
                    Err(Halt::Halted(h)) => return Err(Halt::Halted(h)),
                    Err(Halt::Fails(_) | Halt::Decline(_)) => return Ok(None),
                }
            }
            Ok(Some((all_in, kept)))
        })?;
        let Some((all_in, kept)) = decision else {
            return Ok(None);
        };
        if all_in {
            return Ok(Some(self.bool(true)));
        }
        let allowed = self.op(self.tree.set(kept), id)?;
        let allowed = CoreVal::Static(allowed);
        let unlisted = self.unlisted;
        self.compared(&sorts::of(left), &sorts::of(&allowed), id, |_| unlisted)?;
        self.subseteq(left.clone(), allowed, id).map(Some)
    }

    /// Whether a set of `sort` lowers to a bitmask (`Rep::Set` or `Rep::Mask`) rather than a
    /// capacity-bounded member array, reading the shared layout rules owned by `LayoutPlan`
    pub(in crate::pipeline::specialize) fn is_bitmask_set(&mut self, sort: &Sort) -> bool {
        let Sort::Set(elem) = sort else {
            return false;
        };
        if sorts::has_dynamic(elem) {
            return false;
        }
        match &**elem {
            Sort::Bool => true,
            Sort::Str => self.input.names.len() <= 64 || self.layout.has_bitset(elem),
            Sort::Model => {
                let models_fit = self.models.as_ref().is_some_and(|m| match m.node() {
                    Node::Set(xs) => xs.len() <= 64,
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => false,
                });
                models_fit || self.layout.has_bitset(elem)
            }
            Sort::Int => {
                self.layout.view.is_none()
                    && !self.layout.lists_integers()
                    && self.layout.has_bitset(elem)
                    && self.int_sets_bounded()
            }
            Sort::Bottom
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Symbol
            | Sort::Dynamic => self.layout.has_bitset(elem),
        }
    }

    /// Whether every integer set shape known so far across state variables and temporaries has a
    /// finite element range within `INT_SET`
    fn int_sets_bounded(&mut self) -> bool {
        let shapes: Vec<ShapeId> = self
            .vars
            .iter()
            .chain(self.held.values())
            .copied()
            .collect();
        let mut seen = HashSet::new();
        shapes
            .into_iter()
            .all(|id| self.shape_int_sets_bounded(id, &mut seen))
    }

    fn shape_int_sets_bounded(&mut self, id: ShapeId, seen: &mut HashSet<ShapeId>) -> bool {
        let id = self.shapes.open(id);
        if !seen.insert(id) {
            return true;
        }
        match self.shapes.get(id).clone() {
            Shape::Set { elem, .. } => {
                let elem_id = self.shapes.open(elem);
                match self.shapes.get(elem_id) {
                    Shape::Int(_) => self
                        .shapes
                        .count(elem_id)
                        .is_some_and(|n| n <= INT_SET as u64),
                    Shape::Dynamic => false,
                    Shape::Bottom
                    | Shape::Value(_)
                    | Shape::Atoms(_)
                    | Shape::Set { .. }
                    | Shape::Seq { .. }
                    | Shape::Tuple(_)
                    | Shape::Records(_)
                    | Shape::Fun { .. }
                    | Shape::Map { .. } => self.shape_int_sets_bounded(elem_id, seen),
                }
            }
            Shape::Seq { elem, .. }
            | Shape::Fun { range: elem, .. }
            | Shape::Map { range: elem, .. } => self.shape_int_sets_bounded(elem, seen),
            Shape::Tuple(xs) => xs.iter().all(|&x| self.shape_int_sets_bounded(x, seen)),
            Shape::Records(rows) => rows.iter().all(|r| {
                r.0.iter()
                    .all(|(_, s)| self.shape_int_sets_bounded(*s, seen))
            }),
            Shape::Bottom | Shape::Value(_) | Shape::Atoms(_) | Shape::Int(_) | Shape::Dynamic => {
                true
            }
        }
    }
}
