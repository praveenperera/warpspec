//! What the body of a set filter or map gives each member its set may have, where that is known
//! at compile time. A definition a check reads in many places, or once per member of an
//! unrolled quantifier, spends the probe allowance once for each distinct set of scalars it
//! captures

use std::collections::HashMap;
use std::rc::Rc;

use warpspec_abi::FaultStage;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, LocalSlot, PathEl};
use warpspec_value::canon::{CanonValue, Node};

use super::env::{Bound, Env, FrameId, Source, lookup};
use super::sets::TupleWidth;
use super::{Mode, Raising, St};
use crate::pipeline::types::{Collect, CoreVal, Sort};

/// Everything a probe's answer depends on besides its universe
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Probe {
    kind: Collect,
    width: TupleWidth,
    body: ExprId,
    mode: Mode,
    stage: FaultStage,
    raising: Raising,
    captured: Vec<Captured>,
}

/// A local the body reads from outside. How TLC holds a set or a function is not in its
/// value, so one is told apart by where it was bound too
#[derive(Clone, PartialEq, Eq)]
enum Captured {
    Scalar(CoreVal),
    /// A member of a set written with no local of its own, which every frame evaluates alike
    MemberOf(ExprId, u32, CoreVal),
    Bound(FrameId, u32),
}

impl Captured {
    fn at(env: &Env<'_>, slot: LocalSlot) -> Option<Self> {
        // reading an argument passed unevaluated, or a definition that reads one, marks it
        let (Bound::Val(v), at) = lookup(env, slot)? else {
            return None;
        };
        if is_scalar(&v.value) {
            return Some(Self::Scalar(v.value));
        }
        let frame = at?;
        Some(match &frame.from {
            Source::MemberOf(set) if is_closed(set.expr) => {
                Self::MemberOf(set.expr.id(), slot.idx, v.value)
            }
            Source::MemberOf(_) | Source::Unknown | Source::Startup | Source::PartOf(..) => {
                Self::Bound(frame.id()?, slot.idx)
            }
        })
    }
}

/// The body's value at each member of a probe's universe, none where one of them is known only
/// at run time
pub(super) type Values = Option<Rc<[CanonValue]>>;

struct Answer {
    probe: Probe,
    universe: Vec<CanonValue>,
    values: Values,
}

#[derive(Default)]
pub(super) struct Probes {
    free: HashMap<ExprId, Rc<[LocalSlot]>>,
    answers: HashMap<ExprId, Vec<Answer>>,
}

impl Probes {
    /// The probe of `body`, which a member of the set opens one more frame than `env` for, or
    /// none where it captures more than values
    pub(super) fn probe<'a>(
        &mut self,
        (kind, width, body): (Collect, TupleWidth, &'a Expr),
        env: &Env<'a>,
        st: &St,
        stage: FaultStage,
        raising: Raising,
    ) -> Option<Probe> {
        let free = self.free.entry(body.id()).or_insert_with(|| {
            let mut slots = Vec::new();
            free_slots(body, 1, &mut slots);
            slots.into()
        });
        let captured = free
            .iter()
            .map(|slot| Captured::at(env, *slot))
            .collect::<Option<Vec<_>>>()?;
        Some(Probe {
            kind,
            width,
            body: body.id(),
            mode: st.mode,
            stage,
            raising,
            captured,
        })
    }

    pub(super) fn answer(&self, probe: &Probe, universe: &[CanonValue]) -> Option<Values> {
        self.answers
            .get(&probe.body)?
            .iter()
            .find(|a| a.probe == *probe && a.universe == universe)
            .map(|a| a.values.clone())
    }

    pub(super) fn record(&mut self, probe: Probe, universe: Vec<CanonValue>, values: Values) {
        self.answers.entry(probe.body).or_default().push(Answer {
            probe,
            universe,
            values,
        });
    }
}

fn is_scalar(v: &CoreVal) -> bool {
    match v {
        CoreVal::Static(v) => match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => true,
            Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => false,
        },
        CoreVal::Dynamic(_, sort) => match sort {
            Sort::Bool | Sort::Int | Sort::Str | Sort::Model | Sort::Symbol => true,
            Sort::Bottom
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => false,
        },
    }
}

/// The slots `e` reads past the `depth` frames opened around it, as the frames outside them
/// number them
fn free_slots(e: &Expr, depth: u32, out: &mut Vec<LocalSlot>) {
    let mut read = |slot: &LocalSlot| {
        if let Some(outside) = slot.depth.checked_sub(depth) {
            let slot = LocalSlot {
                depth: outside,
                idx: slot.idx,
            };
            if !out.contains(&slot) {
                out.push(slot);
            }
        }
    };
    match &e.kind {
        ExprKind::Local(slot) => read(slot),
        ExprKind::CallLocal(slot, args) => {
            read(slot);
            args.iter().for_each(|a| free_slots(a, depth, out));
        }
        ExprKind::Let(group, body) => {
            for def in &group.defs {
                let params = u32::from(!def.params.is_empty());
                free_slots(&def.body, depth + 1 + params, out);
            }
            free_slots(body, depth + 1, out);
        }
        ExprKind::Quant(_, binds, body)
        | ExprKind::SetMap(body, binds)
        | ExprKind::FuncCons(binds, body) => {
            for b in binds {
                free_slots(&b.set, depth, out);
            }
            free_slots(body, depth + binds.len() as u32, out);
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            free_slots(&b.set, depth, out);
            free_slots(body, depth + 1, out);
        }
        ExprKind::Lambda(l) => free_slots(&l.body, depth + 1, out),
        ExprKind::Except(f, updates) => {
            free_slots(f, depth, out);
            for (path, value) in updates {
                for el in path {
                    if let PathEl::Idx(indices) = el {
                        indices.iter().for_each(|i| free_slots(i, depth, out));
                    }
                }
                free_slots(value, depth + 1, out);
            }
        }
        _ => e.each_child(&mut |child| free_slots(child, depth, out)),
    }
}

fn is_closed(e: &Expr) -> bool {
    let mut slots = Vec::new();
    free_slots(e, 0, &mut slots);
    slots.is_empty()
}
