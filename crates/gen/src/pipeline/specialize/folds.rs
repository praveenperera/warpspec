//! What the body of a set filter or map gives each member its set may have, where that is known
//! at compile time. A definition a check reads in many places, or once per member of an
//! unrolled quantifier, spends the probe allowance once for each distinct set of scalars it
//! captures

use std::collections::HashMap;
use std::rc::Rc;

use warpspec_abi::FaultStage;
use warpspec_sema::hir::{ConstId, Expr, ExprId, ExprKind, Literal, LocalSlot, PathEl};
use warpspec_value::canon::{CanonValue, Node};

use super::env::{Bound, Env, FrameId, LazyArgument, Source, lookup};
use super::sets::TupleWidth;
use super::{Mode, R, Raising, Spec, St};
use crate::pipeline::types::{Collect, CoreVal, Sort};

/// Everything a probe's answer depends on besides its universe
#[derive(Clone, PartialEq, Eq)]
struct Key {
    kind: Collect,
    width: TupleWidth,
    body: ExprId,
    mode: Mode,
    stage: FaultStage,
    raising: Raising,
    captured: Vec<Captured>,
}

/// A probe and the arguments it reads its captures through
pub(super) struct Probe<'a> {
    key: Key,
    passed: Vec<LazyArgument<'a>>,
}

/// A local the body reads from outside. How TLC holds a set or a function is not in its
/// value, so one is told apart by where it was bound too
#[derive(Clone, PartialEq, Eq)]
enum Captured {
    Scalar(CoreVal),
    /// An argument written as a literal or a constant where the operator is applied
    Literal(Literal),
    Constant(ConstId),
    /// A member of a set written with no local of its own, which every frame evaluates alike
    MemberOf(ExprId, u32, CoreVal),
    Bound(FrameId, u32),
}

impl Captured {
    /// What `slot` holds in `env`. Each argument it is read through joins `passed`, since the
    /// walk remembers which arguments were read
    fn at<'a>(env: &Env<'a>, slot: LocalSlot, passed: &mut Vec<LazyArgument<'a>>) -> Option<Self> {
        let (v, at) = match lookup(env, slot)? {
            (Bound::Val(v), at) => (v, at),
            (Bound::Lazy(arg), _) => {
                let held = match &arg.expr.kind {
                    ExprKind::Local(slot) => Self::at(&arg.env, *slot, passed)?,
                    ExprKind::Lit(literal) => Self::Literal(literal.clone()),
                    ExprKind::Const(constant) => Self::Constant(*constant),
                    _ => return None,
                };
                passed.push(arg);
                return Some(held);
            }
            (Bound::Let(_) | Bound::Op(_), _) => return None,
        };
        if is_scalar(&v.value) {
            return Some(Self::Scalar(v.value));
        }
        let frame = at?;
        Some(match &frame.from {
            Source::MemberOf(set) if is_closed(set.expr) => {
                Self::MemberOf(set.expr.id(), slot.idx, v.value)
            }
            Source::MemberOf(_)
            | Source::ValueOf(_)
            | Source::Unknown
            | Source::Startup
            | Source::PartOf(..) => Self::Bound(frame.id()?, slot.idx),
        })
    }
}

/// The body's value at each member of a probe's universe, none where one of them is known only
/// at run time
pub(super) type Values = Option<Rc<[CanonValue]>>;

/// What a run alone tells of the scalars a body reads
pub(super) struct Unknowns<'a> {
    pub scalars: Vec<(CoreVal, Vec<LocalSlot>)>,
    pub passed: Vec<LazyArgument<'a>>,
}

struct Answer {
    key: Key,
    /// Which of the probe's arguments its evaluation read
    read: Vec<bool>,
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
    /// none where it captures more than values or a read of an argument could stop the walk
    pub(super) fn probe<'a>(
        &mut self,
        (kind, width, body): (Collect, TupleWidth, &'a Expr),
        env: &Env<'a>,
        st: &St,
        stage: FaultStage,
        raising: Raising,
    ) -> Option<Probe<'a>> {
        let mut passed = Vec::new();
        let captured = (self.free(body))
            .iter()
            .map(|slot| Captured::at(env, *slot, &mut passed))
            .collect::<Option<Vec<_>>>()?;
        if passed.iter().any(LazyArgument::walked_in_loop) {
            return None;
        }
        Some(Probe {
            key: Key {
                kind,
                width,
                body: body.id(),
                mode: st.mode,
                stage,
                raising,
                captured,
            },
            passed,
        })
    }

    /// The scalars `body` reads that only a run tells, each with the slots that name it, and the
    /// arguments it reads them through. None where [`Self::probe`] gives none
    pub(super) fn unknowns<'a>(&mut self, body: &'a Expr, env: &Env<'a>) -> Option<Unknowns<'a>> {
        let mut passed = Vec::new();
        let mut scalars: Vec<(CoreVal, Vec<LocalSlot>)> = Vec::new();
        for slot in self.free(body).iter() {
            let Captured::Scalar(v @ CoreVal::Dynamic(..)) = Captured::at(env, *slot, &mut passed)?
            else {
                continue;
            };
            match scalars.iter_mut().find(|(known, _)| *known == v) {
                Some((_, slots)) => slots.push(*slot),
                None => scalars.push((v, vec![*slot])),
            }
        }
        (!passed.iter().any(LazyArgument::walked_in_loop)).then_some(Unknowns { scalars, passed })
    }

    /// The slots `body` reads past the frame a member of its set opens
    fn free(&mut self, body: &Expr) -> Rc<[LocalSlot]> {
        let free = self.free.entry(body.id()).or_insert_with(|| {
            let mut slots = Vec::new();
            free_slots(body, 1, &mut slots);
            slots.into()
        });
        free.clone()
    }

    fn answer(&self, probe: &Probe<'_>, universe: &[CanonValue]) -> Option<&Answer> {
        (self.answers.get(&probe.key.body)?.iter())
            .find(|a| a.key == probe.key && a.universe == universe)
    }

    /// Keeps what `probe` gave, once its evaluation has ended
    pub(super) fn record(&mut self, probe: Probe<'_>, universe: Vec<CanonValue>, values: Values) {
        let read = probe.passed.iter().map(LazyArgument::may_have_value);
        let answer = Answer {
            read: read.collect(),
            key: probe.key,
            universe,
            values,
        };
        self.answers
            .entry(answer.key.body)
            .or_default()
            .push(answer);
    }
}

impl<'a> Spec<'a> {
    /// The values an earlier evaluation of `probe` gave, leaving the arguments it read as that
    /// evaluation left them
    pub(super) fn answered(
        &mut self,
        probe: &Probe<'a>,
        universe: &[CanonValue],
        st: &St,
    ) -> R<Option<Values>> {
        let Some(answer) = self.probes.answer(probe, universe) else {
            return Ok(None);
        };
        let (values, read) = (answer.values.clone(), answer.read.clone());
        for (arg, _) in probe.passed.iter().zip(read).filter(|(_, read)| *read) {
            arg.read(self, st)?;
        }
        Ok(Some(values))
    }
}

fn is_scalar(v: &CoreVal) -> bool {
    match v {
        CoreVal::Static(v) => match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => true,
            Node::Set(_) | Node::Unsorted(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => false,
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
pub(super) fn free_slots(e: &Expr, depth: u32, out: &mut Vec<LocalSlot>) {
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

/// Whether `e` reads `slot`, as the frames around it number the slots
pub(super) fn reads_slot(e: &Expr, slot: LocalSlot) -> bool {
    let mut slots = Vec::new();
    free_slots(e, 0, &mut slots);
    slots.contains(&slot)
}

fn is_closed(e: &Expr) -> bool {
    let mut slots = Vec::new();
    free_slots(e, 0, &mut slots);
    slots.is_empty()
}
