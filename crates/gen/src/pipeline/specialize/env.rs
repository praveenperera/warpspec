//! The environment of local names a walk evaluates in, as the resolved program's frames lay
//! them out: a global operator's parameters open the only frame of its body, a LET group's
//! definitions share one frame, and each bound of a quantifier, CHOOSE, filter, map or function
//! constructor, an `@` of an EXCEPT and a LAMBDA's parameters open one more

use std::rc::Rc;

use warpspec_abi::FaultStage;
use warpspec_sema::hir::{Expr, Lambda, LetDef, LetGroup, LocalSlot, OpId};

use super::super::core_ir::EffectPhase;
use super::super::types::CoreVal;
use super::value::Demand;
use super::{Mode, Raising};

/// Unique deterministic identifier of a lexical frame within one [`super::Spec`] run
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FrameId(u64);

/// Monotonic per-specialization allocator of [`FrameId`] values
#[derive(Default)]
pub(super) struct FrameAlloc(u64);

impl FrameAlloc {
    pub(super) fn next(&mut self) -> FrameId {
        let id = FrameId(self.0);
        self.0 = self.0.checked_add(1).expect("frame id counter overflow");
        id
    }
}

/// The frames of local names, innermost first
pub type Env<'a> = Option<Rc<Frame<'a>>>;

/// An expression paired with the lexical environment its free local slots refer to
#[derive(Clone)]
pub struct Scoped<'a> {
    pub expr: &'a Expr,
    pub env: Env<'a>,
}

/// One frame of local names
pub struct Frame<'a> {
    /// Deterministic identity allocated by [`super::Spec`], or none for synthetic frames built
    /// purely for read-only shape analysis
    pub id: Option<FrameId>,
    pub slots: Vec<Bound<'a>>,
    /// Where the values of the frame come from
    pub from: Source<'a>,
    pub next: Env<'a>,
}

/// Where the values of a frame come from
pub enum Source<'a> {
    /// The walk does not say
    Unknown,
    /// Startup, which normalized them
    Startup,
    /// Each is a member of the scoped set expression, or a part of one
    MemberOf(Scoped<'a>),
    /// Each is a part of the value of the scoped expression
    PartOf(Scoped<'a>),
}

/// What a local name stands for
#[derive(Clone)]
pub enum Bound<'a> {
    /// A value
    Val(CoreVal),
    /// An argument TLC evaluates where the body uses it, never where it is passed: it is
    /// specialized at each use, in the state the use reads, which matches TLC's call-by-need
    /// for an argument with no effects (the only kind the specializer passes this way)
    Lazy(Scoped<'a>),
    /// An operator argument
    Op(Callable<'a>),
    /// A definition of the LET group whose frame holds it
    Let(&'a LetDef),
}

/// An operator a name or argument stands for
#[derive(Clone)]
pub enum Callable<'a> {
    Global(OpId),
    /// A LAMBDA, with the environment it was written in
    Lambda(&'a Lambda, Env<'a>),
    /// A LET definition taking arguments, with the environment of its group's frame
    Let(&'a LetDef, Env<'a>),
}

/// `env` with one more tracked frame of `slots`
pub(super) fn push<'a>(ids: &mut FrameAlloc, env: &Env<'a>, slots: Vec<Bound<'a>>) -> Env<'a> {
    push_from(ids, env, slots, Source::Unknown)
}

/// [`push`] of values that come `from` a place the walk knows
pub(super) fn push_from<'a>(
    ids: &mut FrameAlloc,
    env: &Env<'a>,
    slots: Vec<Bound<'a>>,
    from: Source<'a>,
) -> Env<'a> {
    Some(Rc::new(Frame {
        id: Some(ids.next()),
        slots,
        from,
        next: env.clone(),
    }))
}

/// `env` with the tracked frame of LET group `g`
pub(super) fn let_frame<'a>(ids: &mut FrameAlloc, g: &'a LetGroup, env: &Env<'a>) -> Env<'a> {
    push(ids, env, g.defs.iter().map(Bound::Let).collect())
}

/// `env` with an untracked frame for read-only shape analysis (`ShapeFrames`), never cached
pub(super) fn push_untracked<'a>(env: &Env<'a>, slots: Vec<Bound<'a>>) -> Env<'a> {
    push_untracked_from(env, slots, Source::Unknown)
}

/// [`push_untracked`] of values that come `from` a place the analysis knows
pub(super) fn push_untracked_from<'a>(
    env: &Env<'a>,
    slots: Vec<Bound<'a>>,
    from: Source<'a>,
) -> Env<'a> {
    Some(Rc::new(Frame {
        id: None,
        slots,
        from,
        next: env.clone(),
    }))
}

/// `env` with an untracked LET frame for read-only shape analysis (`ShapeFrames`)
pub(super) fn let_frame_untracked<'a>(g: &'a LetGroup, env: &Env<'a>) -> Env<'a> {
    push_untracked(env, g.defs.iter().map(Bound::Let).collect())
}

/// What `slot` names in `env`, with the environment whose innermost frame holds it, or none
/// for a slot past the environment, which the resolver never writes
pub fn lookup<'a>(env: &Env<'a>, slot: LocalSlot) -> Option<(Bound<'a>, Env<'a>)> {
    let mut at = env.clone();
    for _ in 0..slot.depth {
        at = at?.next.clone();
    }
    let frame = at.clone()?;
    let b = frame.slots.get(slot.idx as usize)?.clone();
    Some((b, at))
}

/// Complete evaluation context that governs a cached local's value and error behavior
#[derive(Clone, Debug)]
pub(super) struct NamedKey {
    pub frame: FrameId,
    pub idx: u32,
    pub mode: Mode,
    pub demand: Demand,
    pub raising: Raising,
    pub stage: FaultStage,
    pub phase: EffectPhase,
    pub searching: bool,
    pub changing: bool,
    pub unlisted: bool,
    pub primed: Vec<Option<CoreVal>>,
}

impl PartialEq for NamedKey {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            frame,
            idx,
            mode,
            demand,
            raising,
            stage,
            phase,
            searching,
            changing,
            unlisted,
            primed,
        } = self;
        *frame == other.frame
            && *idx == other.idx
            && *mode == other.mode
            && *demand == other.demand
            && *raising == other.raising
            && *stage == other.stage
            && *phase == other.phase
            && *searching == other.searching
            && *changing == other.changing
            && *unlisted == other.unlisted
            && *primed == other.primed
    }
}

impl Eq for NamedKey {}

/// A value a name was given where the walk stands, which every later use on the same path
/// under an identical [`NamedKey`] has
pub(super) struct Named {
    pub key: NamedKey,
    pub value: CoreVal,
}

#[cfg(test)]
mod tests {
    use warpspec_abi::FaultStage;
    use warpspec_value::canon::{NameTable, Tree};

    use super::{FrameAlloc, NamedKey, push, push_untracked};
    use crate::pipeline::core_ir::EffectPhase;
    use crate::pipeline::specialize::value::Demand;
    use crate::pipeline::specialize::{Mode, Raising};
    use crate::pipeline::types::CoreVal;

    #[test]
    fn frame_alloc_gives_unique_deterministic_ids_and_untracked_has_none() {
        let mut a = FrameAlloc::default();
        let mut b = FrameAlloc::default();
        let f0 = push(&mut a, &None, Vec::new()).unwrap();
        let f1 = push(&mut a, &Some(f0.clone()), Vec::new()).unwrap();
        let g0 = push(&mut b, &None, Vec::new()).unwrap();
        let g1 = push(&mut b, &Some(g0.clone()), Vec::new()).unwrap();
        assert_eq!(f0.id, g0.id);
        assert_eq!(f1.id, g1.id);
        assert_ne!(f0.id, f1.id);
        assert!(f0.id.is_some());
        let untracked = push_untracked(&None, Vec::new()).unwrap();
        assert_eq!(untracked.id, None);
    }

    #[test]
    fn named_key_distinguishes_every_context_field() {
        let mut ids = FrameAlloc::default();
        let f0 = ids.next();
        let f1 = ids.next();
        let tree = Tree::new(NameTable::new([]));
        let one = CoreVal::Static(tree.int(1));
        let two = CoreVal::Static(tree.int(2));
        let base = NamedKey {
            frame: f0,
            idx: 0,
            mode: Mode::Next,
            demand: Demand::Value,
            raising: Raising::Own,
            stage: FaultStage::Next,
            phase: EffectPhase::Successor,
            searching: false,
            changing: false,
            unlisted: false,
            primed: vec![Some(one.clone()), None],
        };
        assert_eq!(base, base.clone());
        let variants = [
            NamedKey {
                frame: f1,
                ..base.clone()
            },
            NamedKey {
                idx: 1,
                ..base.clone()
            },
            NamedKey {
                mode: Mode::Primed,
                ..base.clone()
            },
            NamedKey {
                demand: Demand::Truth("a conjunct"),
                ..base.clone()
            },
            NamedKey {
                demand: Demand::Invariant,
                ..base.clone()
            },
            NamedKey {
                raising: Raising::Entry,
                ..base.clone()
            },
            NamedKey {
                stage: FaultStage::Constraint,
                ..base.clone()
            },
            NamedKey {
                phase: EffectPhase::State,
                ..base.clone()
            },
            NamedKey {
                searching: true,
                ..base.clone()
            },
            NamedKey {
                changing: true,
                ..base.clone()
            },
            NamedKey {
                unlisted: true,
                ..base.clone()
            },
            NamedKey {
                primed: vec![Some(one), Some(two)],
                ..base.clone()
            },
        ];
        for diff in variants {
            assert_ne!(base, diff);
        }
    }
}
