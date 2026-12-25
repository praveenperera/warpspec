//! The environment of local names a walk evaluates in, as the resolved program's frames lay
//! them out: a global operator's parameters open the only frame of its body, a LET group's
//! definitions share one frame, and each bound of a quantifier, CHOOSE, filter, map or function
//! constructor, an `@` of an EXCEPT and a LAMBDA's parameters open one more

use std::cell::OnceCell;
use std::rc::Rc;

use warpspec_abi::FaultStage;
use warpspec_sema::hir::{Expr, Lambda, LetDef, LetGroup, LocalSlot, OpId};

use super::super::core_ir::EffectPhase;
use super::super::types::CoreVal;
use super::value::Demand;
use super::{Mode, Raising, St};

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
    /// Deterministic identity allocated by [`super::Spec`], or unset for synthetic frames built
    /// purely for read-only analysis until promoted by [`track_env`]
    id: OnceCell<FrameId>,
    pub slots: Vec<Bound<'a>>,
    /// Where the values of the frame come from
    pub from: Source<'a>,
    pub next: Env<'a>,
}

impl Frame<'_> {
    /// The frame's deterministic specialization identifier, or none if untracked
    pub(super) fn id(&self) -> Option<FrameId> {
        self.id.get().copied()
    }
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
        id: OnceCell::from(ids.next()),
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
/// unless promoted via [`track_env`]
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
        id: OnceCell::new(),
        slots,
        from,
        next: env.clone(),
    }))
}

/// `env` with an untracked LET frame for read-only shape analysis (`ShapeFrames`)
pub(super) fn let_frame_untracked<'a>(g: &'a LetGroup, env: &Env<'a>) -> Env<'a> {
    push_untracked(env, g.defs.iter().map(Bound::Let).collect())
}

/// Assigns deterministic [`FrameId`]s to any untracked frames reachable from `env` so
/// expressions compiled inside a `member_shape` reuse cached local evaluations across sibling
/// fields and branches that share the same frame
pub(super) fn track_env<'a>(ids: &mut FrameAlloc, env: &Env<'a>) {
    let mut at = env.as_ref();
    while let Some(frame) = at {
        if frame.id.get().is_some() {
            break;
        }
        let _ = frame.id.set(ids.next());
        for slot in &frame.slots {
            match slot {
                Bound::Lazy(scoped) => track_env(ids, &scoped.env),
                Bound::Op(Callable::Lambda(_, lenv)) | Bound::Op(Callable::Let(_, lenv)) => {
                    track_env(ids, lenv);
                }
                Bound::Val(_) | Bound::Let(_) | Bound::Op(Callable::Global(_)) => {}
            }
        }
        at = frame.next.as_ref();
    }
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

/// Primed-variable state that a cached local's evaluation depended on
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PrimedDeps {
    /// Expression reads no primed variables and cannot observe `Spec::changing`
    None,
    /// Expression can read only the listed primed variable slots (sorted by index)
    Slots {
        slots: Vec<(usize, Option<CoreVal>)>,
        changing: bool,
    },
    /// Conservative fallback when primed dependence cannot be bounded statically
    All {
        primed: Vec<Option<CoreVal>>,
        changing: bool,
    },
}

impl PrimedDeps {
    pub(super) fn matches(&self, st: &St, changing: bool) -> bool {
        match self {
            Self::None => true,
            Self::Slots {
                slots,
                changing: cached_changing,
            } => {
                *cached_changing == changing
                    && slots.iter().all(|(idx, val)| {
                        st.primed.get(*idx).and_then(Option::as_ref) == val.as_ref()
                    })
            }
            Self::All {
                primed,
                changing: cached_changing,
            } => *cached_changing == changing && *primed == st.primed,
        }
    }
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
    pub primed: PrimedDeps,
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
            primed,
        } = self;
        *frame == other.frame
            && *idx == other.idx
            && *mode == other.mode
            && *demand == other.demand
            && *raising == other.raising
            && *stage == other.stage
            && *phase == other.phase
            && *primed == other.primed
    }
}

impl Eq for NamedKey {}

/// Context at a local lookup site, matched against a cached [`Named`] entry
pub(super) struct LookupCtx<'a> {
    pub frame: FrameId,
    pub idx: u32,
    pub mode: Mode,
    pub demand: Demand,
    pub raising: Raising,
    pub stage: FaultStage,
    pub phase: EffectPhase,
    pub changing: bool,
    pub st: &'a St,
}

/// A value a name was given where the walk stands, which every later use on the same path
/// under a compatible [`LookupCtx`] has
pub(super) struct Named {
    pub key: NamedKey,
    pub value: CoreVal,
}

impl Named {
    /// Whether this dominating cached evaluation satisfies a later lookup under `ctx`
    pub(super) fn matches(&self, ctx: &LookupCtx<'_>) -> bool {
        let NamedKey {
            frame,
            idx,
            mode,
            demand,
            raising,
            stage,
            phase,
            primed,
        } = &self.key;
        let LookupCtx {
            frame: want_frame,
            idx: want_idx,
            mode: want_mode,
            demand: want_demand,
            raising: want_raising,
            stage: want_stage,
            phase: want_phase,
            changing,
            st,
        } = *ctx;
        *frame == want_frame
            && *idx == want_idx
            && *mode == want_mode
            && *stage == want_stage
            && *phase == want_phase
            && raising.satisfies(want_raising)
            && demand.satisfies(&self.value, want_demand)
            && primed.matches(st, changing)
    }
}

#[cfg(test)]
mod tests {
    use warpspec_abi::FaultStage;
    use warpspec_value::canon::{NameTable, Tree};

    use super::{
        FrameAlloc, FrameId, LookupCtx, Named, NamedKey, PrimedDeps, push, push_untracked,
        track_env,
    };
    use crate::pipeline::core_ir::{EffectPhase, TempId};
    use crate::pipeline::specialize::value::Demand;
    use crate::pipeline::specialize::{Mode, Raising, St};
    use crate::pipeline::types::{CoreVal, Sort};

    #[test]
    fn frame_alloc_gives_unique_deterministic_ids_and_untracked_has_none() {
        let mut a = FrameAlloc::default();
        let mut b = FrameAlloc::default();
        let f0 = push(&mut a, &None, Vec::new()).unwrap();
        let f1 = push(&mut a, &Some(f0.clone()), Vec::new()).unwrap();
        let g0 = push(&mut b, &None, Vec::new()).unwrap();
        let g1 = push(&mut b, &Some(g0.clone()), Vec::new()).unwrap();
        assert_eq!(f0.id(), g0.id());
        assert_eq!(f1.id(), g1.id());
        assert_ne!(f0.id(), f1.id());
        assert!(f0.id().is_some());
        let untracked = push_untracked(&None, Vec::new()).unwrap();
        assert_eq!(untracked.id(), None);
        let shared = Some(untracked.clone());
        track_env(&mut a, &shared);
        let tracked_id = untracked.id();
        assert!(tracked_id.is_some());
        // promoting the same shared frame again preserves its FrameId
        track_env(&mut a, &shared);
        assert_eq!(untracked.id(), tracked_id);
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
            primed: PrimedDeps::Slots {
                slots: vec![(0, Some(one.clone()))],
                changing: false,
            },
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
                primed: PrimedDeps::None,
                ..base.clone()
            },
            NamedKey {
                primed: PrimedDeps::Slots {
                    slots: vec![(0, Some(one.clone()))],
                    changing: true,
                },
                ..base.clone()
            },
            NamedKey {
                primed: PrimedDeps::Slots {
                    slots: vec![(0, Some(two.clone()))],
                    changing: false,
                },
                ..base.clone()
            },
            NamedKey {
                primed: PrimedDeps::All {
                    primed: vec![Some(one), Some(two)],
                    changing: false,
                },
                ..base.clone()
            },
        ];
        for diff in variants {
            assert_ne!(base, diff);
        }
    }

    #[test]
    fn named_matches_reuses_dominating_entries_and_blocks_incompatible_contexts() {
        let mut ids = FrameAlloc::default();
        let f0 = ids.next();
        let tree = Tree::new(NameTable::new([]));
        let one = CoreVal::Static(tree.int(1));
        let two = CoreVal::Static(tree.int(2));
        let truth_val = CoreVal::Static(tree.bool(true));
        let dynamic_val = CoreVal::Dynamic(TempId(0), Sort::Dynamic);

        let st_initial = St {
            mode: Mode::Next,
            primed: vec![None, None],
        };
        let st_v0_set = St {
            mode: Mode::Next,
            primed: vec![Some(one.clone()), None],
        };
        let st_both_set = St {
            mode: Mode::Next,
            primed: vec![Some(one.clone()), Some(two.clone())],
        };

        fn make_ctx<'a>(
            frame: FrameId,
            st: &'a St,
            demand: Demand,
            raising: Raising,
            changing: bool,
        ) -> LookupCtx<'a> {
            LookupCtx {
                frame,
                idx: 0,
                mode: st.mode,
                demand,
                raising,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                changing,
                st,
            }
        }

        // unprimed boolean entry dominates across primed assignments, changing, Truth labels,
        // Demand::Value, and inner Entry/Unordered raising
        let unprimed_bool = Named {
            key: NamedKey {
                frame: f0,
                idx: 0,
                mode: Mode::Next,
                demand: Demand::Truth("a conjunct"),
                raising: Raising::Own,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                primed: PrimedDeps::None,
            },
            value: truth_val.clone(),
        };
        assert!(unprimed_bool.matches(&make_ctx(
            f0,
            &st_both_set,
            Demand::Truth("an IF condition"),
            Raising::Entry,
            true
        )));
        assert!(unprimed_bool.matches(&make_ctx(
            f0,
            &st_both_set,
            Demand::Value,
            Raising::Unordered,
            true
        )));
        assert!(unprimed_bool.matches(&make_ctx(
            f0,
            &st_v0_set,
            Demand::Invariant,
            Raising::Own,
            false
        )));
        assert!(!unprimed_bool.matches(&make_ctx(
            f0,
            &st_initial,
            Demand::Assignment,
            Raising::Own,
            false
        )));

        // Entry entry never leaks outward to Own or Unordered
        let entry_cached = Named {
            key: NamedKey {
                frame: f0,
                idx: 0,
                mode: Mode::Next,
                demand: Demand::Value,
                raising: Raising::Entry,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                primed: PrimedDeps::None,
            },
            value: one.clone(),
        };
        assert!(entry_cached.matches(&make_ctx(
            f0,
            &st_both_set,
            Demand::Value,
            Raising::Entry,
            false
        )));
        assert!(!entry_cached.matches(&make_ctx(
            f0,
            &st_both_set,
            Demand::Value,
            Raising::Own,
            false
        )));
        assert!(!entry_cached.matches(&make_ctx(
            f0,
            &st_both_set,
            Demand::Value,
            Raising::Unordered,
            false
        )));

        // non-boolean Demand::Value entry is NOT reused for Demand::Truth or Demand::Invariant
        let non_bool = Named {
            key: NamedKey {
                frame: f0,
                idx: 0,
                mode: Mode::Next,
                demand: Demand::Value,
                raising: Raising::Own,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                primed: PrimedDeps::None,
            },
            value: dynamic_val,
        };
        assert!(non_bool.matches(&make_ctx(
            f0,
            &st_initial,
            Demand::Value,
            Raising::Own,
            false
        )));
        assert!(!non_bool.matches(&make_ctx(
            f0,
            &st_initial,
            Demand::Truth("an implication"),
            Raising::Own,
            false
        )));
        assert!(!non_bool.matches(&make_ctx(
            f0,
            &st_initial,
            Demand::Invariant,
            Raising::Own,
            false
        )));

        // primed entry keyed on slot 0 stays valid when slot 1 changes, invalidates when slot 0
        // or changing differs
        let primed_slot0 = Named {
            key: NamedKey {
                frame: f0,
                idx: 0,
                mode: Mode::Next,
                demand: Demand::Value,
                raising: Raising::Own,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                primed: PrimedDeps::Slots {
                    slots: vec![(0, Some(one))],
                    changing: false,
                },
            },
            value: two,
        };
        assert!(primed_slot0.matches(&make_ctx(
            f0,
            &st_v0_set,
            Demand::Value,
            Raising::Own,
            false
        )));
        assert!(primed_slot0.matches(&make_ctx(
            f0,
            &st_both_set,
            Demand::Value,
            Raising::Own,
            false
        )));
        assert!(!primed_slot0.matches(&make_ctx(
            f0,
            &st_initial,
            Demand::Value,
            Raising::Own,
            false
        )));
        assert!(!primed_slot0.matches(&make_ctx(
            f0,
            &st_v0_set,
            Demand::Value,
            Raising::Own,
            true
        )));
    }
}
