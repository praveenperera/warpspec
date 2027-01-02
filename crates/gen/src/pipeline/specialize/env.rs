//! The environment of local names a walk evaluates in, as the resolved program's frames lay
//! them out: a global operator's parameters open the only frame of its body, a LET group's
//! definitions share one frame, and each bound of a quantifier, CHOOSE, filter, map or function
//! constructor, an `@` of an EXCEPT and a LAMBDA's parameters open one more

use crate::pipeline::DeclineRule;
use std::cell::{Cell, OnceCell};
use std::rc::Rc;

use warpspec_abi::FaultStage;
use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Expr, Lambda, LetDef, LetGroup, LocalSlot, OpId};

use super::super::admission::Decline;
use super::super::analysis::{ExceptUpdate, FuncKind};
use super::super::core_ir::EffectPhase;
use super::super::types::CoreVal;
use super::entries::Evaluated;
use super::value::Demand;
use super::{Mode, Raising, SlotValue, Spec, St};

/// Unique deterministic identifier of a lexical frame within one [`super::Spec`] run
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FrameId(u64);

/// Monotonic per-specialization allocator of [`FrameId`] values, which also tell apart the
/// states a composition walks through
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
    evaluation: Evaluation,
    pub(super) slots: Vec<Bound<'a>>,
    /// Where the values of the frame come from
    pub(super) from: Source<'a>,
    pub next: Env<'a>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Evaluation {
    ActionLet,
    MayShare,
}

impl Frame<'_> {
    /// An action LET evaluates its definition anew, unlike a value LET
    pub(super) fn evaluates_per_use(&self) -> bool {
        self.evaluation == Evaluation::ActionLet
    }

    /// The frame's deterministic specialization identifier, or none if untracked
    pub(super) fn id(&self) -> Option<FrameId> {
        self.id.get().copied()
    }
}

/// Where the values of a frame come from
#[derive(Clone)]
pub(crate) enum Source<'a> {
    /// The walk does not say
    Unknown,
    /// Startup, which normalized them
    Startup,
    /// Each is a member of the scoped set expression, or a part of one
    MemberOf(Scoped<'a>),
    /// It is the value of the scoped expression
    ValueOf(Scoped<'a>),
    /// The value selected before this EXCEPT clause
    PartOf(ExceptUpdate<'a>, Env<'a>),
}

/// What a local name stands for
#[derive(Clone)]
pub(super) enum Bound<'a> {
    /// A value
    Val(Evaluated),
    /// An argument whose first value evaluation can change a later action walk
    Lazy(LazyArgument<'a>),
    /// An operator argument
    Op(Callable<'a>),
    /// A definition of the LET group whose frame holds it
    Let(&'a LetDef),
}

impl Bound<'_> {
    pub(super) fn value(v: CoreVal) -> Self {
        Self::Val(v.into())
    }
}

/// All aliases of a parameter share its possible uses. Only a dominating
/// [`Named`] entry proves that a particular value is available on this path
#[derive(Clone)]
pub struct LazyArgument<'a> {
    pub expr: &'a Expr,
    pub env: Env<'a>,
    /// Whether the body it is an argument of names it once, outside any binder
    pub once: bool,
    bound_loop_depth: u32,
    usage: Rc<Cell<ArgumentUse>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArgumentUse {
    Unevaluated,
    WalkedInLoop,
    MayHaveValue,
}

pub(super) struct ArgumentChange {
    usage: Rc<Cell<ArgumentUse>>,
    previous: ArgumentUse,
}

impl ArgumentChange {
    pub(super) fn undo(self) {
        self.usage.set(self.previous);
    }
}

impl<'a> LazyArgument<'a> {
    pub(super) fn new(expr: &'a Expr, env: &Env<'a>, bound_loop_depth: u32) -> Self {
        Self {
            expr,
            env: env.clone(),
            once: false,
            bound_loop_depth,
            usage: Rc::new(Cell::new(ArgumentUse::Unevaluated)),
        }
    }

    /// The argument of a parameter the body reads at most `once`
    pub(super) fn read_once(self, once: bool) -> Self {
        Self { once, ..self }
    }

    fn record(&self, spec: &mut Spec, next: ArgumentUse) -> ArgumentUse {
        let previous = self.usage.replace(next);
        if previous != next
            && let Some(changes) = &mut spec.changes
        {
            changes.arguments.push(ArgumentChange {
                usage: self.usage.clone(),
                previous,
            });
        }
        previous
    }

    pub(super) fn read(&self, spec: &mut Spec<'a>, st: &St) -> super::R<()> {
        if matches!(
            self.record(spec, ArgumentUse::MayHaveValue),
            ArgumentUse::WalkedInLoop
        ) && !spec.repeatable_guard(self.expr, &self.env, st)?
        {
            // the next iteration could see a value where the first saw an action
            return Self::uncertain();
        }
        Ok(())
    }

    pub(super) fn needs_value(&self, spec: &mut Spec) -> bool {
        if self.may_have_value() {
            return true;
        }
        if spec.loops > self.bound_loop_depth {
            self.record(spec, ArgumentUse::WalkedInLoop);
        }
        false
    }

    /// Whether an action in a loop was walked through it before any value read of it
    pub(super) fn walked_in_loop(&self) -> bool {
        matches!(self.usage.get(), ArgumentUse::WalkedInLoop)
    }

    pub(super) fn may_have_value(&self) -> bool {
        matches!(self.usage.get(), ArgumentUse::MayHaveValue)
    }

    /// Whether a use before this point, or an earlier turn of a loop, may share its value
    pub(super) fn used_before(&self, loops: u32) -> bool {
        self.may_have_value() || loops > self.bound_loop_depth
    }

    pub(super) fn uncertain<T>() -> super::R<T> {
        Err(super::Halt::Decline(Decline::check(
            DeclineRule::UnsupportedActionEntry
                .with_detail("an action argument evaluated as a value on only some paths"),
        )))
    }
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
    frame(ids, env, slots, from, Evaluation::MayShare)
}

fn frame<'a>(
    ids: &mut FrameAlloc,
    env: &Env<'a>,
    slots: Vec<Bound<'a>>,
    from: Source<'a>,
    evaluation: Evaluation,
) -> Env<'a> {
    Some(Rc::new(Frame {
        id: OnceCell::from(ids.next()),
        evaluation,
        slots,
        from,
        next: env.clone(),
    }))
}

impl<'a> Spec<'a> {
    /// Bind a LET walked for actions, not evaluated as a value
    pub(super) fn action_let_env(&mut self, group: &'a LetGroup, env: &Env<'a>) -> Env<'a> {
        Evaluation::ActionLet.bind(&mut self.frames, group, env)
    }
}

impl Evaluation {
    fn bind<'a>(self, ids: &mut FrameAlloc, g: &'a LetGroup, env: &Env<'a>) -> Env<'a> {
        self.bind_as(self == Evaluation::ActionLet, ids, g, env)
    }

    /// The frame of `g`, which TLC enumerated or evaluated as `walked` says. Startup also
    /// enumerates a LET of a property, whose definitions may still share their values
    pub(super) fn bind_as<'a>(
        self,
        walked: bool,
        ids: &mut FrameAlloc,
        g: &'a LetGroup,
        env: &Env<'a>,
    ) -> Env<'a> {
        frame(
            ids,
            env,
            g.bound(walked).map(Bound::Let).collect(),
            Source::Unknown,
            self,
        )
    }
}

/// `env` with the tracked frame of LET group `g`
pub(super) fn let_frame<'a>(ids: &mut FrameAlloc, g: &'a LetGroup, env: &Env<'a>) -> Env<'a> {
    Evaluation::MayShare.bind(ids, g, env)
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
        evaluation: Evaluation::MayShare,
        slots,
        from,
        next: env.clone(),
    }))
}

/// `env` with an untracked LET frame for read-only shape analysis (`ShapeFrames`)
pub(super) fn let_frame_untracked<'a>(g: &'a LetGroup, env: &Env<'a>) -> Env<'a> {
    push_untracked(env, g.bound(false).map(Bound::Let).collect())
}

/// Assigns deterministic [`FrameId`]s to any untracked frames reachable from `env` so
/// expressions compiled inside a [`SetForm`](crate::pipeline::analysis::SetForm) reuse cached
/// local evaluations across sibling fields and branches that share the same frame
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
pub(super) fn lookup<'a>(env: &Env<'a>, slot: LocalSlot) -> Option<(Bound<'a>, Env<'a>)> {
    let mut at = env.clone();
    for _ in 0..slot.depth {
        at = at?.next.clone();
    }
    let frame = at.clone()?;
    let b = frame.slots.get(slot.idx as usize)?.clone();
    Some((b, at))
}

/// `env` where each of `slots` holds `value`, in new frames from the innermost to the last that
/// holds one of them
pub(super) fn assuming<'a>(
    ids: &mut FrameAlloc,
    env: &Env<'a>,
    slots: &[LocalSlot],
    value: &CoreVal,
) -> Env<'a> {
    let Some(deepest) = slots.iter().map(|slot| slot.depth).max() else {
        return env.clone();
    };
    let frames: Vec<&Rc<Frame<'a>>> = std::iter::successors(env.as_ref(), |f| f.next.as_ref())
        .take(deepest as usize + 1)
        .collect();
    let outside = frames.last().and_then(|f| f.next.clone());
    frames
        .iter()
        .enumerate()
        .rev()
        .fold(outside, |next, (depth, old)| {
            let mut held = old.slots.clone();
            for slot in slots.iter().filter(|slot| slot.depth as usize == depth) {
                if let Some(bound) = held.get_mut(slot.idx as usize) {
                    *bound = Bound::value(value.clone());
                }
            }
            frame(ids, &next, held, old.from.clone(), old.evaluation)
        })
}

/// Primed-variable state that a cached local's evaluation actually observed
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PrimedDeps {
    /// Evaluation read no primed variables and could not observe `Spec::changing`
    None,
    /// Evaluation consulted the listed primed slots (sorted, deduplicated); `changing` is
    /// `Some(flag)` iff an unassigned slot was consulted so `Spec::changing` governed the
    /// fault cause
    Slots {
        slots: Vec<(usize, Option<SlotValue>)>,
        changing: Option<bool>,
    },
}

impl PrimedDeps {
    pub(super) fn matches(&self, st: &St, changing: bool) -> bool {
        match self {
            Self::None => true,
            Self::Slots {
                slots,
                changing: need,
            } => {
                need.is_none_or(|c| c == changing)
                    && slots.iter().all(|(idx, val)| {
                        st.primed
                            .get(*idx)
                            .and_then(Option::as_ref)
                            .map(|a| &a.held)
                            == val.as_ref()
                    })
            }
        }
    }
}

/// Primed-slot reads recorded dynamically while evaluating a cached local
#[derive(Default)]
pub(super) struct PrimedReads {
    slots: Vec<usize>,
    changing: bool,
}

#[derive(Clone, Copy)]
pub(super) struct ReadMark {
    slots: usize,
    changing: bool,
}

impl PrimedReads {
    /// Whether the evaluation read no primed slot
    pub(super) fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub(super) fn mark(&self) -> ReadMark {
        ReadMark {
            slots: self.slots.len(),
            changing: self.changing,
        }
    }

    pub(super) fn rewind(&mut self, mark: ReadMark) {
        self.slots.truncate(mark.slots);
        self.changing = mark.changing;
    }

    pub(super) fn record_slot(&mut self, idx: usize) {
        self.slots.push(idx);
    }

    pub(super) fn record_changing(&mut self) {
        self.changing = true;
    }

    pub(super) fn extend(&mut self, other: &Self) {
        self.slots.extend_from_slice(&other.slots);
        self.changing |= other.changing;
    }

    pub(super) fn extend_from_deps(&mut self, deps: &PrimedDeps) {
        match deps {
            PrimedDeps::None => {}
            PrimedDeps::Slots { slots, changing } => {
                self.slots.extend(slots.iter().map(|(idx, _)| *idx));
                if changing.is_some() {
                    self.changing = true;
                }
            }
        }
    }

    pub(super) fn into_deps(mut self, st: &St, changing: bool) -> PrimedDeps {
        if self.slots.is_empty() {
            debug_assert!(!self.changing);
            return PrimedDeps::None;
        }
        self.slots.sort_unstable();
        self.slots.dedup();
        let slots = self
            .slots
            .into_iter()
            .map(|idx| {
                (
                    idx,
                    st.primed
                        .get(idx)
                        .and_then(Option::as_ref)
                        .map(|a| a.held.clone()),
                )
            })
            .collect();
        PrimedDeps::Slots {
            slots,
            changing: self.changing.then_some(changing),
        }
    }
}

/// What a name used as a value stands for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NameId {
    /// The slot of a tracked frame
    Local(FrameId, u32),
    /// A global definition without parameters
    Global(OpId),
}

/// Complete evaluation context that governs a cached name's value and error behavior
#[derive(Clone, Debug)]
pub(super) struct NamedKey {
    pub name: NameId,
    pub mode: Mode,
    pub demand: Demand,
    pub target: FunctionTarget,
    pub raising: Raising,
    pub stage: FaultStage,
    pub phase: EffectPhase,
    /// The composition state unprimed variables named, if any
    pub before: Option<FrameId>,
    pub primed: PrimedDeps,
}

/// Context where a name is used, matched against a cached [`Named`] entry
pub(super) struct LookupCtx<'a> {
    pub name: NameId,
    pub mode: Mode,
    pub demand: Demand,
    pub target: FunctionTarget,
    pub raising: Raising,
    pub stage: FaultStage,
    pub phase: EffectPhase,
    pub changing: bool,
    pub st: &'a St<'a>,
}

/// A value a name was given where the walk stands, which every later use on the same path
/// under a compatible [`LookupCtx`] has
pub(super) struct Named {
    pub key: NamedKey,
    pub result: Evaluated,
}

impl Named {
    /// Whether this dominating cached evaluation satisfies a later lookup under `ctx`
    pub(super) fn matches(&self, ctx: &LookupCtx<'_>) -> bool {
        let NamedKey {
            name,
            mode,
            demand,
            target,
            raising,
            stage,
            phase,
            before,
            primed,
        } = &self.key;
        let LookupCtx {
            name: want_name,
            mode: want_mode,
            demand: want_demand,
            target: want_target,
            raising: want_raising,
            stage: want_stage,
            phase: want_phase,
            changing,
            st,
        } = *ctx;
        *name == want_name
            && *mode == want_mode
            && *stage == want_stage
            && *phase == want_phase
            && *before == st.before.id()
            && (*target == want_target || self.built_alike(want_target))
            && raising.satisfies(want_raising)
            && demand.satisfies(&self.result.value, want_demand)
            && primed.matches(st, changing)
    }

    /// Whether what is known of how TLC holds this value, which a use that builds functions
    /// gave, is also true as the target of an application, which leaves them unbuilt
    fn built_alike(&self, target: FunctionTarget) -> bool {
        match target {
            // entries the application did not select may still fail
            FunctionTarget::Reduce => false,
            FunctionTarget::KeepLazy => match self.result.func {
                FuncKind::NotFunction | FuncKind::Tuple | FuncKind::Record | FuncKind::Unknown => {
                    true
                }
                FuncKind::Listed
                | FuncKind::Interval
                | FuncKind::BuiltNonInterval
                | FuncKind::Built
                | FuncKind::LazyListed
                | FuncKind::LazyInterval
                | FuncKind::Lazy
                | FuncKind::NonInterval => false,
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use warpspec_abi::FaultStage;
    use warpspec_sema::evaluation::FunctionTarget;
    use warpspec_value::canon::{NameTable, Tree};

    use super::{
        FrameAlloc, FrameId, LookupCtx, NameId, Named, NamedKey, PrimedDeps, PrimedReads, push,
        push_untracked, track_env,
    };
    use crate::pipeline::core_ir::{EffectPhase, TempId};
    use crate::pipeline::specialize::value::Demand;
    use crate::pipeline::specialize::{Binding, Mode, Raising, St};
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
    fn named_matches_distinguishes_every_context_field() {
        let mut ids = FrameAlloc::default();
        let f0 = ids.next();
        let f1 = ids.next();
        let tree = Tree::new(NameTable::new([]));
        let one = CoreVal::Static(tree.int(1));
        let two = CoreVal::Static(tree.int(2));
        let dyn_val = CoreVal::Dynamic(TempId(0), Sort::Dynamic);

        let st_assigned_and_missing = St::new(
            Mode::Next,
            vec![Some(Binding::default().bind(one.clone())), None],
        );
        let st_primed_mode = St::new(
            Mode::Primed,
            vec![Some(Binding::default().bind(one.clone())), None],
        );
        let st_slot0_changed = St::new(
            Mode::Next,
            vec![Some(Binding::default().bind(two.clone())), None],
        );
        let st_slot1_assigned = St::new(
            Mode::Next,
            vec![
                Some(Binding::default().bind(one.clone())),
                Some(Binding::default().bind(two)),
            ],
        );

        let entry = Named {
            key: NamedKey {
                name: NameId::Local(f0, 0),
                mode: Mode::Next,
                demand: Demand::Value,
                target: FunctionTarget::Reduce,
                raising: Raising::Entry,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                before: None,
                primed: PrimedDeps::Slots {
                    slots: vec![(0, Some(one.into())), (1, None)],
                    changing: Some(false),
                },
            },
            result: dyn_val.into(),
        };
        let base_ctx = LookupCtx {
            name: NameId::Local(f0, 0),
            mode: Mode::Next,
            demand: Demand::Value,
            target: FunctionTarget::Reduce,
            raising: Raising::Entry,
            stage: FaultStage::Next,
            phase: EffectPhase::Successor,
            changing: false,
            st: &st_assigned_and_missing,
        };
        assert!(entry.matches(&base_ctx));

        // each field mutated individually must reject the match
        assert!(!entry.matches(&LookupCtx {
            name: NameId::Local(f1, 0),
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            name: NameId::Local(f0, 1),
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            mode: Mode::Primed,
            st: &st_primed_mode,
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            demand: Demand::Truth("a conjunct"),
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            demand: Demand::Truth("an invariant"),
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            demand: Demand::Assignment,
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            raising: Raising::Own,
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            stage: FaultStage::Constraint,
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            phase: EffectPhase::State,
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            st: &st_slot0_changed,
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            st: &st_slot1_assigned,
            ..base_ctx
        }));
        assert!(!entry.matches(&LookupCtx {
            changing: true,
            ..base_ctx
        }));
    }

    #[test]
    fn primed_reads_records_dedups_and_propagates_changing() {
        let tree = Tree::new(NameTable::new([]));
        let one = CoreVal::Static(tree.int(1));
        let st = St::new(
            Mode::Next,
            vec![Some(Binding::default().bind(one.clone())), None],
        );

        // empty reads become PrimedDeps::None
        assert_eq!(
            PrimedReads::default().into_deps(&st, true),
            PrimedDeps::None
        );

        // assigned-only reads sort/dedup slots and leave changing as None
        let mut assigned_only = PrimedReads::default();
        assigned_only.record_slot(0);
        assigned_only.record_slot(0);
        let deps_assigned = assigned_only.into_deps(&st, true);
        assert_eq!(
            deps_assigned,
            PrimedDeps::Slots {
                slots: vec![(0, Some(one.clone().into()))],
                changing: None,
            }
        );

        // unassigned read captures changing and propagates across extend / extend_from_deps
        let mut inner = PrimedReads::default();
        inner.record_slot(1);
        inner.record_changing();
        let deps_inner = inner.into_deps(&st, false);
        assert_eq!(
            deps_inner,
            PrimedDeps::Slots {
                slots: vec![(1, None)],
                changing: Some(false),
            }
        );

        let mut outer = PrimedReads::default();
        outer.extend_from_deps(&deps_assigned);
        outer.extend_from_deps(&deps_inner);
        let deps_outer = outer.into_deps(&st, false);
        assert_eq!(
            deps_outer,
            PrimedDeps::Slots {
                slots: vec![(0, Some(one.into())), (1, None)],
                changing: Some(false),
            }
        );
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

        let st_initial = St::new(Mode::Next, vec![None, None]);
        let st_v0_set = St::new(
            Mode::Next,
            vec![Some(Binding::default().bind(one.clone())), None],
        );
        let st_both_set = St::new(
            Mode::Next,
            vec![
                Some(Binding::default().bind(one.clone())),
                Some(Binding::default().bind(two.clone())),
            ],
        );

        fn make_ctx<'a>(
            frame: FrameId,
            st: &'a St<'a>,
            demand: Demand,
            raising: Raising,
            changing: bool,
        ) -> LookupCtx<'a> {
            LookupCtx {
                name: NameId::Local(frame, 0),
                mode: st.mode,
                demand,
                target: FunctionTarget::Reduce,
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
                name: NameId::Local(f0, 0),
                mode: Mode::Next,
                demand: Demand::Truth("a conjunct"),
                target: FunctionTarget::Reduce,
                raising: Raising::Own,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                before: None,
                primed: PrimedDeps::None,
            },
            result: truth_val.clone().into(),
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
            Demand::Truth("an invariant"),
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
                name: NameId::Local(f0, 0),
                mode: Mode::Next,
                demand: Demand::Value,
                target: FunctionTarget::Reduce,
                raising: Raising::Entry,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                before: None,
                primed: PrimedDeps::None,
            },
            result: one.clone().into(),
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

        // non-boolean Demand::Value entry is NOT reused for Demand::Truth or Demand::Truth("an invariant")
        let non_bool = Named {
            key: NamedKey {
                name: NameId::Local(f0, 0),
                mode: Mode::Next,
                demand: Demand::Value,
                target: FunctionTarget::Reduce,
                raising: Raising::Own,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                before: None,
                primed: PrimedDeps::None,
            },
            result: dynamic_val.into(),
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
            Demand::Truth("an invariant"),
            Raising::Own,
            false
        )));

        // primed entry keyed on assigned slot 0 stays valid when slot 1 or changing changes,
        // and invalidates when slot 0 differs
        let primed_slot0 = Named {
            key: NamedKey {
                name: NameId::Local(f0, 0),
                mode: Mode::Next,
                demand: Demand::Value,
                target: FunctionTarget::Reduce,
                raising: Raising::Own,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                before: None,
                primed: PrimedDeps::Slots {
                    slots: vec![(0, Some(one.into()))],
                    changing: None,
                },
            },
            result: two.clone().into(),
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
        assert!(primed_slot0.matches(&make_ctx(f0, &st_v0_set, Demand::Value, Raising::Own, true)));
        assert!(!primed_slot0.matches(&make_ctx(
            f0,
            &st_initial,
            Demand::Value,
            Raising::Own,
            false
        )));

        // primed entry that observed an unassigned slot also invalidates when changing flips
        let primed_unassigned = Named {
            key: NamedKey {
                name: NameId::Local(f0, 0),
                mode: Mode::Next,
                demand: Demand::Value,
                target: FunctionTarget::Reduce,
                raising: Raising::Own,
                stage: FaultStage::Next,
                phase: EffectPhase::Successor,
                before: None,
                primed: PrimedDeps::Slots {
                    slots: vec![(1, None)],
                    changing: Some(false),
                },
            },
            result: two.into(),
        };
        assert!(primed_unassigned.matches(&make_ctx(
            f0,
            &st_v0_set,
            Demand::Value,
            Raising::Own,
            false
        )));
        assert!(!primed_unassigned.matches(&make_ctx(
            f0,
            &st_v0_set,
            Demand::Value,
            Raising::Own,
            true
        )));
        assert!(!primed_unassigned.matches(&make_ctx(
            f0,
            &st_both_set,
            Demand::Value,
            Raising::Own,
            false
        )));
    }
}
