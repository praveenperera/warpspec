//! The only constructors of an evaluation's result, and every primitive operation on values
//!
//! An evaluation step is a [`Flow`]: every way it may end on some path, each a
//! [`Outcome::Return`] with its value and the path's context, a [`Outcome::Fault`] where TLC
//! stops with an error, or a [`Outcome::Prune`] where an action's guard is false. A construct
//! the analysis cannot follow is no outcome at all but a [`Halt`] that ends the whole analysis.
//! A flow's outcomes are built only here, by a primitive that states the success it covers
//! and the faults it checks: the rule dispatch in [`super::rules`] composes flows but cannot
//! make a value up. Where a primitive needs proof about an operand, such as that it is a
//! Boolean, a sequence, a set enumerated in TLC's normalized order, an operator of the right
//! arity or a value TLC prints as the canonical text, it takes a witness only a converter
//! here builds ([`BooleanResult`], [`AsSequence`], [`NormalizedMembers`], [`Callable`],
//! [`Renderable`]); the converter returns the operand's faults beside the witness, never
//! instead of a success
//!
//! Canonical operands go through the shared canonical operators (`warpspec_value::canon::ops`
//! and `warpspec_value::integer`), whose errors are TLC's and whose declines mean TLC's answer
//! depends on how its heap holds a value. Abstract operands (an integer interval, a sequence
//! or set known by its size) have a transfer only where its success cover and error predicate
//! are written out here; anything else halts

#![deny(clippy::wildcard_enum_match_arm)]

use std::cell::RefCell;
use std::rc::Rc;

use warpspec_sema::evaluation::{
    AfterAssigned, Constructor, Entry, FunctionTarget, JavaOperator, Walk,
};
use warpspec_sema::hir::{Expr, ExprId, ExprKind, Lambda, LetGroup, LocalSlot, OpId, VarId};
use warpspec_sema::overrides::BagCheck;
use warpspec_sema::plan::ResolvedProgram;
use warpspec_value::canon::{
    CanonValue, CheckError, Decline, FcnClass, Lockstep, Name, Node, OpError, RankedFields, Sort,
    SortId, Sorts, Store, Tree, WalkEnd, ops,
};
use warpspec_value::error::ResourceStop;
use warpspec_value::integer::Division;

use super::domain::{
    Cover, EXACT_LIMIT, INT_MAX, INT_MIN, Iv, Keyed, Keys, Lazy, POSITION_LIMIT, Val,
};
use super::facts::{Behind, Delegates, Listing, Powersets, SetFacts, Shown, is_set};
use super::proof::{Operation, Unproven};
use crate::pipeline::types::{DeclineReason, EffectSummary};

/// Members a set the analysis builds one by one may have; a larger interval is kept as a set
/// known by its size, and any other larger set is a [`Halt::Gap`]
pub(crate) const MEMBER_LIMIT: usize = 4096;

/// Paths of one step compared with one another to drop those that say the same
const DISTINCT_LIMIT: usize = 1024;

/// Members of a set filter whose test may go either way that it follows one choice at a time,
/// which keeps what a later construct reads from the set exact
const UNSURE_LIMIT: usize = 4;

/// Why the analysis stops without a result
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Halt {
    /// A single root expanded past the compiler budget
    Expansion(warpspec_lir::budget::BudgetExceeded),
    /// The canonical value format cannot encode a mathematical integer
    IntegerWidth,
    /// A construct or value the analysis does not follow exactly
    Gap { expr: ExprId, why: String },
    /// TLC's result depends on the Java class, heap order or lazy form of a value (Class C)
    Identity { expr: ExprId, why: String },
    /// An effect no compiled runtime performs, or whose order the input cannot fix
    Effect { expr: ExprId, why: String },
    /// A limit of the engine stopped a value the analysis builds, which TLC would build
    Resource { expr: ExprId, stop: ResourceStop },
    /// Nothing proves TLC does an operation here within `-maxSetSize`, or in the form the
    /// compiled value assumes ([`super::proof::require`])
    Unproven { expr: ExprId, why: Unproven },
    /// What the SYMMETRY's images of a state's values have no compiled form for
    Symmetry(DeclineReason),
    /// Nothing shows that the calls of the recursive definition `name` end
    Recursion { name: String },
}

/// A step of the analysis, or why it stops
pub(crate) type R<T> = Result<T, Halt>;

pub(crate) fn gap<T>(at: &Expr, why: impl Into<String>) -> R<T> {
    Err(Halt::Gap {
        expr: at.id(),
        why: why.into(),
    })
}

/// A value past what the analysis lists, such as a set of more than [`MEMBER_LIMIT`]
/// members: an engine limit, so it stops on a typed resource limit, never a missing feature
pub(crate) fn too_large<T>(at: &Expr, what: &'static str, size: usize) -> R<T> {
    Err(Halt::Resource {
        expr: at.id(),
        stop: ResourceStop::TooLarge {
            what,
            size: u64::try_from(size).unwrap_or(u64::MAX),
        },
    })
}

/// Stops where the members of `l` are needed one by one: on the typed resource limit of a
/// product whose size is known, else as the gap `why`
fn unlisted<T>(at: &Expr, l: &Lazy, why: &str) -> R<T> {
    match l.product_size() {
        Some((what, size)) => too_large(at, what, size),
        None => gap(at, why),
    }
}

/// Requires the proof [`super::proof::require`] gives that TLC does `op` with a value held as
/// `facts` say, or stops at `at`
pub(crate) fn proven(
    at: &Expr,
    op: Operation,
    facts: Option<&SetFacts>,
    max_set_size: u64,
) -> R<()> {
    super::proof::require(op, facts, max_set_size)
        .map_err(|why| Halt::Unproven { expr: at.id(), why })
}

pub(crate) fn identity<T>(at: &Expr, why: impl Into<String>) -> R<T> {
    Err(Halt::Identity {
        expr: at.id(),
        why: why.into(),
    })
}

/// What one expression's evaluations may do, over every context the analysis reached it in
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Summary {
    /// Some evaluation may stop with TLC's error
    pub may_fault: bool,
    /// The effects some evaluation may perform, before an error or a pruned guard included
    pub effects: EffectSummary,
}

impl Summary {
    /// Both summaries' behaviors
    pub fn join(self, o: Summary) -> Summary {
        Summary {
            may_fault: self.may_fault || o.may_fault,
            effects: self.effects.join(o.effects),
        }
    }
}

// ---- frames ----

/// How the uses of a zero-argument LET definition share its value
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Uses {
    /// Each use evaluates it again, in a LET an action holds
    Own,
    /// TLC keeps the value of the first use (`LazyValue`), in a LET it evaluates for a value
    Shared,
}

/// What one local slot holds
#[derive(Clone)]
pub(crate) enum Binding<'p> {
    /// A bound variable's value, computed when it was bound, held as the facts say
    Val(Val, SetFacts),
    /// An operator argument, evaluated where it is used, in its caller's frames and the
    /// state of the use
    Deferred { e: &'p Expr, env: Env<'p> },
    /// Definition `idx` of the LET group whose frame holds this slot
    Def {
        group: &'p LetGroup,
        idx: usize,
        uses: Uses,
        /// Whether every global operator it applies gives one value for one state and arguments
        settled: bool,
    },
    /// An operator handed to an operator parameter
    Op(Closure<'p>),
}

/// An operator a parameter is bound to
#[derive(Clone)]
pub(crate) enum Closure<'p> {
    Global(OpId),
    Lambda(&'p Lambda, Env<'p>),
    /// Definition `idx` of a LET group, whose frame is `frame`
    Def {
        group: &'p LetGroup,
        idx: usize,
        frame: Env<'p>,
    },
}

/// What a zero-argument LET definition evaluated to in its frame, kept so every use reads
/// the one value TLC computes
#[derive(Clone)]
#[expect(
    clippy::large_enum_variant,
    reason = "nearly every one holds a value, so boxing its facts would allocate for each"
)]
pub(crate) enum Memo {
    Ret(Val, EffectSummary, SetFacts),
    Fault(ExprId, EffectSummary),
}

#[derive(Clone)]
struct Frame<'p> {
    stable: Vec<bool>,
    slots: Vec<Binding<'p>>,
    parent: Env<'p>,
    memo: RefCell<Vec<Option<Rc<Vec<Memo>>>>>,
}

/// The local frames, innermost first
#[derive(Clone, Default)]
pub(crate) struct Env<'p>(Option<Rc<Frame<'p>>>);

impl<'p> Env<'p> {
    /// These frames with one more holding `slots`
    pub fn push(&self, slots: Vec<Binding<'p>>) -> Env<'p> {
        let n = slots.len();
        let mut stable: Vec<bool> = Vec::with_capacity(n);
        for slot in &slots {
            stable.push(match slot {
                Binding::Val(..) => true,
                Binding::Def {
                    group,
                    idx,
                    settled,
                    ..
                } => {
                    let def = &group.defs[*idx];
                    let of = |s: LocalSlot| match s.depth.checked_sub(1) {
                        // a definition reads the ones before it in its own frame
                        None => stable.get(s.idx as usize) == Some(&true),
                        Some(depth) => self
                            .lookup(LocalSlot { depth, idx: s.idx })
                            .is_some_and(|(_, env)| env.stable(s.idx as usize)),
                    };
                    def.memo || def.memo_with(of, *settled)
                }
                // an argument that only names a stable binding reads nothing else
                Binding::Deferred { e, env } => {
                    if let ExprKind::Local(s) = &e.kind {
                        (env.lookup(*s)).is_some_and(|(_, frames)| frames.stable(s.idx as usize))
                    } else {
                        matches!(e.kind, ExprKind::Lit(_) | ExprKind::Const(_))
                    }
                }
                Binding::Op(_) => false,
            });
        }
        Env(Some(Rc::new(Frame {
            stable,
            slots,
            parent: self.clone(),
            memo: RefCell::new(vec![None; n]),
        })))
    }

    /// These frames with the innermost one holding `slots` instead
    pub fn replaced(&self, slots: Vec<Binding<'p>>) -> Env<'p> {
        match &self.0 {
            Some(f) => f.parent.push(slots),
            None => self.push(slots),
        }
    }

    /// What slot `s` holds, with the frames from the one holding it outwards
    pub fn lookup(&self, s: LocalSlot) -> Option<(Binding<'p>, Env<'p>)> {
        let mut at = self.clone();
        for _ in 0..s.depth {
            let parent = at.0.as_ref()?.parent.clone();
            at = parent;
        }
        let b = at.0.as_ref()?.slots.get(s.idx as usize)?.clone();
        Some((b, at))
    }

    /// This binding sees only the fixed current state and enclosing stable bindings
    pub fn stable(&self, idx: usize) -> bool {
        self.0
            .as_ref()
            .is_some_and(|f| f.stable.get(idx) == Some(&true))
    }

    /// The kept value of slot `idx` of the innermost frame
    pub fn memo(&self, idx: usize) -> Option<Rc<Vec<Memo>>> {
        self.0.as_ref()?.memo.borrow().get(idx).cloned().flatten()
    }

    /// Keeps the value of slot `idx` of the innermost frame
    pub fn keep(&self, idx: usize, m: Rc<Vec<Memo>>) {
        if let Some(f) = &self.0
            && let Some(slot) = f.memo.borrow_mut().get_mut(idx)
        {
            *slot = Some(m);
        }
    }

    /// These frames where slot `s` keeps only `m`, for the rest of a path that read that value
    fn pinned(&self, s: LocalSlot, m: Memo) -> Env<'p> {
        let Some(frame) = &self.0 else {
            return self.clone();
        };
        let mut frame = Frame::clone(frame);
        match s.depth.checked_sub(1) {
            Some(depth) => frame.parent = frame.parent.pinned(LocalSlot { depth, idx: s.idx }, m),
            None => {
                if let Some(slot) = frame.memo.get_mut().get_mut(s.idx as usize) {
                    *slot = Some(Rc::new(vec![m]));
                }
            }
        }
        Env(Some(Rc::new(frame)))
    }
}

// ---- contexts ----

/// A state variable on one path
#[derive(Clone, Debug, PartialEq, Eq)]
#[expect(
    clippy::large_enum_variant,
    reason = "nearly every one holds a value, so boxing its facts would allocate for each"
)]
pub(crate) enum Slot {
    Unassigned,
    /// Holding this value, held as the facts say
    Assigned(Val, SetFacts),
}

/// The slots of a state whose every variable holds a value, held as its facts say
fn slots(st: Vec<(Val, SetFacts)>) -> Vec<Slot> {
    st.into_iter()
        .map(|(v, facts)| Slot::Assigned(v, facts))
        .collect()
}

/// Which variables an `x = e` or `x \in S` assigns
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Target {
    /// The unprimed variables, as `Init` assigns them
    Init,
    /// The primed variables, as `Next` assigns them
    Next,
    /// None: a value, invariant or constraint
    Neither,
}

/// Where an expression is evaluated on one path: its frames, the state its unprimed variables
/// read, the next state its primed ones read, what it assigns, and the effects the path has
/// performed
#[derive(Clone)]
pub(crate) struct Cx<'p> {
    pub env: Env<'p>,
    cur: Rc<Vec<Slot>>,
    next: Option<Rc<Vec<Slot>>>,
    target: Target,
    /// Whether the state read is a next state reached through a prime
    primed: bool,
    effects: EffectSummary,
    guards: Guards,
}

/// The bounds the comparisons a path took prove of the integers its variables hold: past
/// `y < N`, `y` is below `N` wherever the path reads it, and past `f[k] < N` the value of `f`
/// at `k` is. Every read of a variable meets them, and a value kept for other paths (a LET
/// definition's) is evaluated without them
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Guards(Option<Rc<Vec<(Spot, Sides)>>>);

/// An integer a comparison reads: a state variable, a value at fixed keys inside it, or the
/// size of either
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Spot {
    pub var: VarId,
    /// The keys applied to the variable in turn, a field's name as its string
    pub keys: Vec<CanonValue>,
    /// Whether the integer is the value's `Len` or `Cardinality` rather than the value
    pub size: bool,
}

impl Cx<'_> {
    /// Whether what follows on this path goes as on `o` but for what their comparisons proved
    fn continues_as(&self, o: &Self) -> bool {
        let same = |a: &Option<Rc<Vec<Slot>>>, b: &Option<Rc<Vec<Slot>>>| match (a, b) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            (None, None) => true,
            (Some(_), None) | (None, Some(_)) => false,
        };
        let frames = match (&self.env.0, &o.env.0) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            (None, None) => true,
            (Some(_), None) | (None, Some(_)) => false,
        };
        frames
            && Rc::ptr_eq(&self.cur, &o.cur)
            && same(&self.next, &o.next)
            && self.target == o.target
            && self.primed == o.primed
            && self.effects == o.effects
    }
}

impl Guards {
    fn all(&self) -> &[(Spot, Sides)] {
        self.0.as_deref().map_or(&[], Vec::as_slice)
    }

    /// Both hold
    fn meet(&self, o: &Guards) -> Guards {
        let mut all = self.all().to_vec();
        for (spot, sides) in o.all() {
            match all.iter_mut().find(|(s, _)| s == spot) {
                Some((_, old)) => *old = old.meet(*sides),
                None => all.push((spot.clone(), *sides)),
            }
        }
        Guards((!all.is_empty()).then(|| Rc::new(all)))
    }

    /// Only what holds either way
    fn either(&self, o: &Guards) -> Guards {
        let all: Vec<_> = self
            .all()
            .iter()
            .filter_map(|(spot, sides)| {
                let (_, other) = o.all().iter().find(|(s, _)| s == spot)?;
                Some((spot.clone(), sides.either(*other)))
            })
            .collect();
        Guards((!all.is_empty()).then(|| Rc::new(all)))
    }
}

/// The counts of a function a Bags method takes
#[derive(Clone, Copy)]
struct Counts {
    bounds: Bounds,
    /// Some key surely holds no positive integer
    unfit: bool,
}

/// What integers the counts of a function are
#[derive(Clone, Copy)]
enum Bounds {
    /// It has no key, and so no count
    Empty,
    /// Every one is an integer of this interval
    Within(Iv),
    /// Some may be no integer
    Unknown,
}

impl Counts {
    const NONE: Counts = Counts {
        bounds: Bounds::Empty,
        unfit: false,
    };
    const UNKNOWN: Counts = Counts {
        bounds: Bounds::Unknown,
        unfit: false,
    };

    fn of(v: &Val) -> Counts {
        match v {
            Val::Canon(c) => Keyed::of(c).map_or(Counts::UNKNOWN, |k| Counts::held(k.vals())),
            Val::Keyed(k) => Counts::held(k.vals()),
            Val::Seq { elem: None, .. } => Counts::NONE,
            Val::Seq {
                len,
                elem: Some(elem),
            } => {
                let one = Counts::at(elem);
                Counts {
                    // a sequence that may be empty surely holds no element
                    unfit: one.unfit && len.min() >= 1,
                    ..one
                }
            }
            Val::Int(_) | Val::Set { .. } | Val::Atoms(_) | Val::Lazy(_) => Counts::UNKNOWN,
        }
    }

    /// The counts of a function with a key for each of `vals`, which covers its value
    fn held(vals: &[Cover]) -> Counts {
        vals.iter()
            .map(Counts::at)
            .fold(Counts::NONE, |a, b| Counts {
                bounds: match (a.bounds, b.bounds) {
                    (Bounds::Empty, x) | (x, Bounds::Empty) => x,
                    (Bounds::Within(x), Bounds::Within(y)) => Bounds::Within(x.join(y)),
                    (Bounds::Unknown, _) | (_, Bounds::Unknown) => Bounds::Unknown,
                },
                unfit: a.unfit || b.unfit,
            })
    }

    /// The count `c` covers
    fn at(c: &Cover) -> Counts {
        let integers = |vs: &[CanonValue]| -> Vec<Option<i64>> {
            let int = |v: &CanonValue| match v.node() {
                Node::Int(n) => Some(i64::from(n)),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            };
            vs.iter().map(int).collect()
        };
        match c {
            Cover::Int(iv) => Counts {
                bounds: Bounds::Within(*iv),
                unfit: iv.max() < 1,
            },
            Cover::Exact(vs) => {
                let ns = integers(vs);
                Counts {
                    bounds: match (
                        ns.iter().all(Option::is_some),
                        Iv::enclosing(ns.iter().copied().flatten()),
                    ) {
                        (true, Some(iv)) => Bounds::Within(iv),
                        (true | false, _) => Bounds::Unknown,
                    },
                    unfit: ns.iter().all(|n| n.is_none_or(|n| n < 1)),
                }
            }
            Cover::Atoms(_) | Cover::Set { .. } | Cover::Seq { .. } | Cover::Keyed(_) => Counts {
                bounds: Bounds::Unknown,
                unfit: true,
            },
        }
    }

    /// Whether every count is a positive integer
    fn positive(self) -> bool {
        match self.bounds {
            Bounds::Empty => true,
            Bounds::Within(iv) => iv.min() >= 1,
            Bounds::Unknown => false,
        }
    }
}

/// The bounds comparisons proved of one variable, none on a side none did
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Sides {
    least: Option<i64>,
    most: Option<i64>,
}

impl Sides {
    /// What `v op limit` proves of `v`. A side `limit` holds open proves nothing: it stands
    /// for TLC's limit, which bounds every integer
    fn of(op: IntCmp, limit: Iv) -> Sides {
        let below = |by: i64| Sides {
            least: None,
            most: (!limit.open_hi).then(|| limit.hi.saturating_sub(by)),
        };
        let above = |by: i64| Sides {
            least: (!limit.open_lo).then(|| limit.lo.saturating_add(by)),
            most: None,
        };
        match op {
            IntCmp::Lt => below(1),
            IntCmp::Le => below(0),
            IntCmp::Gt => above(1),
            IntCmp::Ge => above(0),
        }
    }

    /// Both hold
    fn meet(self, o: Sides) -> Sides {
        let tighter = |a: Option<i64>, b: Option<i64>, pick: fn(i64, i64) -> i64| match (a, b) {
            (Some(a), Some(b)) => Some(pick(a, b)),
            (one, None) | (None, one) => one,
        };
        Sides {
            least: tighter(self.least, o.least, i64::max),
            most: tighter(self.most, o.most, i64::min),
        }
    }

    /// What holds where either's bounds do
    fn either(self, o: Sides) -> Sides {
        Sides {
            least: self.least.zip(o.least).map(|(a, b)| a.min(b)),
            most: self.most.zip(o.most).map(|(a, b)| a.max(b)),
        }
    }

    /// Whether `n` is within these bounds
    fn hold(self, n: i64) -> bool {
        self.least.is_none_or(|least| least <= n) && self.most.is_none_or(|most| n <= most)
    }

    /// The integers of `iv` within these bounds, or `iv` itself where none is, which no path
    /// a comparison allows meets
    fn within(self, iv: Iv) -> Iv {
        let mut out = iv;
        if let Some(n) = self.most
            && n < out.max()
        {
            (out.hi, out.open_hi) = (n, false);
            // an open side's seed is no bound
            out.lo = match out.open_lo {
                true => out.lo.min(n),
                false => out.lo,
            };
        }
        if let Some(n) = self.least
            && n > out.min()
        {
            (out.lo, out.open_lo) = (n, false);
            out.hi = match out.open_hi {
                true => out.hi.max(n),
                false => out.hi,
            };
        }
        match out.lo <= out.hi {
            true => out,
            false => iv,
        }
    }
}

impl<'p> Cx<'p> {
    /// Evaluating `Init`: no variable has a value yet
    pub fn init(nvars: usize) -> Self {
        Cx {
            env: Env::default(),
            cur: Rc::new(vec![Slot::Unassigned; nvars]),
            next: None,
            target: Target::Init,
            primed: false,
            effects: EffectSummary::default(),
            guards: Guards::default(),
        }
    }

    /// Evaluating `Next` from the state `pre`, each value held as its facts say
    pub fn next(pre: Vec<(Val, SetFacts)>) -> Self {
        let n = pre.len();
        Cx {
            env: Env::default(),
            cur: Rc::new(slots(pre)),
            next: Some(Rc::new(vec![Slot::Unassigned; n])),
            target: Target::Next,
            primed: false,
            effects: EffectSummary::default(),
            guards: Guards::default(),
        }
    }

    /// Evaluating a state predicate or value on the state `st`, each value held as its facts
    /// say
    pub fn state(st: Vec<(Val, SetFacts)>) -> Self {
        Cx {
            env: Env::default(),
            cur: Rc::new(slots(st)),
            next: None,
            target: Target::Neither,
            primed: false,
            effects: EffectSummary::default(),
            guards: Guards::default(),
        }
    }

    /// Evaluating an action predicate on the step from `pre` to `post`, each value held as its
    /// facts say
    pub fn step(pre: Vec<(Val, SetFacts)>, post: Vec<(Val, SetFacts)>) -> Self {
        Cx {
            env: Env::default(),
            cur: Rc::new(slots(pre)),
            next: Some(Rc::new(slots(post))),
            target: Target::Neither,
            primed: false,
            effects: EffectSummary::default(),
            guards: Guards::default(),
        }
    }

    /// Searching an ENABLED's witness from the state this path reads, with no successor
    /// variable assigned yet
    pub fn searching(&self) -> Self {
        Cx {
            next: Some(Rc::new(vec![Slot::Unassigned; self.cur.len()])),
            target: Target::Next,
            ..self.clone()
        }
    }

    /// The same path in other frames
    pub fn with_env(&self, env: Env<'p>) -> Self {
        Cx {
            env,
            ..self.clone()
        }
    }

    /// Select the action continuation from the actual slots on this path
    pub fn entry(&self, after: AfterAssigned) -> Entry {
        let (walk, slots) = match self.target {
            Target::Init => (Walk::Init, &self.cur),
            Target::Next => (Walk::Next(after), self.next.as_ref().expect("next slots")),
            Target::Neither => return Entry::Value,
        };
        walk.entry(slots, |s| matches!(s, Slot::Assigned(..)))
    }

    /// What `x = e` or `x' = e` assigns here
    pub fn target(&self) -> Target {
        self.target
    }

    /// The slot of `v` an assignment here would fill, if it is still empty
    pub fn unassigned_target(&self, v: VarId) -> bool {
        let slots = match self.target {
            Target::Init => Some(&self.cur),
            Target::Next => self.next.as_ref(),
            Target::Neither => None,
        };
        slots.is_some_and(|s| s.get(v.index()) == Some(&Slot::Unassigned))
    }

    /// The same path evaluating `e'`: the next state is the one read, nothing is assigned,
    /// and no further next state exists
    pub fn primed(&self, at: &Expr) -> R<Self> {
        match &self.next {
            Some(n) => Ok(Cx {
                env: self.env.clone(),
                cur: n.clone(),
                next: None,
                target: Target::Neither,
                primed: true,
                effects: self.effects,
                // they bound the variables of the state read before the prime
                guards: Guards::default(),
            }),
            None => gap(at, "a prime where no next state is defined"),
        }
    }

    /// The path as it was before any comparison on it bounded a variable, for a value other
    /// paths read as well
    pub fn unguarded(&self) -> Self {
        self.guarded_by(Guards::default())
    }

    /// The same path knowing only `guards` of its variables
    fn guarded_by(&self, guards: Guards) -> Self {
        Cx {
            guards,
            ..self.clone()
        }
    }

    /// What the comparisons on the path proved of its variables
    pub fn guards(&self) -> Guards {
        self.guards.clone()
    }

    /// The path past `spot op limit`. An exact variable has no side to tighten: its value
    /// already answered the comparison
    fn compared(&self, spot: Spot, op: IntCmp, limit: Iv) -> Self {
        match self.cur.get(spot.var.index()) {
            Some(Slot::Assigned(Val::Canon(_), _) | Slot::Unassigned) | None => {
                return self.clone();
            }
            Some(Slot::Assigned(..)) => {}
        }
        let one = Guards(Some(Rc::new(vec![(spot, Sides::of(op, limit))])));
        self.guarded_by(self.guards.meet(&one))
    }

    /// Whether evaluation here reads one fixed state pair, so a LET definition that reads
    /// no primed variable has one value wherever its frame is used
    pub fn fixed(&self) -> bool {
        self.target != Target::Init && !self.primed
    }

    /// The path's context with `inner`'s effects, after evaluating something in a derived
    /// context that changed nothing else
    pub fn after(&self, inner: &Cx<'p>) -> Self {
        Cx {
            effects: inner.effects,
            ..self.clone()
        }
    }

    /// How each variable of the assigned state of `target` is held, or none where a variable
    /// is left unassigned
    pub fn assigned_facts(&self) -> Option<Vec<SetFacts>> {
        let slots = match self.target {
            Target::Init => &self.cur,
            Target::Next => self.next.as_ref()?,
            Target::Neither => return None,
        };
        slots
            .iter()
            .map(|s| match s {
                Slot::Assigned(_, facts) => Some(*facts),
                Slot::Unassigned => None,
            })
            .collect()
    }

    /// The assigned state of `target`, or none where a variable is left unassigned
    pub fn assigned(&self) -> Option<Vec<Val>> {
        let slots = match self.target {
            Target::Init => &self.cur,
            Target::Next => self.next.as_ref()?,
            Target::Neither => return None,
        };
        slots
            .iter()
            .map(|s| match s {
                Slot::Assigned(v, _) => Some(v.clone()),
                Slot::Unassigned => None,
            })
            .collect()
    }

    fn effect(mut self, f: EffectSummary) -> Self {
        self.effects = self.effects.join(f);
        self
    }

    /// The path with no effects performed yet, and the effects it had performed, so a step's
    /// own effects are recorded apart from those before it
    pub fn split(self) -> (Self, EffectSummary) {
        let before = self.effects;
        (
            Cx {
                effects: EffectSummary::default(),
                ..self
            },
            before,
        )
    }
}

// ---- flows ----

/// One way an evaluation step may end
#[expect(
    clippy::large_enum_variant,
    reason = "nearly every one holds a value, so boxing its facts would allocate for each"
)]
enum Outcome<'p, T> {
    /// It succeeds with this value, on this path, held as its facts say
    Return(T, Cx<'p>, SetFacts),
    /// TLC stops with an error at this expression, after these effects
    Fault(ExprId, EffectSummary),
    /// An action's guard is false on this path, after these effects
    Prune(EffectSummary),
}

/// Every way an evaluation step may end
#[must_use]
pub(crate) struct Flow<'p, T>(Vec<Outcome<'p, T>>);

impl<'p, T> Flow<'p, T> {
    /// One success nothing more is known of
    fn ret(v: T, cx: Cx<'p>) -> Self {
        Flow(vec![Outcome::Return(v, cx, SetFacts::UNKNOWN)])
    }

    fn fault(at: &Expr, cx: &Cx<'p>) -> Self {
        Flow(vec![Outcome::Fault(at.id(), cx.effects)])
    }

    fn empty() -> Self {
        Flow(Vec::new())
    }

    fn push(&mut self, o: Outcome<'p, T>) {
        self.0.push(o);
    }

    /// The outcomes of both
    pub fn union(mut self, o: Flow<'p, T>) -> Self {
        self.0.extend(o.0);
        self
    }

    /// How many outcomes the step has
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Continues every returning path with `f`; faults and pruned paths end as they are
    pub fn bind<U>(self, mut f: impl FnMut(T, Cx<'p>) -> R<Flow<'p, U>>) -> R<Flow<'p, U>> {
        self.bind_with(|v, _, cx| f(v, cx))
    }

    /// [`Flow::bind`], `f` reading how each path's value is held as well
    pub fn bind_with<U>(
        self,
        mut f: impl FnMut(T, SetFacts, Cx<'p>) -> R<Flow<'p, U>>,
    ) -> R<Flow<'p, U>> {
        let mut out = Flow::empty();
        for o in self.0 {
            match o {
                Outcome::Return(v, cx, facts) => out.0.extend(f(v, facts, cx)?.0),
                Outcome::Fault(e, fx) => out.push(Outcome::Fault(e, fx)),
                Outcome::Prune(fx) => out.push(Outcome::Prune(fx)),
            }
        }
        Ok(out)
    }

    /// The same outcomes, each success held as `f` says of its value
    pub fn with_facts(self, f: impl Fn(&T) -> SetFacts) -> Self {
        Flow(
            self.0
                .into_iter()
                .map(|o| match o {
                    Outcome::Return(v, cx, _) => {
                        let facts = f(&v);
                        Outcome::Return(v, cx, facts)
                    }
                    Outcome::Fault(e, fx) => Outcome::Fault(e, fx),
                    Outcome::Prune(fx) => Outcome::Prune(fx),
                })
                .collect(),
        )
    }

    /// What the step may do
    pub fn summary(&self) -> Summary {
        let mut s = Summary::default();
        for o in &self.0 {
            match o {
                Outcome::Return(_, cx, _) => s.effects = s.effects.join(cx.effects),
                Outcome::Fault(_, fx) => {
                    s.may_fault = true;
                    s.effects = s.effects.join(*fx);
                }
                Outcome::Prune(fx) => s.effects = s.effects.join(*fx),
            }
        }
        s
    }

    /// The value of each returning path, and how it is held
    pub fn held(&self) -> impl Iterator<Item = (&T, SetFacts)> {
        self.0.iter().filter_map(|o| match o {
            Outcome::Return(v, _, facts) => Some((v, *facts)),
            Outcome::Fault(..) | Outcome::Prune(_) => None,
        })
    }

    /// The step as it ends on a path that had performed `base` before it
    pub fn after(self, base: EffectSummary) -> Self {
        Flow(
            self.0
                .into_iter()
                .map(|o| match o {
                    Outcome::Return(v, cx, form) => Outcome::Return(v, cx.effect(base), form),
                    Outcome::Fault(e, fx) => Outcome::Fault(e, fx.join(base)),
                    Outcome::Prune(fx) => Outcome::Prune(fx.join(base)),
                })
                .collect(),
        )
    }

    /// The same outcomes, each success carrying `f` of its value and the facts it had
    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> Flow<'p, U> {
        self.map_with(|v, _| f(v))
    }

    /// [`Flow::map`], `f` reading how each path's value is held as well
    pub fn map_with<U>(self, mut f: impl FnMut(T, SetFacts) -> U) -> Flow<'p, U> {
        Flow(
            self.0
                .into_iter()
                .map(|o| match o {
                    Outcome::Return(v, cx, facts) => Outcome::Return(f(v, facts), cx, facts),
                    Outcome::Fault(e, fx) => Outcome::Fault(e, fx),
                    Outcome::Prune(fx) => Outcome::Prune(fx),
                })
                .collect(),
        )
    }

    /// The same outcomes, each successful path continuing in the frames `env`, as a step
    /// evaluated in other frames (an argument, a definition's body) returns to its caller's
    pub fn rescope(self, env: &Env<'p>) -> Self {
        Flow(
            self.0
                .into_iter()
                .map(|o| match o {
                    Outcome::Return(v, cx, form) => {
                        Outcome::Return(v, cx.with_env(env.clone()), form)
                    }
                    Outcome::Fault(e, fx) => Outcome::Fault(e, fx),
                    Outcome::Prune(fx) => Outcome::Prune(fx),
                })
                .collect(),
        )
    }

    /// The same outcomes, each successful path knowing only `guards` of its variables, for a
    /// step whose own paths say nothing of what follows it, such as one member's turn in a
    /// quantifier
    pub fn guarded_by(self, guards: &Guards) -> Self {
        Flow(
            self.0
                .into_iter()
                .map(|o| match o {
                    Outcome::Return(v, cx, form) => {
                        Outcome::Return(v, cx.guarded_by(guards.clone()), form)
                    }
                    Outcome::Fault(e, fx) => Outcome::Fault(e, fx),
                    Outcome::Prune(fx) => Outcome::Prune(fx),
                })
                .collect(),
        )
    }

    /// The same outcomes, each successful path knowing what `f` says of its variables
    fn guards_with(self, f: impl Fn(&T, &Cx<'p>) -> Guards) -> Self {
        Flow(
            self.0
                .into_iter()
                .map(|o| match o {
                    Outcome::Return(v, cx, form) => {
                        let guards = f(&v, &cx);
                        Outcome::Return(v, cx.guarded_by(guards), form)
                    }
                    Outcome::Fault(e, fx) => Outcome::Fault(e, fx),
                    Outcome::Prune(fx) => Outcome::Prune(fx),
                })
                .collect(),
        )
    }

    /// The outcomes of a value read in the next state, each successful path continuing on
    /// `outer` with the effects it performed
    pub fn unprime(self, outer: &Cx<'p>) -> Self {
        Flow(
            self.0
                .into_iter()
                .map(|o| match o {
                    Outcome::Return(v, cx, form) => Outcome::Return(v, outer.after(&cx), form),
                    Outcome::Fault(e, fx) => Outcome::Fault(e, fx),
                    Outcome::Prune(fx) => Outcome::Prune(fx),
                })
                .collect(),
        )
    }

    /// The successful paths, for a caller that has taken the step's summary
    pub fn returns(self) -> impl Iterator<Item = (T, Cx<'p>)> {
        self.0.into_iter().filter_map(|o| match o {
            Outcome::Return(v, cx, _) => Some((v, cx)),
            Outcome::Fault(..) | Outcome::Prune(_) => None,
        })
    }
}

impl<'p> Flow<'p, Val> {
    /// Whether no path returns a function TLC may keep unbuilt
    pub fn all_built(&self) -> bool {
        self.0.iter().all(|o| match o {
            Outcome::Return(v, _, facts) => !facts.may_be_unbuilt(v),
            Outcome::Fault(..) | Outcome::Prune(_) => true,
        })
    }

    /// One success with the value `v`, of which only what its kind says is known: a scalar
    /// holds no set, and of any other value nothing is known
    fn val(v: Val, cx: Cx<'p>) -> Self {
        let facts = SetFacts::plain(&v);
        Flow(vec![Outcome::Return(v, cx, facts)])
    }

    /// How every successful path holds its set, joined, none where no path returns a set
    pub fn set_facts(&self, sorts: &Sorts) -> Option<SetFacts> {
        self.0
            .iter()
            .filter_map(|o| match o {
                Outcome::Return(v, _, facts) if super::facts::is_set(v) => Some(facts.settle(v)),
                Outcome::Return(..) | Outcome::Fault(..) | Outcome::Prune(_) => None,
            })
            .reduce(|a, b| a.join(&b, sorts))
    }

    /// Whether some successful path's value is or holds a set TLC lists in an order of its own
    /// ([`SetFacts::holds_unordered`]), none where no path returns
    pub fn holds_unordered(&self) -> Option<bool> {
        self.0
            .iter()
            .filter_map(|o| match o {
                Outcome::Return(v, _, facts) => Some(facts.settle(v).holds_unordered(v)),
                Outcome::Fault(..) | Outcome::Prune(_) => None,
            })
            .reduce(|a, b| a || b)
    }

    /// Every successful path's value as a part of a set, record, tuple or function built
    /// from it ([`SetFacts::element`]), none for a value that holds no set
    pub fn elements(&self) -> Vec<SetFacts> {
        self.0
            .iter()
            .filter_map(|o| match o {
                Outcome::Return(v, _, facts) => facts.element(v),
                Outcome::Fault(..) | Outcome::Prune(_) => None,
            })
            .collect()
    }

    /// Join every returning prefix, not just the final result, into the loop's storage
    pub fn join_accumulator(&self, at: &Expr, cover: &mut Cover) -> R<()> {
        for outcome in &self.0 {
            if let Outcome::Return(v, ..) = outcome {
                match Cover::of_val(v).and_then(|next| cover.join(&next)) {
                    Ok(joined) => *cover = joined,
                    Err(lost) => return gap(at, lost.0),
                }
            }
        }
        Ok(())
    }
    /// The largest bounded result a sequence expression can produce
    pub fn sequence_room(&self) -> u32 {
        self.0
            .iter()
            .filter_map(|o| match o {
                Outcome::Return(v, ..) => v.sequence_room(),
                Outcome::Fault(..) | Outcome::Prune(_) => None,
            })
            .max()
            .unwrap_or_default()
    }

    /// The same outcomes, those nothing after them tells apart taken once. A value known only
    /// by a cover is read again at each use, so equal answers about it come from many paths
    pub fn distinct(self) -> Self {
        if !(2..=DISTINCT_LIMIT).contains(&self.0.len()) {
            return self;
        }
        let mut out: Vec<Outcome<'p, Val>> = Vec::with_capacity(self.0.len());
        for o in self.0 {
            let met = out.iter().any(|had| match (had, &o) {
                (Outcome::Return(a, at, fa), Outcome::Return(b, cx, fb)) => {
                    at.continues_as(cx) && fa == fb && at.guards == cx.guards && a == b
                }
                (Outcome::Fault(a, fa), Outcome::Fault(b, fb)) => (a, fa) == (b, fb),
                (Outcome::Prune(a), Outcome::Prune(b)) => a == b,
                (Outcome::Return(..) | Outcome::Fault(..) | Outcome::Prune(_), _) => false,
            });
            if !met {
                out.push(o);
            }
        }
        Flow(out)
    }

    /// Every successful path supplies a set TLC materializes outside KeepLazy
    pub fn builds_entries(&self) -> bool {
        Constructor::of(
            false,
            self.0.iter().filter_map(|o| match o {
                Outcome::Return(_, _, facts) => Some(facts.class.reduces() == Some(true)),
                Outcome::Fault(..) | Outcome::Prune(_) => None,
            }),
        )
        .builds(FunctionTarget::Reduce)
    }

    /// Tool checks the target before evaluating any key
    pub fn proven_function(self, at: &Expr) -> R<Self> {
        let mut proven = false;
        for outcome in &self.0 {
            if let Outcome::Return(f, ..) = outcome {
                if !matches!(f, Val::Seq { .. } | Val::Keyed(_))
                    && !matches!(f, Val::Canon(v) if matches!(v.node(), Node::Seq(_) | Node::Fun(_) | Node::Rec(_)))
                {
                    return gap(at, "an application without a proven function value");
                }
                proven = true;
            }
        }
        if !proven {
            return gap(at, "a target with no proven value");
        }
        Ok(self)
    }

    /// The step's outcomes as they would replay from a kept LET value
    pub fn memo(&self) -> Vec<Memo> {
        self.0
            .iter()
            .filter_map(|o| match o {
                Outcome::Return(v, cx, facts) => {
                    Some(Memo::Ret(v.clone(), cx.effects, facts.settle(v)))
                }
                Outcome::Fault(e, fx) => Some(Memo::Fault(*e, *fx)),
                Outcome::Prune(_) => None,
            })
            .collect()
    }

    /// The value kept in the LET slot `s` read on the path `cx`. TLC computes one, so a path
    /// that read one of several reads the same one after
    pub fn replay(memo: &[Memo], s: LocalSlot, cx: &Cx<'p>) -> Self {
        Flow(
            memo.iter()
                .map(|m| match m {
                    Memo::Ret(v, fx, facts) => {
                        let env = match memo.len() {
                            0 | 1 => cx.env.clone(),
                            _ => cx.env.pinned(s, m.clone()),
                        };
                        let cx = cx.clone().effect(*fx).with_env(env);
                        Outcome::Return(v.clone(), cx, *facts)
                    }
                    Memo::Fault(e, fx) => Outcome::Fault(*e, fx.join(cx.effects)),
                })
                .collect(),
        )
    }
}

impl<'p> Flow<'p, ()> {
    /// The states the paths through an action assign in full; TLC stops with an error at
    /// `at` where a path leaves a variable unassigned
    pub fn complete(self, at: &Expr) -> Flow<'p, Vec<Val>> {
        let mut out = Flow::empty();
        for o in self.0 {
            match o {
                Outcome::Return((), cx, _) => match cx.assigned() {
                    Some(st) => out.push(Outcome::Return(st, cx, SetFacts::UNKNOWN)),
                    None => out.push(Outcome::Fault(at.id(), cx.effects)),
                },
                Outcome::Fault(e, fx) => out.push(Outcome::Fault(e, fx)),
                Outcome::Prune(fx) => out.push(Outcome::Prune(fx)),
            }
        }
        out
    }
}

// ---- witnesses ----

/// A value proven to be `TRUE` or `FALSE`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BooleanResult(bool);

impl BooleanResult {
    pub fn negated(self) -> Self {
        Self(!self.0)
    }

    pub fn holds(self) -> bool {
        self.0
    }
}

/// The members of a finite canonical set, in TLC's normalized order (the canonical order of
/// the startup tree, whose names are ranked as TLC interned them)
pub(crate) struct NormalizedMembers(Vec<CanonValue>);

impl NormalizedMembers {
    pub fn members(&self) -> &[CanonValue] {
        &self.0
    }
}

/// Every member a finite set may have, in the same order
pub(crate) struct PossibleMembers {
    all: Rc<NormalizedMembers>,
    /// Whether the set has every one of them in every state
    pub certain: bool,
}

impl PossibleMembers {
    pub fn all(&self) -> &[CanonValue] {
        self.all.members()
    }
}

impl From<Rc<NormalizedMembers>> for PossibleMembers {
    fn from(all: Rc<NormalizedMembers>) -> Self {
        PossibleMembers { all, certain: true }
    }
}

/// A value proven to be a sequence (never a string)
pub(crate) enum AsSequence {
    Exact(Vec<CanonValue>),
    /// One length, each position covered apart from the others
    Positions(Vec<Cover>),
    Abstract {
        len: Iv,
        elem: Option<Rc<Cover>>,
    },
}

/// An operator of arity `N` that is a definition TLC applies, not a literal it resolved the
/// definition to
pub(crate) struct Callable<'p, const N: usize>(Closure<'p>);

impl<'p, const N: usize> Callable<'p, N> {
    pub fn closure(&self) -> &Closure<'p> {
        &self.0
    }
}

/// An operator argument as TLC hands it to a Java method
pub(crate) enum Operand<'p, const N: usize> {
    /// A definition the method may apply
    Applicable(Callable<'p, N>),
    /// A definition TLC resolved to its literal value, which the method refuses only where it
    /// would apply it
    Literal,
}

/// Where EXCEPT replaces a value
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Place {
    /// At the key of this number in a function known key by key
    Key(usize),
    /// At some position of a sequence of several lengths
    Somewhere,
}

/// The values EXCEPT may put at one place
#[derive(Clone, Debug)]
pub(crate) struct Update {
    place: Place,
    new: Cover,
}

impl Update {
    /// `new` put at `place`
    pub fn new(at: &Expr, place: Place, new: &Val) -> R<Self> {
        Ok(Update {
            place,
            new: Kit::cover_of(at, new)?,
        })
    }

    /// Either update, none at different places or where no one cover holds both values
    fn either(&self, o: &Update) -> Option<Self> {
        (self.place == o.place).then_some(())?;
        Some(Update {
            place: self.place,
            new: self.new.join(&o.new).ok()?,
        })
    }
}

impl Flow<'_, Option<Update>> {
    /// The same outcomes, the paths that differ only in the value they put at one place taken
    /// as one
    fn merged(self) -> Self {
        let mut out: Vec<Outcome<'_, Option<Update>>> = Vec::new();
        for o in self.0 {
            let Outcome::Return(Some(new), cx, facts) = &o else {
                out.push(o);
                continue;
            };
            let same = out.iter_mut().find_map(|had| match had {
                Outcome::Return(Some(old), at, held) if held == facts && at.continues_as(cx) => {
                    Some((old.either(new)?, old, at))
                }
                Outcome::Return(..) | Outcome::Fault(..) | Outcome::Prune(_) => None,
            });
            match same {
                Some((both, old, at)) => {
                    *old = both;
                    at.guards = at.guards.either(&cx.guards);
                }
                None => out.push(o),
            }
        }
        Flow(out)
    }
}

/// The value EXCEPT replaces, and where it stands
#[derive(Clone, Debug)]
pub(crate) struct Selected {
    pub place: Place,
    pub old: Val,
}

/// A value TLC prints as its canonical text, whatever Java class holds it
pub(crate) struct Renderable(Val);

/// A set whose membership test walks a record product's fields, its parts evaluated: the
/// value of [`super::MemberShape`]
#[derive(Clone)]
pub(crate) enum Tested {
    /// A record product, its field sets ranked as `SetOfRcdsValue` sorts them
    Records(RankedFields<Tested>),
    /// A lazy union's operands, in written order
    Union(Vec<Tested>),
    /// `[domain -> range]`, its domain tested whole
    Functions(Box<Tested>, Box<Tested>),
    /// `SUBSET base`
    Subsets(Box<Tested>),
    /// Any other set, and how TLC holds it
    Whole { set: Val, facts: SetFacts },
}

impl Tested {
    /// Whether testing membership enters a powerset anywhere, which walks a candidate's
    /// members in the order TLC lists them ([`SetFacts::has_subset`])
    pub fn has_subset(&self) -> bool {
        match self {
            Tested::Records(fields) => fields.iter().any(|(_, t)| t.has_subset()),
            Tested::Union(parts) => parts.iter().any(Tested::has_subset),
            Tested::Functions(domain, range) => domain.has_subset() || range.has_subset(),
            Tested::Subsets(_) => true,
            Tested::Whole { facts, .. } => facts.has_subset(),
        }
    }
}

// ---- primitives ----

/// The integer operators of the Naturals and Integers modules
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IntOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
}

/// The integer comparisons
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IntCmp {
    Lt,
    Gt,
    Le,
    Ge,
}

impl IntCmp {
    /// What holds where the comparison does not
    fn negated(self) -> IntCmp {
        match self {
            IntCmp::Lt => IntCmp::Ge,
            IntCmp::Ge => IntCmp::Lt,
            IntCmp::Gt => IntCmp::Le,
            IntCmp::Le => IntCmp::Gt,
        }
    }

    /// The same comparison with its operands swapped
    fn flipped(self) -> IntCmp {
        match self {
            IntCmp::Lt => IntCmp::Gt,
            IntCmp::Gt => IntCmp::Lt,
            IntCmp::Le => IntCmp::Ge,
            IntCmp::Ge => IntCmp::Le,
        }
    }
}

/// The set operators the analysis builds canonically
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SetOp {
    Union,
    Intersect,
    Minus,
}

/// The primitives, over the startup tree and the program they read
pub(crate) struct Kit<'a> {
    pub integers: warpspec_sema::IntegerPolicy,
    pub tree: &'a Tree,
    pub program: &'a ResolvedProgram,
}

/// Why a lazily built value with an operand of the wrong kind halts the analysis
const LAZY_OPERAND: &str = "a value TLC builds lazily from an operand of another kind, whose \
                            error TLC raises only where the value is used";

/// Why a subset test whose answer depends on which member TLC lists first halts the analysis
const UNORDERED_RACE: &str = "a subset test of a set TLC lists in an order of its own, where a \
                              member outside the right set and one whose test fails race";

/// Every way a membership test may end: true, false or TLC's error
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Answers {
    yes: bool,
    no: bool,
    fails: bool,
}

impl Answers {
    const YES: Answers = Answers {
        yes: true,
        no: false,
        fails: false,
    };
    const NO: Answers = Answers {
        yes: false,
        no: true,
        fails: false,
    };
    const FAILS: Answers = Answers {
        yes: false,
        no: false,
        fails: true,
    };

    /// The one way a test on exact values ends, none for TLC's error
    fn exactly(t: Option<bool>) -> Answers {
        match t {
            Some(true) => Answers::YES,
            Some(false) => Answers::NO,
            None => Answers::FAILS,
        }
    }

    /// The ways the test `f` gives ends
    fn of(f: &Flow<'_, Val>) -> Answers {
        f.0.iter().fold(Answers::default(), |all, o| {
            all.or(match o {
                Outcome::Return(Val::Canon(v), ..) => match v.node() {
                    Node::Bool(b) => Answers::exactly(Some(b)),
                    Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Set(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => Answers::FAILS,
                },
                Outcome::Return(..) | Outcome::Fault(..) | Outcome::Prune(_) => Answers::FAILS,
            })
        })
    }

    /// Either test's
    fn or(self, o: Answers) -> Answers {
        Answers {
            yes: self.yes || o.yes,
            no: self.no || o.no,
            fails: self.fails || o.fails,
        }
    }

    /// The conjunction of `tests` in order, which stops at the first that is false or fails
    fn in_order(tests: impl IntoIterator<Item = R<Answers>>) -> R<Answers> {
        let mut all = Answers::YES;
        for t in tests {
            let t = t?;
            all = Answers {
                yes: t.yes,
                no: all.no || t.no,
                fails: all.fails || t.fails,
            };
            if !all.yes {
                break;
            }
        }
        Ok(all)
    }

    /// The outcomes of the test at `at` on the path `cx`
    fn flow<'p>(self, kit: &Kit<'_>, at: &Expr, cx: Cx<'p>) -> Flow<'p, Val> {
        let out = match self.fails {
            true => Flow::fault(at, &cx),
            false => Flow::empty(),
        };
        out.union(kit.either(self.yes, self.no, cx))
    }
}

/// How a canonical operator's error reads: TLC's error is a fault on the path, a decline is
/// identity sensitivity or a gap
enum Failed {
    Fault,
    Halt(Halt),
}

fn decline(at: &Expr, d: Decline) -> Halt {
    let why = d.to_string();
    match d {
        Decline::Incomparable { .. } | Decline::Mixed { .. } | Decline::Identity(_) => {
            Halt::Identity { expr: at.id(), why }
        }
        Decline::Layout(_) | Decline::NameOrder(_) | Decline::Refused(_) => {
            Halt::Gap { expr: at.id(), why }
        }
    }
}

fn op_failed(at: &Expr, e: OpError) -> Failed {
    match e {
        OpError::Tlc(_) => Failed::Fault,
        OpError::Decline(d) => Failed::Halt(decline(at, d)),
        OpError::Stop(stop) => Failed::Halt(Halt::Resource {
            expr: at.id(),
            stop,
        }),
    }
}

fn check_failed(at: &Expr, e: CheckError) -> Failed {
    match e {
        CheckError::Tlc(_) => Failed::Fault,
        CheckError::Decline(d) => Failed::Halt(decline(at, d)),
    }
}

fn i32_of(i: i64) -> Option<i32> {
    i32::try_from(i).ok()
}

/// The kind of a canonical value, as TLC's Java classes tell kinds apart
#[derive(Clone, Copy, PartialEq, Eq)]
enum ValueKind {
    Bool,
    Int,
    Str,
    Model,
    Set,
    Seq,
    Rec,
    Fun,
}

fn kind_of(v: &CanonValue) -> ValueKind {
    match v.node() {
        Node::Bool(_) => ValueKind::Bool,
        Node::Int(_) => ValueKind::Int,
        Node::Str(_) => ValueKind::Str,
        Node::Model(_) => ValueKind::Model,
        Node::Set(_) => ValueKind::Set,
        Node::Seq(_) => ValueKind::Seq,
        Node::Rec(_) => ValueKind::Rec,
        Node::Fun(_) => ValueKind::Fun,
    }
}

/// Whether an untyped model value in `c` may reach a powerset where `c` is tested in a set
/// listing `samples`. Only such a value is comparable with a set and yet no set, so no sort
/// tells it from one: every other value meets a powerset only as a set. A powerset always
/// lists the empty set, so one shows wherever its members are all listed. Where no powerset is
/// behind the set, no test of such a value fails
fn meets_powerset(c: &CanonValue, samples: &[&CanonValue], d: Delegates) -> bool {
    if d.powersets == Powersets::None || !holds_untyped_model(c) {
        return false;
    }
    match c.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) => false,
        Node::Model(_) => {
            d.shown != Shown::All || samples.iter().any(|s| matches!(s.node(), Node::Set(_)))
        }
        Node::Set(xs) => {
            let base = set_parts(samples);
            d.powersets == Powersets::Nested && xs.iter().any(|x| meets_powerset(x, &base, d))
        }
        Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => {
            Keyed::of(c).is_some_and(|row| row_meets_powerset(&row, samples, d))
        }
    }
}

/// [`meets_powerset`] for the value at some key of `row`, tested beside the samples' values at
/// that key
fn row_meets_powerset(row: &Keyed, samples: &[&CanonValue], d: Delegates) -> bool {
    row.vals().iter().enumerate().any(|(i, c)| {
        let at: Vec<&CanonValue> = samples
            .iter()
            .filter_map(|s| match (row.keys(), s.node()) {
                (Keys::Positions(n), Node::Seq(ys)) if ys.len() == *n => ys.get(i),
                (Keys::Fields(names), Node::Rec(fs)) => {
                    fs.iter().find(|(n, _)| *n == names[i]).map(|(_, y)| y)
                }
                (Keys::Points(keys), Node::Fun(kv)) => {
                    kv.iter().find(|(k, _)| *k == keys[i]).map(|(_, y)| y)
                }
                (Keys::Positions(_) | Keys::Fields(_) | Keys::Points(_), _) => None,
            })
            .collect();
        cover_meets_powerset(c, &at, d)
    })
}

/// [`meets_powerset`] for some value `c` covers
fn cover_meets_powerset(c: &Cover, samples: &[&CanonValue], d: Delegates) -> bool {
    if d.powersets == Powersets::None {
        return false;
    }
    match c {
        Cover::Exact(vs) | Cover::Atoms(vs) => vs.iter().any(|v| meets_powerset(v, samples, d)),
        Cover::Int(_) => false,
        Cover::Keyed(rows) => rows.iter().any(|row| row_meets_powerset(row, samples, d)),
        Cover::Seq { elem, .. } => elem.as_ref().is_some_and(|e| {
            let elements: Vec<&CanonValue> = samples
                .iter()
                .flat_map(|s| match s.node() {
                    Node::Seq(ys) => ys.iter(),
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Set(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => [].iter(),
                })
                .collect();
            cover_meets_powerset(e, &elements, d)
        }),
        Cover::Set { elem, .. } => {
            d.powersets == Powersets::Nested
                && elem
                    .as_ref()
                    .is_some_and(|e| cover_meets_powerset(e, &set_parts(samples), d))
        }
    }
}

/// The members of every set among `samples`: the base of a powerset listing them
fn set_parts<'v>(samples: &[&'v CanonValue]) -> Vec<&'v CanonValue> {
    samples
        .iter()
        .flat_map(|s| match s.node() {
            Node::Set(ys) => ys.iter(),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => [].iter(),
        })
        .collect()
}

/// Whether some value `a` covers may equal one `b` does: no integer interval meets one apart
/// from it, and no function one that differs from it at a key
fn may_equal(a: &Cover, b: &Cover) -> bool {
    match (a, b) {
        (Cover::Int(x), Cover::Int(y)) => x.max() >= y.min() && y.max() >= x.min(),
        (Cover::Int(x), Cover::Exact(vs)) | (Cover::Exact(vs), Cover::Int(x)) => {
            vs.iter().any(|v| match v.node() {
                Node::Int(i) => (x.min()..=x.max()).contains(&i64::from(i)),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => false,
            })
        }
        (Cover::Exact(xs) | Cover::Atoms(xs), Cover::Exact(ys) | Cover::Atoms(ys)) => {
            xs.iter().any(|x| ys.contains(x))
        }
        (Cover::Keyed(xs), Cover::Keyed(ys)) => {
            xs.iter().any(|x| ys.iter().any(|y| rows_may_equal(x, y)))
        }
        (Cover::Keyed(rows), Cover::Exact(vs)) | (Cover::Exact(vs), Cover::Keyed(rows)) => vs
            .iter()
            .filter_map(Keyed::of)
            .any(|v| rows.iter().any(|row| rows_may_equal(row, &v))),
        (
            Cover::Exact(_)
            | Cover::Int(_)
            | Cover::Seq { .. }
            | Cover::Set { .. }
            | Cover::Keyed(_)
            | Cover::Atoms(_),
            _,
        ) => true,
    }
}

fn rows_may_equal(a: &Keyed, b: &Keyed) -> bool {
    a.keys() == b.keys() && a.vals().iter().zip(b.vals()).all(|(x, y)| may_equal(x, y))
}

fn holds_untyped_model(c: &CanonValue) -> bool {
    match c.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) => false,
        Node::Model(m) => m.model_type().is_none(),
        Node::Set(xs) | Node::Seq(xs) => xs.iter().any(holds_untyped_model),
        Node::Rec(fs) => fs.iter().any(|(_, x)| holds_untyped_model(x)),
        // a key is only compared
        Node::Fun(kv) => kv.iter().any(|(_, x)| holds_untyped_model(x)),
    }
}

impl<'a> Kit<'a> {
    /// The flow of a canonical operator's result on `cx`
    fn canon<'p>(&self, at: &Expr, r: Result<CanonValue, OpError>, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match r {
            Ok(v) => Ok(Flow::val(Val::Canon(v), cx)),
            Err(e) => match op_failed(at, e) {
                Failed::Fault => Ok(Flow::fault(at, &cx)),
                Failed::Halt(h) => Err(h),
            },
        }
    }

    /// The flow of a canonical operator whose value TLC builds lazily: TLC checks the
    /// operands only where the value is used, which the analysis does not follow, so the
    /// error is a gap and never a fault that would end paths TLC continues
    fn lazy_canon<'p>(
        &self,
        at: &Expr,
        r: Result<CanonValue, OpError>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        match r {
            Ok(v) => Ok(Flow::val(Val::Canon(v), cx)),
            Err(e) => match op_failed(at, e) {
                Failed::Fault => gap(at, LAZY_OPERAND),
                Failed::Halt(h) => Err(h),
            },
        }
    }

    fn boolean<'p>(&self, b: bool, cx: Cx<'p>) -> Flow<'p, Val> {
        Flow::val(Val::Canon(self.tree.bool(b)), cx)
    }

    /// `TRUE`, `FALSE` or both, as a comparison may come out
    fn either<'p>(&self, t: bool, f: bool, cx: Cx<'p>) -> Flow<'p, Val> {
        let mut out = Flow::empty();
        if t {
            out = out.union(self.boolean(true, cx.clone()));
        }
        if f {
            out = out.union(self.boolean(false, cx));
        }
        out
    }

    /// The integer `iv` holds where it holds one, else the interval
    pub fn int_val(&self, iv: Iv) -> Val {
        match iv.single().and_then(i32_of) {
            Some(i) => Val::Canon(self.tree.int(i)),
            None => Val::Int(iv),
        }
    }

    /// The integers a value may be, none for a value of another kind
    fn ints(v: &Val) -> Option<Iv> {
        match v {
            Val::Canon(c) => match c.node() {
                Node::Int(i) => Some(Iv::closed(i64::from(i), i64::from(i))),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            },
            Val::Int(iv) => Some(*iv),
            Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Atoms(_) | Val::Lazy(_) => {
                None
            }
        }
    }

    // ---- values known key by key ----

    /// The values of `x`, read from the variable `v`, within what the path's comparisons
    /// proved
    fn narrowed(&self, cx: &Cx<'_>, v: VarId, x: &Val) -> Val {
        let mut out = x.clone();
        for (spot, sides) in cx.guards.all().iter().filter(|(s, _)| s.var == v) {
            let Ok(cover) = Cover::of_val(&out) else {
                continue;
            };
            let within = self.cover_within(&cover, &spot.keys, spot.size, *sides);
            // a cover that would be read as several values is no one value
            if let [one] = within.choices().as_slice() {
                out = self.settled(one.clone());
            }
        }
        self.settled(out)
    }

    /// The values of `c` whose integer at `keys` (or whose value's size there) is within
    /// `sides`, or `c` itself where none is or the analysis does not know the integer apart
    fn cover_within(&self, c: &Cover, keys: &[CanonValue], size: bool, sides: Sides) -> Cover {
        match (c, keys) {
            (Cover::Exact(vs), _) => {
                let kept: Vec<CanonValue> = vs
                    .iter()
                    .filter(|v| self.integer_at(v, keys, size).is_none_or(|n| sides.hold(n)))
                    .cloned()
                    .collect();
                match kept.is_empty() {
                    true => c.clone(),
                    false => Cover::Exact(kept),
                }
            }
            (Cover::Int(iv), []) if !size => Cover::Int(sides.within(*iv)),
            (Cover::Seq { len, elem }, []) if size => Cover::Seq {
                len: sides.within(*len),
                elem: elem.clone(),
            },
            (Cover::Set { card, elem }, []) if size => Cover::Set {
                card: sides.within(*card),
                elem: elem.clone(),
            },
            (Cover::Keyed(rows), [k, rest @ ..]) => {
                let within = |row: &Keyed| match self.key_at(row.keys(), k) {
                    Some(i) => {
                        let inner = self.cover_within(&row.vals()[i], rest, size, sides);
                        row.replaced(i, inner)
                    }
                    None => row.clone(),
                };
                Cover::Keyed(rows.iter().map(within).collect())
            }
            (
                Cover::Int(_)
                | Cover::Seq { .. }
                | Cover::Set { .. }
                | Cover::Keyed(_)
                | Cover::Atoms(_),
                _,
            ) => c.clone(),
        }
    }

    /// The number of the key `k` among `keys`, none where it is not one of them
    fn key_at(&self, keys: &Keys, k: &CanonValue) -> Option<usize> {
        match (keys, k.node()) {
            (Keys::Positions(n), Node::Int(i)) => usize::try_from(i)
                .ok()
                .and_then(|i| i.checked_sub(1))
                .filter(|i| i < n),
            (Keys::Fields(names), Node::Str(s)) => names.iter().position(|n| n == s),
            (Keys::Points(points), _) => points.iter().position(|p| p == k),
            (
                Keys::Positions(_) | Keys::Fields(_),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_),
            ) => None,
        }
    }

    /// The integer the exact `v` holds at `keys`, or the size of its value there
    fn integer_at(&self, v: &CanonValue, keys: &[CanonValue], size: bool) -> Option<i64> {
        let Some((k, rest)) = keys.split_first() else {
            return match (v.node(), size) {
                (Node::Int(i), false) => Some(i64::from(i)),
                (Node::Seq(xs) | Node::Set(xs), true) => i64::try_from(xs.len()).ok(),
                (
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Set(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_),
                    _,
                ) => None,
            };
        };
        let x = match v.node() {
            Node::Seq(xs) => &xs[self.key_at(&Keys::Positions(xs.len()), k)?],
            Node::Rec(fields) => {
                let Node::Str(s) = k.node() else {
                    return None;
                };
                &fields.iter().find(|(n, _)| n == s)?.1
            }
            Node::Fun(graph) => &graph.iter().find(|(p, _)| p == k)?.1,
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => {
                return None;
            }
        };
        self.integer_at(x, rest, size)
    }

    /// The state `cx` reads, each value within what the path's comparisons proved
    pub fn narrowed_state(&self, cx: &Cx<'_>) -> Vec<Option<Val>> {
        cx.cur
            .iter()
            .enumerate()
            .map(|(i, s)| match s {
                Slot::Assigned(x, _) => Some(self.narrowed(cx, VarId::from_index(i), x)),
                Slot::Unassigned => None,
            })
            .collect()
    }

    /// `v`, canonical where it is an integer interval of one member
    fn settled(&self, v: Val) -> Val {
        match v {
            Val::Int(iv) => self.int_val(iv),
            Val::Canon(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => v,
        }
    }

    /// The values `c` covers, one path for each way the analysis reads them
    pub fn held<'p>(&self, c: &Cover, cx: Cx<'p>) -> Flow<'p, Val> {
        c.choices().into_iter().fold(Flow::empty(), |out, v| {
            out.union(Flow::val(self.settled(v), cx.clone()))
        })
    }

    /// The function on `keys` whose value at the key numbered `i` is `at(i)`
    fn on_keys(
        &self,
        keys: &Keys,
        at: impl Fn(usize) -> CanonValue,
    ) -> Result<CanonValue, OpError> {
        let vals = (0..keys.len()).map(at);
        match keys {
            Keys::Positions(_) => ops::seq(self.tree, vals.collect()),
            Keys::Fields(names) => {
                ops::record(self.tree, names.iter().cloned().zip(vals).collect())
            }
            Keys::Points(points) => {
                ops::function(self.tree, points.iter().cloned().zip(vals).collect())
            }
        }
    }

    /// A stand-in for every function on `keys`: the value at each key is that key's number.
    /// A canonical operator that only looks a key up or reads the domain answers on it as on
    /// the functions themselves, errors and declines included
    fn numbered(&self, at: &Expr, keys: &Keys) -> R<CanonValue> {
        let number = |i: usize| self.tree.int(i32::try_from(i).unwrap_or(i32::MAX));
        self.on_keys(keys, number)
            .or_else(|e| match op_failed(at, e) {
                Failed::Fault => gap(at, "a function whose keys TLC does not order"),
                Failed::Halt(h) => Err(h),
            })
    }

    /// The key number a [`Self::numbered`] function gave
    fn number(at: &Expr, v: &Val) -> R<usize> {
        match Self::ints(v).and_then(Iv::single).map(usize::try_from) {
            Some(Ok(i)) => Ok(i),
            Some(Err(_)) | None => gap(at, "a key without a number"),
        }
    }

    /// The function a canonical operator built from [`Self::numbered`] parts: `f`, with the
    /// cover of `vals` each value numbers in its place
    fn placed(&self, at: &Expr, f: &CanonValue, vals: &[Cover]) -> R<Val> {
        let Some(row) = Keyed::of(f) else {
            return gap(at, "a function built as another kind of value");
        };
        let covers = row
            .vals()
            .iter()
            .map(|c| match c {
                Cover::Int(iv) => {
                    let i = Self::number(at, &Val::Int(*iv))?;
                    vals.get(i)
                        .cloned()
                        .ok_or(())
                        .or_else(|()| gap(at, "a key without a value"))
                }
                Cover::Exact(_)
                | Cover::Seq { .. }
                | Cover::Set { .. }
                | Cover::Keyed(_)
                | Cover::Atoms(_) => gap(at, "a key without a number"),
            })
            .collect::<R<Vec<_>>>()?;
        Ok(self.keyed(Keyed::new(row.keys().clone(), covers)))
    }

    /// The functions `k` covers, canonical where it leaves one value at each key
    fn keyed(&self, k: Keyed) -> Val {
        let one = |c: &Cover| match c {
            Cover::Exact(vs) | Cover::Atoms(vs) => match vs.as_slice() {
                [v] => Some(v.clone()),
                _ => None,
            },
            Cover::Int(iv) => iv.single().and_then(i32_of).map(|i| self.tree.int(i)),
            Cover::Keyed(rows) => match rows.as_slice() {
                [row] => match self.keyed(row.clone()) {
                    Val::Canon(v) => Some(v),
                    Val::Int(_)
                    | Val::Seq { .. }
                    | Val::Set { .. }
                    | Val::Keyed(_)
                    | Val::Atoms(_)
                    | Val::Lazy(_) => None,
                },
                _ => None,
            },
            Cover::Seq { .. } | Cover::Set { .. } => None,
        };
        let vals: Option<Vec<CanonValue>> = k.vals().iter().map(one).collect();
        match vals.map(|vals| self.on_keys(k.keys(), |i| vals[i].clone())) {
            Some(Ok(v)) => Val::Canon(v),
            Some(Err(_)) | None => Val::Keyed(Rc::new(k)),
        }
    }

    /// The function, record or tuple `v` is, key by key, none for any other value and for a
    /// sequence of several lengths
    fn row(v: &Val) -> Option<Rc<Keyed>> {
        match v {
            Val::Canon(c) => Keyed::of(c).map(Rc::new),
            Val::Keyed(k) => Some(k.clone()),
            Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Atoms(_) | Val::Lazy(_) => None,
        }
    }

    /// The least sort of every value `c` covers, none where TLC's comparisons among them are
    /// not proven free of errors
    fn cover_sort(&self, c: &Cover) -> Option<SortId> {
        let sorts = self.tree.sorts();
        match c {
            Cover::Exact(vs) | Cover::Atoms(vs) => {
                // many values share few sorts, each of whose joins is looked up
                let mut distinct: Vec<SortId> = Vec::new();
                for v in vs {
                    if !distinct.contains(&v.sort()) {
                        distinct.push(v.sort());
                    }
                }
                sorts.join_all(distinct)
            }
            Cover::Int(_) => Some(SortId::INT),
            Cover::Set { elem: None, .. } => Some(SortId::EMPTY_SET),
            Cover::Set { elem: Some(e), .. } => Some(sorts.set(self.cover_sort(e)?)),
            Cover::Seq { elem: None, .. } => Some(SortId::EMPTY_FCN),
            // no sort holds the tuples of every length
            Cover::Seq { elem: Some(_), .. } => None,
            Cover::Keyed(rows) => {
                let of_row = |row: &Keyed| {
                    let vals = row
                        .vals()
                        .iter()
                        .map(|v| self.cover_sort(v))
                        .collect::<Option<Vec<_>>>()?;
                    match row.keys() {
                        Keys::Positions(_) => Some(sorts.tuple(&vals)),
                        Keys::Points(keys) => Some(
                            sorts.fun(sorts.join_all(keys.iter().map(CanonValue::sort))?, &vals),
                        ),
                        Keys::Fields(_) => {
                            let zero = |_| self.tree.int(0);
                            let named = self.on_keys(row.keys(), zero).ok()?;
                            match sorts.get(named.sort()) {
                                Sort::Fcn(f) => match f.class {
                                    FcnClass::Records(by_names) => {
                                        let (names, _) = by_names.first()?;
                                        Some(sorts.record(names, &vals))
                                    }
                                    FcnClass::Empty | FcnClass::Tuples(_) | FcnClass::Funs(_) => {
                                        None
                                    }
                                },
                                Sort::Never
                                | Sort::Bool
                                | Sort::Int
                                | Sort::Str
                                | Sort::Model(_)
                                | Sort::Set(_) => None,
                            }
                        }
                    }
                };
                let all = rows.iter().map(of_row).collect::<Option<Vec<_>>>()?;
                sorts.join_all(all)
            }
        }
    }

    // ---- literals and startup values ----

    /// An integer literal
    pub fn int_lit<'p>(&self, _at: &Expr, i: i64, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match i32_of(i) {
            Some(i) => Ok(Flow::val(Val::Canon(self.tree.int(i)), cx)),
            None => Err(Halt::IntegerWidth),
        }
    }

    /// A Boolean literal
    pub fn bool_lit<'p>(&self, b: bool, cx: Cx<'p>) -> Flow<'p, Val> {
        self.boolean(b, cx)
    }

    /// The canonical string of `text`, which startup must have ranked
    fn string(&self, at: &Expr, text: &str) -> R<CanonValue> {
        let Some(name) = self.tree.names().get(text) else {
            return gap(
                at,
                format!("the string {text:?} has no rank in TLC's order"),
            );
        };
        self.tree.str(name).map_err(|d| decline(at, d))
    }

    /// The ranked name of a record field
    fn field_name(&self, at: &Expr, text: &str) -> R<Name> {
        match self.tree.names().get(text) {
            Some(n) => Ok(n),
            None => gap(at, format!("the field {text:?} has no rank in TLC's order")),
        }
    }

    /// A string literal
    pub fn str_lit<'p>(&self, at: &Expr, text: &str, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        Ok(Flow::val(Val::Canon(self.string(at, text)?), cx))
    }

    /// A canonical value startup computed and admitted, held as `facts` say
    pub fn startup<'p>(&self, v: &CanonValue, facts: SetFacts, cx: Cx<'p>) -> Flow<'p, Val> {
        Flow::val(Val::Canon(v.clone()), cx).with_facts(|_| facts)
    }

    /// One of the infinite sets TLC holds unconverted
    pub fn lazy<'p>(&self, l: Lazy, cx: Cx<'p>) -> Flow<'p, Val> {
        Flow::val(Val::Lazy(l), cx).with_facts(|_| SetFacts::infinite(None))
    }

    /// `BOOLEAN`
    pub fn booleans<'p>(&self, at: &Expr, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let s = ops::set(self.tree, vec![self.tree.bool(false), self.tree.bool(true)]);
        Ok(self.canon(at, s, cx)?.with_facts(SetFacts::normalized))
    }

    /// The `EvalError` TLC raises wherever it evaluates the construct
    pub fn eval_error<'p>(&self, at: &Expr, cx: Cx<'p>) -> Flow<'p, Val> {
        Flow::fault(at, &cx)
    }

    /// A bound value read where `cx` is, held as `facts` say
    pub fn bound<'p>(&self, v: &Val, facts: SetFacts, cx: Cx<'p>) -> Flow<'p, Val> {
        Flow::val(v.clone(), cx).with_facts(|_| facts)
    }

    // ---- state ----

    /// The unprimed variable `v`: TLC's error where `Init` reads it before assigning it
    pub fn read_var<'p>(&self, at: &Expr, v: VarId, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match cx.cur.get(v.index()) {
            Some(Slot::Assigned(x, facts)) => {
                let facts = *facts;
                let x = match x {
                    Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) => {
                        self.narrowed(&cx, v, x)
                    }
                    Val::Canon(_) | Val::Atoms(_) | Val::Lazy(_) => x.clone(),
                };
                Ok(Flow::val(x, cx).with_facts(|_| facts))
            }
            Some(Slot::Unassigned) => Ok(Flow::fault(at, &cx)),
            None => gap(at, "a variable outside the state"),
        }
    }

    /// The primed variable `v'`: TLC's error where the action reads it before assigning it
    pub fn read_primed<'p>(&self, at: &Expr, v: VarId, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let Some(next) = cx.next.clone() else {
            return gap(at, "a primed variable where no next state is defined");
        };
        match next.get(v.index()) {
            Some(Slot::Assigned(x, facts)) => {
                let facts = *facts;
                Ok(Flow::val(x.clone(), cx).with_facts(|_| facts))
            }
            Some(Slot::Unassigned) => Ok(Flow::fault(at, &cx)),
            None => gap(at, "a variable outside the state"),
        }
    }

    /// Assigns `v` the value `x`, held as `facts` say, on the path, which must not have
    /// assigned it
    pub fn assign<'p>(
        &self,
        at: &Expr,
        v: VarId,
        x: Val,
        facts: SetFacts,
        mut cx: Cx<'p>,
    ) -> R<Flow<'p, ()>> {
        if let Val::Lazy(l) = &x {
            return unlisted(at, l, "a state assigned a set TLC holds unconverted");
        }
        let slots = match cx.target {
            Target::Init => &mut cx.cur,
            Target::Next => match cx.next.as_mut() {
                Some(n) => n,
                None => return gap(at, "an assignment where no next state is defined"),
            },
            Target::Neither => return gap(at, "an assignment outside an action"),
        };
        let slots = Rc::make_mut(slots);
        match slots.get_mut(v.index()) {
            Some(slot @ Slot::Unassigned) => {
                let facts = facts.settle(&x);
                *slot = Slot::Assigned(x, facts);
            }
            Some(Slot::Assigned(..)) | None => {
                return gap(at, "an assignment to a variable already assigned");
            }
        }
        Ok(Flow::ret((), cx))
    }

    /// An action's guard: the path continues where it holds and is pruned where it does not
    pub fn guard<'p>(&self, b: BooleanResult, cx: Cx<'p>) -> Flow<'p, ()> {
        match b.0 {
            true => Flow::ret((), cx),
            false => Flow(vec![Outcome::Prune(cx.effects)]),
        }
    }

    /// Whether the search of an ENABLED, whose `paths` end in witnesses, finds one, on the path
    /// `outer` it searches from. A path stands for one alternative or for one value the state
    /// may hold, so a witness proves only that one may exist
    pub fn witnessed<'p>(&self, paths: Flow<'p, ()>, outer: &Cx<'p>) -> Flow<'p, Val> {
        let effects = paths.summary().effects;
        let outer = outer.clone().effect(effects);
        let found = paths.0.iter().any(|o| matches!(o, Outcome::Return((), ..)));
        let mut out = self.bool_lit(false, outer.clone());
        if found {
            out = out.union(self.bool_lit(true, outer));
        }
        let mut faults: Vec<ExprId> = Vec::new();
        for o in paths.0 {
            if let Outcome::Fault(e, fx) = o
                && !faults.contains(&e)
            {
                faults.push(e);
                out.0.push(Outcome::Fault(e, fx));
            }
        }
        out
    }

    /// An action part that holds without assigning or testing anything
    pub fn pass<'p>(&self, cx: Cx<'p>) -> Flow<'p, ()> {
        Flow::ret((), cx)
    }

    /// An action `\E` over the empty set, where TLC's walk finds no successor
    pub fn no_choice<'p>(&self, cx: Cx<'p>) -> Flow<'p, ()> {
        Flow(vec![Outcome::Prune(cx.effects)])
    }

    /// TLC's error where a CASE has no true arm and no OTHER
    pub fn case_exhausted<'p, T>(&self, at: &Expr, cx: &Cx<'p>) -> Flow<'p, T> {
        Flow::fault(at, cx)
    }

    // ---- witnesses ----

    /// The Boolean `v` is: TLC's error where it is not one
    pub fn as_bool<'p>(&self, at: &Expr, v: &Val, cx: Cx<'p>) -> Flow<'p, BooleanResult> {
        match v {
            Val::Canon(c) => match c.node() {
                Node::Bool(b) => Flow::ret(BooleanResult(b), cx),
                Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => Flow::fault(at, &cx),
            },
            Val::Int(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => Flow::fault(at, &cx),
        }
    }

    /// The members of `v` in TLC's normalized order: TLC's error where it is no set, and a gap
    /// where the analysis holds it only by its size or as an infinite set
    pub fn members<'p>(
        &self,
        at: &Expr,
        v: &Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Rc<NormalizedMembers>>> {
        match v {
            Val::Canon(c) => match c.node() {
                Node::Set(xs) => Ok(Flow::ret(Rc::new(NormalizedMembers(xs.to_vec())), cx)),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => Ok(Flow::fault(at, &cx)),
            },
            Val::Set { .. } => gap(at, "enumerating a set the analysis knows only by its size"),
            Val::Lazy(l) => unlisted(at, l, "enumerating a set TLC holds unconverted"),
            Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                Ok(Flow::fault(at, &cx))
            }
        }
    }

    /// The members of a set known only by its size: some of the values that cover them, none
    /// where those are not listed
    pub fn possible_members(&self, card: Iv, elem: Option<&Cover>) -> Option<PossibleMembers> {
        let listed = match elem {
            Some(elem) => elem.listed(self.tree, EXACT_LIMIT)?,
            None => Vec::new(),
        };
        let all = self.tree.set(listed).ok()?;
        let Node::Set(all) = all.node() else {
            return None;
        };
        Some(PossibleMembers {
            certain: i64::try_from(all.len()) == Ok(card.min()),
            all: Rc::new(NormalizedMembers(all.to_vec())),
        })
    }

    /// The members of the domain of a construct TLC builds lazily (a set filter, a function
    /// constructor): a gap where `v` is no set, an error TLC raises only where the construct
    /// is used
    pub fn lazy_members<'p>(
        &self,
        at: &Expr,
        v: &Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Rc<NormalizedMembers>>> {
        match v {
            Val::Canon(c) => match c.node() {
                Node::Set(_) => self.members(at, v, cx),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => gap(at, LAZY_OPERAND),
            },
            Val::Set { .. } | Val::Lazy(_) => self.members(at, v, cx),
            Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => gap(at, LAZY_OPERAND),
        }
    }

    /// The sequence `v` is: a gap for a string, whose TLC length counts UTF-16 units no
    /// canonical sequence holds, and TLC's error for any other value that is no sequence
    pub fn as_seq<'p>(&self, at: &Expr, v: &Val, cx: Cx<'p>) -> R<Flow<'p, AsSequence>> {
        match v {
            Val::Canon(c) => match c.node() {
                Node::Seq(xs) => Ok(Flow::ret(AsSequence::Exact(xs.to_vec()), cx)),
                Node::Str(_) => gap(at, "a sequence operation on a string"),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Rec(_)
                | Node::Fun(_) => Ok(Flow::fault(at, &cx)),
            },
            Val::Seq { len, elem } => Ok(Flow::ret(
                AsSequence::Abstract {
                    len: *len,
                    elem: elem.clone(),
                },
                cx,
            )),
            Val::Keyed(k) => Ok(match k.keys() {
                Keys::Positions(_) => Flow::ret(AsSequence::Positions(k.vals().to_vec()), cx),
                Keys::Fields(_) | Keys::Points(_) => Flow::fault(at, &cx),
            }),
            Val::Atoms(vs) => match vs.iter().any(|v| kind_of(v) == ValueKind::Str) {
                true => gap(at, "a sequence operation on a string"),
                false => Ok(Flow::fault(at, &cx)),
            },
            Val::Int(_) | Val::Set { .. } | Val::Lazy(_) => Ok(Flow::fault(at, &cx)),
        }
    }

    /// A fold may consume a canonical listing only with evidence of Java's order
    pub fn fold_keys<'p>(
        &self,
        at: &Expr,
        method: super::FoldMethod,
        input: &(Val, SetFacts),
        keys: Option<&(Val, SetFacts)>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Rc<NormalizedMembers>>> {
        use super::FoldMethod as F;
        let (v, facts) = input;
        let listed = |set: &Val, facts: SetFacts, cx| {
            if facts.listing != Listing::Canonical {
                return identity(at, "a fold over a set with unproven Java enumeration order");
            }
            self.members(at, set, cx)
        };
        // FoldSeq deliberately accepts every function, not just sequences. The
        // restricted walk never enumerates the function's own domain
        if method != F::Set
            && !matches!(v, Val::Seq { .. } | Val::Keyed(_))
            && !matches!(v, Val::Canon(c) if matches!(c.node(), Node::Seq(_) | Node::Fun(_) | Node::Rec(_)))
        {
            return Ok(Flow::fault(at, &cx));
        }
        let domain = |cx| self.set_unary(at, SetUnary::Domain, v, cx);
        match method {
            F::Left | F::LeftDomain | F::Right | F::RightDomain => self
                .as_seq(at, v, cx)?
                .bind(|_, c| domain(c))?
                .bind(|d, c| self.members(at, &d, c)),
            F::Function | F::Bag => domain(cx)?.bind(|d, c| listed(&d, facts.domain(&d), c)),
            F::OnSet => {
                let (set, facts) = keys.expect("checked fold signature");
                if !is_set(set) {
                    return Ok(Flow::fault(at, &cx));
                }
                listed(set, *facts, cx)
            }
            F::Set if is_set(v) => listed(v, *facts, cx),
            F::Set => identity(at, "FoldSet with a non-enumerable Java argument"),
        }
    }

    /// Look up the value or count only at the key that needs it
    pub fn fold_item<'p>(
        &self,
        at: &Expr,
        method: super::FoldMethod,
        input: &(Val, SetFacts),
        key: Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, (Binding<'p>, usize)>> {
        use super::FoldMethod as F;
        let (v, facts) = input;
        match method {
            F::Set => Ok(Flow::ret((Binding::Val(key, facts.taken()), 1), cx)),
            F::LeftDomain | F::RightDomain => {
                Ok(Flow::ret((Binding::Val(key, SetFacts::SCALAR), 1), cx))
            }
            F::Left | F::Right | F::Function | F::OnSet => Ok(self
                .apply(at, v, &key, cx)?
                .map(|x| (Binding::Val(x, facts.taken()), 1))),
            F::Bag => self.apply(at, v, &key, cx)?.bind(|count, c| {
                let count = Self::exact(at, &count)?;
                let Node::Int(n @ 1..) = count.node() else {
                    return Ok(Flow::fault(at, &c));
                };
                if n as usize > MEMBER_LIMIT {
                    return too_large(at, "a bag multiplicity", n as usize);
                }
                Ok(Flow::ret(
                    (Binding::Val(key.clone(), SetFacts::UNKNOWN), n as usize),
                    c,
                ))
            }),
        }
    }

    /// Multi-key bags can have a different construction order from their canonical graph
    pub fn independent_bag(&self, body: &Expr, base: &Val, bag: &Val, keys: &[CanonValue]) -> bool {
        use warpspec_sema::hir::{BuiltinId, ExprKind};
        let (Val::Canon(base), Val::Canon(bag)) = (base, bag) else {
            return false;
        };
        let pair = |args: &[Expr]| {
            matches!(args, [a, b] if matches!(
                (&a.kind, &b.kind),
                (ExprKind::Local(LocalSlot { depth: 0, idx: 0 }), ExprKind::Local(LocalSlot { depth: 0, idx: 1 }))
                | (ExprKind::Local(LocalSlot { depth: 0, idx: 1 }), ExprKind::Local(LocalSlot { depth: 0, idx: 0 }))
            ))
        };
        // any prefix fits the canonical integer width, even if zeros come last
        let mut lo = 0i64;
        let mut hi = 0i64;
        let mut magnitude = 1i64;
        for k in keys {
            let Ok(count) = ops::apply::<_, OpError>(self.tree, bag, k) else {
                return false;
            };
            let Node::Int(n @ 1..) = count.node() else {
                return false;
            };
            match (&body.kind, base.node(), k.node()) {
                (ExprKind::Builtin(BuiltinId::Plus, args), Node::Int(b), Node::Int(x))
                    if pair(args) =>
                {
                    let term = i64::from(x) * i64::from(n);
                    lo = lo.saturating_add(term.min(0));
                    hi = hi.saturating_add(term.max(0));
                    if lo < INT_MIN - i64::from(b) || hi > INT_MAX - i64::from(b) {
                        return false;
                    }
                }
                (ExprKind::Builtin(BuiltinId::Times, args), Node::Int(b), Node::Int(x))
                    if pair(args) =>
                {
                    if b != 0 && x != 0 {
                        magnitude = magnitude
                            .saturating_mul(i64::from(x).abs().saturating_pow(n.unsigned_abs()));
                        if magnitude.saturating_mul(i64::from(b).abs()) > INT_MAX {
                            return false;
                        }
                    }
                }
                (ExprKind::And(args) | ExprKind::Or(args), Node::Bool(_), Node::Bool(_))
                    if pair(args) => {}
                _ => return false,
            }
        }
        true
    }

    /// The operator a method is about to apply, and TLC's error where it was handed a literal
    pub fn apply_operand<'p, const N: usize>(
        &self,
        at: &Expr,
        o: &Operand<'p, N>,
        cx: Cx<'p>,
    ) -> Flow<'p, Closure<'p>> {
        match o {
            Operand::Applicable(c) => Flow::ret(c.closure().clone(), cx),
            Operand::Literal => Flow::fault(at, &cx),
        }
    }

    /// `c` as TLC hands an operator argument of arity `N` to a method: a gap where its arity
    /// differs
    pub fn operand<'p, const N: usize>(&self, at: &Expr, c: Closure<'p>) -> R<Operand<'p, N>> {
        let (arity, literal) = match &c {
            Closure::Global(id) => {
                let op = &self.program.ops[*id];
                (op.params.len(), op.literal_body)
            }
            Closure::Lambda(l, _) => (l.params as usize, l.literal_body),
            Closure::Def { group, idx, .. } => {
                let d = &group.defs[*idx];
                (d.params.len(), d.literal_body)
            }
        };
        if arity != N {
            return gap(
                at,
                format!("an operator of arity {arity} where {N} is needed"),
            );
        }
        Ok(match JavaOperator::of(literal) {
            JavaOperator::Literal => Operand::Literal,
            JavaOperator::Callable => Operand::Applicable(Callable(c)),
        })
    }

    /// `v` as TLC prints it: only scalars print as their canonical text whatever Java class
    /// holds them; a set's, record's or function's text depends on how TLC built it
    pub fn renderable(&self, at: &Expr, v: &Val) -> R<Renderable> {
        let scalar = match v {
            Val::Canon(c) => match c.node() {
                Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => true,
                Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => false,
            },
            Val::Int(_) | Val::Atoms(_) => true,
            Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Lazy(_) => false,
        };
        match scalar {
            true => Ok(Renderable(v.clone())),
            false => identity(
                at,
                "shows a set, sequence, record or function, whose text TLC builds from its \
                 Java class",
            ),
        }
    }

    // ---- integers ----

    /// Follow only results that can pass the canonical integer guard
    pub fn arith<'p>(
        &self,
        at: &Expr,
        op: IntOp,
        a: &Val,
        b: &Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let (Some(x), Some(y)) = (Self::ints(a), Self::ints(b)) else {
            return Ok(Flow::fault(at, &cx));
        };
        if let (Some(i), Some(j)) = (x.single(), y.single()) {
            let r = match op {
                IntOp::Add => self.integers.add(i, j),
                IntOp::Sub => self.integers.subtract(i, j),
                IntOp::Mul => self.integers.multiply(i, j),
                IntOp::Div => self.integers.divide(Division::Quotient, i, j),
                IntOp::Mod => self.integers.divide(Division::Modulo, i, j),
                IntOp::Pow => self.integers.power(i, j),
            };
            return Ok(match r {
                // a singleton on one path can still depend on the runtime state
                Ok(n) => match i32_of(n) {
                    Some(n) => Flow::val(Val::Canon(self.tree.int(n)), cx),
                    // Init has no runtime guard and must distinguish width from a TLC error
                    None if cx.target() == Target::Init => return Err(Halt::IntegerWidth),
                    None => Flow::fault(at, &cx),
                },
                Err(f) if f.is_refusal() => return Err(Halt::IntegerWidth),
                Err(_) => Flow::fault(at, &cx),
            });
        }
        let wide = |v: i64| i128::from(v);
        let (smin, smax, klo, khi, mut fault) = match op {
            IntOp::Add => (
                wide(x.min()) + wide(y.min()),
                wide(x.max()) + wide(y.max()),
                wide(x.lo) + wide(y.lo),
                wide(x.hi) + wide(y.hi),
                false,
            ),
            IntOp::Sub => (
                wide(x.min()) - wide(y.max()),
                wide(x.max()) - wide(y.min()),
                wide(x.lo) - wide(y.hi),
                wide(x.hi) - wide(y.lo),
                false,
            ),
            IntOp::Mul => {
                let span = |p: [i128; 4]| (p.into_iter().min(), p.into_iter().max());
                let (smin, smax) = span([
                    wide(x.min()) * wide(y.min()),
                    wide(x.min()) * wide(y.max()),
                    wide(x.max()) * wide(y.min()),
                    wide(x.max()) * wide(y.max()),
                ]);
                let (klo, khi) = span([
                    wide(x.lo) * wide(y.lo),
                    wide(x.lo) * wide(y.hi),
                    wide(x.hi) * wide(y.lo),
                    wide(x.hi) * wide(y.hi),
                ]);
                let (Some(smin), Some(smax), Some(klo), Some(khi)) = (smin, smax, klo, khi) else {
                    return gap(at, "an empty product");
                };
                (smin, smax, klo, khi, false)
            }
            IntOp::Div => {
                let Some(d) = y.single() else {
                    return gap(at, "integer division by a divisor of several values");
                };
                if d == 0 {
                    return Ok(Flow::fault(at, &cx));
                }
                let q = |n: i64| wide(warpspec_value::integer::floor_quotient(n, d).unwrap_or(n));
                let (a1, a2) = (q(x.min()), q(x.max()));
                let (k1, k2) = (q(x.lo), q(x.hi));
                (a1.min(a2), a1.max(a2), k1.min(k2), k1.max(k2), false)
            }
            IntOp::Mod => {
                if y.max() <= 0 {
                    return Ok(Flow::fault(at, &cx));
                }
                // a divisor that may be below one is TLC's error on those paths
                let fault = y.min() <= 0;
                let top = wide(y.max()) - 1;
                match y.single() {
                    Some(d) if x.min() >= 0 && x.max() < d => {
                        (wide(x.min()), wide(x.max()), wide(x.lo), wide(x.hi), fault)
                    }
                    Some(_) | None => (0, top, 0, top, fault),
                }
            }
            IntOp::Pow => return gap(at, "a power of an operand of several values"),
        };
        let range = wide(INT_MIN)..=wide(INT_MAX);
        if !range.contains(&smin) || !range.contains(&smax) {
            fault = true;
        }
        let (lo, hi) = (smin.max(wide(INT_MIN)), smax.min(wide(INT_MAX)));
        let mut out = match fault {
            true => Flow::fault(at, &cx),
            false => Flow::empty(),
        };
        if lo <= hi {
            let clip = |v: i128| v.clamp(lo, hi) as i64;
            let (lo, hi) = (lo as i64, hi as i64);
            let (klo, khi) = (clip(klo), clip(khi));
            let iv = Iv {
                lo: klo,
                hi: khi,
                open_lo: lo < klo && (x.open_lo || x.open_hi || y.open_lo || y.open_hi),
                open_hi: hi > khi && (x.open_lo || x.open_hi || y.open_lo || y.open_hi),
            };
            // a closed result is exactly lo..hi
            let iv = match iv.open_lo || iv.open_hi {
                true => iv,
                false => Iv::closed(lo, hi),
            };
            out = out.union(Flow::val(self.int_val(iv), cx));
        }
        Ok(out)
    }

    /// `-a`
    pub fn neg<'p>(&self, at: &Expr, a: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let zero = Val::Canon(self.tree.int(0));
        self.arith(at, IntOp::Sub, &zero, a, cx)
    }

    /// The one integer `b` is, where `a` is an integer known only by its bounds
    pub fn limit(a: &Val, b: &Val) -> Option<i64> {
        match a {
            Val::Int(_) => Self::ints(b)?.single(),
            Val::Canon(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => None,
        }
    }

    /// The outcomes `f` of the equality `a = b`, each path where it holds reading an integer
    /// it compared within the other's bounds
    pub fn guarded_equal<'p>(
        f: Flow<'p, Val>,
        a: (Option<Spot>, &Val),
        b: (Option<Spot>, &Val),
    ) -> Flow<'p, Val> {
        let (Some(x), Some(y)) = (Self::ints(a.1), Self::ints(b.1)) else {
            return f;
        };
        f.guards_with(|v, cx| {
            let equal = matches!(v, Val::Canon(c) if matches!(c.node(), Node::Bool(true)));
            let mut cx = cx.clone();
            if equal {
                for op in [IntCmp::Le, IntCmp::Ge] {
                    for (spot, limit) in [(&a.0, y), (&b.0, x)] {
                        if let Some(spot) = spot {
                            cx = cx.compared(spot.clone(), op, limit);
                        }
                    }
                }
            }
            cx.guards
        })
    }

    /// The outcomes `f` of the comparison `a op b`, each path reading an integer it compared
    /// within the bound its answer proves
    pub fn guarded<'p>(
        f: Flow<'p, Val>,
        op: IntCmp,
        a: (Option<Spot>, &Val),
        b: (Option<Spot>, &Val),
    ) -> Flow<'p, Val> {
        let (Some(x), Some(y)) = (Self::ints(a.1), Self::ints(b.1)) else {
            return f;
        };
        Flow(
            f.0.into_iter()
                .map(|o| match o {
                    Outcome::Return(v, mut cx, facts) => {
                        let truth = match &v {
                            Val::Canon(c) => match c.node() {
                                Node::Bool(b) => Some(b),
                                Node::Int(_)
                                | Node::Str(_)
                                | Node::Model(_)
                                | Node::Set(_)
                                | Node::Seq(_)
                                | Node::Rec(_)
                                | Node::Fun(_) => None,
                            },
                            Val::Int(_)
                            | Val::Seq { .. }
                            | Val::Set { .. }
                            | Val::Keyed(_)
                            | Val::Atoms(_)
                            | Val::Lazy(_) => None,
                        };
                        if let Some(truth) = truth {
                            let op = match truth {
                                true => op,
                                false => op.negated(),
                            };
                            if let Some(u) = &a.0 {
                                cx = cx.compared(u.clone(), op, y);
                            }
                            if let Some(u) = &b.0 {
                                cx = cx.compared(u.clone(), op.flipped(), x);
                            }
                        }
                        Outcome::Return(v, cx, facts)
                    }
                    Outcome::Fault(e, fx) => Outcome::Fault(e, fx),
                    Outcome::Prune(fx) => Outcome::Prune(fx),
                })
                .collect(),
        )
    }

    /// An integer comparison: TLC's error for an operand of another kind
    pub fn compare<'p>(
        &self,
        at: &Expr,
        op: IntCmp,
        a: &Val,
        b: &Val,
        cx: Cx<'p>,
    ) -> Flow<'p, Val> {
        let (Some(x), Some(y)) = (Self::ints(a), Self::ints(b)) else {
            return Flow::fault(at, &cx);
        };
        let (t, f) = match op {
            IntCmp::Lt => (x.min() < y.max(), x.max() >= y.min()),
            IntCmp::Le => (x.min() <= y.max(), x.max() > y.min()),
            IntCmp::Gt => (x.max() > y.min(), x.min() <= y.max()),
            IntCmp::Ge => (x.max() >= y.min(), x.min() < y.max()),
        };
        self.either(t, f, cx)
    }

    /// The least and the greatest integer `a .. b` may hold, none for bounds of another kind
    pub fn span(a: &Val, b: &Val) -> Option<(i64, i64)> {
        Some((Self::ints(a)?.min(), Self::ints(b)?.max()))
    }

    /// `a .. b`: a canonical set up to [`MEMBER_LIMIT`] members, else a set known by its size
    pub fn range<'p>(&self, at: &Expr, a: &Val, b: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let (Some(x), Some(y)) = (Self::ints(a), Self::ints(b)) else {
            return Ok(Flow::fault(at, &cx));
        };
        if let (Some(lo), Some(hi)) = (x.single(), y.single()) {
            let n = (i128::from(hi) - i128::from(lo) + 1).max(0);
            if n <= MEMBER_LIMIT as i128 {
                let members = (lo..=hi).filter_map(i32_of).map(|i| self.tree.int(i));
                return self.canon(at, ops::set(self.tree, members.collect()), cx);
            }
            let card = i64::try_from(n).unwrap_or(i64::MAX);
            return Ok(Flow::val(
                Val::Set {
                    card: Iv::closed(card, card),
                    elem: Some(Rc::new(Cover::Int(Iv::closed(lo, hi)))),
                },
                cx,
            ));
        }
        let lo = x.min();
        let hi = y.max();
        let most = (i128::from(hi) - i128::from(lo) + 1).max(0);
        let least = (i128::from(y.min()) - i128::from(x.max()) + 1).max(0);
        let card = Iv {
            lo: i64::try_from(least).unwrap_or(i64::MAX),
            hi: i64::try_from(most).unwrap_or(i64::MAX),
            open_lo: false,
            open_hi: false,
        };
        let elem = (lo <= hi).then(|| Rc::new(Cover::Int(Iv::closed(lo, hi))));
        Ok(Flow::val(Val::Set { card, elem }, cx))
    }

    // ---- equality and membership ----

    /// Whether the canonical value `v` is comparable with every value `c` covers, by TLC's
    /// order: a gap where the cover holds kinds the analysis cannot pair
    fn comparable_with(&self, at: &Expr, c: &Cover, v: &CanonValue) -> R<()> {
        let check = |u: &CanonValue| match self.tree.cmp(u, v) {
            Ok(_) => Ok(()),
            Err(e) => match check_failed(at, e) {
                // a clash of kinds TLC raises is no pairing the abstract transfer proves
                Failed::Fault => gap(at, "compares a value with one of another kind"),
                Failed::Halt(h) => Err(h),
            },
        };
        match c {
            Cover::Exact(us) | Cover::Atoms(us) => us.iter().try_for_each(check),
            Cover::Keyed(_) => match self
                .cover_sort(c)
                .is_some_and(|s| self.tree.sorts().compatible(s, v.sort()))
            {
                true => Ok(()),
                false => gap(
                    at,
                    "compares a function with a value it may not compare with",
                ),
            },
            Cover::Int(_) => match v.node() {
                Node::Int(_) => Ok(()),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => gap(at, "compares an integer with another kind"),
            },
            // TLC compares a set with a set and a sequence with a sequence; a set against a
            // tuple is its error, which the abstract transfers do not pair
            Cover::Seq { elem, .. } => {
                let parts = match v.node() {
                    Node::Seq(xs) => xs,
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Set(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => {
                        return gap(at, "compares a sequence with another kind");
                    }
                };
                match elem {
                    Some(e) => parts
                        .iter()
                        .try_for_each(|p| self.comparable_with(at, e, p)),
                    None => Ok(()),
                }
            }
            Cover::Set { elem, .. } => {
                let parts = match v.node() {
                    Node::Set(xs) => xs,
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => {
                        return gap(at, "compares a set with another kind");
                    }
                };
                match elem {
                    Some(e) => parts
                        .iter()
                        .try_for_each(|p| self.comparable_with(at, e, p)),
                    None => Ok(()),
                }
            }
        }
    }

    /// Whether two covers are comparable, by the kinds the abstract transfers pair
    fn covers_comparable(&self, at: &Expr, a: &Cover, b: &Cover) -> R<()> {
        if let (Some(x), Some(y)) = (self.cover_sort(a), self.cover_sort(b))
            && self.tree.sorts().compatible(x, y)
        {
            return Ok(());
        }
        match (a, b) {
            (Cover::Exact(us) | Cover::Atoms(us), other)
            | (other, Cover::Exact(us) | Cover::Atoms(us)) => us
                .iter()
                .try_for_each(|u| self.comparable_with(at, other, u)),
            (Cover::Int(_), Cover::Int(_)) => Ok(()),
            (Cover::Seq { elem: x, .. }, Cover::Seq { elem: y, .. })
            | (Cover::Set { elem: x, .. }, Cover::Set { elem: y, .. }) => match (x, y) {
                (Some(x), Some(y)) => self.covers_comparable(at, x, y),
                (Some(_), None) | (None, Some(_)) | (None, None) => Ok(()),
            },
            (Cover::Seq { elem, .. }, Cover::Keyed(rows))
            | (Cover::Keyed(rows), Cover::Seq { elem, .. }) => {
                for row in rows {
                    if !matches!(row.keys(), Keys::Positions(_)) {
                        return gap(at, "compares a sequence with another kind");
                    }
                    for v in row.vals() {
                        if let Some(e) = elem {
                            self.covers_comparable(at, e, v)?;
                        }
                    }
                }
                Ok(())
            }
            // a domain either settles the comparison or is one both are defined on
            (Cover::Keyed(x), Cover::Keyed(y)) => match (x.as_slice(), y.as_slice()) {
                ([x], [y]) if x.keys() == y.keys() => x
                    .vals()
                    .iter()
                    .zip(y.vals())
                    .try_for_each(|(x, y)| self.covers_comparable(at, x, y)),
                _ => gap(at, "compares functions on domains the analysis cannot pair"),
            },
            (Cover::Int(_) | Cover::Seq { .. } | Cover::Set { .. } | Cover::Keyed(_), _) => {
                gap(at, "compares values of kinds the analysis cannot pair")
            }
        }
    }

    fn cover_of(at: &Expr, v: &Val) -> R<Cover> {
        Cover::of_val(v).map_err(|l| Halt::Gap {
            expr: at.id(),
            why: l.0,
        })
    }

    /// `a = b` by TLC's equality: TLC's error where it raises one, and identity sensitivity
    /// where the answer depends on how TLC holds the values
    pub fn equal<'p>(&self, at: &Expr, a: &Val, b: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match (a, b) {
            (Val::Canon(x), Val::Canon(y)) => match self.tree.eq(x, y) {
                Ok(t) => Ok(self.boolean(t, cx)),
                Err(e) => match check_failed(at, e) {
                    Failed::Fault => Ok(Flow::fault(at, &cx)),
                    Failed::Halt(h) => Err(h),
                },
            },
            (Val::Lazy(_), _) | (_, Val::Lazy(_)) => identity(
                at,
                "compares a set TLC holds unconverted, whose conversion may fail",
            ),
            (x, y) => {
                let (cx_, cy) = (Self::cover_of(at, x)?, Self::cover_of(at, y)?);
                self.covers_comparable(at, &cx_, &cy)?;
                // equal only where both may be one value
                Ok(self.either(may_equal(&cx_, &cy), true, cx))
            }
        }
    }

    /// `x \in s`
    pub fn member<'p>(&self, at: &Expr, x: &Val, s: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match s {
            Val::Canon(set) => {
                let members = match set.node() {
                    Node::Set(ms) => ms,
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => return Ok(Flow::fault(at, &cx)),
                };
                match x {
                    Val::Canon(v) => match ops::mem::<_, OpError>(self.tree, v, set) {
                        Ok(t) => Ok(self.boolean(t, cx)),
                        Err(e) => match op_failed(at, e) {
                            Failed::Fault => Ok(Flow::fault(at, &cx)),
                            Failed::Halt(h) => Err(h),
                        },
                    },
                    Val::Int(iv) => {
                        self.comparable_with(
                            at,
                            &Cover::Exact(members.to_vec()),
                            &self.tree.int(0),
                        )?;
                        let inside = members
                            .iter()
                            .filter(|m| match m.node() {
                                Node::Int(i) => (iv.min()..=iv.max()).contains(&i64::from(i)),
                                Node::Bool(_)
                                | Node::Str(_)
                                | Node::Model(_)
                                | Node::Set(_)
                                | Node::Seq(_)
                                | Node::Rec(_)
                                | Node::Fun(_) => false,
                            })
                            .count();
                        let span = i128::from(iv.max()) - i128::from(iv.min()) + 1;
                        Ok(self.either(inside > 0, (inside as i128) < span, cx))
                    }
                    Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                        if members.is_empty() {
                            return Ok(self.boolean(false, cx));
                        }
                        let (c, ms) = (Self::cover_of(at, x)?, Cover::Exact(members.to_vec()));
                        self.covers_comparable(at, &c, &ms)?;
                        Ok(self.either(may_equal(&c, &ms), true, cx))
                    }
                    Val::Lazy(_) => identity(at, "tests membership of a set TLC holds unconverted"),
                }
            }
            Val::Set { card, elem } => {
                let Some(e) = elem else {
                    return Ok(self.boolean(false, cx));
                };
                let c = Self::cover_of(at, x)?;
                self.covers_comparable(at, &c, e)?;
                // a set of as many integers as its interval holds them all
                if let (Cover::Int(all), Some(i)) = (&**e, Self::ints(x))
                    && card.single().is_some()
                    && card.single() == all.max().checked_sub(all.min()).map(|n| n + 1)
                {
                    let yes = i.min() <= all.max() && i.max() >= all.min();
                    let no = i.min() < all.min() || i.max() > all.max();
                    return Ok(self.either(yes, no, cx));
                }
                Ok(self.either(may_equal(&c, e), true, cx))
            }
            Val::Lazy(l) => self.lazy_member(at, x, l, cx),
            Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                Ok(Flow::fault(at, &cx))
            }
        }
    }

    /// Membership in `Nat`, `Int`, `STRING` or `Seq(S)`, as TLC tests it without converting
    /// the set: by the value's kind; a model value, whose test depends on its type, is a gap
    fn lazy_member<'p>(&self, at: &Expr, x: &Val, l: &Lazy, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        if let Lazy::Functions { .. } | Lazy::Tuples(_) | Lazy::Records(_) = l {
            return Ok(self.in_product(at, x, l)?.flow(self, at, cx));
        }
        match (l, x) {
            (Lazy::Nat | Lazy::Int, Val::Int(iv)) => {
                let t = match l {
                    Lazy::Nat => (iv.max() >= 0, iv.min() < 0),
                    Lazy::Int
                    | Lazy::Strings
                    | Lazy::SeqOf(_)
                    | Lazy::Functions { .. }
                    | Lazy::Tuples(_)
                    | Lazy::Records(_) => (true, false),
                };
                Ok(self.either(t.0, t.1, cx))
            }
            (_, Val::Lazy(_)) => identity(at, "tests membership of a set TLC holds unconverted"),
            (_, Val::Atoms(vs)) => {
                let mut all = Answers::default();
                for v in vs.iter() {
                    all = all.or(Answers::exactly(self.lazy_holds(at, l, v)?));
                }
                Ok(all.flow(self, at, cx))
            }
            (Lazy::SeqOf(s), Val::Keyed(k)) => match k.keys() {
                Keys::Positions(_) => {
                    let tests = k.vals().iter().map(|v| self.covers_in(at, v, s));
                    Ok(Answers::in_order(tests)?.flow(self, at, cx))
                }
                Keys::Fields(_) | Keys::Points(_) => Ok(Flow::fault(at, &cx)),
            },
            (Lazy::SeqOf(s), Val::Seq { elem, .. }) => {
                if let Some(e) = elem {
                    for value in e.choices() {
                        let cases = self.member(at, &value, s, cx.clone())?;
                        if cases
                            .0
                            .iter()
                            .any(|case| !matches!(case, Outcome::Return(..)))
                        {
                            return gap(at, "sequence membership can fail on an element");
                        }
                    }
                }
                Ok(self.either(true, true, cx))
            }
            (
                Lazy::Nat | Lazy::Int | Lazy::Strings,
                Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_),
            )
            | (Lazy::Strings, Val::Int(_))
            | (Lazy::SeqOf(_), Val::Int(_) | Val::Set { .. }) => Ok(Flow::fault(at, &cx)),
            (
                Lazy::Functions { .. } | Lazy::Tuples(_) | Lazy::Records(_),
                Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_),
            ) => gap(at, "a product tested as another set"),
            (_, Val::Canon(v)) => Ok(match self.lazy_holds(at, l, v)? {
                Some(t) => self.boolean(t, cx),
                None => Flow::fault(at, &cx),
            }),
        }
    }

    /// How a test of any value `c` covers in the set `s` may end
    fn covers_in(&self, at: &Expr, c: &Cover, s: &Val) -> R<Answers> {
        let mut all = Answers::default();
        for v in c.choices() {
            let f = self.member(at, &self.settled(v), s, Cx::state(Vec::new()))?;
            all = all.or(Answers::of(&f));
        }
        Ok(all)
    }

    /// How a test of `x` in a product of sets the analysis does not list may end: TLC tests a
    /// function's domain, a tuple's length or a record's names, then each part in order
    /// (`SetOfFcnsValue.member`, `SetOfTuplesValue.member`, `SetOfRcdsValue.member`)
    fn in_product(&self, at: &Expr, x: &Val, l: &Lazy) -> R<Answers> {
        let atom = |v: &CanonValue| matches!(v.node(), Node::Model(_));
        let model = match x {
            Val::Canon(v) => atom(v),
            Val::Atoms(vs) => vs.iter().any(atom),
            Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Lazy(_) => false,
        };
        if model {
            return gap(at, "membership of a model value in a product of sets");
        }
        if let Val::Lazy(_) = x {
            return identity(at, "tests membership of a set TLC holds unconverted");
        }
        if let Val::Seq { len, elem } = x {
            return self.sequences_in_product(at, *len, elem.as_deref(), l);
        }
        let Some(row) = Self::row(x) else {
            return Ok(Answers::FAILS);
        };
        let each = |sets: &[&Val]| {
            let tests = row.vals().iter().zip(sets);
            Answers::in_order(tests.map(|(v, s)| self.covers_in(at, v, s)))
        };
        match l {
            Lazy::Functions { domain, range } => match self.on_domain(at, row.keys(), domain)? {
                true => each(&vec![&**range; row.keys().len()]),
                false => Ok(Answers::NO),
            },
            Lazy::Tuples(sets) => match row.keys() {
                Keys::Positions(n) if *n == sets.len() => each(&sets.iter().collect::<Vec<_>>()),
                Keys::Positions(_) => Ok(Answers::NO),
                Keys::Fields(_) | Keys::Points(_) => {
                    gap(at, "a product test of a function that is no tuple")
                }
            },
            Lazy::Records(sets) => match row.keys() {
                Keys::Fields(names) if names.len() != sets.len() => Ok(Answers::NO),
                Keys::Fields(names) if names.iter().zip(sets).all(|(n, (m, _))| n == m) => {
                    each(&sets.iter().map(|(_, s)| s).collect::<Vec<_>>())
                }
                Keys::Fields(_) | Keys::Positions(_) | Keys::Points(_) => {
                    gap(at, "a record product test of a value on other names")
                }
            },
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::SeqOf(_) => {
                gap(at, "an infinite set tested as a product")
            }
        }
    }

    /// [`Self::in_product`] of a sequence of a length in `len` whose elements `elem` covers
    fn sequences_in_product(
        &self,
        at: &Expr,
        len: Iv,
        elem: Option<&Cover>,
        l: &Lazy,
    ) -> R<Answers> {
        let sets: Vec<&Val> = match l {
            Lazy::Functions { domain, range } => {
                let Node::Set(keys) = domain.node() else {
                    return gap(at, LAZY_OPERAND);
                };
                match self.on_domain(at, &Keys::Positions(keys.len()), domain)? {
                    true => vec![&**range; keys.len()],
                    false => return Ok(Answers::NO),
                }
            }
            Lazy::Tuples(sets) => sets.iter().collect(),
            Lazy::Records(_) | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::SeqOf(_) => {
                return gap(at, "a record product test of a sequence");
            }
        };
        let n = i64::try_from(sets.len()).unwrap_or(INT_MAX);
        let (fits, other) = (
            (len.min()..=len.max()).contains(&n),
            len.single() != Some(n),
        );
        let mut all = match fits {
            true => Answers::in_order(
                sets.iter()
                    .filter_map(|s| elem.map(|e| self.covers_in(at, e, s))),
            )?,
            false => Answers::default(),
        };
        if other {
            all = all.or(Answers::NO);
        }
        Ok(all)
    }

    /// Whether the functions on `keys` have the canonical set `domain` as theirs, as TLC
    /// compares the two
    fn on_domain(&self, at: &Expr, keys: &Keys, domain: &CanonValue) -> R<bool> {
        let have = ops::domain::<_, OpError>(self.tree, &self.numbered(at, keys)?);
        let Ok(have) = have else {
            return gap(at, "the domain of a function");
        };
        self.tree
            .eq(&have, domain)
            .or_else(|_| identity(at, "a function set's domain compared by class"))
    }

    /// Whether the canonical `v` is in the infinite set `l`, none where TLC stops with its
    /// error; a model value, whose test depends on its type, is a gap
    fn lazy_holds(&self, at: &Expr, l: &Lazy, v: &CanonValue) -> R<Option<bool>> {
        if let Lazy::Functions { .. } | Lazy::Tuples(_) | Lazy::Records(_) = l {
            return match self.in_product(at, &Val::Canon(v.clone()), l)? {
                Answers::YES => Ok(Some(true)),
                Answers::NO => Ok(Some(false)),
                Answers::FAILS => Ok(None),
                _ => gap(at, "a membership test in a set not held exactly"),
            };
        }
        Ok(match (l, v.node()) {
            (Lazy::Nat, Node::Int(i)) => Some(i >= 0),
            (Lazy::Int, Node::Int(_)) | (Lazy::Strings, Node::Str(_)) => Some(true),
            (_, Node::Model(_)) => {
                return gap(at, "membership of a model value in an infinite set");
            }
            (Lazy::SeqOf(s), Node::Seq(xs)) => {
                let mut all = true;
                for e in xs {
                    match self.holds_whole(at, e, s)? {
                        Some(true) => {}
                        Some(false) => {
                            all = false;
                            break;
                        }
                        None => return Ok(None),
                    }
                }
                Some(all)
            }
            (Lazy::SeqOf(_), Node::Str(_)) => {
                return gap(at, "membership of a string in a set of sequences");
            }
            (
                Lazy::Nat
                | Lazy::Int
                | Lazy::Strings
                | Lazy::SeqOf(_)
                | Lazy::Functions { .. }
                | Lazy::Tuples(_)
                | Lazy::Records(_),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_),
            ) => None,
        })
    }

    // ---- sets ----

    /// `{a, b, ...}`: canonical where every element is; TLC's sort of the members must be
    /// proven to compare them
    pub fn set_enum<'p>(&self, at: &Expr, xs: Vec<Val>, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let mut canon = Vec::with_capacity(xs.len());
        for x in &xs {
            match x {
                Val::Canon(c) => canon.push(c.clone()),
                Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                    return self.abstract_set(at, &xs, cx);
                }
                Val::Lazy(_) => {
                    return identity(at, "a set holding a set TLC holds unconverted");
                }
            }
        }
        self.canon(at, ops::set(self.tree, canon), cx)
    }

    /// A set of some abstract members, known by its size
    fn abstract_set<'p>(&self, at: &Expr, xs: &[Val], cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let mut elem: Option<Cover> = None;
        for x in xs {
            let c = Self::cover_of(at, x)?;
            if let Some(e) = &elem {
                self.covers_comparable(at, e, &c)?;
            }
            elem = Some(match elem {
                Some(e) => e.join(&c).map_err(|l| Halt::Gap {
                    expr: at.id(),
                    why: l.0,
                })?,
                None => c,
            });
        }
        let n = i64::try_from(xs.len()).unwrap_or(i64::MAX);
        Ok(Flow::val(
            Val::Set {
                card: Iv::closed(n.min(1), n),
                elem: elem.map(Rc::new),
            },
            cx,
        ))
    }

    /// `a \cup b`, `a \cap b` or `a \ b`
    pub fn set_op<'p>(
        &self,
        at: &Expr,
        op: SetOp,
        a: &Val,
        b: &Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        match (a, b) {
            (Val::Canon(x), Val::Canon(y)) => {
                let r = match op {
                    SetOp::Union => ops::union(self.tree, x, y),
                    SetOp::Intersect => ops::intersect(self.tree, x, y),
                    SetOp::Minus => ops::diff(self.tree, x, y),
                };
                self.lazy_canon(at, r, cx)
            }
            (Val::Lazy(_), _) | (_, Val::Lazy(_)) => {
                gap(at, "a set operation on a set TLC holds unconverted")
            }
            (x, y) => {
                let (Some((ca, ea)), Some((cb, eb))) = (self.set_shape(x), self.set_shape(y))
                else {
                    return gap(at, LAZY_OPERAND);
                };
                if let (Some(p), Some(q)) = (&ea, &eb) {
                    self.covers_comparable(at, p, q)?;
                }
                let (card, elem) = match op {
                    SetOp::Union => {
                        let elem = match (ea, eb) {
                            (Some(p), Some(q)) => Some(p.join(&q).map_err(|l| Halt::Gap {
                                expr: at.id(),
                                why: l.0,
                            })?),
                            (p, q) => p.or(q),
                        };
                        let card = Iv {
                            lo: ca.lo.max(cb.lo),
                            hi: ca.hi.saturating_add(cb.hi),
                            open_lo: false,
                            open_hi: ca.open_hi || cb.open_hi,
                        };
                        (card, elem)
                    }
                    SetOp::Intersect | SetOp::Minus => {
                        let card = Iv {
                            lo: 0,
                            hi: ca.hi,
                            open_lo: false,
                            open_hi: ca.open_hi,
                        };
                        (card, ea)
                    }
                };
                Ok(Flow::val(
                    Val::Set {
                        card,
                        elem: elem.map(Rc::new),
                    },
                    cx,
                ))
            }
        }
    }

    /// A set value's size and member cover, none for a value that is no set
    fn set_shape(&self, v: &Val) -> Option<(Iv, Option<Cover>)> {
        match v {
            Val::Canon(c) => match c.node() {
                Node::Set(ms) => {
                    let n = i64::try_from(ms.len()).unwrap_or(i64::MAX);
                    let elem = (!ms.is_empty()).then(|| Cover::Exact(ms.to_vec()));
                    Some((Iv::closed(n, n), elem))
                }
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            },
            Val::Set { card, elem } => Some((*card, elem.as_deref().cloned())),
            Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) | Val::Lazy(_) => None,
        }
    }

    /// The fields of a record product, each name ranked as TLC interned it
    pub fn ranked<T>(&self, at: &Expr, fields: Vec<(&str, T)>) -> R<RankedFields<T>> {
        let mut named = Vec::with_capacity(fields.len());
        for (n, v) in fields {
            named.push((self.field_name(at, n)?, v));
        }
        RankedFields::new(named).map_err(|e| Halt::Gap {
            expr: at.id(),
            why: format!("record product fields TLC cannot rank: {e:?}"),
        })
    }

    /// `x \in s` for a set whose test walks a record product's fields
    pub fn shape_member<'p>(&self, at: &Expr, x: &Val, s: &Tested, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        Ok(self.tested_in(at, x, s)?.flow(self, at, cx))
    }

    /// How a test of `x` in a set tested by its parts may end
    fn tested_in(&self, at: &Expr, x: &Val, s: &Tested) -> R<Answers> {
        if let Val::Canon(x) = x {
            return Ok(Answers::exactly(self.holds(at, x, s)?));
        }
        let covered = |c: &Cover, s: &Tested| {
            let mut all = Answers::default();
            for v in c.choices() {
                all = all.or(self.tested_in(at, &self.settled(v), s)?);
            }
            Ok(all)
        };
        match s {
            Tested::Whole { set, facts } => {
                self.lazily_tested(at, x, set, facts)?;
                let f = self.member(at, x, set, Cx::state(Vec::new()))?;
                Ok(Answers::of(&f))
            }
            Tested::Records(product) => {
                let row = Self::row(x);
                let Some((row, Keys::Fields(names))) = row.as_ref().map(|r| (r, r.keys())) else {
                    return gap(at, "a record product test of a value that is no record");
                };
                let fields = names.iter().cloned().zip(row.vals()).collect();
                let ranked = |e: &dyn std::fmt::Debug| Halt::Gap {
                    expr: at.id(),
                    why: format!("a record product test TLC cannot rank: {e:?}"),
                };
                let candidate = RankedFields::new(fields).map_err(|e| ranked(&e))?;
                match product.lockstep(&candidate).map_err(|e| ranked(&e))? {
                    Lockstep::Lengths => Ok(Answers::NO),
                    Lockstep::Walk { prefix, end } => {
                        let parts = prefix.into_iter().map(|p| covered(p.have, p.want));
                        let last = (end != WalkEnd::Matched).then_some(Ok(Answers::NO));
                        Answers::in_order(parts.chain(last))
                    }
                }
            }
            Tested::Union(parts) => {
                let mut all = Answers::NO;
                for p in parts {
                    if !all.no {
                        break;
                    }
                    all = Answers { no: false, ..all }.or(self.tested_in(at, x, p)?);
                }
                Ok(all)
            }
            Tested::Functions(domain, range) => {
                let Tested::Whole {
                    set: Val::Canon(domain),
                    ..
                } = &**domain
                else {
                    return gap(at, "a function set over a domain not held exactly");
                };
                let Some(row) = Self::row(x) else {
                    return gap(at, "a function set test of a value not known by its keys");
                };
                match self.on_domain(at, row.keys(), domain)? {
                    true => Answers::in_order(row.vals().iter().map(|v| covered(v, range))),
                    false => Ok(Answers::NO),
                }
            }
            Tested::Subsets(base) => match x {
                Val::Set { card, elem } => {
                    let each = match elem {
                        Some(e) => covered(e, base)?,
                        None => Answers::YES,
                    };
                    // any number of members may all lie in the base, or none be there to test
                    Ok(Answers {
                        yes: each.yes || card.min() <= 0,
                        ..each
                    })
                }
                Val::Atoms(_) => gap(at, "a powerset test of a model value"),
                Val::Canon(_) | Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) => Ok(Answers::FAILS),
                Val::Lazy(_) => identity(at, "tests membership of a set TLC holds unconverted"),
            },
        }
    }

    /// `x \in SUBSET base` as `SubsetValue.member` tests it: each member of `x`, listed as
    /// `listing` says, until the first outside `base`; TLC's error for a value that is no set
    pub fn powerset_member<'p>(
        &self,
        at: &Expr,
        x: &Val,
        listing: Listing,
        base: &Tested,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        if let Val::Set { .. } = x {
            return self.shape_subset(at, x, listing, base, cx);
        }
        let exact = Self::exact(at, x)?;
        match exact.node() {
            Node::Set(_) => self.shape_subset(at, x, listing, base, cx),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => Ok(Flow::fault(at, &cx)),
        }
    }

    /// `xs \subseteq s` for a set tested by its parts: each member of `xs`, listed as
    /// `listing` says, until the first outside `s`
    pub fn shape_subset<'p>(
        &self,
        at: &Expr,
        xs: &Val,
        listing: Listing,
        s: &Tested,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        if let Val::Set { card, elem } = xs {
            let mut each = Answers::default();
            for v in elem.iter().flat_map(|e| e.choices()) {
                each = each.or(self.tested_in(at, &self.settled(v), s)?);
            }
            if each.no && each.fails && listing == Listing::Unordered {
                return identity(at, UNORDERED_RACE);
            }
            let all = Answers {
                yes: each.yes || card.min() <= 0,
                ..each
            };
            return Ok(all.flow(self, at, cx));
        }
        let xs = Self::exact(at, xs)?;
        let Node::Set(xs) = xs.node() else {
            return gap(at, LAZY_OPERAND);
        };
        self.walked(at, listing, xs.iter().map(|x| self.holds(at, x, s)), cx)
    }

    /// The answer of `EnumerableValue.isSubsetEq`, which tests each member of the left set
    /// (`tests`, none where the test fails with TLC's error) in the order it lists them and
    /// stops at the first outside. A set listed canonically is walked in that order; one
    /// listed in an order of its own gives the same answer only where no member outside the
    /// right set sits beside one whose test fails, since that order decides which comes first
    fn walked<'p>(
        &self,
        at: &Expr,
        listing: Listing,
        tests: impl Iterator<Item = R<Option<bool>>>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let (mut outside, mut fails) = (false, false);
        for t in tests {
            match (t?, listing) {
                (Some(true), _) => {}
                (Some(false), Listing::Canonical) => return Ok(self.boolean(false, cx)),
                (None, Listing::Canonical) => return Ok(Flow::fault(at, &cx)),
                (Some(false), Listing::Unordered) => outside = true,
                (None, Listing::Unordered) => fails = true,
            }
        }
        match (outside, fails) {
            (true, true) => identity(at, UNORDERED_RACE),
            (true, false) => Ok(self.boolean(false, cx)),
            (false, true) => Ok(Flow::fault(at, &cx)),
            (false, false) => Ok(self.boolean(true, cx)),
        }
    }

    /// One canonical operator's test, none where it fails with TLC's error
    fn tested(&self, at: &Expr, r: Result<bool, OpError>) -> R<Option<bool>> {
        match r {
            Ok(t) => Ok(Some(t)),
            Err(e) => match op_failed(at, e) {
                Failed::Fault => Ok(None),
                Failed::Halt(h) => Err(h),
            },
        }
    }

    /// Whether `x` is among the members `set` lists, none where comparing them fails with
    /// TLC's error
    fn holds_whole(&self, at: &Expr, x: &CanonValue, set: &Val) -> R<Option<bool>> {
        match set {
            Val::Canon(set) => match set.node() {
                Node::Set(_) => self.tested(at, ops::mem::<_, OpError>(self.tree, x, set)),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => Ok(None),
            },
            Val::Lazy(l) => self.lazy_holds(at, l, x),
            Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                gap(at, "a membership test in a set not held exactly")
            }
        }
    }

    /// The sort of a set holding every member a membership test in the set `v`, held as
    /// `facts` say, compares its candidate with, none where nothing proves one
    pub fn tested_sort(&self, v: &Val, facts: &SetFacts) -> Option<SortId> {
        match v {
            Val::Canon(set) => match set.node() {
                Node::Set(_) => self.tested_beside(set.sort(), facts),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            },
            Val::Int(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => None,
        }
    }

    /// [`Self::tested_sort`] of a set of sort `listed`
    fn tested_beside(&self, listed: SortId, facts: &SetFacts) -> Option<SortId> {
        match facts.behind() {
            Behind::Listed => Some(listed),
            Behind::Sorted(behind) => self.tree.sorts().join(behind, listed),
            Behind::Unproven => None,
        }
    }

    /// [`Self::tested_sort`] of a set listing `members`
    pub fn tested_members(&self, members: &[CanonValue], facts: &SetFacts) -> Option<SortId> {
        let sorts = self.tree.sorts();
        let listed = sorts.join_all(members.iter().map(CanonValue::sort))?;
        self.tested_beside(sorts.set(listed), facts)
    }

    /// The sort covering both of two sets a test compares with
    pub fn tested_either(&self, a: Option<SortId>, b: Option<SortId>) -> Option<SortId> {
        self.tree.sorts().join(a?, b?)
    }

    /// [`Self::tested_sort`] of `SUBSET` of a set tested by `base`
    pub fn tested_subsets(&self, base: Option<SortId>) -> Option<SortId> {
        Some(self.tree.sorts().set(base?))
    }

    /// [`Self::tested_sort`] of the product of `factors`, each tested in its own position.
    /// It names every factor, whether or not the product is empty
    pub fn tested_product(&self, factors: &[(&Val, SetFacts)]) -> Option<SortId> {
        let sorts = self.tree.sorts();
        let row = factors
            .iter()
            .map(|(v, f)| sorts.elem(self.tested_sort(v, f)?))
            .collect::<Option<Vec<_>>>()?;
        Some(sorts.set(sorts.tuple(&row)))
    }

    /// [`Self::tested_sort`] of `[domain -> range]`: TLC compares the candidate's domain with
    /// the members `domain` lists and tests each of its values in the range. None for a domain
    /// holding a string, whose functions are records
    pub fn tested_functions(&self, domain: &Val, range: &Val, held: &SetFacts) -> Option<SortId> {
        let sorts = self.tree.sorts();
        let Node::Set(keys) = Self::canonical(domain)?.node() else {
            return None;
        };
        let value = sorts.elem(self.tested_sort(range, held)?)?;
        let row = vec![value; keys.len()];
        let counted = keys.iter().zip(1i64..).all(|(k, n)| match k.node() {
            Node::Int(i) => i64::from(i) == n,
            Node::Bool(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => false,
        });
        let member = match counted {
            true => sorts.tuple(&row),
            false if keys.iter().any(|k| matches!(k.node(), Node::Str(_))) => return None,
            false => sorts.fun(sorts.join_all(keys.iter().map(CanonValue::sort))?, &row),
        };
        Some(sorts.set(member))
    }

    fn canonical(v: &Val) -> Option<&CanonValue> {
        match v {
            Val::Canon(c) => Some(c),
            Val::Int(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => None,
        }
    }

    /// Proves that testing `x` in the set `s`, held as `facts` say, answers as comparing it
    /// with the members `s` lists does. A lazy filter, `\cap`, `\`, product or function set
    /// compares `x` with members of the sets it was built from, and fails where one it does
    /// not list is of another kind. A powerset TLC keeps (`SubsetValue.member`) fails for a
    /// value it cannot enumerate, and tests each member of a set in its base, which fails
    /// where a comparison of two sets would stop at their sizes
    pub fn lazily_tested(&self, at: &Expr, x: &Val, s: &Val, facts: &SetFacts) -> R<()> {
        let Some(d) = facts.delegated_test() else {
            return Ok(());
        };
        let proven = match x {
            Val::Canon(c) => self.tests_as_listed(c, s, d),
            Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                self.covers_test_as_listed(at, &Self::cover_of(at, x)?, s, d)
            }
            Val::Lazy(_) => false,
        };
        Self::delegated_rule(at, proven)
    }

    /// [`Self::lazily_tested`] of every member of `xs`, as `\subseteq`, `\cap` and `\` test
    /// them
    pub fn lazily_walked(&self, at: &Expr, xs: &Val, s: &Val, facts: &SetFacts) -> R<()> {
        let Some(d) = facts.delegated_test() else {
            return Ok(());
        };
        let proven = match self.set_shape(xs) {
            Some((_, Some(members))) => self.covers_test_as_listed(at, &members, s, d),
            Some((_, None)) => true,
            None => false,
        };
        Self::delegated_rule(at, proven)
    }

    fn delegated_rule(at: &Expr, proven: bool) -> R<()> {
        match proven {
            true => Ok(()),
            false => identity(
                at,
                "membership in a lazy set whose member test may differ from a comparison with \
                 the listed members: it holds a powerset or hides members of the sets it was \
                 built from",
            ),
        }
    }

    /// Whether TLC tests `c` in `s`, which delegates as `d` says, without an error and with
    /// the answer its listed members give
    fn tests_as_listed(&self, c: &CanonValue, s: &Val, d: Delegates) -> bool {
        let set = match s {
            Val::Canon(set) => set,
            Val::Lazy(Lazy::SeqOf(of)) => {
                return match c.node() {
                    Node::Seq(xs) => xs.iter().all(|x| self.tests_as_listed(x, of, d)),
                    // no other value reaches a test of the elements
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Set(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => true,
                };
            }
            Val::Lazy(Lazy::Nat | Lazy::Int | Lazy::Strings) => return true,
            Val::Lazy(Lazy::Functions { .. } | Lazy::Tuples(_) | Lazy::Records(_)) => {
                return self.parts_test_as_listed(&Val::Canon(c.clone()), s, |c, s| match c {
                    Cover::Exact(vs) => vs.iter().all(|v| self.tests_as_listed(v, s, d)),
                    Cover::Int(_) => self.tests_as_listed(&self.tree.int(0), s, d),
                    Cover::Seq { .. } | Cover::Set { .. } | Cover::Keyed(_) | Cover::Atoms(_) => {
                        false
                    }
                });
            }
            // an abstract set shows only a cover of its members, which the test itself
            // compares with, but no powerset
            Val::Set { .. } => {
                return d.powersets == Powersets::None && self.beside_hidden(c.sort(), None, d);
            }
            // a value that is no set tests nothing
            Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => return true,
        };
        let Node::Set(members) = set.node() else {
            return true;
        };
        let sorts = self.tree.sorts();
        let Some(listed) = sorts.elem(self.tree.sort(set)) else {
            return false;
        };
        sorts.compatible(c.sort(), listed)
            && self.beside_hidden(c.sort(), Some(listed), d)
            && !meets_powerset(c, &members.iter().collect::<Vec<_>>(), d)
    }

    /// Whether `test` holds of each part of the function or tuple `c` and the set of the
    /// product `s` TLC tests that part in. A value of another form reaches no such test
    fn parts_test_as_listed(&self, c: &Val, s: &Val, test: impl Fn(&Cover, &Val) -> bool) -> bool {
        let Val::Lazy(l) = s else {
            return false;
        };
        if let Val::Seq { elem, .. } = c {
            return elem.as_deref().is_none_or(|e| match l {
                Lazy::Functions { range, .. } => test(e, range),
                Lazy::Tuples(sets) => sets.iter().all(|s| test(e, s)),
                Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::SeqOf(_) | Lazy::Records(_) => true,
            });
        }
        let Some(row) = Self::row(c) else {
            return true;
        };
        let each = |sets: Vec<&Val>| {
            sets.len() != row.vals().len() || row.vals().iter().zip(sets).all(|(c, s)| test(c, s))
        };
        match l {
            Lazy::Functions { range, .. } => each(vec![&**range; row.vals().len()]),
            Lazy::Tuples(sets) => each(sets.iter().collect()),
            Lazy::Records(sets) => each(sets.iter().map(|(_, s)| s).collect()),
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::SeqOf(_) => true,
        }
    }

    /// Whether a candidate of sort `c` is comparable with every member a test delegating as
    /// `d` says meets beside the listed ones, whose sort is `listed` where they are known
    fn beside_hidden(&self, c: SortId, listed: Option<SortId>, d: Delegates) -> bool {
        let sorts = self.tree.sorts();
        let behind = match d.behind {
            Behind::Listed | Behind::Unproven => false,
            Behind::Sorted(set) => sorts.elem(set).is_some_and(|e| sorts.compatible(c, e)),
        };
        match d.shown {
            Shown::All => true,
            // the set behind the survivors joins their sort, so a candidate whose sort they
            // already have is comparable with the members it does not show too
            Shown::Survivors => behind || listed.is_some_and(|l| sorts.join(c, l) == Some(l)),
            Shown::Hidden => behind,
        }
    }

    /// Whether every value `c` covers is comparable with every value of sort `s`
    fn cover_compatible(&self, c: &Cover, s: SortId) -> bool {
        let sorts = self.tree.sorts();
        match c {
            Cover::Exact(vs) => vs.iter().all(|v| sorts.compatible(v.sort(), s)),
            Cover::Atoms(vs) => vs.iter().all(|v| sorts.compatible(v.sort(), s)),
            Cover::Int(_) => sorts.compatible(SortId::INT, s),
            Cover::Keyed(_) => self.cover_sort(c).is_some_and(|c| sorts.compatible(c, s)),
            Cover::Set { elem, .. } => {
                s == SortId::NEVER
                    || sorts
                        .elem(s)
                        .is_some_and(|e| elem.as_ref().is_none_or(|c| self.cover_compatible(c, e)))
            }
            Cover::Seq { elem, .. } => match sorts.get(s) {
                Sort::Never => true,
                Sort::Fcn(fs) => match fs.class {
                    FcnClass::Empty => true,
                    // a position is compared only with one of a tuple as long
                    FcnClass::Tuples(rows) => elem.as_ref().is_none_or(|c| {
                        rows.iter().all(|(n, row)| {
                            (0..*n as usize).all(|i| self.cover_compatible(c, row.at(i)))
                        })
                    }),
                    FcnClass::Records(_) | FcnClass::Funs(_) => false,
                },
                Sort::Bool | Sort::Int | Sort::Str | Sort::Model(_) | Sort::Set(_) => false,
            },
        }
    }

    /// [`Self::tests_as_listed`] for every value `c` covers
    fn covers_test_as_listed(&self, at: &Expr, c: &Cover, s: &Val, d: Delegates) -> bool {
        if let Cover::Exact(vs) | Cover::Atoms(vs) = c {
            return vs.iter().all(|v| self.tests_as_listed(v, s, d));
        }
        match s {
            Val::Canon(set) => match set.node() {
                Node::Set(members) => {
                    self.cover_beside_hidden(c, d)
                        && members
                            .iter()
                            .all(|m| self.comparable_with(at, c, m).is_ok())
                        && !cover_meets_powerset(c, &members.iter().collect::<Vec<_>>(), d)
                }
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => true,
            },
            Val::Lazy(Lazy::SeqOf(of)) => match c {
                Cover::Seq { elem: Some(e), .. } => self.covers_test_as_listed(at, e, of, d),
                Cover::Keyed(rows) => rows
                    .iter()
                    .flat_map(|row| row.vals())
                    .all(|v| self.covers_test_as_listed(at, v, of, d)),
                Cover::Seq { elem: None, .. }
                | Cover::Exact(_)
                | Cover::Int(_)
                | Cover::Atoms(_)
                | Cover::Set { .. } => true,
            },
            Val::Lazy(Lazy::Functions { .. } | Lazy::Tuples(_) | Lazy::Records(_)) => {
                c.choices().iter().all(|c| {
                    self.parts_test_as_listed(c, s, |c, s| self.covers_test_as_listed(at, c, s, d))
                })
            }
            Val::Lazy(Lazy::Nat | Lazy::Int | Lazy::Strings) => true,
            Val::Set { .. } => d.powersets == Powersets::None && self.cover_beside_hidden(c, d),
            Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => true,
        }
    }

    /// [`Self::beside_hidden`] for every value `c` covers
    fn cover_beside_hidden(&self, c: &Cover, d: Delegates) -> bool {
        match (d.shown, d.behind) {
            (Shown::All, _) => true,
            (Shown::Survivors | Shown::Hidden, Behind::Sorted(set)) => self
                .tree
                .sorts()
                .elem(set)
                .is_some_and(|e| self.cover_compatible(c, e)),
            (Shown::Survivors | Shown::Hidden, Behind::Listed | Behind::Unproven) => false,
        }
    }

    /// Whether `x` is in `s` as TLC's classes test it, none where TLC stops with its error
    fn holds(&self, at: &Expr, x: &CanonValue, s: &Tested) -> R<Option<bool>> {
        match s {
            Tested::Whole { set, facts } => {
                self.lazily_tested(at, &Val::Canon(x.clone()), set, facts)?;
                self.holds_whole(at, x, set)
            }
            Tested::Records(product) => {
                // TLC converts a function or tuple to a record before it walks the fields
                let Node::Rec(fields) = x.node() else {
                    return gap(at, "a record product test of a value that is no record");
                };
                let candidate =
                    RankedFields::new(fields.iter().map(|(n, v)| (n.clone(), v.clone())).collect())
                        .map_err(|e| Halt::Gap {
                            expr: at.id(),
                            why: format!("a record TLC cannot rank: {e:?}"),
                        })?;
                let walk = product.lockstep(&candidate).map_err(|e| Halt::Gap {
                    expr: at.id(),
                    why: format!("a record product test TLC cannot rank: {e:?}"),
                })?;
                match walk {
                    Lockstep::Lengths => Ok(Some(false)),
                    Lockstep::Walk { prefix, end } => {
                        for pair in prefix {
                            match self.holds(at, pair.have, pair.want)? {
                                Some(true) => {}
                                other => return Ok(other),
                            }
                        }
                        Ok(Some(end == WalkEnd::Matched))
                    }
                }
            }
            Tested::Union(parts) => {
                for p in parts {
                    match self.holds(at, x, p)? {
                        Some(false) => {}
                        other => return Ok(other),
                    }
                }
                Ok(Some(false))
            }
            Tested::Functions(domain, range) => {
                let Tested::Whole {
                    set: Val::Canon(domain),
                    ..
                } = &**domain
                else {
                    return gap(at, "a function set over a domain not held exactly");
                };
                let graph: Vec<(CanonValue, CanonValue)> = match x.node() {
                    Node::Fun(kv) => kv.to_vec(),
                    Node::Rec(kv) => {
                        let mut g = Vec::with_capacity(kv.len());
                        for (n, v) in kv {
                            g.push((
                                self.tree.str(n.clone()).map_err(|d| decline(at, d))?,
                                v.clone(),
                            ));
                        }
                        g
                    }
                    Node::Seq(xs) => xs
                        .iter()
                        .enumerate()
                        .map(|(i, v)| {
                            (
                                self.tree.int(i32::try_from(i + 1).unwrap_or(i32::MAX)),
                                v.clone(),
                            )
                        })
                        .collect(),
                    Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => {
                        return gap(at, "a function set test of a value that is no function");
                    }
                };
                // TLC asks one side or the other whether the domains are equal, by their classes
                let have = ops::domain::<_, OpError>(self.tree, x).map_err(|_| Halt::Gap {
                    expr: at.id(),
                    why: "the domain of a function".into(),
                })?;
                match self.tree.eq(&have, domain) {
                    Ok(true) => {}
                    Ok(false) => return Ok(Some(false)),
                    Err(_) => return identity(at, "a function set's domain compared by class"),
                }
                for (_, v) in &graph {
                    match self.holds(at, v, range)? {
                        Some(true) => {}
                        other => return Ok(other),
                    }
                }
                Ok(Some(true))
            }
            Tested::Subsets(base) => {
                let Node::Set(xs) = x.node() else {
                    return Ok(None);
                };
                for m in xs {
                    match self.holds(at, m, base)? {
                        Some(true) => {}
                        other => return Ok(other),
                    }
                }
                Ok(Some(true))
            }
        }
    }

    /// `a \subseteq b`, which TLC answers by enumerating `a`, listed as `listing` says
    pub fn subseteq<'p>(
        &self,
        at: &Expr,
        a: &Val,
        listing: Listing,
        b: &Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        match (a, b) {
            (Val::Canon(x), Val::Canon(y)) => {
                // a left set listed in an order of its own is tested one member at a time
                if listing == Listing::Unordered
                    && let Node::Set(xs) = x.node()
                    && !xs.is_empty()
                {
                    let tests = xs
                        .iter()
                        .map(|m| self.tested(at, ops::mem::<_, OpError>(self.tree, m, y)));
                    return self.walked(at, listing, tests, cx);
                }
                let t = ops::is_subseteq::<_, OpError>(self.tree, x, y);
                match self.tested(at, t)? {
                    Some(t) => Ok(self.boolean(t, cx)),
                    None => Ok(Flow::fault(at, &cx)),
                }
            }
            (Val::Canon(_) | Val::Set { .. }, Val::Set { .. } | Val::Canon(_)) => {
                let (Some((ca, ea)), Some((cb, eb))) = (self.set_shape(a), self.set_shape(b))
                else {
                    return gap(at, "a subset test on a non-set");
                };
                if let (Some(x), Some(y)) = (ea, eb) {
                    self.covers_comparable(at, &x, &y)?;
                }
                Ok(self.either(ca.min() <= cb.max(), ca.max() > 0, cx))
            }
            (Val::Canon(x), Val::Lazy(l)) => {
                let Node::Set(xs) = x.node() else {
                    return gap(at, "a subset test on a non-set");
                };
                let tests = xs.iter().map(|m| self.lazy_holds(at, l, m));
                self.walked(at, listing, tests, cx)
            }
            (Val::Set { .. }, Val::Lazy(_)) => {
                let whole = Tested::Whole {
                    set: b.clone(),
                    facts: SetFacts::infinite(None),
                };
                self.shape_subset(at, a, listing, &whole, cx)
            }
            (
                Val::Canon(_)
                | Val::Int(_)
                | Val::Seq { .. }
                | Val::Set { .. }
                | Val::Keyed(_)
                | Val::Atoms(_)
                | Val::Lazy(_),
                _,
            ) => gap(
                at,
                "a subset test on a set the analysis does not hold exactly",
            ),
        }
    }

    /// A one-operand canonical set operator: `SUBSET`, `UNION`, `DOMAIN`
    pub fn set_unary<'p>(
        &self,
        at: &Expr,
        which: SetUnary,
        a: &Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        match (which, a) {
            (SetUnary::Subset, Val::Canon(x)) => {
                // the analysis follows fewer subsets than the store would build
                if let Node::Set(ms) = x.node()
                    && ms.len() > 12
                {
                    return too_large(at, "SUBSET of a set", ms.len());
                }
                self.lazy_canon(at, ops::subset(self.tree, x), cx)
            }
            (SetUnary::Union, Val::Canon(x)) => {
                self.lazy_canon(at, ops::big_union(self.tree, x), cx)
            }
            (SetUnary::Domain, Val::Canon(x)) => match x.node() {
                Node::Str(_) => gap(at, "DOMAIN of a string"),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => self.canon(at, ops::domain(self.tree, x), cx),
            },
            (SetUnary::Domain, Val::Keyed(k)) => {
                let numbered = Val::Canon(self.numbered(at, k.keys())?);
                self.set_unary(at, which, &numbered, cx)
            }
            (SetUnary::Subset | SetUnary::Union, Val::Keyed(_) | Val::Atoms(_)) => {
                gap(at, LAZY_OPERAND)
            }
            (SetUnary::Domain, Val::Atoms(vs)) => {
                match vs.iter().any(|v| kind_of(v) == ValueKind::Str) {
                    true => gap(at, "DOMAIN of a string"),
                    false => Ok(Flow::fault(at, &cx)),
                }
            }
            (SetUnary::Domain, Val::Seq { len, .. }) => {
                let top = len.max();
                let elem = (top >= 1).then(|| Rc::new(Cover::Int(Iv::closed(1, top))));
                Ok(Flow::val(Val::Set { card: *len, elem }, cx))
            }
            (SetUnary::Subset | SetUnary::Union | SetUnary::Domain, Val::Lazy(_)) => {
                gap(at, "an operator on a set TLC holds unconverted")
            }
            (SetUnary::Subset | SetUnary::Union | SetUnary::Domain, Val::Set { .. })
            | (SetUnary::Subset | SetUnary::Union, Val::Seq { .. }) => gap(
                at,
                "an operator on a value the analysis knows only by its size",
            ),
            (SetUnary::Subset | SetUnary::Union, Val::Int(_)) => gap(at, LAZY_OPERAND),
            // TLC takes DOMAIN as it evaluates it
            (SetUnary::Domain, Val::Int(_)) => Ok(Flow::fault(at, &cx)),
        }
    }

    /// `Cardinality(s)`: TLC's error for a set of more members than its integers count
    pub fn cardinality<'p>(&self, at: &Expr, a: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match self.set_shape(a) {
            Some((card, elem)) => {
                // an open size stands for any size past its seed, so TLC's overflow error is
                // possible unless the members' own universe is no larger than TLC's limit
                let bounded = elem
                    .as_ref()
                    .and_then(Cover::count)
                    .is_some_and(|n| n <= INT_MAX as u64);
                let over = card.max() > INT_MAX || (card.open_hi && !bounded);
                if over && self.integers == warpspec_sema::IntegerPolicy::Math {
                    return Err(Halt::IntegerWidth);
                }
                let mut out = match over {
                    true => Flow::fault(at, &cx),
                    false => Flow::empty(),
                };
                if card.min() <= INT_MAX {
                    let iv = Iv {
                        lo: card.lo.min(INT_MAX),
                        hi: card.hi.min(INT_MAX),
                        open_lo: false,
                        open_hi: card.open_hi,
                    };
                    out = out.union(Flow::val(self.int_val(iv), cx));
                }
                Ok(out)
            }
            None => match a {
                Val::Lazy(l) => unlisted(at, l, "Cardinality of a set TLC holds unconverted"),
                Val::Canon(_)
                | Val::Int(_)
                | Val::Seq { .. }
                | Val::Set { .. }
                | Val::Keyed(_)
                | Val::Atoms(_) => Ok(Flow::fault(at, &cx)),
            },
        }
    }

    /// Whether the operands `vs` pass the checks the Java method of the Bags operator `check`
    /// makes before the source body gives its result, or fail them on every path here. A bag is
    /// a function, sequences and records included, and `\oplus` adds positive counts alone;
    /// counts that may pass or fail, or whose casts or differences may, have no plan
    pub fn bag_operands(&self, at: &Expr, check: BagCheck, vs: &[(Val, SetFacts)]) -> R<bool> {
        let unplanned = || gap(at, super::unplanned(check.method()));
        let function = |v: &Val| match v {
            Val::Canon(c) => Ok(matches!(
                c.node(),
                Node::Seq(_) | Node::Rec(_) | Node::Fun(_)
            )),
            Val::Seq { .. } | Val::Keyed(_) => Ok(true),
            Val::Int(_) | Val::Atoms(_) | Val::Set { .. } => Ok(false),
            Val::Lazy(_) => gap(at, "a Bags operator on a set TLC holds unconverted"),
        };
        match (check, vs) {
            (BagCheck::Set, [(s, _)]) => match s {
                Val::Canon(c) => Ok(matches!(c.node(), Node::Set(_))),
                Val::Set { .. } => Ok(true),
                Val::Int(_) | Val::Atoms(_) | Val::Seq { .. } | Val::Keyed(_) => Ok(false),
                Val::Lazy(_) => gap(at, "a Bags operator on a set TLC holds unconverted"),
            },
            (BagCheck::Function, [(f, _)]) | (BagCheck::Member | BagCheck::Copies, [_, (f, _)]) => {
                function(f)
            }
            (BagCheck::Sum, [(a, _), (b, _)]) => {
                if !function(a)? || !function(b)? {
                    return Ok(false);
                }
                let (a, b) = (Counts::of(a), Counts::of(b));
                if a.unfit || b.unfit {
                    return Ok(false);
                }
                match a.positive() && b.positive() {
                    true => Ok(true),
                    false => unplanned(),
                }
            }
            (BagCheck::Difference, [(a, _), (b, _)]) => {
                if !function(a)? || !function(b)? {
                    return Ok(false);
                }
                match (Counts::of(a).bounds, Counts::of(b).bounds) {
                    (Bounds::Empty, _) | (Bounds::Within(_), Bounds::Empty) => Ok(true),
                    // Java wraps a difference past its integers
                    (Bounds::Within(x), Bounds::Within(y))
                        if x.min().saturating_sub(y.max()) >= INT_MIN
                            && x.max().saturating_sub(y.min()) <= INT_MAX =>
                    {
                        Ok(true)
                    }
                    (Bounds::Within(_) | Bounds::Unknown, _) => unplanned(),
                }
            }
            _ => unplanned(),
        }
    }

    /// What the source body `v` of the Bags operator `check` gives, as its Java method returns
    /// it: the counts of a bag it builds are positive, and `CopiesIn` gives an integer alone
    pub fn bag_result<'p>(
        &self,
        at: &Expr,
        check: BagCheck,
        v: Val,
        facts: SetFacts,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let v = match check {
            BagCheck::Sum | BagCheck::Difference => self.positive(v),
            BagCheck::Copies => match &v {
                Val::Int(_) => v,
                Val::Canon(c) if matches!(c.node(), Node::Int(_)) => v,
                Val::Canon(_)
                | Val::Seq { .. }
                | Val::Set { .. }
                | Val::Keyed(_)
                | Val::Atoms(_)
                | Val::Lazy(_) => return gap(at, super::unplanned(check.method())),
            },
            BagCheck::Set
            | BagCheck::Function
            | BagCheck::Member
            | BagCheck::Image
            | BagCheck::Subset
            | BagCheck::Union => v,
        };
        Ok(self.bound(&v, facts, cx))
    }

    /// The functions `v` whose every count is positive
    fn positive(&self, v: Val) -> Val {
        let sides = Sides::of(IntCmp::Ge, Iv::closed(1, 1));
        let within = |c: &Cover| self.cover_within(c, &[], false, sides);
        match v {
            Val::Keyed(k) => {
                let vals = k.vals().iter().map(within).collect();
                self.settled(Val::Keyed(Rc::new(Keyed::new(k.keys().clone(), vals))))
            }
            Val::Seq {
                len,
                elem: Some(elem),
            } => Val::Seq {
                len,
                elem: Some(Rc::new(within(&elem))),
            },
            v @ (Val::Canon(_)
            | Val::Int(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Atoms(_)
            | Val::Lazy(_)) => v,
        }
    }

    /// TLC's error at `at`
    pub fn failed<'p>(&self, at: &Expr, cx: Cx<'p>) -> Flow<'p, Val> {
        Flow::fault(at, &cx)
    }

    /// `IsFiniteSet(s)`: true of every set the analysis holds by value or size; false of
    /// `Nat` and `Int`; a gap for any other set TLC holds unconverted, whose own test may fail
    pub fn is_finite<'p>(&self, at: &Expr, a: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match a {
            Val::Lazy(Lazy::Nat | Lazy::Int) => Ok(self.boolean(false, cx)),
            Val::Lazy(
                Lazy::Strings
                | Lazy::SeqOf(_)
                | Lazy::Functions { .. }
                | Lazy::Tuples(_)
                | Lazy::Records(_),
            ) => gap(at, "IsFiniteSet of a set TLC holds unconverted"),
            Val::Set { .. } => Ok(self.boolean(true, cx)),
            Val::Canon(c) => match c.node() {
                Node::Set(_) => Ok(self.boolean(true, cx)),
                Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => {
                    Ok(Flow::fault(at, &cx))
                }
                // TLC returns TRUE on tuples, records and reduced functions, but errors on
                // lazy FcnLambdaValue, which canonical values do not distinguish
                Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => {
                    identity(at, "IsFiniteSet on a function depends on its TLC class")
                }
            },
            Val::Seq { .. } => identity(at, "IsFiniteSet on a sequence depends on its TLC class"),
            Val::Keyed(_) => identity(at, "IsFiniteSet on a function depends on its TLC class"),
            Val::Int(_) | Val::Atoms(_) => Ok(Flow::fault(at, &cx)),
        }
    }

    /// The canonical set of `members` this construct enumerated, none past
    /// [`MEMBER_LIMIT`]
    pub fn collected<'p>(
        &self,
        at: &Expr,
        members: Vec<CanonValue>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        if members.len() > MEMBER_LIMIT {
            return too_large(at, "a set", members.len());
        }
        self.canon(at, ops::set(self.tree, members), cx)
    }

    /// The rows of a product of `sets`, one member of each, none where some set is not
    /// canonical or there are more than [`MEMBER_LIMIT`] rows to list
    fn listed_rows(at: &Expr, sets: &[&Val]) -> R<Option<Vec<Vec<CanonValue>>>> {
        let mut parts = Vec::with_capacity(sets.len());
        for s in sets {
            match s {
                Val::Canon(c) => {
                    let Node::Set(ms) = c.node() else {
                        return gap(at, LAZY_OPERAND);
                    };
                    parts.push(Some(ms));
                }
                Val::Set { .. } | Val::Lazy(_) => parts.push(None),
                Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                    return gap(at, LAZY_OPERAND);
                }
            }
        }
        let Some(parts) = parts.into_iter().collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        // an empty set anywhere leaves no rows, however many the sets before it would make
        let rows = ops::product_rows(parts, MEMBER_LIMIT, "the rows of a product");
        Ok(rows.ok().map(Iterator::collect))
    }

    /// `S \X T \X ...`: a canonical set up to [`MEMBER_LIMIT`] tuples, past which it is only
    /// tested
    pub fn product<'p>(&self, at: &Expr, sets: Vec<Val>, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let Some(rows) = Self::listed_rows(at, &sets.iter().collect::<Vec<_>>())? else {
            return Ok(Flow::val(Val::Lazy(Lazy::Tuples(sets)), cx));
        };
        let mut tuples = Vec::with_capacity(rows.len());
        for r in rows {
            match ops::seq::<_, OpError>(self.tree, r) {
                Ok(t) => tuples.push(t),
                Err(e) => {
                    return match op_failed(at, e) {
                        Failed::Fault => gap(at, LAZY_OPERAND),
                        Failed::Halt(h) => Err(h),
                    };
                }
            }
        }
        self.collected(at, tuples, cx)
    }

    /// `[S -> T]` over a canonical domain: a canonical set up to [`MEMBER_LIMIT`] functions,
    /// past which, or over a range not held exactly, it is only tested
    pub fn func_set<'p>(&self, at: &Expr, s: &Val, t: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let Val::Canon(sv) = s else {
            return gap(at, "a set of functions over a domain not held exactly");
        };
        let Node::Set(dom) = sv.node() else {
            return gap(at, LAZY_OPERAND);
        };
        let untold = || {
            let functions = Lazy::Functions {
                domain: sv.clone(),
                range: Box::new(t.clone()),
            };
            Ok(Flow::val(Val::Lazy(functions), cx.clone()))
        };
        let rng = match t {
            Val::Canon(tv) => match tv.node() {
                Node::Set(rng) => rng,
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => return gap(at, LAZY_OPERAND),
            },
            Val::Set { .. } | Val::Lazy(_) => return untold(),
            Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                return gap(at, LAZY_OPERAND);
            }
        };
        let count = (rng.len() as f64).powi(dom.len() as i32);
        if count > MEMBER_LIMIT as f64 {
            return untold();
        }
        let mut graphs: Vec<Vec<(CanonValue, CanonValue)>> = vec![Vec::new()];
        for k in dom {
            graphs = graphs
                .into_iter()
                .flat_map(|g| {
                    rng.iter().map(move |v| {
                        let mut g = g.clone();
                        g.push((k.clone(), v.clone()));
                        g
                    })
                })
                .collect();
        }
        let mut fs = Vec::with_capacity(graphs.len());
        for g in graphs {
            match ops::function::<_, OpError>(self.tree, g) {
                Ok(f) => fs.push(f),
                Err(e) => {
                    return match op_failed(at, e) {
                        Failed::Fault => gap(at, LAZY_OPERAND),
                        Failed::Halt(h) => Err(h),
                    };
                }
            }
        }
        self.collected(at, fs, cx)
    }

    // ---- sequences ----

    /// `Len(s)`
    pub fn len<'p>(&self, s: &AsSequence, cx: Cx<'p>) -> Flow<'p, Val> {
        match s {
            AsSequence::Exact(xs) => {
                let n = i32::try_from(xs.len()).unwrap_or(i32::MAX);
                Flow::val(Val::Canon(self.tree.int(n)), cx)
            }
            AsSequence::Positions(xs) => {
                let n = i32::try_from(xs.len()).unwrap_or(i32::MAX);
                Flow::val(Val::Canon(self.tree.int(n)), cx)
            }
            AsSequence::Abstract { len, .. } => Flow::val(self.int_val(*len), cx),
        }
    }

    /// The elements an abstract sequence's element cover holds, one path each
    fn elems<'p>(&self, at: &Expr, elem: &Option<Rc<Cover>>, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let Some(e) = elem else {
            return gap(at, "an element of a sequence that is always empty");
        };
        Ok(self.held(e, cx))
    }

    /// The tuples whose positions `parts` cover, or the sequences of that length where the
    /// analysis does not follow that many positions apart
    fn positions(&self, at: &Expr, parts: Vec<Cover>) -> R<Val> {
        if parts.len() <= POSITION_LIMIT {
            return Ok(self.keyed(Keyed::new(Keys::Positions(parts.len()), parts)));
        }
        let n = i64::try_from(parts.len()).unwrap_or(INT_MAX);
        self.seq_val(at, Iv::closed(n, n), parts)
    }

    /// `Head(s)`: TLC's error on the empty sequence
    pub fn head<'p>(&self, at: &Expr, s: &AsSequence, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match s {
            AsSequence::Exact(xs) => match xs.first() {
                Some(x) => Ok(Flow::val(Val::Canon(x.clone()), cx)),
                None => Ok(Flow::fault(at, &cx)),
            },
            AsSequence::Positions(xs) => match xs.first() {
                Some(x) => Ok(self.held(x, cx)),
                None => Ok(Flow::fault(at, &cx)),
            },
            AsSequence::Abstract { len, elem } => {
                let mut out = match len.min() <= 0 {
                    true => Flow::fault(at, &cx),
                    false => Flow::empty(),
                };
                if len.max() >= 1 {
                    out = out.union(self.elems(at, elem, cx)?);
                }
                Ok(out)
            }
        }
    }

    /// `Tail(s)`: TLC's error on the empty sequence
    pub fn tail<'p>(&self, at: &Expr, s: &AsSequence, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match s {
            AsSequence::Exact(xs) => match xs.split_first() {
                Some((_, rest)) => self.canon(at, ops::seq(self.tree, rest.to_vec()), cx),
                None => Ok(Flow::fault(at, &cx)),
            },
            AsSequence::Positions(xs) => match xs.split_first() {
                Some((_, rest)) => Ok(Flow::val(self.positions(at, rest.to_vec())?, cx)),
                None => Ok(Flow::fault(at, &cx)),
            },
            AsSequence::Abstract { len, elem } => {
                let mut out = match len.min() <= 0 {
                    true => Flow::fault(at, &cx),
                    false => Flow::empty(),
                };
                if len.max() >= 1 {
                    let len = Iv {
                        lo: (len.lo - 1).max(0),
                        hi: (len.hi - 1).max(0),
                        open_lo: false,
                        open_hi: len.open_hi,
                    };
                    out = out.union(Flow::val(
                        Val::Seq {
                            len,
                            elem: elem.clone(),
                        },
                        cx,
                    ));
                }
                Ok(out)
            }
        }
    }

    /// Some sequence of a length in `len` whose elements lie in `parts`
    fn seq_val(&self, at: &Expr, len: Iv, parts: Vec<Cover>) -> R<Val> {
        let mut elem: Option<Cover> = None;
        for c in parts {
            if let Some(e) = &elem {
                self.covers_comparable(at, e, &c)?;
            }
            elem = Some(match elem {
                Some(e) => e.join(&c).map_err(|l| Halt::Gap {
                    expr: at.id(),
                    why: l.0,
                })?,
                None => c,
            });
        }
        Ok(Val::Seq {
            len,
            elem: elem.map(Rc::new),
        })
    }

    /// The cover of each position of a sequence of one length, none for one of several
    fn seq_positions(s: &AsSequence) -> Option<Vec<Cover>> {
        match s {
            AsSequence::Exact(xs) => {
                Some(xs.iter().map(|x| Cover::Exact(vec![x.clone()])).collect())
            }
            AsSequence::Positions(xs) => Some(xs.clone()),
            AsSequence::Abstract { .. } => None,
        }
    }

    /// The length of a sequence and covers that together hold its elements
    fn seq_shape(s: &AsSequence) -> (Iv, Vec<Cover>) {
        match s {
            AsSequence::Exact(xs) => {
                let n = i64::try_from(xs.len()).unwrap_or(i64::MAX);
                let elem = (!xs.is_empty()).then(|| Cover::Exact(xs.clone()));
                (Iv::closed(n, n), elem.into_iter().collect())
            }
            AsSequence::Positions(xs) => {
                let n = i64::try_from(xs.len()).unwrap_or(i64::MAX);
                (Iv::closed(n, n), xs.clone())
            }
            AsSequence::Abstract { len, elem } => {
                (*len, elem.as_deref().cloned().into_iter().collect())
            }
        }
    }

    /// `Append(s, x)`
    pub fn append<'p>(&self, at: &Expr, s: &AsSequence, x: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match (s, x) {
            (AsSequence::Exact(xs), Val::Canon(v)) => {
                let mut all = xs.clone();
                all.push(v.clone());
                self.canon(at, ops::seq(self.tree, all), cx)
            }
            (_, Val::Lazy(_)) => gap(at, "a sequence holding a set TLC holds unconverted"),
            (s, x) => {
                if let Some(mut parts) = Self::seq_positions(s) {
                    parts.push(Self::cover_of(at, x)?);
                    return Ok(Flow::val(self.positions(at, parts)?, cx));
                }
                let (len, elem) = Self::seq_shape(s);
                let len = Iv {
                    lo: len.lo.saturating_add(1),
                    hi: len.hi.saturating_add(1),
                    ..len
                };
                let mut parts = vec![Self::cover_of(at, x)?];
                parts.extend(elem);
                Ok(Flow::val(self.seq_val(at, len, parts)?, cx))
            }
        }
    }

    /// `s \o t`
    pub fn concat<'p>(
        &self,
        at: &Expr,
        s: &AsSequence,
        t: &AsSequence,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        match (s, t) {
            (AsSequence::Exact(xs), AsSequence::Exact(ys)) => {
                let all = xs.iter().chain(ys).cloned().collect();
                self.canon(at, ops::seq(self.tree, all), cx)
            }
            (s, t) => {
                if let (Some(mut x), Some(y)) = (Self::seq_positions(s), Self::seq_positions(t)) {
                    x.extend(y);
                    return Ok(Flow::val(self.positions(at, x)?, cx));
                }
                let ((a, x), (b, y)) = (Self::seq_shape(s), Self::seq_shape(t));
                let len = Iv {
                    lo: a.lo.saturating_add(b.lo),
                    hi: a.hi.saturating_add(b.hi),
                    open_lo: false,
                    open_hi: a.open_hi || b.open_hi,
                };
                let all = x.into_iter().chain(y).collect();
                Ok(Flow::val(self.seq_val(at, len, all)?, cx))
            }
        }
    }

    /// `SubSeq(s, m, n)`: `<<>>` where `m > n`, else TLC's error for a bound outside the
    /// sequence
    pub fn subseq<'p>(
        &self,
        at: &Expr,
        s: &AsSequence,
        m: &Val,
        n: &Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let (Some(m), Some(n)) = (Self::ints(m), Self::ints(n)) else {
            return Ok(Flow::fault(at, &cx));
        };
        if let (AsSequence::Positions(xs), Some(m), Some(n)) = (s, m.single(), n.single()) {
            if m > n {
                return self.canon(at, ops::seq(self.tree, Vec::new()), cx);
            }
            return match (usize::try_from(m), usize::try_from(n)) {
                (Ok(m @ 1..), Ok(n)) if n <= xs.len() => {
                    Ok(Flow::val(self.positions(at, xs[m - 1..n].to_vec())?, cx))
                }
                _ => Ok(Flow::fault(at, &cx)),
            };
        }
        match (s, m.single(), n.single()) {
            (AsSequence::Exact(xs), Some(m), Some(n)) => {
                let v = ops::seq::<_, OpError>(self.tree, xs.clone());
                match v {
                    Ok(v) => self.canon(at, ops::subseq(self.tree, &v, m, n), cx),
                    Err(e) => match op_failed(at, e) {
                        Failed::Fault => Ok(Flow::fault(at, &cx)),
                        Failed::Halt(h) => Err(h),
                    },
                }
            }
            (s, _, _) => {
                let (len, elem) = Self::seq_shape(s);
                let mut out = Flow::empty();
                if m.max() > n.min() {
                    out = out.union(self.canon(at, ops::seq(self.tree, Vec::new()), cx.clone())?);
                }
                if m.min() > n.max() {
                    return Ok(out);
                }
                if m.min() < 1 || n.max() > len.min() {
                    out = out.union(Flow::fault(at, &cx));
                }
                // the bounds of a slice that is taken, with the seed an open length keeps
                let (first, last) = (m.min().max(1), len.max().min(n.max()));
                if first > last {
                    return Ok(out);
                }
                let hi = match len.open_hi {
                    true => last.min(len.hi.max(first)),
                    false => last,
                };
                let most = hi - first + 1;
                let len = Iv {
                    lo: n
                        .min()
                        .saturating_sub(m.max())
                        .saturating_add(1)
                        .clamp(1, most),
                    hi: most,
                    open_lo: false,
                    open_hi: hi < last,
                };
                Ok(out.union(Flow::val(self.seq_val(at, len, elem)?, cx)))
            }
        }
    }

    // ---- functions and records ----

    /// `f[x]`
    pub fn apply<'p>(&self, at: &Expr, f: &Val, x: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match (f, x) {
            (Val::Canon(g), Val::Canon(k)) => {
                if let Node::Str(_) = g.node() {
                    return gap(at, "a string applied as a function");
                }
                self.canon(at, ops::apply(self.tree, g, k), cx)
            }
            (Val::Seq { len, elem }, x) => {
                let Some(i) = Self::ints(x) else {
                    return gap(at, "a sequence applied to a value that is no integer");
                };
                let outside = i.min() < 1 || i.max() > len.min();
                let inside = i.max() >= 1 && i.min() <= len.max();
                let mut out = match outside {
                    true => Flow::fault(at, &cx),
                    false => Flow::empty(),
                };
                if inside {
                    out = out.union(self.elems(at, elem, cx)?);
                }
                Ok(out)
            }
            (Val::Keyed(k), x) => {
                let numbered = Val::Canon(self.numbered(at, k.keys())?);
                self.apply(at, &numbered, x, cx)?.bind(|i, c| {
                    let i = Self::number(at, &i)?;
                    Ok(self.held(&k.vals()[i], c))
                })
            }
            (Val::Canon(g), Val::Int(iv)) => self.apply_at_interval(at, g, *iv, cx),
            (Val::Canon(_), Val::Atoms(xs)) => {
                let mut out = Flow::empty();
                for x in xs.iter() {
                    out = out.union(self.apply(at, f, &Val::Canon(x.clone()), cx.clone())?);
                }
                Ok(out)
            }
            (Val::Canon(_), Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Lazy(_))
            | (Val::Int(_) | Val::Set { .. } | Val::Atoms(_) | Val::Lazy(_), _) => gap(
                at,
                "a function application the analysis does not hold exactly",
            ),
        }
    }

    /// `g[i]` for some integer `i` of `iv`: the value at each key of the interval in `g`'s
    /// domain, and TLC's error where the interval holds an integer outside it; a gap where
    /// the domain holds keys of another kind, which TLC compares by their Java class
    fn apply_at_interval<'p>(
        &self,
        at: &Expr,
        g: &CanonValue,
        iv: Iv,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        match g.node() {
            Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => {}
            Node::Str(_) => return gap(at, "a string applied as a function"),
            Node::Bool(_) | Node::Int(_) | Node::Model(_) | Node::Set(_) => {
                return Ok(Flow::fault(at, &cx));
            }
        }
        let dom = match ops::domain::<_, OpError>(self.tree, g) {
            Ok(d) => d,
            Err(e) => {
                return match op_failed(at, e) {
                    Failed::Fault => Ok(Flow::fault(at, &cx)),
                    Failed::Halt(h) => Err(h),
                };
            }
        };
        let keys: Vec<CanonValue> = match dom.node() {
            Node::Set(ks) => ks.to_vec(),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => return gap(at, "a function whose domain is no set"),
        };
        let mut out = Flow::empty();
        let mut inside: i128 = 0;
        for k in &keys {
            match k.node() {
                Node::Int(i) if (iv.min()..=iv.max()).contains(&i64::from(i)) => {
                    inside += 1;
                    out = out.union(self.canon(at, ops::apply(self.tree, g, k), cx.clone())?);
                }
                Node::Int(_) => {}
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => {
                    return gap(at, "an integer key against a domain of another kind");
                }
            }
        }
        let span = i128::from(iv.max()) - i128::from(iv.min()) + 1;
        if inside < span {
            out = out.union(Flow::fault(at, &cx));
        }
        Ok(out)
    }

    /// `r.name`
    pub fn field<'p>(&self, at: &Expr, r: &Val, name: &str, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let n = self.field_name(at, name)?;
        if let Val::Keyed(k) = r {
            let numbered = self.numbered(at, k.keys())?;
            let field = self.canon(at, ops::field(self.tree, &numbered, &n), cx)?;
            return field.bind(|i, c| {
                let i = Self::number(at, &i)?;
                Ok(self.held(&k.vals()[i], c))
            });
        }
        let Val::Canon(v) = r else {
            return gap(at, "a field of a value not held exactly");
        };
        self.canon(at, ops::field(self.tree, v, &n), cx)
    }

    /// `<<a, b, ...>>`
    pub fn tuple<'p>(&self, at: &Expr, xs: Vec<Val>, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let mut canon = Vec::with_capacity(xs.len());
        for x in &xs {
            match x {
                Val::Canon(c) => canon.push(c.clone()),
                Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                    let parts = xs
                        .iter()
                        .map(|x| Self::cover_of(at, x))
                        .collect::<R<Vec<_>>>()?;
                    return Ok(Flow::val(self.positions(at, parts)?, cx));
                }
                Val::Lazy(_) => return gap(at, "a tuple holding a set TLC holds unconverted"),
            }
        }
        self.canon(at, ops::seq(self.tree, canon), cx)
    }

    /// `[a |-> x, b |-> y, ...]`
    pub fn record<'p>(&self, at: &Expr, fields: Vec<(&str, Val)>, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let mut named = Vec::with_capacity(fields.len());
        for (name, v) in fields {
            named.push((self.field_name(at, name)?, v));
        }
        let (names, vals): (Vec<_>, Vec<_>) = named.into_iter().unzip();
        if let Some(vals) = vals.iter().map(Self::canonical).collect::<Option<Vec<_>>>() {
            let fs = names.into_iter().zip(vals.into_iter().cloned()).collect();
            return self.canon(at, ops::record(self.tree, fs), cx);
        }
        let covers = vals
            .iter()
            .map(|v| Self::cover_of(at, v))
            .collect::<R<Vec<_>>>()?;
        let numbers = (0i32..).map(|i| self.tree.int(i));
        let fs = names.into_iter().zip(numbers).collect();
        self.canon(at, ops::record(self.tree, fs), cx)?
            .bind(|r, c| {
                Ok(Flow::val(
                    self.placed(at, &Self::exact(at, &r)?, &covers)?,
                    c,
                ))
            })
    }

    /// `[a : S, b : T, ...]`: a canonical set up to [`MEMBER_LIMIT`] records, past which it is
    /// only tested
    pub fn record_set<'p>(
        &self,
        at: &Expr,
        fields: Vec<(&str, Val)>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let sets: Vec<&Val> = fields.iter().map(|(_, s)| s).collect();
        let Some(rows) = Self::listed_rows(at, &sets)? else {
            let ranked = self.ranked(at, fields)?;
            let fields = ranked.iter().map(|(n, s)| (n.clone(), s.clone())).collect();
            return Ok(Flow::val(Val::Lazy(Lazy::Records(fields)), cx));
        };
        let names = fields
            .iter()
            .map(|(name, _)| self.field_name(at, name))
            .collect::<R<Vec<_>>>()?;
        let mut recs = Vec::with_capacity(rows.len());
        for r in rows {
            let r = names.iter().cloned().zip(r).collect();
            match ops::record::<_, OpError>(self.tree, r) {
                Ok(v) => recs.push(v),
                Err(e) => {
                    return match op_failed(at, e) {
                        Failed::Fault => gap(at, LAZY_OPERAND),
                        Failed::Halt(h) => Err(h),
                    };
                }
            }
        }
        self.collected(at, recs, cx)
    }

    /// The function a constructor TLC builds lazily makes of `graph`, the value at each
    /// canonical key among those beside it
    pub fn function<'p>(
        &self,
        at: &Expr,
        graph: Vec<(CanonValue, Cover)>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let (keys, vals): (Vec<_>, Vec<_>) = graph.into_iter().unzip();
        let one = |c: &Cover| match c {
            Cover::Exact(vs) => match vs.as_slice() {
                [v] => Some(v.clone()),
                _ => None,
            },
            Cover::Int(_)
            | Cover::Seq { .. }
            | Cover::Set { .. }
            | Cover::Keyed(_)
            | Cover::Atoms(_) => None,
        };
        if let Some(exact) = vals.iter().map(one).collect::<Option<Vec<_>>>() {
            let graph = keys.into_iter().zip(exact).collect();
            return self.lazy_canon(at, ops::function(self.tree, graph), cx);
        }
        let numbers = (0i32..).map(|i| self.tree.int(i));
        let graph = keys.into_iter().zip(numbers).collect();
        self.lazy_canon(at, ops::function(self.tree, graph), cx)?
            .bind(|f, c| Ok(Flow::val(self.placed(at, &Self::exact(at, &f)?, &vals)?, c)))
    }

    /// One cover of every value `f` may return, for a part of a function
    pub fn joined(&self, at: &Expr, vals: impl IntoIterator<Item = Val>) -> R<Cover> {
        let mut all: Option<Cover> = None;
        for v in vals {
            let one = Self::cover_of(at, &v)?;
            all = Some(match all {
                Some(c) => c.join(&one).map_err(|l| Halt::Gap {
                    expr: at.id(),
                    why: l.0,
                })?,
                None => one,
            });
        }
        all.ok_or(()).or_else(|()| gap(at, "a part with no value"))
    }

    /// `a :> b`
    pub fn colon_gt<'p>(&self, at: &Expr, a: &Val, b: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let Val::Canon(k) = a else {
            return gap(at, ":> of a key not held exactly");
        };
        if let Val::Canon(v) = b {
            return self.canon(at, ops::single(self.tree, k, v), cx);
        }
        let covers = [Self::cover_of(at, b)?];
        self.canon(at, ops::single(self.tree, k, &self.tree.int(0)), cx)?
            .bind(|f, c| {
                Ok(Flow::val(
                    self.placed(at, &Self::exact(at, &f)?, &covers)?,
                    c,
                ))
            })
    }

    /// `f @@ g`, which TLC builds in vectors it grows to the merged domain's size, even where
    /// one function is empty
    pub fn at_at<'p>(
        &self,
        at: &Expr,
        f: &Val,
        g: &Val,
        max_set_size: u64,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let numbered;
        let (f, g, covers) = match (f, g) {
            (Val::Canon(f), Val::Canon(g)) => (f, g, None),
            (f, g) => {
                let (Some(x), Some(y)) = (Self::row(f), Self::row(g)) else {
                    return gap(at, "@@ of a value the analysis does not know key by key");
                };
                // the merge takes each value from one operand, which its number tells
                let from = x.vals().len();
                let number = |i: usize| self.tree.int(i32::try_from(i).unwrap_or(i32::MAX));
                let Ok(second) = self.on_keys(y.keys(), |i| number(from + i)) else {
                    return gap(at, "@@ of a function whose keys TLC does not order");
                };
                let covers: Vec<Cover> = x.vals().iter().chain(y.vals()).cloned().collect();
                numbered = (self.numbered(at, x.keys())?, second);
                (&numbered.0, &numbered.1, Some(covers))
            }
        };
        let merged = ops::merge_fcn(self.tree, f, g);
        if let Ok(m) = &merged {
            let Ok(dom) = ops::domain::<_, OpError>(self.tree, m) else {
                return gap(at, "@@ of a value with no domain");
            };
            let Node::Set(keys) = dom.node() else {
                return gap(at, "@@ of a value whose domain is no set");
            };
            let keys = keys.len();
            proven(at, Operation::Grow(keys as u64), None, max_set_size)?;
        }
        let merged = self.canon(at, merged, cx)?;
        match covers {
            None => Ok(merged),
            Some(covers) => merged.bind(|m, c| {
                Ok(Flow::val(
                    self.placed(at, &Self::exact(at, &m)?, &covers)?,
                    c,
                ))
            }),
        }
    }

    /// Where EXCEPT puts a value in `f` at `key`, with the value there: none where the key is
    /// outside the domain (TLC then leaves the function as it is and never evaluates the new
    /// value), and TLC's error where `f` is no function
    pub fn select<'p>(
        &self,
        at: &Expr,
        f: &Val,
        key: &Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Option<Selected>>> {
        match f {
            Val::Canon(g) => match g.node() {
                Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => {}
                Node::Str(_) => return gap(at, "EXCEPT on a string"),
                Node::Bool(_) | Node::Int(_) | Node::Model(_) | Node::Set(_) => {
                    return Ok(Flow::fault(at, &cx));
                }
            },
            Val::Seq { len, elem } => {
                let Some(i) = Self::ints(key) else {
                    return gap(at, "EXCEPT on a sequence at a key that is no integer");
                };
                let mut out = Flow::empty();
                if i.min() < 1 || i.max() > len.min() {
                    out = out.union(Flow::ret(None, cx.clone()));
                }
                if i.max() >= 1 && i.min() <= len.max() {
                    let old = self.elems(at, elem, cx)?;
                    out = out.union(old.map(|old| {
                        Some(Selected {
                            place: Place::Somewhere,
                            old,
                        })
                    }));
                }
                return Ok(out);
            }
            Val::Keyed(_) => {}
            Val::Int(_) | Val::Set { .. } => return Ok(Flow::fault(at, &cx)),
            Val::Atoms(_) | Val::Lazy(_) => {
                return gap(at, "EXCEPT on a value not held exactly");
            }
        }
        let Some(row) = Self::row(f) else {
            return gap(
                at,
                "EXCEPT on a value the analysis does not know key by key",
            );
        };
        self.key_number(at, row.keys(), key, cx)?.bind(|i, c| {
            let Some(i) = i else {
                return Ok(Flow::ret(None, c));
            };
            Ok(self.held(&row.vals()[i], c).map(|old| {
                Some(Selected {
                    place: Place::Key(i),
                    old,
                })
            }))
        })
    }

    /// The number of `key` among `keys`, as EXCEPT looks it up: none outside them
    fn key_number<'p>(
        &self,
        at: &Expr,
        keys: &Keys,
        key: &Val,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Option<usize>>> {
        let g = &self.numbered(at, keys)?;
        let dom = match ops::domain::<_, OpError>(self.tree, g) {
            Ok(d) => d,
            Err(e) => {
                return match op_failed(at, e) {
                    Failed::Fault => Ok(Flow::fault(at, &cx)),
                    Failed::Halt(h) => Err(h),
                };
            }
        };
        let k = match key {
            Val::Canon(k) => k,
            // each key the interval holds, and any integer outside the domain
            Val::Int(iv) => {
                let Node::Set(ms) = dom.node() else {
                    return gap(at, "a function whose domain is no set");
                };
                let mut out = Flow::empty();
                let mut inside: i128 = 0;
                for (i, m) in ms.iter().enumerate() {
                    let Node::Int(n) = m.node() else {
                        return gap(at, "an integer key against a domain of another kind");
                    };
                    if (iv.min()..=iv.max()).contains(&i64::from(n)) {
                        inside += 1;
                        out = out.union(Flow::ret(Some(i), cx.clone()));
                    }
                }
                if inside < i128::from(iv.max()) - i128::from(iv.min()) + 1 {
                    out = out.union(Flow::ret(None, cx));
                }
                return Ok(out);
            }
            Val::Atoms(vs) => {
                let mut out = Flow::empty();
                for v in vs.iter() {
                    let one = Val::Canon(v.clone());
                    out = out.union(self.key_number(at, keys, &one, cx.clone())?);
                }
                return Ok(out);
            }
            Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Lazy(_) => {
                return gap(at, "EXCEPT at a key not held exactly");
            }
        };
        match ops::mem::<_, OpError>(self.tree, k, &dom) {
            // TLC skips a key outside the domain only where its Java class compares the key
            // with the domain; an interval domain, a tuple or a record fails a key of another
            // kind, which the canonical form no longer tells apart. With no keys TLC may hold
            // a tuple or a function, and an integer is skipped in both; only an empty record,
            // which no operator analyzed here builds, would fail it
            Ok(false) => match dom.node() {
                Node::Set(ms)
                    if ms.iter().all(|m| kind_of(m) == kind_of(k))
                        && (!ms.is_empty() || kind_of(k) == ValueKind::Int) =>
                {
                    Ok(Flow::ret(None, cx))
                }
                Node::Set(_)
                | Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => gap(
                    at,
                    "EXCEPT at a key outside the domain, whose kind TLC's Java class may reject",
                ),
            },
            Ok(true) => match ops::apply::<_, OpError>(self.tree, g, k) {
                Ok(i) => Ok(Flow::ret(Some(Self::number(at, &Val::Canon(i))?), cx)),
                Err(e) => match op_failed(at, e) {
                    Failed::Fault => Ok(Flow::fault(at, &cx)),
                    Failed::Halt(h) => Err(h),
                },
            },
            Err(e) => match op_failed(at, e) {
                Failed::Fault => Ok(Flow::fault(at, &cx)),
                Failed::Halt(h) => Err(h),
            },
        }
    }

    /// `v` as each path of `news` updates it, `v` itself on a path whose key is outside its
    /// domain. Where `v` is not held exactly, the paths that differ only in the value they put
    /// at one place are taken as one that puts any of them, so updates do not multiply paths
    pub fn except<'p>(
        &self,
        at: &Expr,
        v: &Val,
        news: Flow<'p, Option<Update>>,
    ) -> R<Flow<'p, Val>> {
        let news = match v {
            Val::Canon(_) => news,
            Val::Int(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => news.merged(),
        };
        news.bind_with(|new, facts, cx| match new {
            None => Ok(self.bound(v, facts, cx)),
            Some(new) => Ok(Flow::val(self.updated(at, v, new)?, cx).with_facts(|_| facts)),
        })
    }

    fn updated(&self, at: &Expr, f: &Val, new: Update) -> R<Val> {
        let Update { place, new } = new;
        match (place, f) {
            (Place::Key(i), f) => {
                let Some(row) = Self::row(f) else {
                    return gap(
                        at,
                        "EXCEPT on a value the analysis does not know key by key",
                    );
                };
                Ok(self.keyed(row.replaced(i, new)))
            }
            (Place::Somewhere, Val::Seq { len, elem }) => {
                let parts = elem.as_deref().cloned().into_iter().chain([new]);
                self.seq_val(at, *len, parts.collect())
            }
            (
                Place::Somewhere,
                Val::Canon(_)
                | Val::Int(_)
                | Val::Set { .. }
                | Val::Keyed(_)
                | Val::Atoms(_)
                | Val::Lazy(_),
            ) => gap(at, "EXCEPT at an unknown key of a value known key by key"),
        }
    }

    /// The canonical value of `v` where the analysis holds it exactly
    pub fn exact(at: &Expr, v: &Val) -> R<CanonValue> {
        match v {
            Val::Canon(c) => Ok(c.clone()),
            Val::Int(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => gap(
                at,
                "a value not held exactly where its exact value is needed",
            ),
        }
    }

    // ---- quantifiers ----

    /// `\E` (or `\A` where `forall`) over members whose bodies gave `bodies`, as TLC may
    /// evaluate them in any order the set's Java form enumerates: true where some (every)
    /// member may give it, false where every (some) member may, and TLC's error where a body
    /// may fail before the answer is settled. A path no member decided evaluated every one of
    /// them, so it knows what all their comparisons proved
    pub fn quantify<'p>(
        &self,
        at: &Expr,
        forall: bool,
        bodies: Vec<Flow<'p, BooleanResult>>,
        certain: bool,
        cx: Cx<'p>,
    ) -> Flow<'p, Val> {
        let mut effects = EffectSummary::default();
        let mut fault = false;
        let (mut some_decides, mut all_continue) = (false, true);
        let mut proved = cx.guards.clone();
        for b in bodies {
            let s = b.summary();
            effects = effects.join(s.effects);
            fault |= s.may_fault;
            let (mut decides, mut continues) = (false, false);
            let mut each: Option<Guards> = None;
            for (r, c) in b.returns() {
                match r.holds() != forall {
                    true => decides = true,
                    false => {
                        continues = true;
                        each = Some(match each {
                            Some(g) => g.either(&c.guards),
                            None => c.guards,
                        });
                    }
                }
            }
            proved = each.map_or(proved.clone(), |g| proved.meet(&g));
            some_decides |= decides;
            all_continue &= continues;
        }
        if !certain {
            // the members that decide may be absent, and with them what the others prove
            all_continue = true;
            proved = cx.guards.clone();
        }
        let cx = cx.effect(effects);
        let out = match fault {
            true => Flow::fault(at, &cx),
            false => Flow::empty(),
        };
        // `\E`'s deciding value is TRUE, `\A`'s is FALSE
        let out = out.union(self.either(
            if forall { all_continue } else { some_decides },
            if forall { some_decides } else { all_continue },
            cx,
        ));
        out.guards_with(|v, cx| {
            let holds = matches!(v, Val::Canon(c) if matches!(c.node(), Node::Bool(true)));
            match holds == forall {
                true => proved.clone(),
                false => cx.guards.clone(),
            }
        })
    }

    /// `CHOOSE x \in S : P` over members whose predicates gave `bodies`: any member whose
    /// predicate may hold, in whatever order TLC enumerates the set; TLC's error where a
    /// predicate may fail, and where no member's predicate is sure to hold, since a state
    /// may then have no member that satisfies it
    pub fn choose<'p>(
        &self,
        at: &Expr,
        bodies: Vec<(CanonValue, Flow<'p, BooleanResult>)>,
        certain: bool,
        cx: Cx<'p>,
    ) -> Flow<'p, Val> {
        let mut effects = EffectSummary::default();
        let mut fault = false;
        let mut sure = false;
        let mut chosen = Vec::new();
        for (m, b) in bodies {
            let s = b.summary();
            effects = effects.join(s.effects);
            fault |= s.may_fault;
            let ends = b.len();
            let holds: Vec<bool> = b.returns().map(|(r, _)| r.holds()).collect();
            // only a predicate that ends every path TRUE settles the choice in every state
            sure |= certain
                && !s.may_fault
                && !holds.is_empty()
                && holds.len() == ends
                && holds.iter().all(|h| *h);
            if holds.iter().any(|h| *h) {
                chosen.push(m);
            }
        }
        let cx = cx.effect(effects);
        let mut out = match fault || !sure {
            true => Flow::fault(at, &cx),
            false => Flow::empty(),
        };
        for m in chosen {
            out = out.union(Flow::val(Val::Canon(m), cx.clone()));
        }
        out
    }

    /// The canonical results of a construct TLC evaluates for every member before it has a
    /// value (a set map) or on demand (a set filter, a function constructor), each member's
    /// part given by `parts`: where every part has one successful value and no error or
    /// effect, `build` makes the value; a part that may fail, vary or act is a gap for a
    /// lazy construct, whose error TLC raises only where the part is demanded, and TLC's
    /// error for an eager one. Where they are not `certain`, some members may be absent
    pub fn each_member<'p, T>(
        &self,
        at: &Expr,
        lazy: bool,
        parts: Vec<Flow<'p, T>>,
        certain: bool,
        cx: Cx<'p>,
        build: impl FnOnce(Vec<T>, Cx<'p>) -> R<Flow<'p, Val>>,
    ) -> R<Flow<'p, Val>> {
        let mut vals = Vec::with_capacity(parts.len());
        let mut fault = false;
        for p in parts {
            let s = p.summary();
            if s.effects.any() {
                return gap(at, "a construct whose parts print or write registers");
            }
            fault |= s.may_fault;
            let mut rets: Vec<T> = p.returns().map(|(v, _)| v).collect();
            if !lazy && rets.is_empty() && s.may_fault {
                match certain {
                    true => return Ok(Flow::fault(at, &cx)),
                    // a set without the member gives a value without its part
                    false => continue,
                }
            }
            if rets.len() != 1 {
                return gap(at, "a construct whose part has several values or none");
            }
            if let Some(v) = rets.pop() {
                vals.push(v);
            }
        }
        match (fault, lazy) {
            (false, true | false) => build(vals, cx),
            (true, true) => gap(
                at,
                "a construct TLC evaluates on demand, whose part may fail where demanded",
            ),
            // each part's one value is what every path that does not fail gives it
            (true, false) => {
                let fails = Flow::fault(at, &cx);
                Ok(fails.union(build(vals, cx)?))
            }
        }
    }

    /// The set of `vals` where each may be absent
    pub fn some_of<'p>(&self, at: &Expr, vals: &[Val], cx: Cx<'p>) -> R<Flow<'p, Val>> {
        Ok(self.abstract_set(at, vals, cx)?.map(|v| match v {
            Val::Set { card, elem } => Val::Set {
                card: Iv::closed(0, card.max()),
                elem,
            },
            v @ (Val::Canon(_)
            | Val::Int(_)
            | Val::Seq { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_)) => v,
        }))
    }

    /// The members a set filter keeps, each test given by `parts`: one path for each choice of
    /// up to [`UNSURE_LIMIT`] members whose test may go either way or that may be absent, past which the set is known
    /// by its size
    pub fn kept<'p>(
        &self,
        at: &Expr,
        members: Vec<CanonValue>,
        parts: Vec<Flow<'p, BooleanResult>>,
        certain: bool,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let mut sure = Vec::new();
        let mut unsure = Vec::new();
        for (m, part) in members.into_iter().zip(parts) {
            let s = part.summary();
            if s.effects.any() {
                return gap(at, "a construct whose parts print or write registers");
            }
            if s.may_fault {
                return gap(
                    at,
                    "a construct TLC evaluates on demand, whose part may fail where demanded",
                );
            }
            let answers: Vec<bool> = part.returns().map(|(t, _)| t.holds()).collect();
            match (answers.contains(&true), answers.contains(&false)) {
                (true, no) if no || !certain => unsure.push(m),
                (true, _) => sure.push(m),
                (false, true) => {}
                (false, false) => return gap(at, "a set filter whose test has no value"),
            }
        }
        if unsure.len() <= UNSURE_LIMIT {
            let mut out = Flow::empty();
            for choice in 0..1usize << unsure.len() {
                let chosen = unsure
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| choice >> i & 1 == 1)
                    .map(|(_, m)| m);
                let members = sure.iter().chain(chosen).cloned().collect();
                out = out.union(self.collected(at, members, cx.clone())?);
            }
            return Ok(out);
        }
        let least = i64::try_from(sure.len()).unwrap_or(INT_MAX);
        let most = i64::try_from(sure.len() + unsure.len()).unwrap_or(INT_MAX);
        let members = sure.into_iter().chain(unsure).map(Val::Canon);
        Ok(Flow::val(
            Val::Set {
                card: Iv::closed(least, most),
                elem: Some(Rc::new(self.joined(at, members)?)),
            },
            cx,
        ))
    }

    /// The sequence `SelectSeq` keeps, each of `runs` the elements of as many positions as its
    /// interval says and what the test makes of them
    pub fn selected<'p>(
        &self,
        at: &Expr,
        runs: Vec<(Iv, Flow<'p, (Val, BooleanResult)>)>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let one = Iv::closed(1, 1);
        let mut fails = Flow::empty();
        let (mut least, mut most) = (0i64, 0i64);
        let mut kept: Vec<Cover> = Vec::new();
        let mut placed = true;
        for (times, tested) in runs {
            let s = tested.summary();
            if s.effects.any() {
                return gap(at, "SelectSeq whose test prints or writes registers");
            }
            if s.may_fault {
                fails = fails.union(Flow::fault(at, &cx));
            }
            let answers = tested.returns().map(|(v, _)| v);
            let (yes, no): (Vec<_>, Vec<_>) = answers.partition(|(_, t)| t.holds());
            if yes.is_empty() && no.is_empty() && times.min() > 0 {
                return Ok(fails);
            }
            placed &= times == one && (yes.is_empty() || no.is_empty());
            if yes.is_empty() {
                continue;
            }
            most = most.saturating_add(times.max());
            if no.is_empty() {
                least = least.saturating_add(times.min());
            }
            kept.push(self.joined(at, yes.into_iter().map(|(v, _)| v))?);
        }
        let out = match placed {
            true => self.positions(at, kept)?,
            false => self.seq_val(at, Iv::closed(least, most), kept)?,
        };
        Ok(fails.union(Flow::val(out, cx)))
    }

    /// [`Self::each_member`] of a function's entries, each held by one cover of every value it
    /// may take
    pub fn each_entry<'p>(
        &self,
        at: &Expr,
        lazy: bool,
        parts: Vec<Flow<'p, Val>>,
        cx: Cx<'p>,
        build: impl FnOnce(Vec<Cover>, Cx<'p>) -> R<Flow<'p, Val>>,
    ) -> R<Flow<'p, Val>> {
        let covers = parts
            .into_iter()
            .map(|p| {
                let mut out: Vec<Outcome<'p, Cover>> = Vec::new();
                let mut vals = Vec::new();
                let mut path = None;
                for o in p.0 {
                    match o {
                        Outcome::Return(v, cx, facts) => {
                            if cx.effects.any() {
                                return gap(at, "a construct whose parts print or write registers");
                            }
                            vals.push(v);
                            path = Some((cx, facts));
                        }
                        Outcome::Fault(e, fx) => out.push(Outcome::Fault(e, fx)),
                        Outcome::Prune(fx) => out.push(Outcome::Prune(fx)),
                    }
                }
                if let Some((cx, facts)) = path {
                    out.push(Outcome::Return(self.joined(at, vals)?, cx, facts));
                }
                Ok(Flow(out))
            })
            .collect::<R<Vec<_>>>()?;
        self.each_member(at, lazy, covers, true, cx, build)
    }

    // ---- TLC module ----

    /// `Print(out, val)`: prints both and returns `val`
    pub fn print<'p>(&self, out: Renderable, val: Renderable, cx: Cx<'p>) -> Flow<'p, Val> {
        let _shown = out.0;
        Flow::val(
            val.0,
            cx.effect(EffectSummary {
                prints: true,
                ..EffectSummary::default()
            }),
        )
    }

    /// `PrintT(out)`
    pub fn print_t<'p>(&self, out: Renderable, cx: Cx<'p>) -> Flow<'p, Val> {
        let _shown = out.0;
        let cx = cx.effect(EffectSummary {
            prints: true,
            ..EffectSummary::default()
        });
        self.boolean(true, cx)
    }

    /// `Assert(c, msg)`: `TRUE` where `c` is, else TLC's error showing `msg`, whose text must
    /// then be TLC's
    pub fn assert<'p>(&self, at: &Expr, c: &Val, msg: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let holds = match c {
            Val::Canon(v) => match v.node() {
                Node::Bool(b) => b,
                Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => false,
            },
            Val::Int(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => false,
        };
        if holds {
            return Ok(self.boolean(true, cx));
        }
        self.renderable(at, msg)?;
        Ok(Flow::fault(at, &cx))
    }

    /// `TLCSet(i, v)` of a numbered register
    pub fn tlc_set<'p>(&self, at: &Expr, key: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let numbered = Self::ints(key).is_some_and(|k| k.min() >= 0);
        if !numbered {
            return Err(Halt::Effect {
                expr: at.id(),
                why: "TLCSet of a named or negative register".into(),
            });
        }
        let cx = cx.effect(EffectSummary {
            writes_registers: true,
            ..EffectSummary::default()
        });
        Ok(self.boolean(true, cx))
    }

    /// `ToString(v)`: TLC's text of the value, a string startup must have ranked
    pub fn to_string<'p>(&self, at: &Expr, v: Renderable, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let text = match &v.0 {
            Val::Canon(c) => match c.node() {
                Node::Bool(b) => match b {
                    true => "TRUE".to_string(),
                    false => "FALSE".to_string(),
                },
                Node::Int(i) => i.to_string(),
                Node::Str(n) => {
                    let s = n.as_str();
                    if s.chars()
                        .any(|ch| ch == '"' || ch == '\\' || ch.is_control())
                    {
                        return gap(at, "ToString of a string TLC escapes");
                    }
                    format!("\"{s}\"")
                }
                Node::Model(n) => n.as_str().to_string(),
                Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => {
                    return identity(at, "ToString of a compound value");
                }
            },
            Val::Int(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => {
                return gap(at, "ToString of a value not held exactly");
            }
        };
        self.str_lit(at, &text, cx)
    }

    /// `Seq(S)` of a canonical set, which TLC holds unconverted
    pub fn seq_set<'p>(&self, at: &Expr, s: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match s {
            Val::Canon(c) => match c.node() {
                Node::Set(_) => Ok(Flow::val(Val::Lazy(Lazy::SeqOf(Box::new(s.clone()))), cx)
                    .with_facts(|_| SetFacts::infinite(None))),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => gap(at, "Seq of a value that is no set"),
            },
            Val::Lazy(_) => Ok(Flow::val(Val::Lazy(Lazy::SeqOf(Box::new(s.clone()))), cx)
                .with_facts(|_| SetFacts::infinite(None))),
            Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                gap(at, "Seq of a set not held exactly")
            }
        }
    }

    /// `x' \in S` (or `x \in S` in `Init`): one path assigning each member TLC may pick, held
    /// as `facts` say (a member of `S` as `S` holds it, until the step ends), and none from
    /// the empty set; TLC's error where `S` is no set
    pub fn assign_in<'p>(
        &self,
        at: &Expr,
        v: VarId,
        s: &Val,
        facts: SetFacts,
        cx: Cx<'p>,
    ) -> R<Flow<'p, ()>> {
        let picks: Vec<Val> = match s {
            Val::Canon(c) => match c.node() {
                Node::Set(ms) => ms.iter().cloned().map(Val::Canon).collect(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => return Ok(Flow::fault(at, &cx)),
            },
            Val::Set { card, elem } => {
                let mut out = match card.min() <= 0 {
                    true => Flow(vec![Outcome::Prune(cx.effects)]),
                    false => Flow::empty(),
                };
                if let Some(e) = elem {
                    for pick in e.choices() {
                        out = out.union(self.assign(at, v, pick, facts, cx.clone())?);
                    }
                }
                return Ok(out);
            }
            Val::Lazy(l) => {
                return unlisted(
                    at,
                    l,
                    "a variable drawn from a set the analysis does not list",
                );
            }
            Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => {
                return Ok(Flow::fault(at, &cx));
            }
        };
        if picks.is_empty() {
            return Ok(Flow(vec![Outcome::Prune(cx.effects)]));
        }
        let mut out = Flow::empty();
        for pick in picks {
            out = out.union(self.assign(at, v, pick, facts, cx.clone())?);
        }
        Ok(out)
    }

    /// The `n` parts a tuple binder binds of member `m`: TLC's error where it is no tuple of
    /// `n` parts
    pub fn untuple<'p>(&self, at: &Expr, m: &CanonValue, n: u32, cx: Cx<'p>) -> Flow<'p, Vec<Val>> {
        match m.node() {
            Node::Seq(xs) if xs.len() == n as usize => {
                Flow::ret(xs.iter().cloned().map(Val::Canon).collect(), cx)
            }
            Node::Seq(_)
            | Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Rec(_)
            | Node::Fun(_) => Flow::fault(at, &cx),
        }
    }

    /// The tuple key of a function of several bounds
    pub fn key(&self, at: &Expr, parts: Vec<CanonValue>) -> R<CanonValue> {
        match ops::seq::<_, OpError>(self.tree, parts) {
            Ok(k) => Ok(k),
            Err(e) => match op_failed(at, e) {
                Failed::Fault => gap(at, "a function key TLC cannot build"),
                Failed::Halt(h) => Err(h),
            },
        }
    }
}

/// The one-operand set operators
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SetUnary {
    Subset,
    Union,
    Domain,
}
