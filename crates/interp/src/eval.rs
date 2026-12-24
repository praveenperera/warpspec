//! Evaluating resolved expressions to values, as TLC evaluates them: left to right, with
//! `/\`, `\/`, `=>`, IF and CASE short-circuiting, and TLC's errors

mod closures;
mod unbuilt;

use closures::Closures;
use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::{Rc, Weak};
use unbuilt::ActionForm;
use warpspec_abi::effect_gate::EffectCount;
pub(crate) use warpspec_sema::evaluation::Defer;
use warpspec_sema::evaluation::{Constructor, DefinitionSlot, FunctionTarget};
use warpspec_sema::plan::Destination;
use warpspec_tlc_value::draw::{DrawCall, DrawRecorder, Input, StartupDraw};
use warpspec_tlc_value::order::OrderStamp;
use warpspec_tlc_value::{FcnKind, RuntimeClass, SelectMiss};

use crate::check::MemoryLimit;
use crate::diagnostic::ValueSource;
use crate::error::{Fault, R, TlcError};
use crate::load::Program;
use crate::memory::{BudgetedVec, Gate};
use crate::value::{self, Atom, Cutoff, Dom, Items, Lazy, LazySet, Listed, Origin, Value};
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, JavaNative, Lambda, LetDef, LetGroup, LocalSlot,
    OpDef, OpId, PathEl, Temporal, VarId,
};

/// Materialize only the outer function for Java's toFcnRcd and toRcd conversions
pub(crate) fn concrete_function<'v>(v: &'v Value, budget: value::Budget<'_>) -> R<Cow<'v, Value>> {
    match v {
        Value::LazyFun(id) => Ok(Cow::Owned(budget.lazy_eval()?.fun_materialize(*id)?)),
        _ => Ok(Cow::Borrowed(v)),
    }
}

/// The frames of local names, innermost first
pub(crate) type Env<'p> = Option<Rc<Frame<'p>>>;

pub(crate) struct Frame<'p> {
    pub slots: Vec<Binding<'p>>,
    activation: Option<Rc<Activation<'p>>>,
    pub next: Env<'p>,
}

impl<'p> Frame<'p> {
    pub(crate) fn new(slots: Vec<Binding<'p>>, next: Env<'p>) -> Self {
        Self {
            slots,
            next,
            activation: None,
        }
    }
}

/// What a local name is bound to
pub(crate) enum Binding<'p> {
    Val(Value),
    /// An argument not yet evaluated, as an action's operator gets one: it may read primed
    /// variables that only later conjuncts assign
    Thunk(&'p Expr, Env<'p>),
    /// An argument an expression passes to an operator, evaluated where the body first uses
    /// it, as TLC passes a `LazyValue`, so one the body never reads never runs; its value is
    /// kept for the states it was computed in
    Arg(&'p Expr, Env<'p>, Memo<'p>),
    /// An operator argument
    Op(Closure<'p>),
    /// A LET definition of the group whose frame holds it, with how the frame was entered,
    /// and the value it keeps for the states it was computed in
    Let(&'p LetDef, LetFrom, Memo<'p>),
}

/// The state a function's entries read. TLC's `FcnLambdaValue` keeps the states it was built
/// on, so where it was built, and not where it is applied, settles what its body reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EntryState {
    /// The state of the use, which evaluates the constructor anew
    Use,
    /// No state: TLC keeps the function from startup, unbuilt on its empty state
    Startup,
}

impl EntryState {
    /// The context an entry is evaluated in where the function is used in `cx`
    fn context<'a>(self, cx: &'a Ctx<'a>) -> &'a Ctx<'a> {
        match self {
            Self::Use => cx,
            Self::Startup => &Ctx::CONSTANT,
        }
    }
}

/// A recursive function definition as a use of it finds it
struct RecursiveFunction {
    /// The domain of each bound
    sets: Vec<Value>,
    state: EntryState,
}

/// One entry of a recursive function, its argument checked and bound
pub(crate) struct RecursiveEntry<'p> {
    pub(crate) body: &'p Expr,
    pub(crate) env: Env<'p>,
    /// What the entry reads as a value. TLC walks an entry applied as an action on the step
    /// being built instead, whatever the function was built on
    state: EntryState,
}

/// The result of evaluating the function target of `f[args]` with TLC's `EvalControl.KeepLazy`:
/// either a materialized value or an unbuilt function constructor closure (`FcnLambdaValue`)
#[derive(Clone)]
enum Callable<'p> {
    Val(Value, ValueSource),
    Lambda {
        binds: &'p [Bind],
        sets: Vec<Value>,
        body: &'p Expr,
        env: Env<'p>,
        state: EntryState,
    },
}

/// Environment stored inside a [`Memo`]'s cached lambda: [`CachedEnv::SelfFrame`] avoids
/// storing a strong `Rc` back to the owning `LET` frame (breaking the direct `Rc` cycle)
#[derive(Clone)]
enum CachedEnv<'p> {
    SelfFrame,
    Env(Env<'p>),
}

/// Cached entry inside [`Memo`]: either a materialized [`Value`] or a lazy function closure
/// whose direct back-reference to its owning `LET` frame is replaced by [`CachedEnv::SelfFrame`]
#[derive(Clone)]
enum Cached<'p> {
    Val(Value, ValueSource),
    Lambda {
        binds: &'p [Bind],
        sets: Vec<Value>,
        body: &'p Expr,
        env: CachedEnv<'p>,
        state: EntryState,
    },
}

impl<'p> Cached<'p> {
    fn from_callable(c: &Callable<'p>, owner: Option<&Rc<Frame<'p>>>) -> Self {
        match c {
            Callable::Val(v, at) => Cached::Val(v.clone(), *at),
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
            } => {
                let cached_env = match (env, owner) {
                    (Some(f), Some(o)) if Rc::ptr_eq(f, o) => CachedEnv::SelfFrame,
                    _ => CachedEnv::Env(env.clone()),
                };
                Cached::Lambda {
                    binds,
                    sets: sets.clone(),
                    body,
                    env: cached_env,
                    state: *state,
                }
            }
        }
    }

    fn into_callable(self, owner: Option<&Rc<Frame<'p>>>) -> Callable<'p> {
        match self {
            Cached::Val(v, at) => Callable::Val(v, at),
            Cached::Lambda {
                binds,
                sets,
                body,
                env,
                state,
            } => {
                let env = match env {
                    CachedEnv::SelfFrame => owner.cloned(),
                    CachedEnv::Env(e) => e,
                };
                Callable::Lambda {
                    binds,
                    sets,
                    body,
                    env,
                    state,
                }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FunctionBuild {
    Construct(Effects),
    Force,
}

/// An early application shares its domain only with its own recursive calls
struct EarlyDomain<'a>(&'a RefCell<Vec<(OpId, Vec<Value>)>>);

impl Drop for EarlyDomain<'_> {
    fn drop(&mut self) {
        self.0.borrow_mut().pop();
    }
}

/// Whether `target` appears anywhere in `start`'s parent chain (including `start` itself)
fn frame_reaches<'p>(start: &Rc<Frame<'p>>, target: &Rc<Frame<'p>>) -> bool {
    let mut cur = Some(start);
    while let Some(f) = cur {
        if Rc::ptr_eq(f, target) {
            return true;
        }
        cur = f.next.as_ref();
    }
    false
}

/// Breaks any strict-descendant `Cached::Lambda` `Rc` cycles recorded during a lazy `App` or
/// `DOMAIN` evaluation once the outermost lazy evaluation unwinds back to a materialized [`Value`].
/// Preserves all caches (including `SelfFrame` and nested `LET` lambdas) while any returned
/// closure is still live on the evaluation stack.
struct LazyScope<'a, 'p>(&'a Machine<'p>);

fn clear_frame_cyclic_lambdas(env: &Env<'_>) {
    if let Some(frame) = env {
        for slot in &frame.slots {
            if let Binding::Let(_, _, memo) = slot {
                memo.clear_cyclic_lambda(frame);
            }
        }
    }
}

impl Drop for LazyScope<'_, '_> {
    fn drop(&mut self) {
        let next = self.0.lazy_depth.get() - 1;
        self.0.lazy_depth.set(next);
        if next == 0 {
            let frames = std::mem::take(&mut *self.0.cyclic_frames.borrow_mut());
            for weak in frames {
                if let Some(frame) = weak.upgrade() {
                    clear_frame_cyclic_lambdas(&Some(frame));
                }
            }
        }
    }
}

/// TLC's `EC.TLC_ENCOUNTERED_FORMULA_IN_PREDICATE` error message for evaluating a temporal
/// operator as a predicate or action (`Tool.java`)
pub(crate) fn temporal_formula_error(t: Temporal) -> String {
    let sym = match t {
        Temporal::Always => "[]A",
        Temporal::Eventually => "<>A",
        Temporal::LeadsTo => "a ~> b",
        Temporal::Wf => "WF",
        Temporal::Sf => "SF",
        Temporal::Eexists => "\\EE",
        Temporal::Aforall => "\\AA",
    };
    format!("TLC encountered a temporal formula ({sym}) when evaluating a predicate or action.")
}

/// A set enumeration a membership test reads as TLC holds it
enum Written<'p, 'e> {
    /// A definition or argument shares the set's current normalization state
    Kept(Value),
    /// The members to evaluate, where, and what keeps the set once it is built
    Members(&'p [Expr], Env<'p>, Ctx<'e>, Option<Keep<'e, 'p>>),
}

/// What keeps a set enumeration's value once it is built
enum Keep<'e, 'p> {
    /// A global definition's kept value, which TLC sorts as it pre-evaluates it
    Global(&'e RefCell<Fold<Value>>),
    /// A LET definition's kept value, which TLC keeps unsorted
    Let(&'e Memo<'p>),
}

/// The value (or lazy function closure) a lazy argument or LET definition keeps, as TLC's
/// `LazyValue` caches one: with the states and control it was computed under, and reused only
/// under the same control where each variable those states assigned holds the same value. So a
/// value computed for one partial successor, or outside an ENABLED, is never read for another
/// successor or inside an ENABLED's witness
pub(crate) struct Memo<'p>(RefCell<Option<Kept<Cached<'p>>>>);

impl Default for Memo<'_> {
    fn default() -> Self {
        Memo(RefCell::new(None))
    }
}

struct Kept<T> {
    value: T,
    enabled: bool,
    /// The variables of the current state, then of the next, `None` where unassigned, as TLC
    /// copies both states into a `LazyValue`'s cache; one allocation, as a value is kept at
    /// every first use of an argument
    seen: Vec<Option<Value>>,
    /// Where the next state's variables start in `seen`
    split: usize,
}

/// Appends the variables `st` assigns, `None` where it assigns none
fn snapshot(st: St<'_>, out: &mut Vec<Option<Value>>) {
    match st {
        St::None => {}
        St::Full(s) => out.extend(s.iter().cloned().map(Some)),
        St::Partial(s) => out.extend_from_slice(s),
    }
}

/// Whether `st` assigns each variable `kept` assigns the same value, as TLC's
/// `TLCState.isSubset`: a pair TLC cannot compare is not the same
fn within(kept: &[Option<Value>], st: St<'_>, same: impl Fn(&Value, &Value) -> bool) -> bool {
    for (i, k) in kept.iter().enumerate() {
        let Some(k) = k else { continue };
        let now = match st {
            St::None => None,
            St::Full(s) => s.get(i),
            St::Partial(s) => s.get(i).and_then(Option::as_ref),
        };
        if !now.is_some_and(|now| same(now, k)) {
            return false;
        }
    }
    true
}

/// How many variables `st` holds a slot for
fn width(st: St<'_>) -> usize {
    match st {
        St::None => 0,
        St::Full(s) => s.len(),
        St::Partial(s) => s.len(),
    }
}

impl<T: Clone> Kept<T> {
    /// `v`, computed in `cx`, with the states and control it was computed under
    fn of(cx: &Ctx, v: &T) -> Self {
        let mut seen = Vec::with_capacity(width(cx.cur) + width(cx.next));
        snapshot(cx.cur, &mut seen);
        let split = seen.len();
        snapshot(cx.next, &mut seen);
        Kept {
            value: v.clone(),
            enabled: cx.enabled,
            seen,
            split,
        }
    }

    /// The value, when it may be reused in `cx`: under the same control, where each
    /// variable it was computed with holds the same value
    fn reuse(&self, cx: &Ctx, same: impl Fn(&Value, &Value) -> bool) -> Option<T> {
        let (cur, next) = self.seen.split_at(self.split);
        (self.enabled == cx.enabled && within(cur, cx.cur, &same) && within(next, cx.next, same))
            .then(|| self.value.clone())
    }
}

impl<'p> Memo<'p> {
    /// The materialized value kept for evaluating in `cx`, if one may be reused there. TLC
    /// evaluates a primed expression with no next state, where it never caches
    fn get(&self, cx: &Ctx, budget: value::Budget<'_>) -> Option<Value> {
        match self.get_callable(cx, budget, None)? {
            Callable::Val(v, _) => Some(v),
            Callable::Lambda { .. } => None,
        }
    }

    /// The kept value or lazy function closure for evaluating in `cx`, if one may be reused there
    fn get_callable(
        &self,
        cx: &Ctx,
        budget: value::Budget<'_>,
        owner: Option<&Rc<Frame<'p>>>,
    ) -> Option<Callable<'p>> {
        if cx.primed {
            return None;
        }
        self.0
            .borrow()
            .as_ref()?
            .reuse(cx, |a, b| value::same(a, b, budget))
            .map(|c| c.into_callable(owner))
    }

    /// Keeps `v`, computed in `cx`, in place of any value kept before
    fn put(&self, cx: &Ctx, v: &Value) {
        if cx.primed {
            return;
        }
        *self.0.borrow_mut() = Some(Kept::of(cx, &Cached::Val(v.clone(), ValueSource::Unknown)));
    }

    /// Keeps `c` (either a materialized value or a lazy function closure), computed in `cx`,
    /// in place of any value kept before. Records `owner` in `cyclic` whenever caching a
    /// strict-descendant frame lambda that forms an indirect `Rc` cycle so [`LazyScope`] breaks
    /// the cycle once the enclosing lazy evaluation finishes.
    fn put_callable(
        &self,
        cx: &Ctx,
        c: &Callable<'p>,
        owner: Option<&Rc<Frame<'p>>>,
        cyclic: &RefCell<Vec<Weak<Frame<'p>>>>,
    ) {
        if cx.primed {
            return;
        }
        if let (Callable::Lambda { env: Some(f), .. }, Some(o)) = (c, owner)
            && !Rc::ptr_eq(f, o)
            && frame_reaches(f, o)
        {
            cyclic.borrow_mut().push(Rc::downgrade(o));
        }
        *self.0.borrow_mut() = Some(Kept::of(cx, &Cached::from_callable(c, owner)));
    }

    /// Breaks a cached lambda cycle without evicting memoized values used by escaped closures
    fn clear_cyclic_lambda(&self, owner: &Rc<Frame<'p>>) {
        let mut slot = self.0.borrow_mut();
        if let Some(Kept {
            value:
                Cached::Lambda {
                    env: CachedEnv::Env(Some(f)),
                    ..
                },
            ..
        }) = slot.as_ref()
            && frame_reaches(f, owner)
        {
            *slot = None;
        }
    }
}

/// Which values a machine keeps of one global operator between evaluations, as the load
/// decided once for every machine of the run; each machine's [`OpCache`] holds the values
#[derive(Clone, Debug, Default)]
pub(crate) struct CachePlan {
    /// Whether it is an INSTANCE substitution's definition that keeps its value ([`SubstMemo`])
    pub(crate) subst: bool,
    /// The state variables a state-level definition's kept value is keyed by ([`StateMemo`])
    pub(crate) state_memo: Option<(Vec<VarId>, MemoShape)>,
}

/// What TLC's `SpecProcessor` holds of a definition it computes at startup. TLC computes each
/// in its place and drops the error of one that fails. Here only a definition whose startup
/// shows (`StartupOrder::eager`) is computed there, and any other at its first use, so a
/// missing value alone would not tell one still to compute from one TLC failed to compute
#[derive(Clone, Debug, Default)]
pub(crate) enum Fold<T> {
    /// Not computed yet
    #[default]
    Pending,
    /// Every use reads this value
    Folded(T),
    /// Computing it failed, so every use evaluates the definition in its own state
    Unfolded,
}

impl<T> Fold<T> {
    pub(crate) fn value(&self) -> Option<&T> {
        match self {
            Self::Folded(v) => Some(v),
            Self::Pending | Self::Unfolded => None,
        }
    }

    /// Records that TLC failed to compute the definition, which leaves a value an earlier step
    /// kept in place
    fn drop_error(&mut self) {
        if let Self::Pending = self {
            *self = Self::Unfolded;
        }
    }

    /// The same state holding what `f` makes of the value
    pub(crate) fn try_map<U, E>(&self, f: impl FnOnce(&T) -> Result<U, E>) -> Result<Fold<U>, E> {
        Ok(match self {
            Self::Pending => Fold::Pending,
            Self::Folded(v) => Fold::Folded(f(v)?),
            Self::Unfolded => Fold::Unfolded,
        })
    }
}

/// What the machine keeps of one global operator between evaluations, beside its resolved
/// definition, which holds none of it
#[derive(Debug, Default)]
pub(crate) struct OpCache {
    /// The value of a definition TLC computes at startup
    pub(crate) memo: RefCell<Fold<Value>>,
    /// Whether SpecProcessor stored a value on the declaration, which a use folding the
    /// definition into `memo` on its own does not
    pub(crate) declared: Cell<bool>,
    /// What TLC's root table holds of the definition, which a later value of the declaration
    /// leaves in place
    pub(crate) root: RefCell<RootEntry>,
    /// What an INSTANCE substitution's pure, state-level definition keeps between uses
    pub(crate) subst: Option<SubstMemo>,
    /// What a pure state-level 0-arg definition reading a subset of state variables keeps
    /// between calls with identical values of those variables
    pub(crate) state_memo: Option<StateMemo>,
    /// The domain sets of a recursive function definition TLC computes at startup
    pub(crate) rec_dom: RefCell<Fold<Vec<Value>>>,
    /// The definition as the target of an application in an action reads it
    pub(crate) action_form: RefCell<ActionForm>,
}

/// A definition's entry in TLC's root table (`defns`), which the cfg's fields read by name. The
/// spec's own uses read the declaration instead, so the two hold different values where a
/// definition that draws is computed again for a constant the cfg replaces by it
#[derive(Clone, Debug, Default)]
pub(crate) enum RootEntry {
    /// The definition itself, as SANY left it
    #[default]
    Definition,
    /// The value startup first computed in its place
    Value(Value),
    /// The recursive function startup computed in its place, of which it kept the domain alone
    Function,
}

impl RootEntry {
    /// Puts what startup computed in the definition's place. SpecProcessor replaces only an
    /// entry that still holds the definition, so the first value stays
    fn install(&mut self, computed: Self) {
        if let Self::Definition = self {
            *self = computed;
        }
    }
}

impl OpCache {
    /// An empty cache of the shape `plan` gives
    pub(crate) fn of(plan: &CachePlan) -> Self {
        OpCache {
            memo: RefCell::default(),
            declared: Cell::default(),
            root: RefCell::default(),
            subst: plan.subst.then(SubstMemo::default),
            state_memo: plan
                .state_memo
                .clone()
                .map(|(vars, shape)| StateMemo::new(vars, shape)),
            rec_dom: RefCell::default(),
            action_form: RefCell::default(),
        }
    }
}

/// The values an INSTANCE substitution's definition keeps, one computed unprimed and one
/// primed, as TLC passes a substitution to the instantiated module's operators as a
/// `LazyValue` that keeps its value. Only a definition that reaches no effect and no ENABLED
/// keeps one ([`crate::load`]). Each call gets a fresh `LazyValue` in TLC, so a result
/// can outlive the call only if later comparisons cannot change it
#[derive(Default)]
pub(crate) struct SubstMemo([RefCell<Option<Kept<Value>>>; 2]);

impl std::fmt::Debug for SubstMemo {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SubstMemo")
    }
}

impl SubstMemo {
    fn get(&self, cx: &Ctx) -> Option<Value> {
        // a cache lookup between distinct calls must not normalize the new state
        self.0[usize::from(cx.primed)]
            .borrow()
            .as_ref()?
            .reuse(cx, Value::identical)
    }

    fn put(&self, cx: &Ctx, v: &Value) {
        *self.0[usize::from(cx.primed)].borrow_mut() = value::can_reuse(v)
            .then(|| Kept::of(cx, v))
            .filter(|kept| kept.seen.iter().flatten().all(value::can_reuse));
    }
}

/// The definitions a [`StateMemo`] keeps the value of, by the shape of their body: the load
/// plans a memo only for these, and [`StateMemo::get`] serves each of them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MemoShape {
    /// `{x \in S : P}`, which also keeps the walk of a filter it leaves lazy
    Filter,
    /// `{e : x \in S}`
    Map,
    /// `[x \in S |-> e]`
    Function,
    /// `\A x \in S : P` or `\E x \in S : P`
    Quantifier,
}

impl MemoShape {
    /// The shape of a definition whose body is `body`, if a memo can keep its value
    pub(crate) fn of(body: &ExprKind) -> Option<Self> {
        match body {
            ExprKind::SetFilter(..) => Some(Self::Filter),
            ExprKind::SetMap(..) => Some(Self::Map),
            ExprKind::FuncCons(..) => Some(Self::Function),
            ExprKind::Quant(..) => Some(Self::Quantifier),
            _ => None,
        }
    }
}

/// What a [`StateMemo`] keys a kept value by: the values of the variables the definition
/// reads, and the [`OrderStamp`] of their orders when the evaluation began. A value is kept
/// only where its evaluation normalized none of them in place, and served only for identical
/// values that hold no list TLC may still normalize or that match its stamp, so a hit skips
/// no normalization TLC would make
pub(crate) struct MemoKey {
    vars: Vec<Value>,
    stamp: OrderStamp,
}

impl MemoKey {
    /// The key of `cx`'s state, none where a variable it reads is unset or holds a lazy
    /// value, whose listing an evaluation can change
    fn capture(memo: &StateMemo, cx: &Ctx) -> Option<Self> {
        let vars = memo
            .vars
            .iter()
            .map(|&v| match cx.cur {
                St::None => None,
                St::Full(s) => s.get(v.index()).cloned(),
                St::Partial(s) => s.get(v.index()).and_then(Option::clone),
            })
            .collect::<Option<Vec<_>>>()?;
        let stamp = OrderStamp::of_all(&vars);
        (!stamp.holds_lazy()).then_some(Self { vars, stamp })
    }

    /// Whether a value kept under `kept` serves this key: identical values, and an evaluation
    /// here could normalize no list the kept one did not leave as it was. With no list left to
    /// normalize that holds at once; otherwise the stamps must match, as a list kept sorted
    /// may be one this key still holds as written
    fn serves(&self, kept: &MemoKey) -> bool {
        (self.stamp.pending() == 0 || self.stamp == kept.stamp)
            && self
                .vars
                .iter()
                .zip(kept.vars.iter())
                .all(|(cur, k)| cur.identical(k))
    }

    /// Whether the evaluation since the key was captured normalized none of its values,
    /// which share their orders with the state's
    fn unchanged(&self) -> bool {
        OrderStamp::of_all(&self.vars) == self.stamp
    }
}

/// One-entry cache for a pure, state-level 0-arg operator keyed solely by the subset of
/// state variables it actually reads (e.g. `totalOpOrder` reading only `opQ` while `opOrder'`
/// ranges over `SUBSET(opId' \X opId')`).
pub(crate) struct StateMemo {
    vars: Vec<VarId>,
    shape: MemoShape,
    last: RefCell<Option<(MemoKey, StateResult)>>,
}

#[derive(Clone)]
enum StateResult {
    Value(Value),
    // only the passing members are immutable. The base and the filter each
    // have a source and a listing lifetime belonging to one evaluation
    Filter(Items<Value>, value::Walk),
    // SUBSET enumerates a normalized domain even when the expression that
    // produced it contains a UNION whose own walk can change
    Powerset {
        domain: Items<Value>,
        passed: Items<Value>,
    },
}

impl std::fmt::Debug for StateMemo {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("StateMemo")
    }
}

/// What [`StateMemo::get`] found: the value, or the key to keep the value the caller
/// evaluates under, captured before that evaluation
pub(crate) enum Memoized {
    Hit(Value),
    Miss(Option<MemoKey>),
}

/// A filter's view of the memo of the definition it evaluates, under the key captured
/// before the evaluation began
#[derive(Clone, Copy)]
pub(crate) struct MemoScope<'m> {
    memo: &'m StateMemo,
    key: &'m MemoKey,
}

impl MemoScope<'_> {
    fn lookup(self) -> Option<StateResult> {
        self.memo.lookup(self.key)
    }

    fn store(self, result: StateResult) {
        self.memo.store(self.key, result);
    }
}

impl StateMemo {
    pub(crate) fn new(vars: Vec<VarId>, shape: MemoShape) -> Self {
        Self {
            vars,
            shape,
            last: RefCell::new(None),
        }
    }

    fn lookup(&self, key: &MemoKey) -> Option<StateResult> {
        let borrow = self.last.borrow();
        let (kept, val) = borrow.as_ref()?;
        key.serves(kept).then(|| val.clone())
    }

    /// The kept value for `cx`'s state, evaluating a filter here so its walk can be kept
    pub(crate) fn get<'p>(&self, m: &Machine<'p>, op: &'p OpDef, cx: &Ctx) -> R<Memoized> {
        let Some(key) = MemoKey::capture(self, cx) else {
            return Ok(Memoized::Miss(None));
        };
        let cached = self.lookup(&key);
        if let Some(StateResult::Value(v)) = cached {
            return Ok(Memoized::Hit(v));
        }
        match self.shape {
            MemoShape::Map | MemoShape::Function | MemoShape::Quantifier => {
                Ok(Memoized::Miss(Some(key)))
            }
            MemoShape::Filter => {
                let ExprKind::SetFilter(b, body) = &op.body.kind else {
                    unreachable!("the load plans a filter's memo only for a filter")
                };
                let _depth = m.enter()?;
                let base = m.eval(&b.set, &None, cx)?;
                if let Some(StateResult::Filter(xs, walk)) = cached
                    && value::can_reuse_filter(&base, &xs)
                {
                    return Ok(Memoized::Hit(Value::Lazy(LazySet::new(Lazy::Unreduced(
                        xs,
                        walk,
                        Origin::Filter(base, Listed::default()),
                    )))));
                }
                let scope = MemoScope {
                    memo: self,
                    key: &key,
                };
                let v = m.filter((b, body), base, &None, cx, Some(scope))?;
                // a lazy filter caches only its completed walk inside filter
                if !matches!(v, Value::Lazy(_)) {
                    self.put(key, &v);
                }
                Ok(Memoized::Hit(v))
            }
        }
    }

    /// Keeps `val`, evaluated in the state `key` was captured from
    pub(crate) fn put(&self, key: MemoKey, val: &Value) {
        if value::can_reuse(val) && !val.needs_fingerprint_norm() && key.unchanged() {
            *self.last.borrow_mut() = Some((key, StateResult::Value(val.clone())));
        }
    }

    fn store(&self, key: &MemoKey, result: StateResult) {
        if key.unchanged() {
            let key = MemoKey {
                vars: key.vars.clone(),
                stamp: key.stamp,
            };
            *self.last.borrow_mut() = Some((key, result));
        }
    }
}

/// How a LET's frame was entered, which decides whether TLC keeps the values of its
/// zero-argument definitions
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LetFrom {
    /// Evaluated as an expression: TLC keeps each definition's value once computed in the
    /// frame, so an effect in it (`TLCSet`, `Print`, `TLCGet`) runs once however often it is
    /// read
    Expression,
    /// Walked as part of Init or an action: TLC evaluates a definition again at each use
    Action,
    /// Walked while searching an ENABLED's witness, which TLC's `enabled` does with the
    /// definitions in its context, as an expression's; each is evaluated again at each use,
    /// as an action's
    Enabled,
}

impl LetFrom {
    /// Whether the frame keeps each definition's value once computed
    pub(crate) fn keeps_values(self) -> bool {
        match self {
            LetFrom::Expression => true,
            LetFrom::Action | LetFrom::Enabled => false,
        }
    }

    /// Whether TLC holds the frame's definitions in its `Context`: its walk of Init and of
    /// an action (`getInitStates`, `getNextStates`, `getActions`) takes a LET's body without
    /// them, which keeps `TLCEval`'s cache of a constant there
    pub(crate) fn in_tlc_context(self) -> bool {
        match self {
            LetFrom::Expression | LetFrom::Enabled => true,
            LetFrom::Action => false,
        }
    }
}

/// An operator value
#[derive(Clone)]
pub(crate) enum Closure<'p> {
    Global(OpId),
    Lambda(&'p Lambda, Env<'p>),
    /// A LET definition, with the LET's frame
    Let(&'p LetDef, Rc<Frame<'p>>),
    /// An operator constant no cfg value reaches, which fails only where it is applied
    Undefined,
}

/// The refusal of an undefined operator passed to an operator TLC computes in Java: the JVM
/// fails to cast it to a value before the method runs, applied or not
pub(crate) fn undefined_java_operand() -> Fault {
    Fault::unsupported(
        "a constant with no value passed as an operator to one TLC computes in Java, which fails on it by a Java cast",
    )
}

/// A state, or the next state being built
#[derive(Clone, Copy)]
pub(crate) enum St<'a> {
    None,
    Full(&'a [Value]),
    /// A successor being built, one slot per variable; an ENABLED's witness holds after them
    /// one slot per variable an instance's ENABLED primes apart ([`warpspec_sema::hir::FreshVar`])
    Partial(&'a [Option<Value>]),
}

/// The states an expression reads: unprimed variables from `cur`, primed ones from `next`
#[derive(Clone, Copy)]
pub(crate) struct Ctx<'a> {
    pub cur: St<'a>,
    pub next: St<'a>,
    /// Inside `e'`, where `cur` is the next state
    pub primed: bool,
    /// Inside an ENABLED's witness, where TLC evaluates under its `Enabled` control
    pub enabled: bool,
}

impl<'a> Ctx<'a> {
    pub const CONSTANT: Ctx<'static> = Ctx {
        cur: St::None,
        next: St::None,
        primed: false,
        enabled: false,
    };

    /// A successor `t` read where the enumeration holds it, alone or as the step from `s`
    pub fn succ(s: Option<&'a [Value]>, t: St<'a>) -> Self {
        Ctx {
            cur: s.map_or(t, St::Full),
            next: if s.is_some() { t } else { St::None },
            primed: false,
            enabled: false,
        }
    }

    /// The context of `e'` evaluated in this one: the next state read as the current one
    pub fn primed(&self) -> Ctx<'a> {
        Ctx {
            cur: self.next,
            next: St::None,
            primed: true,
            enabled: self.enabled,
        }
    }
}

/// Owned snapshot of [`St`] captured when constructing a lazy function or lazy filter
#[derive(Clone)]
pub(crate) enum SnapSt {
    None,
    Full(Rc<[Value]>),
    Partial(Rc<[Option<Value>]>),
}

impl SnapSt {
    fn from_st(st: St<'_>) -> Self {
        match st {
            St::None => SnapSt::None,
            St::Full(vs) => SnapSt::Full(Rc::from(vs)),
            St::Partial(vs) => SnapSt::Partial(Rc::from(vs)),
        }
    }

    fn as_st(&self) -> St<'_> {
        match self {
            SnapSt::None => St::None,
            SnapSt::Full(vs) => St::Full(vs),
            SnapSt::Partial(vs) => St::Partial(vs),
        }
    }
}

/// Owned snapshot of [`Ctx`] captured when constructing a lazy function or lazy filter
#[derive(Clone)]
pub(crate) struct SnapCtx {
    cur: SnapSt,
    next: SnapSt,
    primed: bool,
    enabled: bool,
}

impl SnapCtx {
    fn from_ctx(cx: &Ctx<'_>) -> Self {
        SnapCtx {
            cur: SnapSt::from_st(cx.cur),
            next: SnapSt::from_st(cx.next),
            primed: cx.primed,
            enabled: cx.enabled,
        }
    }

    fn as_ctx(&self) -> Ctx<'_> {
        Ctx {
            cur: self.cur.as_st(),
            next: self.next.as_st(),
            primed: self.primed,
            enabled: self.enabled,
        }
    }
}

/// One deferred `EXCEPT` update on a lazy function (`FcnLambdaValue.excepts`)
#[derive(Clone)]
pub(crate) struct LazyExcept {
    pub path: Vec<Value>,
    pub value: Value,
}

/// Matched `EXCEPT` updates at a key of a lazy function (`FcnLambdaValue.ExceptMatch`)
struct ExceptMatch {
    replacement: Option<Value>,
    suffixes: Vec<LazyExcept>,
}

/// Closure state of a lazy function (`FcnLambdaValue`) addressed by [`value::LazyFunId`]
#[derive(Clone)]
pub(crate) struct LazyFunEntry<'p> {
    pub binds: &'p [Bind],
    pub sets: Vec<Value>,
    pub body: &'p Expr,
    pub env: Env<'p>,
    pub ctx: SnapCtx,
    pub excepts: Vec<LazyExcept>,
}

/// Closure state of a lazy set filter (`SetPredValue`) addressed by [`value::LazyFilterId`]
#[derive(Clone)]
pub(crate) struct LazyFilterEntry<'p> {
    pub bind: &'p Bind,
    pub set: Value,
    pub body: &'p Expr,
    pub env: Env<'p>,
    pub ctx: SnapCtx,
}

/// How deep evaluation may recurse before the interpreter gives up
const MAX_DEPTH: u32 = 20_000;

/// The stack the interpreter's thread runs on: evaluation recurses with the spec's own
/// recursion, as TLC's does
pub(crate) const STACK: usize = 256 << 20;

/// The least stack the interpreter's thread runs on under an address-space limit
const MIN_STACK: usize = 16 << 20;

/// The stack the interpreter's thread runs on under an address-space limit of
/// `address_space` (`RLIMIT_AS`), which holds a thread's whole stack from the start: an
/// eighth of the limit, between [`MIN_STACK`] and [`STACK`], so a tight limit leaves room for
/// the values a search builds; evaluation that recurses past it gives up as unsupported
pub(crate) fn stack_for(address_space: Option<u64>) -> usize {
    match address_space {
        Some(max) => usize::try_from(max / 8).map_or(STACK, |s| s.clamp(MIN_STACK, STACK)),
        None => STACK,
    }
}

/// The stack evaluation may use of a thread's `stack` before the interpreter gives up rather
/// than overflow: a frame count alone cannot bound it, as an unoptimized build's frames are
/// many times larger
fn stack_budget(stack: usize) -> usize {
    stack / 4 * 3
}

/// Where the stack is now, as an address
fn stack_here() -> usize {
    let probe = 0u8;
    std::ptr::addr_of!(probe) as usize
}

/// A TLC register: one `TLCSet` numbers, or one it names with a string starting `s:`
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Register {
    Index(i64),
    Named(Atom),
}

impl Register {
    /// The register key `k` names, if it names one: a nonnegative integer or a string
    /// starting `s:`, which TLC keeps apart from its counters and settings
    pub(crate) fn of(k: &Value) -> Option<Self> {
        match k {
            Value::Int(i) if *i >= 0 => Some(Self::Index(*i)),
            Value::Str(s) if s.as_str().starts_with(NAMED_PREFIX) => Some(Self::Named(s.clone())),
            _ => None,
        }
    }
}

/// An access to shared state or the evaluation level in a liveness row
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Shared {
    Level,
    FileRead,
    /// A read of one register, or of every register where `None`
    Read(Option<Register>),
    Write(Register),
    /// A `TLCCache` entry found
    CacheHit(TlcCacheKey),
    /// A `TLCCache` entry filled
    CacheFill(TlcCacheKey),
}

/// What starts the name of a register TLC names rather than numbers
pub(crate) const NAMED_PREFIX: &str = "s:";

/// Cache key for `TLCExt!TLCCache` constant-level entries: `(expression, closure_val)`.
pub(crate) type TlcCacheKey = (ExprId, Value);

/// Startup's random calls in evaluation order, the one owner of how many it recorded
struct StartupDraws {
    /// `Err` with why once a call could not be recorded, after which none is
    record: Result<DrawRecorder, String>,
    /// Calls the record holds; it stays where the record stopped once recording fails
    position: EffectCount,
}

impl Default for StartupDraws {
    fn default() -> Self {
        Self {
            record: Ok(DrawRecorder::default()),
            position: EffectCount::ZERO,
        }
    }
}

impl StartupDraws {
    fn recording(&self) -> bool {
        self.record.is_ok()
    }

    fn push(&mut self, draw: Result<StartupDraw, String>) {
        match (&mut self.record, draw) {
            (Ok(draws), Ok(draw)) => {
                draws.push(draw);
                self.position = self.position.incremented();
            }
            (Ok(_), Err(why)) => self.record = Err(why),
            (Err(_), _) => {}
        }
    }
}

/// Evaluates a program's expressions
pub(crate) struct Machine<'p> {
    pub(crate) actions: std::cell::OnceCell<Vec<crate::action::split::Planned<'p>>>,
    /// The constraints startup kept, read through [`Machine::constraints`]
    pub(crate) constraints:
        std::cell::OnceCell<std::sync::Arc<crate::constraints::ActiveConstraints>>,
    pub prog: &'p Program,
    /// What Print and PrintT printed, in order, as [`crate::Report::prints`] holds it
    pub prints: RefCell<Vec<Vec<String>>>,
    /// What the machine may do outside its evaluation, fixed when it is made
    pub(crate) authority: crate::capability::Authority<'p>,
    /// TLC's registers, which TLCSet writes and TLCGet reads
    pub regs: RefCell<HashMap<Register, Value>>,
    /// The registers once Init's states were all checked: TLC computes them on its main
    /// thread, whose writes land on every worker, so a worker that took no step holds these
    pub init_regs: RefCell<Option<HashMap<Register, Value>>>,
    /// Whether the search wrote a named register other than `_POSSIBLE`'s once Init's states
    /// were checked, which lands on whichever of TLC's workers took that step
    pub(crate) named_after_init: Cell<bool>,
    /// The named registers a finalizer (ALIAS or POSTCONDITION) wrote
    pub(crate) post_named: RefCell<HashMap<Register, Value>>,
    /// The named registers a finalizer wrote on only the failing worker's copy, with which
    /// finalizer wrote each
    pub(crate) post_caller_only: RefCell<HashMap<Register, crate::execution::FinalizerRole>>,
    /// Count of writes to `regs` (`TLCSet` / `TLCGetAndSet`), for O(1) mutation detection
    pub reg_writes: Cell<u64>,
    /// Shared accesses in evaluation order within a liveness row
    pub(crate) shared_log: RefCell<Option<Vec<Shared>>>,
    /// The depth of the state being expanded, which `TLCGet("level")` reads
    pub level: Cell<u64>,
    /// Explicit level of the next state (`TLCGet("level")'`), when it differs from `level + 1`
    /// (inside `ENABLED`, where `s1` is an empty state at level 1, or inside `\cdot`)
    pub next_level: Cell<Option<u64>>,
    /// The count of distinct states kept by the active BFS checker (`theFPSet.size()`),
    /// `Some(n)` during BFS search and `None` at startup, simulation, or unreduced liveness
    pub distinct: Cell<Option<u64>>,
    /// The maximum state level kept so far by TLC's breadth-first search (`ConcurrentTLCTrace.getLevel`),
    /// which `TLCGet("diameter")` reads (1 once the model checker exists); None outside BFS
    pub diameter: Cell<Option<u64>>,
    pub(crate) walk: Cell<Option<crate::simulate::WalkContext>>,
    depth: Cell<u32>,
    /// When evaluation gives up for the caller's time limit, checked every few thousand
    /// steps, so no one enumeration or closure outlasts the limit by much
    cutoff: Cutoff,
    ticks: Cell<u32>,
    /// Whether evaluation gave up at the deadline
    expired: Cell<bool>,
    /// Where the stack was when the machine was made, which evaluation's use is measured from
    stack_base: usize,
    /// The stack evaluation may use from `stack_base`
    stack_budget: usize,
    /// What the check may hold in memory, which the search's tables and the large values
    /// evaluation builds are admitted against
    pub(crate) memory: Rc<Gate>,
    /// Whether a builtin with an effect or a varying value may run where it is evaluated
    pub effects: Cell<Effects>,
    /// The unbuilt unions with a member on both sides that constant definitions computed,
    /// by definition: TLC shares one such value and builds it in place on the first
    /// operation that needs it built, such as `Cardinality`, after which it walks no repeat
    shared_cups: RefCell<Vec<(LazySet, String)>>,
    /// The step of TLC's startup being computed ([`warpspec_sema::plan::StartupPlan`]), where a
    /// definition may make a new string, or `None` outside startup
    pub(crate) startup_at: Cell<Option<usize>>,
    environment_loaded: Cell<bool>,
    /// Tool.getActions uses TLCState.Empty before any checker owns registers
    pub(crate) splitting_actions: Cell<bool>,
    early_domains: RefCell<Vec<(OpId, Vec<Value>)>>,
    /// Whether TLC is still computing what it computes once at startup, where a file write
    /// or a process runs once, or searching, where it would run for each state
    pub(crate) stage: StageCell,
    /// A stop finishes the current enumeration before the next dequeue
    pub queue: Cell<Queue>,
    /// The model values `TLCModelValue` made, which CBOR's decoder reads back
    pub made_models: RefCell<std::collections::HashSet<String>>,
    /// The model values `TLCModelValue` made, in creation order (for TLCFP / IOSerialize)
    pub made_models_order: RefCell<Vec<String>>,
    /// `TLCExt!TLCCache` constant-level memo table keyed by `(expression, closure_val)`
    #[allow(clippy::mutable_key_type)]
    pub cache: RefCell<HashMap<TlcCacheKey, Value>>,
    /// SANY's level of each expression `TLCExt!TLCCache` caches, by its node, which is
    /// the same wherever it is evaluated, as it reads the definition it is written in as
    /// written
    pub tlc_cache_levels: RefCell<HashMap<ExprId, crate::level::Level>>,
    /// Admitted states tracked for `TLCExt!PickSuccessor` (populated only when
    /// `prog.uses_pick_successor` is true so TLC's fingerprint-set shortcut runs lazily
    /// only when `PickSuccessor` itself is evaluated, in both `Next` and `ACTION_CONSTRAINT`).
    #[allow(clippy::mutable_key_type)]
    pub seen_states: RefCell<std::collections::HashSet<Vec<Value>>>,
    /// The current behavior prefix of state records for `TLCExt!Trace` (`None` outside a state)
    pub trace_prefix: RefCell<Option<Vec<Value>>>,
    /// What the evaluation in progress is part of, which only its phase owner sets
    context: RefCell<crate::execution::Context>,
    /// Whether evaluation read a variable where it has no state since this was last cleared,
    /// which tells a formula that short-circuits before reading one from one that reads one
    pub read_stateless: Cell<bool>,
    /// The variable whose missing value in a partial successor evaluation read last
    pub unassigned: Cell<Option<VarId>>,
    /// Whether the check wrote a file or started a process, which an evaluation after it
    /// would read past
    pub changed_world: Cell<bool>,
    /// State writes wait until the checker knows whether TLC would reconstruct a trace
    pub(crate) pending_writes: RefCell<BudgetedVec<crate::java::PendingWrite>>,
    /// The base seed chosen for this run, used to derive deterministic per-state RNG streams
    /// when `Randomization` runs in `Next` (matching TLC's state-keyed trace recovery)
    run_seed: u64,
    /// The state of the generator `RandomElement` / `Randomization` draws from, seeded from
    /// `-seed` when configured or at random otherwise
    rng: Cell<u64>,
    /// Choices a second evaluation may make differently
    pub(crate) draws: Cell<Draws>,
    pub(crate) enumerable: Cell<warpspec_sema::jvm::EnumerableRandom>,
    pub(crate) calls: crate::diagnostic::CallStack,
    pub(crate) init_diagnostic: RefCell<Option<crate::check::InitDiagnostic>>,
    pub(crate) init_end: Cell<Option<usize>>,
    pub(crate) messages: RefCell<crate::check::CheckMessages>,
    pub(crate) liveness_prints: RefCell<Vec<Vec<String>>>,
    startup_draws: RefCell<StartupDraws>,
    /// Nesting depth of active lazy `App` / `DOMAIN` evaluations
    lazy_depth: Cell<u32>,
    /// The definition being computed as TLC computes it at startup, if any ([`Machine::fold`])
    folding: Cell<Option<Folding>>,
    /// TLC carries KeepLazy into expressions nested in the target of an application
    keep_lazy: Cell<bool>,
    /// Whether the function target of an application in an action is being evaluated, in which
    /// a function TLC leaves unbuilt has to stay so ([`unbuilt`])
    unbuilt: Cell<bool>,
    /// Whether the entries of each function target an action applied may fork
    forking: RefCell<HashMap<warpspec_sema::hir::ExprId, bool>>,
    /// `LET` frames whose memos cached a strict-descendant `Cached::Lambda` during the current
    /// lazy evaluation; drained when `lazy_depth` unwinds to 0 to break indirect `Rc` cycles
    cyclic_frames: RefCell<Vec<Weak<Frame<'p>>>>,
    /// Arena of lazy functions (`FcnLambdaValue`) referenced by [`value::LazyFunId`]
    pub(crate) lazy_funs: RefCell<Closures<value::PendingFunction<LazyFunEntry<'p>>>>,
    /// Arena of lazy set filters (`SetPredValue`) referenced by [`value::LazyFilterId`]
    pub(crate) lazy_filters: RefCell<Closures<LazyFilterEntry<'p>>>,
}

/// Choices that can make a second run differ from the first
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Draws {
    /// No independent choices
    #[default]
    None,
    /// An unspecified fingerprint polynomial or a draw during the search
    Other,
    /// At least one random value from startup, which a fresh evaluator cannot recover
    Startup,
}

#[derive(Clone, Copy, Debug)]
struct StartupEnd {
    prints: usize,
    interned: usize,
}

/// The current stage and the inputs available at the end of startup
/// Only [`Machine::enter_stage`] moves it, so wherever startup ends the boundary is kept
#[derive(Debug, Default)]
pub(crate) struct StageCell {
    now: Cell<Stage>,
    startup_end: Cell<Option<StartupEnd>>,
}

impl StageCell {
    pub(crate) fn get(&self) -> Stage {
        self.now.get()
    }
}

/// Whether the BFS checker can accept another dequeue
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Queue {
    Absent,
    Running,
    Finished,
}

/// What TLC is computing
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Stage {
    /// Sequential BFS enumeration including inline state checks, outside replay
    Ordered,
    /// The constant definitions, constant checks and ASSUMEs, each evaluated once
    #[default]
    Startup,
    /// Computing initial states from Init
    Init,
    /// Exploring successor states from Next
    Search,
}

/// What the definition a fold computes reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Folding {
    /// No state, so an error in it is the same at every use
    Constant,
    /// The state, of which startup has none, so each use may do what the fold cannot
    ReadsState,
}

/// Whether a builtin with an effect or a varying value (`Print`, `PrintT`, `TLCSet`,
/// `TLCGet`, `RandomElement`, `JavaTime`) may run
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effects {
    /// It runs, as TLC runs it there
    Run,
    /// Evaluation TLC defers that the interpreter does in full, so the effect would run at
    /// another time or for values TLC never evaluates
    Deferred(Deferral),
}

/// What TLC evaluates later than the interpreter does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deferral {
    /// Checking a compiled witness before accepting its result
    Verification,
    /// The entries of a function built in full, which TLC builds lazily and evaluates only at
    /// the entries it applies, or once it must list them
    FunctionEntries,
    /// The predicate of a filter TLC keeps lazy (`{x \in S : P}` over a set it does not
    /// list), which TLC tests only on the members a later walk or membership test reaches,
    /// in that walk's order
    FilterPredicate,
    /// A liveness atom or a constant part of a temporal formula, which TLC evaluates as it
    /// builds the behavior graph and its tableau, at times the interpreter does not follow
    Liveness,
    /// The search over every state that checks the temporal PROPERTIES under a SYMMETRY once
    /// the search by orbits is done, which TLC never makes
    Unreduced,
}

impl Deferral {
    /// Where the effect stands, for the refusal
    pub fn site(self) -> &'static str {
        match self {
            Deferral::FunctionEntries => {
                "the entries of a function built in full, which TLC evaluates only at the entries it applies"
            }
            Deferral::FilterPredicate => {
                "the predicate of a filter TLC keeps lazy, which TLC tests only on the members a later use reaches"
            }
            Deferral::Liveness => {
                "a liveness atom or temporal formula, which TLC evaluates as it builds the behavior graph"
            }
            Deferral::Verification => "compiled witness verification",
            Deferral::Unreduced => {
                "the search over every state that checks the temporal PROPERTIES under a SYMMETRY, which TLC never makes"
            }
        }
    }
}

/// How many evaluation steps pass between looks at the clock
pub(crate) use crate::value::TICKS_PER_CLOCK;

/// How many evaluation steps pass between readings of the memory the process holds, which
/// bound what many small values built between two readings can hold
pub(crate) use crate::value::TICKS_PER_MEMORY;

/// Looks a slot up: its binding and the frame holding it
pub(crate) fn lookup<'e, 'p>(
    env: &'e Env<'p>,
    s: LocalSlot,
) -> (&'e Binding<'p>, &'e Rc<Frame<'p>>) {
    let mut f = env.as_ref().expect("a compiled slot is in scope");
    for _ in 0..s.depth {
        f = f.next.as_ref().expect("a compiled slot is in scope");
    }
    (&f.slots[s.idx as usize], f)
}

pub(crate) fn push<'p>(env: &Env<'p>, slots: Vec<Binding<'p>>) -> Env<'p> {
    Some(Rc::new(Frame::new(slots, env.clone())))
}

impl<'p> Machine<'p> {
    /// Moves evaluation to `stage`. The first move out of startup marks how many prints
    /// startup made, which TLC prints whatever the check that follows gives
    pub(crate) fn enter_stage(&self, stage: Stage) {
        let cell = &self.stage;
        if cell.now.get() == Stage::Startup
            && stage != Stage::Startup
            && cell.startup_end.get().is_none()
        {
            cell.startup_end.set(Some(StartupEnd {
                prints: self.prints.borrow().len(),
                interned: self.prog.interner.ranked(),
            }));
        }
        cell.now.set(stage);
    }

    /// How many of the prints made so far startup made: all of them while evaluation has
    /// not left it
    pub(crate) fn startup_prints(&self) -> usize {
        let made = self.prints.borrow().len();
        self.stage
            .startup_end
            .get()
            .map_or(made, |end| end.prints.min(made))
    }
}

impl<'p> Machine<'p> {
    /// Whether the caller can discard this run
    pub(crate) fn cancellable(&self) -> bool {
        self.cutoff.cancel.is_some()
    }

    /// The machine on a thread whose stack is `stack` bytes deep, giving up once `cutoff`
    /// passes and short of the memory `memory` lets the check hold
    pub(crate) fn with_limits(
        prog: &'p Program,
        authority: crate::capability::Authority<'p>,
        cutoff: Cutoff,
        memory: MemoryLimit,
        stack: usize,
    ) -> Self {
        let run_seed = prog.simulation_seed.or(prog.seed).unwrap_or_else(|| {
            use std::hash::{BuildHasher, Hasher};
            std::collections::hash_map::RandomState::new()
                .build_hasher()
                .finish()
        });
        Machine {
            actions: Default::default(),
            constraints: Default::default(),
            prog,
            prints: RefCell::new(Vec::new()),
            authority,
            regs: RefCell::new(HashMap::new()),
            init_regs: RefCell::new(None),
            named_after_init: Cell::new(false),
            post_named: RefCell::new(HashMap::new()),
            post_caller_only: RefCell::new(HashMap::new()),
            reg_writes: Cell::new(0),
            shared_log: RefCell::new(None),
            level: Cell::new(0),
            next_level: Cell::new(None),
            distinct: Cell::new(None),
            diameter: Cell::new(None),
            walk: Cell::new(None),
            depth: Cell::new(0),
            cutoff,
            ticks: Cell::new(0),
            expired: Cell::new(false),
            stack_base: stack_here(),
            stack_budget: stack_budget(stack),
            memory: Rc::new(Gate::new(memory)),
            effects: Cell::new(Effects::Run),
            shared_cups: RefCell::default(),
            startup_at: Cell::new(None),
            environment_loaded: Cell::new(false),
            splitting_actions: Cell::new(false),
            early_domains: RefCell::default(),
            stage: StageCell::default(),
            queue: Cell::new(Queue::Absent),
            made_models: RefCell::new(std::collections::HashSet::new()),
            made_models_order: RefCell::new(Vec::new()),
            cache: RefCell::new(HashMap::new()),
            tlc_cache_levels: RefCell::new(HashMap::new()),
            seen_states: RefCell::new(std::collections::HashSet::new()),
            trace_prefix: RefCell::new(None),
            context: RefCell::new(crate::execution::Context::Running),
            read_stateless: Cell::new(false),
            unassigned: Cell::new(None),
            changed_world: Cell::new(false),
            pending_writes: RefCell::new(BudgetedVec::new()),
            run_seed,
            rng: Cell::new(run_seed),
            draws: Cell::new(Draws::None),
            enumerable: Cell::new(warpspec_sema::jvm::EnumerableRandom::new(run_seed)),
            calls: Default::default(),
            init_diagnostic: RefCell::default(),
            init_end: Cell::default(),
            messages: RefCell::default(),
            liveness_prints: RefCell::default(),
            startup_draws: RefCell::default(),
            lazy_depth: Cell::new(0),
            folding: Cell::new(None),
            keep_lazy: Cell::new(false),
            unbuilt: Cell::new(false),
            forking: RefCell::default(),
            cyclic_frames: RefCell::new(Vec::new()),
            lazy_funs: RefCell::default(),
            lazy_filters: RefCell::default(),
        }
    }

    /// Level of the next state (`s1`), defaulting to `level + 1` unless overridden by
    /// `ENABLED` or action composition (`\cdot`)
    pub(crate) fn next_state_level(&self) -> u64 {
        self.next_level
            .get()
            .unwrap_or_else(|| self.level.get() + 1)
    }

    /// Runs `f` with `(level, next_level)` temporarily set to `(cur, next)` and restores both
    pub(crate) fn with_levels<T>(&self, cur: u64, next: Option<u64>, f: impl FnOnce() -> T) -> T {
        let prev_cur = self.level.replace(cur);
        let prev_next = self.next_level.replace(next);
        let r = f();
        self.level.set(prev_cur);
        self.next_level.set(prev_next);
        r
    }

    /// Reseeds `rng` deterministically from this run's base seed and `state`'s hash, so
    /// re-expanding the same state during trace recovery yields the exact same random draws
    pub(crate) fn seed_state_rng(&self, state: &[Value]) {
        let h = Value::seq_hash(state.iter());
        let mut z = self.run_seed ^ h.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        self.rng.set(z ^ (z >> 31));
    }

    pub(crate) fn rng_state(&self) -> u64 {
        self.rng.get()
    }

    pub(crate) fn set_rng_state(&self, state: u64) {
        self.rng.set(state);
    }

    /// Records `access` where a liveness row is recording
    pub(crate) fn log_shared(&self, access: impl FnOnce() -> Shared) {
        if let Some(log) = self.shared_log.borrow_mut().as_mut() {
            log.push(access());
        }
    }

    pub(crate) fn record_draw(&self, call: DrawCall<&Value>, value: Value) -> R<Value> {
        use warpspec_abi::effect_gate::{EffectEvent, Observation};
        // a recording failure belongs to replay, never to the spec's ASSUME
        let draw = (self.stage.get() == Stage::Startup && self.startup_draws.borrow().recording())
            .then(|| {
                call.try_map(|v| Input::new(v, self.budget()))
                    .and_then(|call| {
                        value::check_replay_text(&value)?;
                        value
                            .to_tla_string(self.budget())
                            .map(|result| StartupDraw { call, result })
                    })
                    .map_err(|e| format!("cannot record startup draw {}: {e}", call.name()))
            });
        let observation = match draw {
            Some(Ok(_)) => Observation::RecordedDraw,
            Some(Err(_)) | None => Observation::Nondeterministic,
        };
        // a refused draw returns no value, so the record never holds it
        self.observe(EffectEvent::Observe(observation))?;
        if let Some(draw) = draw {
            self.startup_draws.borrow_mut().push(draw);
        }
        Ok(value)
    }

    /// Startup's recorded draws: the calls a replay checks by position, including seeded
    /// ones that do not make the run random
    pub(crate) fn draw_position(&self) -> EffectCount {
        self.startup_draws.borrow().position
    }

    pub(crate) fn take_replay_inputs(&self) -> Result<crate::ReplayInputs, String> {
        let draws = self.startup_draws.take().record?.finish();
        for (key, v) in self.regs.borrow().iter() {
            if matches!(key, Register::Index(_)) {
                value::check_replay_text(v).map_err(|e| e.to_string())?;
            }
        }
        let interner = &self.prog.interner;
        let end = self
            .stage
            .startup_end
            .get()
            .map_or_else(|| interner.ranked(), |end| end.interned);
        let names = interner.names_in(self.prog.interned_at_load..end.min(interner.known_prefix()));
        Ok(crate::ReplayInputs { draws, names })
    }

    /// A later search choice must not hide an earlier startup draw
    pub(crate) fn record_choice(&self, choice: Draws) {
        self.draws.set(self.draws.get().max(choice));
    }

    /// Next raw 64-bit pseudo-random word from `rng`, recording unseeded draws
    pub(crate) fn draw_u64(&self) -> u64 {
        if self.prog.seed.is_none() {
            self.record_choice(match self.stage.get() {
                Stage::Startup => Draws::Startup,
                Stage::Init | Stage::Ordered | Stage::Search => Draws::Other,
            });
        }
        // SplitMix64, as simulation draws
        let s = self.rng.get().wrapping_add(0x9e37_79b9_7f4a_7c15);
        self.rng.set(s);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number drawn uniformly below `n`, which is not zero, from `rng`
    pub(crate) fn draw_below(&self, n: u64) -> u64 {
        let threshold = n.wrapping_neg() % n;
        loop {
            let r = self.draw_u64();
            if r >= threshold {
                return r % n;
            }
        }
    }

    /// A 128-bit number drawn uniformly below `n`, which is not zero, from `rng`
    pub(crate) fn draw_below_u128(&self, n: u128) -> u128 {
        if n <= u128::from(u64::MAX) {
            return u128::from(self.draw_below(n as u64));
        }
        // Unbiased rejection sampling over 128 bits.
        let threshold = n.wrapping_neg() % n;
        loop {
            let hi = u128::from(self.draw_u64());
            let lo = u128::from(self.draw_u64());
            let r = (hi << 64) | lo;
            if r >= threshold {
                return r % n;
            }
        }
    }

    /// A uniform double in `[0.0, 1.0)` drawn from `rng`
    pub(crate) fn draw_f64(&self) -> f64 {
        ((self.draw_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    /// The 0-based index of model value `name` in TLC's model value table
    pub(crate) fn model_index(&self, name: &str) -> usize {
        if let Some(pos) = self.prog.model_order.iter().position(|m| m == name) {
            return pos;
        }
        let made = self.made_models_order.borrow();
        if let Some(pos) = made.iter().position(|m| m == name) {
            return self.prog.model_order.len() + pos;
        }
        drop(made);
        let mut made = self.made_models_order.borrow_mut();
        let idx = self.prog.model_order.len() + made.len();
        made.push(name.to_string());
        idx
    }

    /// All known model value names in 0-based TLC model index order
    pub(crate) fn all_models(&self) -> Vec<String> {
        let mut all = self.prog.model_order.clone();
        all.extend(self.made_models_order.borrow().iter().cloned());
        all
    }

    /// Builds a state record `[v1 |-> s[0], ...]` for `TLCExt!Trace`, unnormalized in the
    /// variables' order as TLC's `RecordValue(TLCState)` builds it
    pub(crate) fn state_record(&self, vals: &[Value]) -> R<Value> {
        crate::render::check_width(self.prog, vals.len())?;
        let i = &self.prog.interner;
        let fields: Vec<(Atom, Value)> = self
            .prog
            .hir
            .vars
            .iter()
            .zip(vals)
            .map(|(name, v)| (i.atom(name), v.clone()))
            .collect();
        if fields.is_empty() {
            return Ok(Value::empty_seq());
        }
        Value::insertion_record(fields, self.budget())
    }

    /// Time, set-size and memory limits for this machine, with its lazy-value evaluator attached
    pub(crate) fn budget(&self) -> value::Budget<'_> {
        value::Budget::new(
            self.prog.integers,
            &self.cutoff,
            &self.ticks,
            &self.expired,
            self.prog.max_set_size,
            &self.memory,
        )
        .with_eval(self)
    }

    /// Estimates heap bytes directly owned by a captured state snapshot
    fn snap_bytes(st: &SnapSt) -> u64 {
        match st {
            SnapSt::None => 0,
            SnapSt::Full(vs) => (vs.len() * std::mem::size_of::<Value>()) as u64,
            SnapSt::Partial(vs) => (vs.len() * std::mem::size_of::<Option<Value>>()) as u64,
        }
    }

    /// Stores a lazy function closure in the arena and returns its opaque value handle
    fn alloc_lazy_fun(&self, pending: value::PendingFunction<LazyFunEntry<'p>>) -> R<Value> {
        let entry = pending.entry();
        let extra = Self::snap_bytes(&entry.ctx.cur)
            .saturating_add(Self::snap_bytes(&entry.ctx.next))
            .saturating_add((entry.sets.len() * std::mem::size_of::<Value>()) as u64)
            .saturating_add((entry.excepts.len() * std::mem::size_of::<LazyExcept>()) as u64);
        if extra > 0 {
            self.memory
                .admit_value_growth(extra, || "lazy function closure".to_string())?;
        }
        let id = self
            .lazy_funs
            .borrow_mut()
            .insert(pending, value::LazyFunId, &self.memory)?;
        Ok(Value::LazyFun(id))
    }

    /// Stores a lazy filter closure in the arena and returns its opaque lazy set value
    fn alloc_lazy_filter(&self, entry: LazyFilterEntry<'p>) -> R<Value> {
        let extra =
            Self::snap_bytes(&entry.ctx.cur).saturating_add(Self::snap_bytes(&entry.ctx.next));
        if extra > 0 {
            self.memory
                .admit_value_growth(extra, || "lazy filter closure".to_string())?;
        }
        let id = self
            .lazy_filters
            .borrow_mut()
            .insert(entry, value::LazyFilterId, &self.memory)?;
        Ok(Value::Lazy(LazySet::new(Lazy::Filter(id))))
    }

    /// Whether evaluation gave up at the deadline, rather than for what the spec needs
    pub fn expired(&self) -> bool {
        self.expired.get()
    }

    /// The current deadline, if any (forwarded to parallel BFS workers)
    pub(crate) fn deadline(&self) -> Option<std::time::Instant> {
        self.cutoff.deadline.get()
    }

    /// Runs `f` with no time limit, which holds again once it returns; cancellation still holds
    pub(crate) fn untimed<T>(&self, f: impl FnOnce() -> T) -> T {
        let deadline = self.cutoff.deadline.take();
        let r = f();
        self.cutoff.deadline.set(deadline);
        r
    }

    /// Whether the deadline has passed, noting that evaluation gives up
    pub fn past_deadline(&self) -> bool {
        if self.cutoff.passed() {
            self.expired.set(true);
        }
        self.expired.get()
    }

    pub(crate) fn enter(&self) -> R<DepthGuard<'_>> {
        let t = self.ticks.get().wrapping_add(1);
        self.ticks.set(t);
        if t.is_multiple_of(TICKS_PER_CLOCK) {
            if self.past_deadline() {
                return Err(Fault::unsupported("evaluation passed the time limit"));
            }
            if t.is_multiple_of(TICKS_PER_MEMORY) {
                self.memory.admit(0, || "a state being evaluated".into())?;
            }
        }
        let d = self.depth.get() + 1;
        if d > MAX_DEPTH || self.stack_base.abs_diff(stack_here()) > self.stack_budget {
            return Err(Fault::unsupported(
                "evaluation recursed deeper than the interpreter allows",
            ));
        }
        self.depth.set(d);
        Ok(DepthGuard(&self.depth))
    }

    /// Variable `v` in `st`: TLC names an unassigned one without its prime, as it reads the
    /// variable inside the prime
    pub fn var(&self, st: St<'_>, v: VarId) -> R<Value> {
        let i = v.index();
        let name = || &self.prog.hir.vars[i];
        match st {
            St::Full(s) => Ok(s[i].clone()),
            St::Partial(s) => s[i].clone().ok_or_else(|| {
                self.unassigned.set(Some(v));
                Fault::undefined(format!(
                    "In evaluation, the identifier {} is either undefined or not an operator",
                    name()
                ))
            }),
            St::None => {
                self.read_stateless.set(true);
                Err(Fault::undefined(format!(
                    "In evaluation, the identifier {} is either undefined or not an operator",
                    name()
                )))
            }
        }
    }

    pub fn bool(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<bool> {
        // `Tool` tests a condition is a Boolean itself, whatever value it reads
        self.eval(e, env, cx)?
            .as_bool()
            .inspect_err(|f| self.raised_here(f))
    }

    /// The value of `e`
    pub fn eval(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        // Tool.eval passes the target's control to every operand, including Java
        // arguments. Only the target of an application adds KeepLazy
        let result = self.frame(e, || {
            if self.keep_lazy.get() {
                self.eval_component(e, env, cx)
            } else {
                let _g = self.enter()?;
                self.eval_node(e, env, cx)
            }
        });
        self.prog
            .interner
            .check_order()
            .map_err(Fault::unsupported)?;
        result
    }

    fn located_error(&self, e: &Expr, mut reason: String) -> String {
        if let Some(at) = self.prog.locations.get(&e.id()) {
            reason.push('\n');
            reason.push_str(&at.location());
        }
        reason
    }

    fn eval_node(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if let Some(entry) = self.recursive_entry(e, env, cx)? {
            return self.eval(entry.body, &entry.env, entry.state.context(cx));
        }
        match &e.kind {
            ExprKind::Lit(l) => Ok(self.prog.literal(l)),
            ExprKind::Const(c) => Ok(self.prog.constant(*c).clone()),
            ExprKind::EvalError(m) => Err(self.eval_error(m, e)),
            ExprKind::Unsupported(m) => Err(Fault::unsupported(m.to_string())),
            ExprKind::Local(s) => self.local(*s, env, cx),
            ExprKind::Var(i) | ExprKind::Primed(i) => {
                let primed = matches!(e.kind, ExprKind::Primed(_));
                let state = if primed { cx.next } else { cx.cur };
                self.var(state, *i).map_err(|mut fault| {
                    // TLC reads `x` inside the prime of `x'`, and names that `x`
                    let at = match primed {
                        true => self.prog.locations.primed(&e.id()),
                        false => self.prog.locations.get(&e.id()),
                    };
                    if let Fault::Undefined(reason) = &mut fault
                        && let Some(at) = at
                    {
                        reason.push_str(".\n");
                        reason.push_str(&at.location());
                    }
                    fault
                })
            }
            ExprKind::Fresh(v) => match cx.cur {
                // an ENABLED's witness, which holds the variables it primes apart after the
                // state's own
                St::Partial(w) if (v.slot as usize) < w.len() => {
                    w[v.slot as usize].clone().ok_or_else(|| {
                        Fault::undefined(format!(
                            "In evaluation, the identifier {}' is either undefined or not an operator",
                            self.prog.fresh_name(v.slot)
                        ))
                    })
                }
                _ => self.eval(&v.sub, env, cx),
            },
            ExprKind::Prime(x) => {
                if cx.primed {
                    return Err(Fault::unsupported("a primed expression inside a prime"));
                }
                let pcx = cx.primed();
                self.eval(x, env, &pcx)
            }
            ExprKind::Call(id, _) if self.computes_body(e) => {
                self.eval(&self.prog.hir.ops[*id].body, &None, cx)
            }
            ExprKind::Call(id, args) => self.call_global(*id, args, env, cx),
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(c) => {
                        let c = c.clone();
                        self.call_closure(&c, e, args, env, cx)
                    }
                    Binding::Let(d, ..) => {
                        let c = Closure::Let(d, frame.clone());
                        self.call_closure(&c, e, args, env, cx)
                    }
                    Binding::Val(v) if args.is_empty() => Ok(v.clone()),
                    _ => Err(Fault::unsupported("applying a value as an operator")),
                }
            }
            ExprKind::Lambda(_) | ExprKind::OpRef(_) => {
                Err(Fault::unsupported("an operator used as a value"))
            }
            // Tool.setSource applies even when the operation returns an
            // operand, as with an empty union or a function's sole domain
            ExprKind::Builtin(bi @ (BuiltinId::Union | BuiltinId::Intersect | BuiltinId::SetMinus | BuiltinId::BigUnion | BuiltinId::Domain | BuiltinId::Subset), args) => {
                self.builtin(*bi, args, env, cx).map(Value::at_source)
            }
            ExprKind::Builtin(bi, args) => self.builtin(*bi, args, env, cx),
            ExprKind::And(xs) => {
                for x in xs {
                    if !self.bool(x, env, cx)? {
                        return Ok(Value::FALSE);
                    }
                }
                Ok(Value::TRUE)
            }
            ExprKind::Or(xs) => {
                for x in xs {
                    if self.bool(x, env, cx)? {
                        return Ok(Value::TRUE);
                    }
                }
                Ok(Value::FALSE)
            }
            ExprKind::Label(x) => self.eval(x, env, cx),
            ExprKind::Not(x) => Ok(Value::Bool(!self.bool(x, env, cx)?)),
            ExprKind::Implies(a, b) => Ok(Value::Bool(
                !self.bool(a, env, cx)? || self.bool(b, env, cx)?,
            )),
            ExprKind::Equiv(a, b) => {
                // TLC evaluates both sides before it checks either is a Boolean
                let (x, y) = (self.eval(a, env, cx)?, self.eval(b, env, cx)?);
                match (x, y) {
                    (Value::Bool(x), Value::Bool(y)) => Ok(Value::Bool(x == y)),
                    _ => Err(self.evaluator_fault(
                        "Attempted to evaluate an expression of form P <=> Q when P or Q was not a boolean.".into(),
                    )),
                }
            }
            ExprKind::Eq(a, b) => {
                let x = self.eval(a, env, cx)?;
                let y = self.eval(b, env, cx)?;
                // TLC compares through the left value, `x.equals(y)`
                let eq = value::eq(&x, &y, self.budget()).inspect_err(|f| self.raised_on_with(&x, &[&y], f))?;
                Ok(Value::Bool(eq))
            }
            ExprKind::Neq(a, b) => {
                let x = self.eval(a, env, cx)?;
                let y = self.eval(b, env, cx)?;
                let eq = value::eq(&x, &y, self.budget()).inspect_err(|f| self.raised_on_with(&x, &[&y], f))?;
                Ok(Value::Bool(!eq))
            }
            ExprKind::In(a, b) => {
                let x = self.eval(a, env, cx)?;
                self.member_of(&x, b, env, cx).map(Value::Bool)
            }
            ExprKind::NotIn(a, b) => {
                let x = self.eval(a, env, cx)?;
                self.member_of(&x, b, env, cx).map(|m| Value::Bool(!m))
            }
            ExprKind::If(c, a, b) => {
                if self.bool(c, env, cx)? {
                    self.eval(a, env, cx)
                } else {
                    self.eval(b, env, cx)
                }
            }
            ExprKind::Case(arms, other) => {
                for (p, x) in arms {
                    if self.bool(p, env, cx)? {
                        return self.eval(x, env, cx);
                    }
                }
                match other {
                    Some(o) => self.eval(o, env, cx),
                    None => Err(self.evaluator_fault(
                        self.located_error(e, "Attempted to evaluate a CASE with no conditions true.".into()),
                    )),
                }
            }
            ExprKind::Let(g, body) => {
                let env = let_frame(g, env, LetFrom::Expression);
                let _lazy = self.enter_lazy();
                let res = self.eval(body, &env, cx);
                clear_frame_cyclic_lambdas(&env);
                res
            }
            ExprKind::Quant(forall, binds, body) => {
                let sets = self.bind_sets(binds, env, cx)?;
                // \A is true unless a member fails it, \E false unless one satisfies it
                let mut result = *forall;
                self.each_binding(binds, &sets, env, &mut |env| {
                    if self.bool(body, env, cx)? != *forall {
                        result = !*forall;
                        return Ok(false);
                    }
                    Ok(true)
                })?;
                Ok(Value::Bool(result))
            }
            ExprKind::Choose(b, body) => {
                let set = self.eval(&b.set, env, cx)?;
                let budget = self.budget();
                let members =
                    Members::normalized(&set, budget).inspect_err(|f| self.raised_on(&set, f))?;
                for i in 0..members.len() {
                    budget.tick()?;
                    let x = members.get(i, budget)?;
                    let env2 = push(env, destructure_slots(b, &x)?);
                    if self.bool(body, &env2, cx)? {
                        return Ok(x);
                    }
                }
                Err(self.failed_choose(e))
            }
            ExprKind::SetEnum(xs) => {
                let budget = self.budget();
                let mut vs = Vec::with_capacity(xs.len());
                for x in xs {
                    budget.tick()?;
                    vs.push(self.eval(x, env, cx)?);
                }
                // TLC's SetEnumerate allocates `new ValueVec(alen)` and never grows it
                Value::enumeration(vs, budget)
            }
            ExprKind::SetFilter(b, body) => {
                let set = self.eval(&b.set, env, cx)?;
                self.filter((b, body), set, env, cx, None)
            }
            ExprKind::SetMap(body, binds) => {
                let sets = self.bind_sets(binds, env, cx)?;
                let budget = self.budget();
                let mut out = Vec::new();
                self.each_binding(binds, &sets, env, &mut |env| {
                    budget.tick()?;
                    budget.push(&mut out, self.eval(body, env, cx)?)?;
                    // TLC's SetOfAll pushes every image into `new ValueVec()` before dedup
                    budget.check_set_size(out.len() as u64)?;
                    Ok(true)
                })?;
                Value::enumeration(out, budget)
            }
            ExprKind::FuncCons(binds, body) => {
                let sets = self.bind_sets(binds, env, cx)?;
                // TLC materializes reducible domains outside KeepLazy. Intervals also
                // guarantee the same entry order, independently of set normalization
                // eval_lazy_mode handles KeepLazy before it reaches this strict path
                // lazy_depth also tracks LET frame lifetimes, independently of KeepLazy
                if matches!(sets.as_slice(), [Value::Lazy(l)] if matches!(&**l, Lazy::Interval(..)))
                {
                    return self.build_func_cons_eager(binds, &sets, body, env, cx, FunctionBuild::Construct(self.effects.get()));
                }
                self.build_func_cons(binds, &sets, body, env, cx)
            }
            ExprKind::FuncSet(d, r) => {
                let d = self.eval(d, env, cx)?;
                let r = self.eval(r, env, cx)?;
                // TLC checks that domain and range are sets only when an operation inspects them
                Ok(Value::Lazy(LazySet::new(Lazy::FunSet(d, r))))
            }
            ExprKind::Record(fs) => {
                let fs = fs
                    .iter()
                    .map(|(a, x)| Ok((self.prog.atom(*a).clone(), self.eval(x, env, cx)?)))
                    .collect::<R<Vec<_>>>()?;
                Value::written_record(fs, self.budget())
            }
            ExprKind::RecordSet(fs) => {
                // keep written field order and defer set checks, as TLC's SetOfRcdsValue does
                let fs = fs
                    .iter()
                    .map(|(a, x)| Ok((self.prog.atom(*a).clone(), self.eval(x, env, cx)?)))
                    .collect::<R<Vec<_>>>()?;
                Ok(Value::Lazy(LazySet::new(Lazy::RecSet(fs))))
            }
            ExprKind::Except(f, ups) => self.eval_except(f, ups, env, cx),
            ExprKind::App(f, args) => {
                let _lazy = self.enter_lazy();
                let target = self.eval_target(f, env, cx)?;
                match self.apply_callable(target, args, env, cx, None)? {
                    Callable::Val(v, _) => Ok(v),
                    Callable::Lambda { .. } => unreachable!("result mode is None"),
                }
            }
            ExprKind::Field(r, a) => {
                let a = self.prog.atom(*a);
                if let Some(key) = self.direct_tlc_get_key(r, env) {
                    let direct = match key {
                        "config" => Some(self.config_field(a.as_str())),
                        "stats" if self.context().finalizer_slots().is_some() => {
                            Some(self.stats_field(a.as_str()))
                        }
                        "spec" => Some(self.spec_field(a.as_str())),
                        _ => None,
                    };
                    if let Some(res) = direct {
                        if let Effects::Deferred(at) = self.effects.get() {
                            return Err(Fault::unsupported(format!("TlcGet in {}", at.site())));
                        }
                        return res;
                    }
                }
                let rv = match &r.kind {
                    // one field of a record the Java builds, whose order it then never shows
                    ExprKind::Builtin(BuiltinId::Java(op), args)
                        if op.gives_result_record()
                            && matches!(a.as_str(), "exitValue" | "stdout" | "stderr") =>
                    {
                        self.java_gated(*op, args, env, cx, crate::java::Taken::OneField)?
                    }
                    _ => self.eval(r, env, cx)?,
                };
                // TLC's `OPCODE_rs` calls `toRcd()`, which materializes `FcnLambdaValue` via
                // `toFcnRcd()` before field lookup
                let rv = concrete_function(&rv, self.budget())?;
                if rv.is_fcn() {
                    let field = rv.apply(&Value::Str(a.clone()), self.budget());
                    // `OPCODE_rs` selects from a tuple or record by a name, which it compares
                    // with no value of the expression's own
                    let selected = field.inspect_err(|f| {
                        if matches!(rv.runtime_class(), RuntimeClass::Tuple | RuntimeClass::Record)
                        {
                            self.raised_here(f);
                        }
                    })?;
                    match selected {
                        Some(v) => Ok(v),
                        // printing the record can fail before Tool raises the field error
                        None => Err(self.evaluator_fault_formatting(&[&rv], self.located_error(e,format!(
                            "Attempted to select nonexistent field \"{}\" from the record\n{rv}",
                            a.as_str()
                        )))),
                    }
                } else {
                    Err(self.evaluator_fault_formatting(&[&rv], format!(
                        "Attempted to access field '{}' of {} {rv}, which is not a record",
                        a.as_str(),
                        rv.describe()
                    )))
                }
            }
            ExprKind::Tuple(xs) => Value::seq(
                xs.iter()
                    .map(|x| self.eval(x, env, cx))
                    .collect::<R<Vec<_>>>()?,
                self.budget(),
            ),
            ExprKind::Product(xs) => {
                // TLC checks that each factor is a set only when an operation inspects it
                let ss = xs
                    .iter()
                    .map(|x| self.eval(x, env, cx))
                    .collect::<R<Vec<_>>>()?;
                Ok(Value::Lazy(LazySet::new(Lazy::Product(ss))))
            }
            ExprKind::Unchanged(x) => {
                if cx.primed {
                    return Err(Fault::unsupported("UNCHANGED inside a prime"));
                }
                let now = self.eval(x, env, cx)?;
                let pcx = cx.primed();
                let then = self.eval(x, env, &pcx)?;
                Ok(Value::Bool(value::eq(&now, &then, self.budget())?))
            }
            ExprKind::SquareAct(a, v) => {
                if self.bool(a, env, cx)? {
                    return Ok(Value::TRUE);
                }
                self.unchanged_value(v, env, cx).map(Value::Bool)
            }
            ExprKind::AngleAct(a, v) => {
                if !self.bool(a, env, cx)? {
                    return Ok(Value::FALSE);
                }
                self.unchanged_value(v, env, cx).map(|b| Value::Bool(!b))
            }
            ExprKind::Compose(a, b) => {
                if let Some(why) = self.prog.jvm.cdot_disabled() {
                    return Err(Fault::unsupported(format!(
                        "The current version of TLC does not support action composition ({why}). \
                         An incomplete implementation can be enabled via the tlc2.tool.impl.Tool.cdot=true java property."
                    )));
                }
                if cx.primed {
                    return Err(Fault::unsupported("\\cdot inside a prime"));
                }
                // Tool.java `eval` of `A \cdot B`: enumerate `A` into an empty intermediate state
                // `t` (at initial level 1), then test `B` from `t` (at level + 1) to `cx.next`
                let cur_lvl = self.level.get();
                let outer_next = self.next_state_level();
                let iss = self.with_levels(cur_lvl, Some(1), || {
                    crate::action::compose_states(self, a, env, cx.cur)
                })?;
                self.with_levels(cur_lvl + 1, Some(outer_next), || {
                    for t in &iss {
                        let cx2 = Ctx {
                            cur: St::Partial(t),
                            next: cx.next,
                            primed: false,
                            enabled: cx.enabled,
                        };
                        if self.bool(b, env, &cx2)? {
                            return Ok(Value::TRUE);
                        }
                    }
                    Ok(Value::FALSE)
                })
            }
            // TLC's `enabled` reads unprimed variables from its `s0`: the state, the next
            // state inside `e'` (which TLC evaluates with the next state as `s0`), an empty
            // state during constant folding (where reading any unprimed variable raises
            // TLC's undefined-identifier error and constant-only ENABLED folds cleanly), or
            // the initial state as far as Init has assigned it, where a variable not yet
            // assigned is TLC's undefined-identifier error
            ExprKind::Enabled(a) => match cx.cur {
                St::Full(_) | St::None => {
                    let base = if cx.primed {
                        self.next_state_level()
                    } else {
                        self.level.get()
                    };
                    self.with_levels(base, Some(1), || self.enabled(a, env, cx.cur))
                        .map(Value::Bool)
                }
                // a successor checked where the enumeration holds it, an ENABLED's witness or
                // the initial state being built; never a witness that holds variables an
                // instance's ENABLED primes apart past the state's own, which the action
                // would read in place of the expressions they stand for
                St::Partial(p) if p.len() == self.prog.hir.vars.len() => {
                    let base = if cx.primed {
                        self.next_state_level()
                    } else {
                        self.level.get()
                    };
                    self.with_levels(base, Some(1), || self.enabled(a, env, cx.cur))
                        .map(Value::Bool)
                }
                _ => Err(Fault::unsupported("ENABLED outside a state")),
            },
            ExprKind::Temporal(t, _) => Err(Fault::eval(temporal_formula_error(*t))),
        }
    }

    /// Whether every UNION reached through binary unions is built for this walk
    fn fresh_unions(&self, expr: &Expr, depth: usize) -> bool {
        let Some(next) = depth.checked_sub(1) else {
            return false;
        };
        match &expr.kind {
            ExprKind::Builtin(BuiltinId::BigUnion | BuiltinId::Range, _) | ExprKind::SetEnum(_) => {
                true
            }
            ExprKind::Builtin(BuiltinId::Union, args) => {
                args.iter().all(|arg| self.fresh_unions(arg, next))
            }
            ExprKind::Call(id, _) if !self.may_keep(*id) => {
                self.fresh_unions(&self.prog.hir.ops[*id].body, next)
            }
            ExprKind::If(_, yes, no) => self.fresh_unions(yes, next) && self.fresh_unions(no, next),
            ExprKind::Case(arms, other) => {
                arms.iter().all(|(_, value)| self.fresh_unions(value, next))
                    && other
                        .as_ref()
                        .is_none_or(|value| self.fresh_unions(value, next))
            }
            ExprKind::Label(inner) => self.fresh_unions(inner, next),
            _ => false,
        }
    }

    /// Assignment walks a fresh UNION before TLC can convert it to a set enumeration
    pub(crate) fn assignment_members(&self, expr: &Expr, set: &Value) -> R<Members> {
        self.walk_shared(set)?;
        Members::walk(set, self.budget(), self.fresh_unions(expr, 32))
    }

    /// `{x \in S : P}` over the set `set` that `S` evaluated to
    fn filter(
        &self,
        (b, body): (&'p Bind, &'p Expr),
        set: Value,
        env: &Env<'p>,
        cx: &Ctx,
        memo: Option<MemoScope<'_>>,
    ) -> R<Value> {
        let budget = self.budget();
        // Exact set-theoretic equivalence for filters of a powerset by a pointwise universal
        // predicate: `{E \in SUBSET S : \A e \in E : P(e)} == SUBSET {e \in S : P(e)}` when
        // `P` is pure, independent of `E`, and Boolean on every member of `S`. This preserves
        // exact membership, cardinality, and TLC's SubsetValue enumeration order without
        // walking 2^|S| subsets (e.g. SpanTreeTest5Nodes's 2^32 powerset).
        if let Some(reduced) = self.subset_forall_filter((b, body), &set, env, cx)? {
            return Ok(reduced);
        }
        // TLC lists the members of a set enumeration or interval that pass into a
        // ValueVec, which -maxSetSize bounds, and keeps a filter of any other set as
        // a lazy SetPredValue
        let reducible = value::is_reducible(&set);
        // TLC keeps a filter over any non-reducible set as a lazy `SetPredValue`; when the
        // base is infinite/unlisted, hold it as an opaque lazy filter closure without listing
        if !reducible && matches!(&set, Value::Lazy(l) if value::is_unlisted(l)) {
            return self.alloc_lazy_filter(LazyFilterEntry {
                bind: b,
                set,
                body,
                env: env.clone(),
                ctx: SnapCtx::from_ctx(cx),
            });
        }
        // the interpreter lists a filter TLC keeps lazy, and a base it cannot list
        // (SUBSET of a set whose members do not compare) TLC may never list: TLC
        // tests a member against the base and P alone, a rule the interpreter lacks.
        // A fresh `UNION` (built right here or by a non-memoized operator) has never been
        // converted in place in TLC, so TLC's `UnionValue.elements()` always walks `xs` as built.
        let fresh_union = self.fresh_unions(&b.set, 32);
        let members = match (&set, fresh_union) {
            (Value::Lazy(l), true) if let Lazy::Union(s) = &**l => {
                match Members::of_union(&set, s, budget, true) {
                    Err(Fault::Unsupported(_))
                        if !self.expired() && self.memory.stopped().is_none() =>
                    {
                        return self.alloc_lazy_filter(LazyFilterEntry {
                            bind: b,
                            set,
                            body,
                            env: env.clone(),
                            ctx: SnapCtx::from_ctx(cx),
                        });
                    }
                    r => r?,
                }
            }
            _ => match Members::of(&set, budget) {
                Err(Fault::Unsupported(why))
                    if !reducible
                        && matches!(&set, Value::Lazy(l) if matches!(&**l, Lazy::Union(_)))
                        && why.starts_with("walking ") =>
                {
                    return Err(Fault::Unsupported(why));
                }
                Err(
                    Fault::Unsupported(_)
                    | Fault::Eval(_)
                    | Fault::Method(_)
                    | Fault::Sourced(_)
                    | Fault::Undefined(_),
                ) if !reducible
                    && !self.expired()
                    && self.memory.stopped().is_none()
                    && set.is_set() =>
                {
                    return self.alloc_lazy_filter(LazyFilterEntry {
                        bind: b,
                        set,
                        body,
                        env: env.clone(),
                        ctx: SnapCtx::from_ctx(cx),
                    });
                }
                Err(
                    Fault::MaybeEval(why)
                    | Fault::Eval(why)
                    | Fault::Method(why)
                    | Fault::Sourced(why)
                    | Fault::Undefined(why)
                    | Fault::Module(why)
                    | Fault::Arithmetic(_, why)
                    | Fault::EmptySequence(why)
                    | Fault::Overflow(why)
                    | Fault::Assert(why),
                ) if !reducible && set.is_set() => {
                    return Err(Fault::unsupported(format!(
                        "a filter TLC keeps lazy over a set it lists only where it must: {why}"
                    )));
                }
                r => r?,
            },
        };
        // open the fresh domain before using a prior walk. Only immutable
        // elements and passing subsets survive across evaluations
        let powerset = match (&members, memo) {
            (Members::Subset(domain, _), Some(memo)) if domain.iter().all(value::can_reuse) => {
                Some((memo, domain))
            }
            _ => None,
        };
        if let Some((memo, domain)) = powerset
            && let Some(StateResult::Powerset {
                domain: old,
                passed,
            }) = memo.lookup()
            && domain.len() == old.len()
            && domain.iter().zip(old.iter()).all(|(a, b)| a.identical(b))
        {
            return Ok(Value::unreduced_walk(
                passed,
                members.sorted(),
                Origin::Filter(set, Listed::default()),
            ));
        }
        let mut out = Vec::new();
        // an outer label or build keeps its own, stricter mode
        let was = self.effects.get();
        if !reducible && was == Effects::Run {
            self.effects
                .set(Effects::Deferred(Deferral::FilterPredicate));
        }
        let walked = self.filter_members((b, body), &members, reducible, env, cx, &mut out);
        self.effects.set(was);
        match walked {
            Ok(_) => {}
            // a predicate that reads the state fails on whichever member a later operation of
            // the fold asks about, so the filter keeps it rather than the failure alone
            Err(f)
                if !reducible
                    && self.folding.get() == Some(Folding::ReadsState)
                    && f.is_tlc_error() =>
            {
                return self.alloc_lazy_filter(LazyFilterEntry {
                    bind: b,
                    set,
                    body,
                    env: env.clone(),
                    ctx: SnapCtx::from_ctx(cx),
                });
            }
            Err(f) if !reducible => match TlcError::of(&f) {
                Some(err) => {
                    return Ok(Value::Lazy(LazySet::new(Lazy::FailedFilter(
                        set,
                        budget.items(out)?,
                        err,
                    ))));
                }
                None => return Err(f),
            },
            Err(f) => return Err(f),
        }
        if reducible {
            return members.subset(out, budget);
        }
        let result = members.unreduced(out, Origin::Filter(set, Listed::default()), budget)?;
        if let Some(memo) = memo
            && let Value::Lazy(l) = &result
            && let Lazy::Unreduced(xs, walk, Origin::Filter(base, _)) = &**l
        {
            if let Some((_, domain)) = powerset {
                if xs.iter().all(value::can_reuse) {
                    memo.store(StateResult::Powerset {
                        domain: domain.clone(),
                        passed: xs.clone(),
                    });
                }
            } else if value::can_reuse_filter(base, xs) {
                memo.store(StateResult::Filter(xs.clone(), *walk));
            }
        }
        Ok(result)
    }

    /// Reduces `{E \in SUBSET S : \A e \in E : P(e)}` (and pure conjunctions of such
    /// universal quantifiers over `E`) to `SUBSET {e \in S : P(e)}` when `P` is pure,
    /// independent of `E`, and evaluates to a Boolean on every member of `S`. Returns `None`
    /// to fall back to general filtering whenever any precondition does not hold.
    fn subset_forall_filter(
        &self,
        (b, body): (&'p Bind, &'p Expr),
        set: &Value,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Option<Value>> {
        if b.tuple {
            return Ok(None);
        }
        let Value::Lazy(l) = set else {
            return Ok(None);
        };
        let Lazy::Subset(inner_s) = &**l else {
            return Ok(None);
        };
        let mut preds: Vec<(&'p Bind, &'p Expr)> = Vec::new();
        if !collect_subset_forall_preds(body, &mut preds) || preds.is_empty() {
            return Ok(None);
        }
        if preds
            .iter()
            .any(|(_, p)| references_slot(p, 1, 0) || expr_has_effects(p))
        {
            return Ok(None);
        }
        let budget = self.budget();
        let Ok(base_members) = Members::of(inner_s, budget) else {
            return Ok(None);
        };
        // Only run the reduction when the inner base `S` itself is small enough to scan cleanly.
        if base_members.len() > value::LIST_LIMIT as u128 {
            return Ok(None);
        }
        // Dummy frame for `E` (unreferenced by `P`), so `P`'s local slots resolve directly.
        let e_env = push(env, vec![Binding::Val(Value::FALSE)]);
        let was = self.effects.get();
        if was == Effects::Run {
            self.effects
                .set(Effects::Deferred(Deferral::FilterPredicate));
        }
        let mut good = Vec::new();
        let mut aborted = false;
        for i in 0..base_members.len() {
            budget.tick()?;
            let elem = base_members.get(i, budget)?;
            let mut keep = true;
            for &(qb, qp) in &preds {
                let Ok(slots) = bind_slots(qb, &elem) else {
                    aborted = true;
                    break;
                };
                let qenv = push(&e_env, slots);
                match self.eval(qp, &qenv, cx) {
                    Ok(Value::Bool(true)) => {}
                    Ok(Value::Bool(false)) => {
                        keep = false;
                        break;
                    }
                    // If `P` fails or is non-Boolean on any `e \in S`, fall back so we never
                    // raise an error on an element TLC's enumeration order would not reach.
                    Ok(_)
                    | Err(
                        Fault::Eval(_)
                        | Fault::Method(_)
                        | Fault::Sourced(_)
                        | Fault::Undefined(_)
                        | Fault::Module(_)
                        | Fault::Arithmetic(_, _)
                        | Fault::EmptySequence(_)
                        | Fault::Overflow(_)
                        | Fault::Assert(_),
                    ) => {
                        aborted = true;
                        break;
                    }
                    Err(u) => {
                        self.effects.set(was);
                        return Err(u);
                    }
                }
            }
            if aborted {
                break;
            }
            if keep {
                budget.push(&mut good, elem)?;
            }
        }
        self.effects.set(was);
        if aborted {
            return Ok(None);
        }
        let good_set = base_members.subset(good, budget)?;
        let good_items = good_set.members_for_enum(budget)?;
        if good_items.len() < 63 && (1u64 << good_items.len()) <= value::LIST_LIMIT {
            let n = 1usize << good_items.len();
            let mut out = budget.vec(n)?;
            for i in 0..n {
                budget.tick()?;
                out.push(value::subset_at(&good_items, i as u64));
            }
            return Ok(Some(Value::unreduced_walk(
                budget.items(out)?,
                true,
                Origin::Filter(set.clone(), Listed::default()),
            )));
        }
        Ok(Some(Value::Lazy(LazySet::new(Lazy::Subset(good_set)))))
    }

    /// The filter `{x \in S : P}` that `set` builds afresh at this use, written there or as
    /// the body of a definition of no arguments TLC does not keep (or has not yet listed),
    /// with the environment and context its body evaluates in
    fn fresh_filter<'e>(
        &self,
        set: &'p Expr,
        env: &'e Env<'p>,
    ) -> Option<((&'p Bind, &'p Expr), Option<&'e Env<'p>>)> {
        match &set.kind {
            ExprKind::SetFilter(b, body) => Some(((b, body), Some(env))),
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.prog.hir.ops[*id];
                let cache = self.prog.cache(*id);
                match &op.body.kind {
                    ExprKind::SetFilter(b, body)
                        if op.params.is_empty() && cache.memo.borrow().value().is_none() =>
                    {
                        Some(((b, body), None))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `x \in {y \in S : P}` for a filter built at this use. TLC keeps a filter of a set
    /// other than an enumeration or interval as a SetPredValue, whose `member` tests `x \in S`
    /// and then `P(x)` and lists nothing, so the interpreter does not list it either; an error
    /// in `P(x)` is one TLC wraps as the listing would not, which tier 0 declines
    fn filter_member(
        &self,
        x: &Value,
        (b, body): (&'p Bind, &'p Expr),
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<bool> {
        // Nested filter or lazy set operation (e.g. `{B \in Break : IsSolution(B)}`): test
        // membership in the base recursively without eagerly materializing it.
        if self.fresh_filter(&b.set, env).is_some()
            || matches!(
                &b.set.kind,
                ExprKind::Builtin(
                    BuiltinId::SetMinus | BuiltinId::Intersect | BuiltinId::BigUnion,
                    _
                )
            )
        {
            if !self
                .member_of(x, &b.set, env, cx)
                .map_err(Fault::demote_module)?
            {
                return Ok(false);
            }
            let env2 = push(env, destructure_slots(b, x)?);
            let was = self.effects.get();
            if was == Effects::Run {
                self.effects
                    .set(Effects::Deferred(Deferral::FilterPredicate));
            }
            let holds = self.bool(body, &env2, cx);
            self.effects.set(was);
            return self.lazily(holds, "{x \\in S : P}'s P");
        }
        let set = self.eval(&b.set, env, cx)?;
        if value::is_reducible(&set) {
            let built = self.filter((b, body), set, env, cx, None)?;
            return value::member(x, &built, self.budget());
        }
        let budget = self.budget();
        // TLC's lazy sets wrap an error a member test raises in a FingerprintException
        if !value::member(x, &set, budget).map_err(Fault::demote_module)? {
            return Ok(false);
        }
        let env2 = push(env, destructure_slots(b, x)?);
        let was = self.effects.get();
        if was == Effects::Run {
            self.effects
                .set(Effects::Deferred(Deferral::FilterPredicate));
        }
        let holds = self.bool(body, &env2, cx);
        self.effects.set(was);
        self.lazily(holds, "{x \\in S : P}'s P")
    }

    /// Whether `x` is a member of the set `set` evaluates to. TLC tests a set it has just
    /// enumerated, which it has not sorted, member by member in the order written, so it
    /// compares `x` with each member until one equals it and fails only on a member it
    /// reaches that it cannot compare, where sorting the set would fail before any. A set
    /// enumeration named by a LET definition is one TLC has not sorted either, and so is one
    /// named by a definition of no arguments that TLC pre-evaluates only when it can sort it
    /// (`SpecProcessor.evalConstantDefn`'s `deepNormalize`), evaluating it again at each use
    /// otherwise
    fn member_of(&self, x: &Value, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<bool> {
        if let ExprKind::Call(id, _) = &set.kind {
            self.settle(*id)?;
        }
        if let Some((filter, fenv)) = self.fresh_filter(set, env) {
            let none = None;
            return self.filter_member(x, filter, fenv.unwrap_or(&none), cx);
        }
        let budget = self.budget();
        // TLC keeps `A \ B` (when `A` is not Reducible), `A \cap B` (when neither is
        // Reducible), and `UNION S` (when `S` is not a set enumeration of set enumerations)
        // lazy, testing membership directly against their operands without materializing
        // potentially millions of elements.
        match &set.kind {
            ExprKind::Builtin(BuiltinId::SetMinus, args) if args.len() == 2 => {
                let a = self.eval(&args[0], env, cx)?;
                let b = self.eval(&args[1], env, cx)?;
                if !value::is_reducible(&a) {
                    let in_a = value::member(x, &a, budget).map_err(Fault::demote_module)?;
                    return Ok(in_a && !value::member(x, &b, budget).map_err(Fault::demote_module)?);
                }
                let s = self.builtin_set_minus_vals(a, b)?;
                return value::member(x, &s, budget);
            }
            ExprKind::Builtin(BuiltinId::Intersect, args) if args.len() == 2 => {
                let a = self.eval(&args[0], env, cx)?;
                let b = self.eval(&args[1], env, cx)?;
                if !value::is_reducible(&a) && !value::is_reducible(&b) {
                    let in_a = value::member(x, &a, budget).map_err(Fault::demote_module)?;
                    return Ok(in_a && value::member(x, &b, budget).map_err(Fault::demote_module)?);
                }
                let s = self.builtin_intersect_vals(a, b)?;
                return value::member(x, &s, budget);
            }
            ExprKind::Builtin(BuiltinId::BigUnion, args) if args.len() == 1 => {
                let s = self.eval(&args[0], env, cx)?;
                let u = self.builtin_big_union_val(s)?;
                return value::member(x, &u, budget);
            }
            _ => {}
        }
        let Some(written) = self.written_set(set, env, cx, budget) else {
            let s = self.eval(set, env, cx)?;
            return value::member(x, &s, budget).inspect_err(|f| {
                // these native operators supply values without a source in TLC's diagnostic pass
                if matches!(
                    set.kind,
                    ExprKind::Builtin(
                        BuiltinId::Range | BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings,
                        _
                    )
                ) {
                    self.raised_here_formatting(&[x], f);
                } else {
                    self.raised_on_with(&s, &[x], f);
                }
            });
        };
        let (xs, xenv, xcx, keeps) = match written {
            Written::Kept(v) => return value::member(x, &v, budget),
            Written::Members(xs, xenv, xcx, keeps) => (xs, xenv, xcx, keeps),
        };
        // an effect that ran evaluating a set TLC keeps, but which is kept here only once it
        // sorts, would run again at the next use
        let before = keeps
            .is_some()
            .then(|| (self.prints.borrow().len(), self.regs.borrow().clone()));
        let ran = |m: &Self| {
            before
                .as_ref()
                .is_some_and(|(p, r)| m.prints.borrow().len() != *p || *m.regs.borrow() != *r)
        };
        let members = xs
            .iter()
            .map(|e| self.eval(e, &xenv, &xcx))
            .collect::<R<Vec<_>>>()?;
        if let Some(keep) = keeps {
            let built = match keep {
                Keep::Global(_) => Value::set_unsized(members.clone(), budget, false),
                Keep::Let(_) => Value::enumeration(members.clone(), budget),
            };
            match built {
                Ok(v) => {
                    let sorted = matches!(keep, Keep::Global(_));
                    match keep {
                        Keep::Global(memo) => {
                            self.clear_sources(&v)?;
                            *memo.borrow_mut() = Fold::Folded(v.clone());
                        }
                        Keep::Let(memo) => memo.put(&xcx, &v),
                    }
                    if sorted {
                        return value::member(x, &v, budget);
                    }
                }
                Err(Fault::MaybeEval(why)) if ran(self) => return Err(Fault::MaybeEval(why)),
                // TLC leaves the set unsorted and tests it as written
                Err(Fault::MaybeEval(_)) => {}
                Err(f) => return Err(f),
            }
        }
        // the set was built here, which TLC's replay of Init builds with its source
        Self::scan(x, members.iter(), budget).map_err(Fault::sourced)
    }

    /// Whether `x` equals a member of `members`, compared in their order as TLC's unsorted
    /// `ValueVec.search` compares them, each member asked to equal `x`
    fn scan<'v>(
        x: &Value,
        members: impl Iterator<Item = &'v Value>,
        budget: value::Budget<'_>,
    ) -> R<bool> {
        for m in members {
            if value::eq(m, x, budget).map_err(Fault::wrapped)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `set` when it is a set enumeration TLC may hold unsorted: written there, or named by a
    /// global definition or a LET definition of no arguments whose body is one
    fn written_set<'e>(
        &'e self,
        set: &'p Expr,
        env: &'e Env<'p>,
        cx: &Ctx<'e>,
        budget: value::Budget<'_>,
    ) -> Option<Written<'p, 'e>> {
        match &set.kind {
            ExprKind::SetEnum(xs) => Some(Written::Members(xs, env.clone(), *cx, None)),
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.prog.hir.ops[*id];
                let cache = self.prog.cache(*id);
                let ExprKind::SetEnum(xs) = &op.body.kind else {
                    return None;
                };
                if !op.params.is_empty() {
                    return None;
                }
                if !self.may_keep(*id) {
                    return Some(Written::Members(xs, None, *cx, None));
                }
                if let Some(v) = cache.memo.borrow().value() {
                    return Some(Written::Kept(v.clone()));
                }
                Some(Written::Members(
                    xs,
                    None,
                    Ctx::CONSTANT,
                    Some(Keep::Global(&cache.memo)),
                ))
            }
            ExprKind::Local(s) => match lookup(env, *s) {
                // an argument TLC passes as a `LazyValue`, which keeps the set as enumerated
                (
                    Binding::Arg(
                        Expr {
                            kind: ExprKind::SetEnum(xs),
                            ..
                        },
                        aenv,
                        memo,
                    ),
                    _,
                ) => {
                    if let Some(v) = memo.get(cx, budget) {
                        return Some(Written::Kept(v));
                    }
                    Some(Written::Members(
                        xs,
                        aenv.clone(),
                        *cx,
                        Some(Keep::Let(memo)),
                    ))
                }
                (
                    Binding::Thunk(
                        Expr {
                            kind: ExprKind::SetEnum(xs),
                            ..
                        },
                        aenv,
                    ),
                    _,
                ) => Some(Written::Members(xs, aenv.clone(), *cx, None)),
                (Binding::Let(d, from, memo), frame) => {
                    self.written_let(d, *from, memo, frame, cx, budget)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// A LET definition of no arguments whose body is a set enumeration, which TLC keeps as
    /// it enumerated it
    fn written_let<'e>(
        &'e self,
        d: &'p LetDef,
        from: LetFrom,
        memo: &'e Memo<'p>,
        frame: &'e Rc<Frame<'p>>,
        cx: &Ctx<'e>,
        budget: value::Budget<'_>,
    ) -> Option<Written<'p, 'e>> {
        let ExprKind::SetEnum(xs) = &d.body.kind else {
            return None;
        };
        if !d.params.is_empty() {
            return None;
        }
        let keep = d.memo || from.keeps_values();
        if keep && let Some(v) = memo.get(cx, budget) {
            return Some(Written::Kept(v));
        }
        Some(Written::Members(
            xs,
            Some(frame.clone()),
            *cx,
            keep.then_some(Keep::Let(memo)),
        ))
    }

    /// Whether `v` is unchanged from the current state to the next
    fn unchanged_value(&self, v: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<bool> {
        let now = self.eval(v, env, cx)?;
        let pcx = cx.primed();
        let then = self.eval(v, env, &pcx)?;
        value::eq(&now, &then, self.budget())
    }

    pub(crate) fn local(&self, s: LocalSlot, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let (b, frame) = lookup(env, s);
        match b {
            Binding::Val(v) => Ok(v.clone()),
            Binding::Thunk(x, tenv) => self.eval(x, tenv, cx),
            Binding::Arg(x, tenv, memo) => {
                match memo.get_callable(cx, self.budget(), None) {
                    Some(Callable::Val(v, _)) => return Ok(v),
                    Some(Callable::Lambda {
                        binds,
                        sets,
                        body,
                        env: lenv,
                        state,
                    }) => {
                        let v =
                            self.build_func_cons(binds, &sets, body, &lenv, state.context(cx))?;
                        memo.put(cx, &v);
                        return Ok(v);
                    }
                    None => {}
                }
                let v = self.eval(x, tenv, cx)?;
                memo.put(cx, &v);
                Ok(v)
            }
            Binding::Let(d, from, memo) => {
                if !d.params.is_empty() {
                    return Err(Fault::unsupported("an operator used as a value"));
                }
                // an expression's LET keeps every value, as TLC keeps it, effects and all;
                // one an action walks keeps only a value that cannot differ between uses
                let keep = d.memo || from.keeps_values();
                if keep {
                    match memo.get_callable(cx, self.budget(), Some(frame)) {
                        Some(Callable::Val(v, _)) => return Ok(v),
                        Some(Callable::Lambda {
                            binds,
                            sets,
                            body,
                            env: lenv,
                            state,
                        }) => {
                            let v =
                                self.build_func_cons(binds, &sets, body, &lenv, state.context(cx))?;
                            memo.put(cx, &v);
                            return Ok(v);
                        }
                        None => {}
                    }
                }
                let fenv = Some(frame.clone());
                let v = self.eval(&d.body, &fenv, cx)?;
                if keep {
                    memo.put(cx, &v);
                }
                Ok(v)
            }
            Binding::Op(c) => match c {
                Closure::Global(id) if self.prog.hir.ops[*id].params.is_empty() => {
                    self.call_global(*id, &[], env, cx)
                }
                _ => Err(Fault::unsupported("an operator used as a value")),
            },
        }
    }

    /// Materializes a function constructor `[binds |-> body]` from already-evaluated bound sets
    /// `sets` in `env`, or holds it as a lazy `FcnLambdaValue` when a bound cannot be listed
    fn build_func_cons(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        body: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let reducible = sets.iter().all(value::is_reducible);
        if self.unbuilt.get() && (self.keep_lazy.get() || !reducible) {
            return self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                binds,
                sets: sets.to_vec(),
                body,
                env: env.clone(),
                ctx: SnapCtx::from_ctx(cx),
                excepts: Vec::new(),
            }));
        }
        if !reducible {
            let budget = self.budget();
            let mut keep_lazy = false;
            for s in sets {
                if !s.is_set() {
                    continue;
                }
                if matches!(s, Value::Lazy(l) if value::is_unlisted(l)) {
                    keep_lazy = true;
                    break;
                }
                if let Err(e) = Members::normalized(s, budget) {
                    if self.expired() || self.memory.stopped().is_some() {
                        return Err(e);
                    }
                    keep_lazy = true;
                    break;
                }
            }
            if keep_lazy {
                return self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                    binds,
                    sets: sets.to_vec(),
                    body,
                    env: env.clone(),
                    ctx: SnapCtx::from_ctx(cx),
                    excepts: Vec::new(),
                }));
            }
        }
        self.build_func_cons_eager(
            binds,
            sets,
            body,
            env,
            cx,
            FunctionBuild::Construct(Effects::Deferred(Deferral::FunctionEntries)),
        )
    }

    /// Eagerly materializes a function constructor `[binds |-> body]` to a canonical function value
    fn build_func_cons_eager(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        body: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        build: FunctionBuild,
    ) -> R<Value> {
        let mut kv = Vec::new();
        let single = binds.len() == 1;
        let mut keys: Vec<Value> = Vec::new();
        let eager = sets.iter().all(value::is_reducible);
        let _domain = self.early_domain(body, sets);
        let walked = self.each_binding_keys(binds, sets, env, &mut keys, &mut |env, keys| {
            let k = if single {
                keys[0].clone()
            } else {
                // one key a bound name
                Value::tuple(Items::small(keys.to_vec()))
            };
            // an outer label or build keeps its own, stricter mode
            let was = self.effects.get();
            if was == Effects::Run {
                self.effects.set(match build {
                    FunctionBuild::Construct(effects) => effects,
                    FunctionBuild::Force => Effects::Deferred(Deferral::FunctionEntries),
                });
            }
            let v = self
                .bound_entry(body, env, &k, sets)
                .and_then(|(entry, inner)| self.eval(entry, &inner, cx));
            self.effects.set(was);
            // Tool.eval leaves recursive functions lazy. A failed speculative entry
            // becomes observable only when the caller actually forces the function
            let v = match v {
                Err(f)
                    if eager
                        && matches!(build, FunctionBuild::Construct(_))
                        && TlcError::of(&f).is_some() =>
                {
                    let recursive = self
                        .function_helper(body, env, 0)
                        .is_some_and(|helper| helper.recursive);
                    if recursive || self.keep_lazy.get() {
                        return Ok(false);
                    }
                    // an indirect domain can have lost its lazy form during materialization
                    if !binds.iter().all(|b| {
                        matches!(
                            b.set.kind,
                            ExprKind::SetEnum(_)
                                | ExprKind::Builtin(BuiltinId::Boolean | BuiltinId::Range, _)
                        )
                    }) {
                        return self.lazily(Err(f), "a function over an indirect domain");
                    }
                    // a function built outside the call-stack tool has no source to wrap with
                    return Err(match self.untraced() {
                        true => f,
                        false => f.wrapped().sourced(),
                    });
                }
                other => other?,
            };
            let entry = (k, v);
            self.budget().push(&mut kv, entry)?;
            Ok(true)
        });
        let unbuilt = || {
            self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                binds,
                sets: sets.to_vec(),
                body,
                env: env.clone(),
                ctx: SnapCtx::from_ctx(cx),
                excepts: Vec::new(),
            }))
        };
        match walked {
            Ok(false) => return unbuilt(),
            Ok(true) => {}
            // TLC builds no entry of a function on a set it holds lazily until it must. In a
            // fold the error is dropped unless TLC meets it there, so the function has to
            // stay unbuilt to tell whether the definition keeps a value
            Err(f)
                if !eager
                    && self.in_fold()
                    && (f.is_tlc_error() || matches!(f, Fault::MaybeEval(_))) =>
            {
                return match build {
                    FunctionBuild::Construct(_) => unbuilt(),
                    FunctionBuild::Force => Err(f),
                };
            }
            Err(
                Fault::Eval(why)
                | Fault::Method(why)
                | Fault::Sourced(why)
                | Fault::Undefined(why)
                | Fault::Module(why)
                | Fault::Arithmetic(_, why)
                | Fault::EmptySequence(why)
                | Fault::Overflow(why)
                | Fault::Assert(why)
                | Fault::MaybeEval(why),
            ) if !eager => {
                return Err(Fault::unsupported(format!(
                    "a function TLC keeps lazy over a domain it lists only where it must: {why}"
                )));
            }
            Err(f) => return Err(f),
        }
        // TLC keeps the domain it built the function on: one interval as written, and
        // the keys listed for any other set or for several bounds, and holds it unbuilt
        // where a bound is neither a set enumeration nor an interval
        let dom = match sets {
            _ if !eager => Dom::Unbuilt,
            [set] => Dom::of(set),
            _ => Dom::Listed,
        };
        if single && warpspec_tlc_value::set_enum_items(&sets[0]).is_some() {
            Value::on_normalized_domain(kv, dom, self.budget())
        } else {
            Value::fun(kv, dom, self.budget())
        }
    }

    /// `r`, computed eagerly for `what`, which TLC computes only where it is used: an error
    /// there may be one TLC never meets or reports as another, so the interpreter cannot
    /// report it as TLC would. In a fold it only has to fail as TLC's does, since TLC drops
    /// whichever error it is: nothing there comes from a state, so each set still has the form
    /// TLC built it in
    fn lazily<T>(&self, r: R<T>, what: &str) -> R<T> {
        match r {
            Err(f) if f.is_tlc_error() && !self.in_fold() => Err(Fault::unsupported(format!(
                "an error in {what}, which TLC evaluates only where it is used: {}",
                f.message()
            ))),
            r => r,
        }
    }

    fn enter_lazy(&self) -> LazyScope<'_, 'p> {
        self.lazy_depth.set(self.lazy_depth.get() + 1);
        LazyScope(self)
    }

    fn eval_target(&self, f: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Callable<'p>> {
        let prev = self.keep_lazy.replace(true);
        let target = self.eval_lazy_mode(f, env, cx, FunctionTarget::KeepLazy);
        self.keep_lazy.set(prev);
        target
    }

    /// TLC passes the caller's evaluation control to the operand of `DOMAIN`
    pub(crate) fn eval_domain(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let _lazy = self.enter_lazy();
        let mode = if self.keep_lazy.get() {
            FunctionTarget::KeepLazy
        } else {
            FunctionTarget::Reduce
        };
        match self.eval_lazy_mode(e, env, cx, mode)? {
            Callable::Lambda { sets, .. } => {
                if sets.len() == 1 {
                    Ok(sets.into_iter().next().expect("one bound"))
                } else {
                    Ok(Value::Lazy(LazySet::new(Lazy::Product(sets))))
                }
            }
            Callable::Val(v, _) => v.domain(self.budget()),
        }
    }

    /// Reduce before returning to an argument or LET memo so later reads share the entries
    fn eval_lazy_mode(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        self.frame(e, || self.lazy_node(e, env, cx, mode))
    }

    fn lazy_node(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        let _g = self.enter()?;
        if let Some(entry) = self.recursive_entry(e, env, cx)? {
            return self.eval_entry(entry.body, &entry.env, entry.state, cx, mode);
        }
        match &e.kind {
            ExprKind::FuncCons(binds, body) => {
                let sets = self.bind_sets(binds, env, cx)?;
                let recursive = self
                    .function_helper(body, env, binds.len())
                    .is_some_and(|helper| helper.recursive);
                if Constructor::of(recursive, sets.iter().map(value::is_reducible)).builds(mode) {
                    return self
                        .build_func_cons_eager(
                            binds,
                            &sets,
                            body,
                            env,
                            cx,
                            FunctionBuild::Construct(self.effects.get()),
                        )
                        .map(|v| Callable::Val(v, ValueSource::Unknown));
                }
                Ok(Callable::Lambda {
                    binds,
                    sets,
                    body,
                    env: env.clone(),
                    state: EntryState::Use,
                })
            }
            ExprKind::Label(x) => self.eval_lazy_mode(x, env, cx, mode),
            ExprKind::If(c, t, f) => {
                if self.bool(c, env, cx)? {
                    self.eval_lazy_mode(t, env, cx, mode)
                } else {
                    self.eval_lazy_mode(f, env, cx, mode)
                }
            }
            ExprKind::Case(arms, other) => {
                for (p, x) in arms {
                    if self.bool(p, env, cx)? {
                        return self.eval_lazy_mode(x, env, cx, mode);
                    }
                }
                match other {
                    Some(o) => self.eval_lazy_mode(o, env, cx, mode),
                    None => Err(self.evaluator_fault(self.located_error(
                        e,
                        "Attempted to evaluate a CASE with no conditions true.".into(),
                    ))),
                }
            }
            ExprKind::Let(g, body) => {
                let env = let_frame(g, env, LetFrom::Expression);
                self.eval_lazy_mode(body, &env, cx, mode)
            }
            ExprKind::App(f, args) => {
                let target = self.eval_target(f, env, cx)?;
                self.apply_callable(target, args, env, cx, Some(mode))
            }
            ExprKind::Call(id, _) if self.computes_body(e) => {
                self.eval_lazy_mode(&self.prog.hir.ops[*id].body, &None, cx, mode)
            }
            ExprKind::Call(id, args) => self.call_global_lazy(*id, args, env, cx, mode),
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(c) => {
                        let c = c.clone();
                        self.call_closure_lazy(&c, e, args, env, cx, mode)
                    }
                    Binding::Let(d, ..) => {
                        let c = Closure::Let(d, frame.clone());
                        self.call_closure_lazy(&c, e, args, env, cx, mode)
                    }
                    Binding::Val(v) if args.is_empty() => {
                        Ok(Callable::Val(v.clone(), ValueSource::Unknown))
                    }
                    _ => Err(Fault::unsupported("applying a value as an operator")),
                }
            }
            ExprKind::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Thunk(x, tenv) => self.eval_lazy_mode(x, tenv, cx, mode),
                    Binding::Arg(x, tenv, memo) => {
                        if let Some(c) = memo.get_callable(cx, self.budget(), None) {
                            return Ok(c);
                        }
                        let res = self.eval_lazy_mode(x, tenv, cx, mode)?;
                        memo.put_callable(cx, &res, None, &self.cyclic_frames);
                        Ok(res)
                    }
                    Binding::Let(d, from, memo) if d.params.is_empty() => {
                        let keep = d.memo || from.keeps_values();
                        if keep && let Some(c) = memo.get_callable(cx, self.budget(), Some(frame)) {
                            return Ok(c);
                        }
                        let fenv = Some(frame.clone());
                        let res = self.eval_lazy_mode(&d.body, &fenv, cx, mode)?;
                        if keep {
                            memo.put_callable(cx, &res, Some(frame), &self.cyclic_frames);
                        }
                        Ok(res)
                    }
                    Binding::Op(Closure::Global(id))
                        if self.prog.hir.ops[*id].params.is_empty() =>
                    {
                        self.call_global_lazy(*id, &[], env, cx, mode)
                    }
                    _ => self
                        .local(*s, env, cx)
                        .map(|v| Callable::Val(v, ValueSource::Unknown)),
                }
            }
            _ => {
                let v = self.eval_node(e, env, cx)?;
                Ok(Callable::Val(v, self.built_by(e, env, cx)))
            }
        }
    }

    /// Which expression built the value `e` evaluates to in `env` and `cx`, as TLC's call-stack
    /// tool records it as the value's source: the one owner of a value's source for an
    /// assignment and for a function application's receiver. It follows only the bindings and
    /// definitions that pass a value on unchanged, and is [`ValueSource::Unknown`] wherever
    /// the value's source depends on more than the expression
    pub(crate) fn built_by(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> ValueSource {
        if !self.in_diagnostic() {
            return ValueSource::Unknown;
        }
        let (mut e, mut env, mut cx) = (e, env.clone(), *cx);
        // a chain of definitions longer than this is refused rather than followed
        for _ in 0..32 {
            match &e.kind {
                // fingerprinting a state evaluates with no call-stack tool, which sets none
                ExprKind::Tuple(_) | ExprKind::Record(_) if self.untraced() => {
                    return ValueSource::Unsourced;
                }
                // Tool.evalAppl sets the source of the TupleValue and RecordValue it builds
                ExprKind::Tuple(_) | ExprKind::Record(_) => return ValueSource::Built(e.id()),
                // a cfg constant, or a definition SpecProcessor computed at startup
                ExprKind::Const(_) => return ValueSource::Unsourced,
                ExprKind::Var(i) => return self.var_source(i.index(), false, &cx),
                ExprKind::Primed(i) => return self.var_source(i.index(), true, &cx),
                ExprKind::Prime(x) if !cx.primed => {
                    e = x;
                    cx = cx.primed();
                }
                ExprKind::Label(x) => e = x,
                ExprKind::Let(g, body) => {
                    env = let_frame(g, &env, LetFrom::Expression);
                    e = body;
                }
                ExprKind::Local(s) => {
                    let (b, frame) = lookup(&env, *s);
                    match b {
                        Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => {
                            let tenv = tenv.clone();
                            e = x;
                            env = tenv;
                        }
                        Binding::Let(d, ..) if d.params.is_empty() => {
                            let frame = Some(frame.clone());
                            e = &d.body;
                            env = frame;
                        }
                        Binding::Val(_) | Binding::Op(_) | Binding::Let(..) => {
                            return ValueSource::Unknown;
                        }
                    }
                }
                ExprKind::Call(id, args) if args.is_empty() => {
                    let op = &self.prog.hir.ops[*id];
                    if !op.params.is_empty() || op.rec_fn {
                        return ValueSource::Unknown;
                    }
                    if self.may_keep(*id) {
                        return match self.prog.cache(*id).memo.borrow().value().is_some() {
                            true => ValueSource::Unsourced,
                            false => ValueSource::Unknown,
                        };
                    }
                    e = &op.body;
                    env = None;
                }
                _ => return ValueSource::Unknown,
            }
        }
        ValueSource::Unknown
    }

    /// Unwraps a direct `TLCGet("config" | "stats" | "spec")` expression through nullary `LET`,
    /// thunk, or argument bindings so `LET s == TLCGet("stats") IN s.diameter` reads modeled
    /// fields without materializing unmodeled fields like wall-clock duration
    fn direct_tlc_get_key(&self, mut e: &'p Expr, env: &Env<'p>) -> Option<&'static str> {
        let mut cur = env.clone();
        for _ in 0..8 {
            match &e.kind {
                ExprKind::Builtin(BuiltinId::TlcGet, args) => {
                    if let [arg] = args.as_slice()
                        && let Some(Value::Str(s)) = self.prog.literal_value(arg)
                    {
                        return match s.as_str() {
                            "config" => Some("config"),
                            "stats" => Some("stats"),
                            "spec" => Some("spec"),
                            _ => None,
                        };
                    }
                    return None;
                }
                ExprKind::Local(s) => {
                    let (b, frame) = lookup(&cur, *s);
                    match b {
                        Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => {
                            e = x;
                            cur = tenv.clone();
                        }
                        Binding::Let(d, _, _) if d.params.is_empty() => {
                            e = &d.body;
                            cur = Some(frame.clone());
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        None
    }

    fn early_domain(&self, body: &Expr, sets: &[Value]) -> Option<EarlyDomain<'_>> {
        self.startup_at.get()?;
        let ExprKind::Call(id, _) = &body.kind else {
            return None;
        };
        let owner = self.prog.hir.ops.saved_domain_owner(*id)?;
        let cache = self.prog.cache(owner);
        if cache.rec_dom.borrow().value().is_some() {
            return None;
        }
        self.early_domains.borrow_mut().push((owner, sets.to_vec()));
        Some(EarlyDomain(&self.early_domains))
    }

    /// Stores evaluated domain sets in `cache.rec_dom` and registers any shared repeated unbuilt
    /// unions in `self.shared_cups` (matching `cache.memo`) so walking the domain refuses rather
    /// than yielding duplicate members after an in-place build such as `Cardinality`
    fn store_rec_dom(&self, id: OpId, sets: Vec<Value>) -> R<()> {
        let op = &self.prog.hir.ops[id];
        let cache = self.prog.cache(id);
        for v in &sets {
            self.clear_sources(v)?;
            if let Value::Lazy(l) = v
                && self.shared_cup_direct(l).is_none()
                && self.shared_repeat(v)?
            {
                self.shared_cups
                    .borrow_mut()
                    .push((l.clone(), op.name.clone()));
            }
        }
        *cache.rec_dom.borrow_mut() = Fold::Folded(sets);
        Ok(())
    }

    /// Whether TLC has come to the step of startup that computes `id`. One a cfg substitution
    /// reads before its step is evaluated there as written
    fn fold_due(&self, id: OpId) -> bool {
        self.startup_at
            .get()
            .is_none_or(|at| self.prog.plan.startup.storage.keeps(id, at))
    }

    /// Whether the call `e` of a constant definition computes its body again rather than reading
    /// the value kept for it. TLC does so at every call that reads the definition as written
    /// ([`warpspec_sema::plan::WrittenReads`]), which shows where the body has effects or where
    /// an action applies a function it leaves unbuilt
    fn computes_body(&self, e: &Expr) -> bool {
        let written = &self.prog.hir.as_written;
        written.repeats_effects(e.id()) || (self.unbuilt.get() && written.holds(e.id()))
    }

    /// Whether the call `e` of `id` stands for a value TLC computed at startup, so an action
    /// tests that value and never walks the body
    pub(crate) fn reads_kept(&self, e: &Expr, id: OpId) -> R<bool> {
        Ok(self.kept(id)? && !self.prog.hir.as_written.holds(e.id()))
    }

    /// Whether a use of `id` may read a value TLC computed at startup rather than the body.
    /// It settles a definition that reads the state ([`Self::settle`]) first, as its body
    /// means something else at each use
    pub(crate) fn kept(&self, id: OpId) -> R<bool> {
        self.settle(id)?;
        Ok(self.may_keep(id))
    }

    /// [`Self::kept`] by what is known so far, which holds once the use has been evaluated
    fn may_keep(&self, id: OpId) -> bool {
        self.prog.hir.ops[id].startup.keeps_value()
            && self.fold_due(id)
            && !matches!(*self.prog.cache(id).memo.borrow(), Fold::Unfolded)
    }

    /// Computes `id` if it reads the state and TLC has already tried to compute it
    fn settle(&self, id: OpId) -> R<()> {
        if self.prog.reads_state(id) {
            self.folded(id)?;
        }
        Ok(())
    }

    /// The value TLC holds in place of the definition `id`, computed now if startup left it for
    /// its first use, or `None` where TLC evaluates the body at each use
    pub(crate) fn folded(&self, id: OpId) -> R<Option<Value>> {
        if !self.prog.hir.ops[id].startup.keeps_value() {
            return Ok(None);
        }
        match &*self.prog.cache(id).memo.borrow() {
            Fold::Folded(v) => return Ok(Some(v.clone())),
            Fold::Unfolded => return Ok(None),
            Fold::Pending => {}
        }
        if !self.fold_due(id) {
            return Ok(None);
        }
        match self.fold_global(id) {
            Ok(v) => Ok(Some(v)),
            Err(f) if f.is_refusal() => Err(f),
            Err(_) => Ok(None),
        }
    }

    /// The recursive function `id` as a use of it in `cx` finds it. TLC computes the domain
    /// alone at startup, and where that succeeds it keeps the function, unbuilt on startup's
    /// empty state, so every use shares the domain and an entry that reads the state fails.
    /// Where it fails TLC keeps nothing, and each use evaluates `binds` and the entries itself.
    /// It holds no `RefCell` borrow across an evaluation
    fn recursive_function(&self, id: OpId, binds: &'p [Bind], cx: &Ctx) -> R<RecursiveFunction> {
        let (mut kept, pending) = match &*self.prog.cache(id).rec_dom.borrow() {
            Fold::Folded(sets) => (Some(sets.clone()), false),
            Fold::Unfolded => (None, false),
            Fold::Pending => (None, true),
        };
        if pending && self.prog.hir.ops[id].startup.keeps_domain() && self.fold_due(id) {
            kept = match self.fold_domain(id, binds) {
                Ok(sets) => Some(sets),
                Err(f) if f.is_refusal() => return Err(f),
                Err(_) => None,
            };
        }
        let sets = match kept {
            Some(sets) => sets,
            None => self.bind_sets(binds, &None, cx)?,
        };
        Ok(RecursiveFunction {
            sets,
            state: self.entry_state(id),
        })
    }

    /// The state the entries of the recursive function `id` read, by whether startup kept its
    /// domain
    fn entry_state(&self, id: OpId) -> EntryState {
        match &*self.prog.cache(id).rec_dom.borrow() {
            Fold::Folded(_) => EntryState::Startup,
            Fold::Pending | Fold::Unfolded => EntryState::Use,
        }
    }

    /// Whether IOUtils has read its environment in this machine
    pub(crate) fn io_utils_initialized(&self) -> bool {
        self.environment_loaded.get()
    }

    /// Starts this machine where another of the same run left IOUtils: initialized there, its
    /// environment's names are already among those this machine's interner was seeded with
    pub(crate) fn thaw_io_utils(&self, initialized: bool) {
        self.environment_loaded.set(initialized);
    }

    /// IOUtils constructs ENV in its static initializer on the first method call, interning
    /// every variable's name and value. The environment comes from the run's host where the
    /// machine is live, from the inputs a recorded run was given, and nowhere else: a machine
    /// that may not read the host refuses rather than initialize IOUtils without it
    pub(crate) fn initialize_io_utils(&self) -> R<()> {
        if self.environment_loaded.get() {
            return Ok(());
        }
        let Some(env) = self.authority.environment() else {
            return Err(Fault::unsupported(
                "IOUtils reading the environment as it initializes, in an evaluation that \
                 may not read the host",
            ));
        };
        let vars = env.all();
        self.environment_loaded.set(true);
        let interner = &self.prog.interner;
        match vars.and_then(|vars| warpspec_sema::order::io_environment_of(vars, &[])) {
            Ok(entries) => {
                for (key, value) in entries {
                    interner.atom(&key);
                    interner.atom(&value);
                }
            }
            Err(reason) => interner.unknown_environment(reason),
        }
        Ok(())
    }

    /// Evaluate a startup instruction. Only a successful normalization commits its destinations
    pub(crate) fn compute_startup(
        &self,
        id: OpId,
        slot: DefinitionSlot,
        destination: Destination,
    ) -> R<()> {
        let op = &self.prog.hir.ops[id];
        let cache = self.prog.cache(id);
        if slot == DefinitionSlot::Own && cache.declared.get() {
            return Ok(());
        }
        if matches!(
            op.body.kind,
            ExprKind::Builtin(BuiltinId::Java(JavaNative::IoEnv), _)
        ) {
            self.initialize_io_utils()?;
            // each use reads the environment IOUtils now holds
            *cache.memo.borrow_mut() = Fold::Unfolded;
            return Ok(());
        }
        let computed = if op.rec_fn {
            let ExprKind::FuncCons(binds, _) = &op.body.kind else {
                return Err(Fault::unsupported("recursive definition without a domain"));
            };
            self.fold_domain(id, binds)?;
            RootEntry::Function
        } else {
            RootEntry::Value(self.fold_global(id)?)
        };
        cache.declared.set(true);
        match destination {
            Destination::Declaration => {}
            Destination::DeclarationAndRoot => cache.root.borrow_mut().install(computed),
        }
        Ok(())
    }

    /// What TLC's root table holds of the definition, never the declaration's own value
    pub(crate) fn root_entry(&self, id: OpId) -> RootEntry {
        self.prog.cache(id).root.borrow().clone()
    }

    /// Whether startup replaced the definition in TLC's root table
    pub(crate) fn root_written(&self, id: OpId) -> bool {
        !matches!(*self.prog.cache(id).root.borrow(), RootEntry::Definition)
    }

    fn call_global_lazy(
        &self,
        id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        let op = &self.prog.hir.ops[id];
        check_arity(op, args)?;
        let cache = self.prog.cache(id);
        if op.params.is_empty() {
            // a definition SpecProcessor failed to compute is left to the caller's EvalControl
            if let Some(v) = self.folded(id)? {
                let v = self.held_form(id, v)?;
                return Ok(Callable::Val(v, ValueSource::Unsourced));
            }
            if op.rec_fn
                && let ExprKind::FuncCons(binds, body) = &op.body.kind
            {
                let RecursiveFunction { sets, state } = self.recursive_function(id, binds, cx)?;
                return Ok(Callable::Lambda {
                    binds,
                    sets,
                    body,
                    env: None,
                    state,
                });
            }
            let body_mode = if op.rec_fn {
                FunctionTarget::KeepLazy
            } else {
                mode
            };
            // use `subst` / `state_memo` only when already cached; never force an uncached
            // function constructor eagerly under KeepLazy, as TLC evaluates only the applied entry
            if let Some(memo) = &cache.subst {
                if let Some(v) = memo.get(cx) {
                    return Ok(Callable::Val(v, self.built_by(&op.body, &None, cx)));
                }
                let res = self.eval_lazy_mode(&op.body, &None, cx, body_mode)?;
                if let Callable::Val(v, _) = &res {
                    memo.put(cx, v);
                }
                return Ok(res);
            }
            if let Some(memo) = &cache.state_memo {
                let key = match memo.get(self, op, cx)? {
                    Memoized::Hit(v) => {
                        return Ok(Callable::Val(v, self.built_by(&op.body, &None, cx)));
                    }
                    Memoized::Miss(key) => key,
                };
                let res = self.eval_lazy_mode(&op.body, &None, cx, body_mode)?;
                if let (Some(key), Callable::Val(v, _)) = (key, &res) {
                    memo.put(key, v);
                }
                return Ok(res);
            }
            return self.eval_lazy_mode(&op.body, &None, cx, body_mode);
        }
        if let Some(owner) = self.prog.hir.ops.saved_domain_owner(id) {
            let entry = self.saved_entry(op, owner, args, env, cx)?;
            return self.eval_entry(entry.body, &entry.env, entry.state, cx, mode);
        }
        let slots = self.global_args(id, args, env, cx)?;
        let fenv = push(&None, slots);
        let mode = if op.rec_fn {
            FunctionTarget::KeepLazy
        } else {
            mode
        };
        self.eval_lazy_mode(&op.body, &fenv, cx, mode)
    }

    /// [`Machine::call_closure`], leaving a function the call gives unbuilt
    fn call_closure_lazy(
        &self,
        c: &Closure<'p>,
        applied: &'p Expr,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        match c {
            Closure::Global(id) => self.call_global_lazy(*id, args, env, cx, mode),
            Closure::Lambda(l, lenv) => {
                let slots = args
                    .iter()
                    .map(|a| self.arg_binding(a, 0, env, cx, Defer::FirstUse))
                    .collect::<R<Vec<_>>>()?;
                if slots.len() != l.params as usize {
                    return Err(Fault::unsupported("a LAMBDA applied to the wrong arity"));
                }
                let fenv = push(lenv, slots);
                self.eval_lazy_mode(&l.body, &fenv, cx, mode)
            }
            Closure::Let(d, frame) => {
                let fenv = Some(frame.clone());
                if d.params.is_empty() {
                    return self.eval_lazy_mode(&d.body, &fenv, cx, mode);
                }
                let slots = args
                    .iter()
                    .zip(&d.params)
                    .map(|(a, &k)| self.arg_binding(a, k, env, cx, Defer::FirstUse))
                    .collect::<R<Vec<_>>>()?;
                let fenv = push(&fenv, slots);
                self.eval_lazy_mode(&d.body, &fenv, cx, mode)
            }
            Closure::Undefined => Err(self.undefined_application(applied)),
        }
    }

    /// Evaluates the entry `body` of a function used in `cx`, whose entries read `state`. A
    /// function the entry returns unbuilt was built on that state too, and keeps it
    fn eval_entry(
        &self,
        body: &'p Expr,
        env: &Env<'p>,
        state: EntryState,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        let mut result = self.eval_lazy_mode(body, env, state.context(cx), mode)?;
        if let (EntryState::Startup, Callable::Lambda { state: kept, .. }) = (state, &mut result) {
            *kept = EntryState::Startup;
        }
        Ok(result)
    }

    /// Applies `target` to `args`, evaluating the body lazily under `result_mode` when `Some`
    fn apply_callable(
        &self,
        target: Callable<'p>,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        result_mode: Option<FunctionTarget>,
    ) -> R<Callable<'p>> {
        let (binds, sets, body, fenv, state) = match target {
            Callable::Val(fv, source) => {
                // TLC checks it applies a function before it evaluates the argument
                if !fv.is_fcn() {
                    let reason = format!(
                        "A non-function ({} {fv}) was applied as a function.",
                        fv.describe()
                    );
                    // Tool.evalAppl raises this itself, never through a value's source
                    self.freeze(
                        crate::CheckError::Raised(TlcError::Eval(reason.clone())),
                        None,
                    );
                    return Err(Fault::eval(reason));
                }
                let k = self.function_key(args, env, cx)?;
                if let Value::LazyFun(id) = fv {
                    return self
                        .lazy_fun_apply(id, &k)
                        .map(|v| Callable::Val(v, ValueSource::Unknown));
                }
                return fv
                    .select_placing_miss(&k, self.budget(), |miss, reason| {
                        // TLC's `TupleValue.apply` and `RecordValue.apply` format only the key
                        // on a wrong-kind key, and only the receiver on a missing index or field
                        let formatted: &[&Value] = match miss {
                            SelectMiss::WrongKeyKind => &[&k],
                            SelectMiss::OutOfDomain => &[&fv],
                        };
                        match source {
                            ValueSource::Built(at) => self.freeze_formatting(
                                crate::CheckError::Raised(TlcError::Sourced(reason.clone())),
                                Some(at),
                                formatted,
                            ),
                            ValueSource::Unsourced => self.freeze_formatting(
                                crate::CheckError::Raised(TlcError::Eval(reason.clone())),
                                None,
                                formatted,
                            ),
                            // only tuple and record misses reach this callback; the expression
                            // frame keeps their source unknown unless we can place it above
                            ValueSource::Unknown => {}
                        }
                        Fault::eval(reason)
                    })
                    .map(|v| Callable::Val(v, ValueSource::Unknown));
            }
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
            } => (binds, sets, body, env, state),
        };
        let key = self.function_key(args, env, cx)?;
        let use_cx = cx;
        let cx = state.context(cx);
        let _domain = self.early_domain(body, &sets);
        let domain_miss = |key: &Value| -> Fault {
            let mut ks = String::new();
            key.write_tla(&mut ks);
            let ppr_k = crate::formats::ppr(&ks);
            if let Ok(fv) = self.build_func_cons(binds, &sets, body, &fenv, cx) {
                let mut fs = String::new();
                fv.write_tla(&mut fs);
                let ppr_f = crate::formats::ppr(&fs);
                let fault = fv.select_fault(key,
                    Fault::eval(format!(
                        "In applying the function\n{ppr_f},\nthe first argument is:\n{ppr_k}\nwhich is not in its domain.\n"
                    )),
                );
                self.raised_here_formatting(&[key, &fv], &fault);
                fault
            } else {
                let fault = Fault::eval(format!(
                    "In applying the function,\nthe first argument is:\n{ppr_k}\nwhich is not in its domain.\n"
                ));
                self.raised_here_formatting(&[key], &fault);
                fault
            }
        };
        let (key, inner) = self.bind_lambda_key(binds, &sets, &fenv, &key, domain_miss)?;
        let (body, inner) = self.bound_entry(body, &inner, &key, &sets)?;
        if let Some(mode) = result_mode {
            self.eval_entry(body, &inner, state, use_cx, mode)
        } else {
            self.eval(body, &inner, cx)
                .map(|v| Callable::Val(v, ValueSource::Unknown))
        }
    }

    /// The bindings of the arguments `args` of the global operator `id`
    fn global_args(
        &self,
        id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Vec<Binding<'p>>> {
        let op = &self.prog.hir.ops[id];
        args.iter()
            .zip(&op.params)
            .zip(&op.read_once)
            .map(|((a, &k), &once)| {
                let b = self.arg_binding(a, k, env, cx, Defer::value(once))?;
                // the method fails before it runs, though the body here may never apply it
                if matches!(b, Binding::Op(Closure::Undefined))
                    && self.prog.java_operators.contains(&id)
                {
                    return Err(undefined_java_operand());
                }
                Ok(b)
            })
            .collect()
    }

    /// The binding an argument expression passes for a parameter of arity `arity`
    pub(crate) fn arg_binding(
        &self,
        a: &'p Expr,
        arity: u32,
        env: &Env<'p>,
        _cx: &Ctx,
        defer: Defer,
    ) -> R<Binding<'p>> {
        if arity > 0 {
            return self.operator_argument(a, env).map(Binding::Op);
        }
        Ok(match (defer, &a.kind) {
            (Defer::EachUse | Defer::Once, _) => Binding::Thunk(a, env.clone()),
            // a literal or a variable reads the same value at each use as the one a kept
            // value would hold, and fails alike, so keeping it saves nothing; a bound value
            // is that value already
            (
                Defer::FirstUse,
                ExprKind::Lit(_) | ExprKind::Const(_) | ExprKind::Var(_) | ExprKind::Primed(_),
            ) => Binding::Thunk(a, env.clone()),
            (Defer::FirstUse, ExprKind::Local(s)) => match lookup(env, *s).0 {
                Binding::Val(v) => Binding::Val(v.clone()),
                _ => Binding::Arg(a, env.clone(), Memo::default()),
            },
            (Defer::FirstUse, _) => Binding::Arg(a, env.clone(), Memo::default()),
        })
    }

    /// Whether a definition is being computed as TLC computes it at startup
    pub(crate) fn in_fold(&self) -> bool {
        self.folding.get().is_some()
    }

    /// Runs `compute` as `SpecProcessor.evalConstantDefn` runs at startup, wherever the run is now.
    /// The control and the diagnostic stack of a use are not startup's, and an error TLC drops
    /// there must leave no trace at the use
    fn fold<T>(&self, id: OpId, compute: impl FnOnce() -> R<T>) -> R<T> {
        let folding = self.folding.replace(Some(if self.prog.reads_state(id) {
            Folding::ReadsState
        } else {
            Folding::Constant
        }));
        let keep_lazy = self.keep_lazy.replace(false);
        let read_stateless = self.read_stateless.get();
        let result = self.off_stack(compute);
        self.read_stateless.set(read_stateless);
        self.keep_lazy.set(keep_lazy);
        self.folding.set(folding);
        result
    }

    /// Computes `id` as startup does and records how that ended: TLC keeps the value once it has
    /// normalized it, and keeps none on an error. A refusal decides neither
    fn fold_global(&self, id: OpId) -> R<Value> {
        let op = &self.prog.hir.ops[id];
        let cache = self.prog.cache(id);
        let ranked = self.prog.interner.ranked();
        let result = self.fold(id, || {
            let v = self.eval(&op.body, &None, &Ctx::CONSTANT)?;
            v.normalize_constant(self.budget())?;
            Ok(v)
        });
        // TLC computes every such definition at startup, in their order, and interns a
        // string one makes then; the startup pass computes each that may make one, so
        // a new string here is one that pass missed, whose rank may not be TLC's
        if self.startup_at.get().is_none() && self.prog.interner.ranked() != ranked {
            return Err(Fault::unsupported(format!(
                "the constant definition {}, which makes a string TLC interns as it computes the definitions at startup",
                op.name
            )));
        }
        let v = match result {
            Ok(v) => v,
            Err(f) => {
                if !f.is_refusal() {
                    cache.memo.borrow_mut().drop_error();
                }
                return Err(f);
            }
        };
        self.clear_sources(&v)?;
        if let Value::Lazy(l) = &v
            && self.shared_repeat(&v)?
        {
            self.shared_cups
                .borrow_mut()
                .push((l.clone(), op.name.clone()));
        }
        *cache.memo.borrow_mut() = Fold::Folded(v.clone());
        Ok(v)
    }

    /// [`Self::fold_global`] for a recursive function, of which TLC computes the domain alone
    fn fold_domain(&self, id: OpId, binds: &'p [Bind]) -> R<Vec<Value>> {
        let sets = match self.fold(id, || self.bind_sets(binds, &None, &Ctx::CONSTANT)) {
            Ok(sets) => sets,
            Err(f) => {
                if !f.is_refusal() {
                    self.prog.cache(id).rec_dom.borrow_mut().drop_error();
                }
                return Err(f);
            }
        };
        self.store_rec_dom(id, sets.clone())?;
        Ok(sets)
    }

    /// Evaluate a cfg finalizer without reading its own startup value
    pub(crate) fn call_written_global(&self, id: OpId, args: &'p [Expr], cx: &Ctx) -> R<Value> {
        let op = &self.prog.hir.ops[id];
        if op.startup.keeps_value() {
            check_arity(op, args)?;
            self.eval(&op.body, &None, cx)
        } else {
            self.call_global(id, args, &None, cx)
        }
    }

    pub(crate) fn call_global(
        &self,
        id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let op = &self.prog.hir.ops[id];
        check_arity(op, args)?;
        let cache = self.prog.cache(id);
        if op.params.is_empty() {
            if let Some(v) = self.folded(id)? {
                return self.held_form(id, v);
            }
            if op.rec_fn
                && let ExprKind::FuncCons(binds, body) = &op.body.kind
            {
                let RecursiveFunction { sets, state } = self.recursive_function(id, binds, cx)?;
                return self.build_func_cons(binds, &sets, body, &None, state.context(cx));
            }
            if let Some(memo) = &cache.subst {
                if let Some(v) = memo.get(cx) {
                    return Ok(v);
                }
                let v = self.eval(&op.body, &None, cx)?;
                memo.put(cx, &v);
                return Ok(v);
            }
            if let Some(memo) = &cache.state_memo {
                let key = match memo.get(self, op, cx)? {
                    Memoized::Hit(v) => return Ok(v),
                    Memoized::Miss(key) => key,
                };
                let v = self.eval(&op.body, &None, cx)?;
                if let Some(key) = key {
                    memo.put(key, &v);
                }
                return Ok(v);
            }
            return self.eval(&op.body, &None, cx);
        }
        if let Some(owner) = self.prog.hir.ops.saved_domain_owner(id) {
            let entry = self.saved_entry(op, owner, args, env, cx)?;
            return self.eval(entry.body, &entry.env, entry.state.context(cx));
        }
        let slots = self.global_args(id, args, env, cx)?;
        let fenv = push(&None, slots);
        self.eval(&op.body, &fenv, cx)
    }

    /// Evaluates a constant recursive function's `f!app($arg)` helper by checking membership
    /// against `owner`'s cached domain (`owner.rec_dom`) rather than re-evaluating the domain
    /// expressions on every recursive step
    pub(crate) fn saved_entry(
        &self,
        op: &'p OpDef,
        owner_id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<RecursiveEntry<'p>> {
        let owner = &self.prog.hir.ops[owner_id];
        let (ExprKind::FuncCons(binds, _), [arg]) = (&owner.body.kind, args) else {
            return Err(Fault::unsupported("unexpected saved function application"));
        };
        // only the lowered recursive call uses this activation's domain. A cfg
        // substitution that reads the function again constructs a fresh lambda
        let active = self
            .early_domains
            .borrow()
            .iter()
            .rev()
            .find(|(id, _)| *id == owner_id)
            .map(|(_, sets)| sets.clone());
        let RecursiveFunction { sets, state } = match active {
            Some(sets) => RecursiveFunction {
                sets,
                state: self.entry_state(owner_id),
            },
            None => self.recursive_function(owner_id, binds, cx)?,
        };
        let key = self.eval(arg, env, cx)?;
        self.check_function_key(&key, &sets)?;
        let (body, env) = function_entry(&op.body, None, Vec::new(), key, None)?;
        Ok(RecursiveEntry { body, env, state })
    }

    fn check_function_key(&self, arg: &Value, sets: &[Value]) -> R<()> {
        let budget = self.budget();
        let in_dom = if sets.len() == 1 {
            value::member(arg, &sets[0], budget)?
        } else {
            let mut ok = true;
            for (j, s) in sets.iter().enumerate() {
                let part = apply(arg, &Value::Int(j as i64 + 1), budget)?;
                if !value::member(&part, s, budget)? {
                    ok = false;
                    break;
                }
            }
            ok
        };
        if !in_dom {
            return Err(Fault::eval(format!(
                "In applying a function, the argument {arg} is not in its domain"
            )));
        }
        Ok(())
    }

    /// Whether both sides of the unbuilt union `v` hold a member, which TLC's `SetCupValue`
    /// walks twice until it builds the union in place; not where `v` is no unbuilt union or a
    /// side cannot be walked, which fails where TLC walks it too
    fn shared_repeat(&self, v: &Value) -> R<bool> {
        let Value::Lazy(l) = v else {
            return Ok(false);
        };
        let Lazy::Cup(a, b, _) = &**l else {
            return Ok(false);
        };
        if value::is_unlisted(l) {
            return Ok(false);
        }
        let budget = self.budget();
        let Ok(mb) = Members::of(b, budget) else {
            return Ok(false);
        };
        for i in 0..mb.len() {
            budget.tick()?;
            // checking for repeats must not force a deferred predicate fault
            let x = match mb.get(i, budget) {
                Ok(x) => x,
                Err(f) if f.is_tlc_error() => return Ok(false),
                Err(f) => return Err(f),
            };
            if value::member(&x, a, budget).unwrap_or(false) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Runs `f` in `context`, then puts back the context it replaced
    pub(crate) fn in_context<T>(
        &self,
        context: crate::execution::Context,
        f: impl FnOnce() -> T,
    ) -> T {
        let was = self.context.replace(context);
        let out = f();
        *self.context.borrow_mut() = was;
        out
    }

    /// The context of the evaluation in progress
    pub(crate) fn context(&self) -> std::cell::Ref<'_, crate::execution::Context> {
        self.context.borrow()
    }

    /// Whether any constant definition with a repeated unbuilt union is registered.
    pub(crate) fn has_shared_cups(&self) -> bool {
        !self.shared_cups.borrow().is_empty()
    }

    /// If `lazy` itself is registered in [`Machine::shared_cups`], returns the first matching
    /// constant definition name.
    pub(crate) fn shared_cup_direct(&self, lazy: &LazySet) -> Option<String> {
        self.shared_cups
            .borrow()
            .iter()
            .find(|(c, _)| c.shares_listing(lazy))
            .map(|(_, name)| name.clone())
    }

    /// If walking `set` reaches an entry in [`Machine::shared_cups`], returns the first
    /// matching constant definition name in [`Machine::walk_shared`] traversal order.
    fn shared_cup_name(&self, set: &Value) -> Option<String> {
        let shared = self.shared_cups.borrow();
        if shared.is_empty() {
            return None;
        }
        fn find<'a>(set: &Value, shared: &'a [(LazySet, String)]) -> Option<&'a str> {
            let Value::Lazy(l) = set else {
                return None;
            };
            if let Some((_, name)) = shared.iter().find(|(c, _)| c.shares_listing(l)) {
                return Some(name.as_str());
            }
            match &**l {
                Lazy::Cup(a, b, _) => find(a, shared).or_else(|| find(b, shared)),
                Lazy::Product(ss) => ss.iter().find_map(|s| find(s, shared)),
                Lazy::Union(s) => find(s, shared),
                _ => None,
            }
        }
        find(set, &shared).map(str::to_owned)
    }

    /// Registers a decoded startup memo value in [`Machine::shared_cups`] on a worker machine.
    pub(crate) fn push_shared_cup(&self, lazy: LazySet, name: String) {
        self.shared_cups.borrow_mut().push((lazy, name));
    }

    /// Refuses walking `set` in TLC's `elements()` order where the walk reaches a union a
    /// constant definition shares with a repeat ([`Machine::shared_cups`]): TLC meets the
    /// repeat only until some operation built the shared value in place, which the
    /// interpreter does not track
    pub(crate) fn walk_shared(&self, set: &Value) -> R<()> {
        if let Some(name) = self.shared_cup_name(set) {
            return Err(Fault::unsupported(format!(
                "walking the constant definition {name}, an unbuilt union with a member on both \
                 sides, which TLC walks with the repeat only until an operation such as \
                 Cardinality builds it in place"
            )));
        }
        Ok(())
    }

    /// The value of the application `applied` of the operator value `c` to `args`
    pub(crate) fn call_closure(
        &self,
        c: &Closure<'p>,
        applied: &'p Expr,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        match c {
            Closure::Global(id) => self.call_global(*id, args, env, cx),
            Closure::Lambda(l, lenv) => {
                let slots = args
                    .iter()
                    .map(|a| self.arg_binding(a, 0, env, cx, Defer::FirstUse))
                    .collect::<R<Vec<_>>>()?;
                if slots.len() != l.params as usize {
                    return Err(Fault::unsupported("a LAMBDA applied to the wrong arity"));
                }
                let fenv = push(lenv, slots);
                self.eval(&l.body, &fenv, cx)
            }
            Closure::Let(d, frame) => {
                let fenv = Some(frame.clone());
                if d.params.is_empty() {
                    return self.eval(&d.body, &fenv, cx);
                }
                let slots = args
                    .iter()
                    .zip(&d.params)
                    .map(|(a, &k)| self.arg_binding(a, k, env, cx, Defer::FirstUse))
                    .collect::<R<Vec<_>>>()?;
                let fenv = push(&fenv, slots);
                self.eval(&d.body, &fenv, cx)
            }
            Closure::Undefined => Err(self.undefined_application(applied)),
        }
    }

    /// TLC's error for the application `applied` of an operator nothing defines, raised before
    /// any argument is evaluated: it names the parameter applied, whatever was passed for it
    fn undefined_application(&self, applied: &Expr) -> Fault {
        match self.prog.applied_parameters.get(&applied.id()) {
            Some(f) => self.eval_error(
                &format!(
                    "In evaluation, the identifier {f} is either undefined or not an operator."
                ),
                applied,
            ),
            None => Fault::Internal("an applied operator parameter without a name".into()),
        }
    }

    /// TLC's evaluation error `m` at `e`, which it shows where `m` names an undefined identifier
    fn eval_error(&self, m: &str, e: &Expr) -> Fault {
        let mut reason = m.to_string();
        if warpspec_value::error::undefined_identifier(m).is_some()
            && let Some(at) = self.prog.locations.get(&e.id())
        {
            reason.push('\n');
            reason.push_str(&at.location());
        }
        Fault::eval(reason)
    }

    /// Calls an operator value on argument values
    pub(crate) fn apply_closure(&self, c: &Closure<'p>, args: Vec<Value>, cx: &Ctx) -> R<Value> {
        let _g = self.enter()?;
        let slots: Vec<Binding<'p>> = args.into_iter().map(Binding::Val).collect();
        match c {
            Closure::Global(id) => {
                let op = &self.prog.hir.ops[*id];
                if op.params.len() != slots.len() || op.params.iter().any(|&k| k > 0) {
                    return Err(Fault::unsupported(format!(
                        "{} applied as an operator argument",
                        op.name
                    )));
                }
                let fenv = push(&None, slots);
                self.eval(&op.body, &fenv, cx)
            }
            Closure::Lambda(l, lenv) => {
                if slots.len() != l.params as usize {
                    return Err(Fault::unsupported("a LAMBDA applied to the wrong arity"));
                }
                let fenv = push(lenv, slots);
                self.eval(&l.body, &fenv, cx)
            }
            Closure::Let(d, frame) => {
                if d.params.len() != slots.len() || d.params.iter().any(|&k| k > 0) {
                    return Err(Fault::unsupported(format!(
                        "{} applied as an operator argument",
                        d.name
                    )));
                }
                let fenv = push(&Some(frame.clone()), slots);
                self.eval(&d.body, &fenv, cx)
            }
            Closure::Undefined => Err(undefined_java_operand()),
        }
    }

    /// The sets of each bound, evaluated in the scope around the binder once per set written:
    /// a bound sharing the set of the one before it (`x, y \in S`) reuses its value, as TLC
    /// evaluates `S` once
    pub(crate) fn bind_sets(&self, binds: &'p [Bind], env: &Env<'p>, cx: &Ctx) -> R<Vec<Value>> {
        let mut sets: Vec<Value> = Vec::with_capacity(binds.len());
        for b in binds {
            let s = match sets.last() {
                Some(prev) if b.shares_set => prev.clone(),
                _ => self.beside_target(|| self.eval(&b.set, env, cx))?,
            };
            sets.push(s);
        }
        Ok(sets)
    }

    /// Walks a lazy filter's set as TLC's enumerator does and keeps each entry whose
    /// predicate holds, repeats included; `into_vector` grows the `ValueVec` of
    /// `SetPredValue.toSetEnum`, which `-maxSetSize` bounds
    fn filter_walk(&self, id: value::LazyFilterId, into_vector: bool) -> R<Vec<Value>> {
        let _g = self.enter()?;
        let entry = self.lazy_filters.borrow()[id.0 as usize].clone();
        let budget = self.budget();
        let non_enum = match &entry.set {
            Value::Set(_) => false,
            Value::Lazy(l) => matches!(&**l, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_)),
            _ => true,
        };
        if non_enum {
            return Err(Fault::eval(format!(
                "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
                entry.set
            )));
        }
        let members = Members::of(&entry.set, budget)?;
        let cx = entry.ctx.as_ctx();
        let mut out = Vec::new();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            let env2 = push(&entry.env, destructure_slots(entry.bind, &x)?);
            if self
                .bool(entry.body, &env2, &cx)
                .map_err(Fault::demote_module)?
            {
                budget.push(&mut out, x)?;
                if into_vector {
                    budget.check_set_size(out.len() as u64)?;
                }
            }
        }
        Ok(out)
    }

    /// The members of `members` that pass the filter `{b : body}`, onto `out`, under
    /// -maxSetSize where TLC lists the filter (`reducible`)
    fn filter_members(
        &self,
        (b, body): (&'p Bind, &'p Expr),
        members: &Members,
        reducible: bool,
        env: &Env<'p>,
        cx: &Ctx,
        out: &mut Vec<Value>,
    ) -> R<()> {
        let budget = self.budget();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            // TLC binds a tuple bound to the member as it evaluates P on it; for non-reducible
            // sets `filter` captures any TlcError into `Lazy::FailedFilter`
            let env2 = push(env, destructure_slots(b, &x)?);
            if self.bool(body, &env2, cx)? {
                budget.push(out, x)?;
                if reducible {
                    budget.check_set_size(out.len() as u64)?;
                }
            }
        }
        Ok(())
    }

    /// Calls `f` with the environment of each binding of `binds` to members of `sets` until it
    /// returns false, in the order of TLC's `ContextEnumerator`, which varies the first bound
    /// fastest and walks each set normalized, so a quantifier over two bounds meets an error
    /// or a witness when TLC does
    pub(crate) fn each_binding(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        env: &Env<'p>,
        f: &mut dyn FnMut(&Env<'p>) -> R<bool>,
    ) -> R<bool> {
        let budget = self.budget();
        let dims: Vec<Members> = sets
            .iter()
            // a set lists its own members, `elements()`, so its failure is raised through it
            .map(|s| Members::normalized(s, budget).inspect_err(|f| self.raised_on(s, f)))
            .collect::<R<_>>()?;
        if dims.iter().any(|d| d.len() == 0) {
            return Ok(true);
        }
        let mut at = vec![0u128; dims.len()];
        loop {
            budget.tick()?;
            let mut inner = env.clone();
            for ((b, d), &i) in binds.iter().zip(&dims).zip(&at) {
                let x = d.get(i, budget)?;
                inner = push(&inner, bind_slots(b, &x)?);
            }
            if !f(&inner)? {
                return Ok(false);
            }
            // advance the first bound, carrying into the next as each wraps
            let mut k = 0;
            loop {
                let Some(i) = at.get_mut(k) else {
                    return Ok(true);
                };
                *i += 1;
                if *i < dims[k].len() {
                    break;
                }
                *i = 0;
                k += 1;
            }
        }
    }

    /// Calls `f` with the environment and keys of each binding of `binds` to members of
    /// `sets`, the first bound slowest, as a function's domain is ordered, until it returns
    /// false
    pub(crate) fn each_binding_keys(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        env: &Env<'p>,
        keys: &mut Vec<Value>,
        f: &mut dyn FnMut(&Env<'p>, &[Value]) -> R<bool>,
    ) -> R<bool> {
        // FcnParams creates every enumerator before inspecting the first key.
        // Even a domain past an empty one must sort, and must sort only once
        let domains = sets
            .iter()
            .map(|s| Members::normalized(s, self.budget()))
            .collect::<R<Vec<_>>>()?;
        self.each_domain_key(binds, &domains, env, keys, f)
    }

    fn each_domain_key(
        &self,
        binds: &'p [Bind],
        domains: &[Members],
        env: &Env<'p>,
        keys: &mut Vec<Value>,
        f: &mut dyn FnMut(&Env<'p>, &[Value]) -> R<bool>,
    ) -> R<bool> {
        let Some((b, rest)) = binds.split_first() else {
            return f(env, keys);
        };
        let members = &domains[0];
        let go = |x: &Value,
                  keys: &mut Vec<Value>,
                  f: &mut dyn FnMut(&Env<'p>, &[Value]) -> R<bool>|
         -> R<bool> {
            let env2 = push(env, destructure_slots(b, x)?);
            keys.push(x.clone());
            let more = self.each_domain_key(rest, &domains[1..], &env2, keys, f)?;
            keys.pop();
            Ok(more)
        };
        let budget = self.budget();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            if !go(&x, keys, f)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A nested operand needs a value slot even for an unapplied lambda
    fn eval_component(&self, x: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        match self.eval_lazy_mode(x, env, cx, FunctionTarget::KeepLazy)? {
            Callable::Val(v, _) => Ok(v),
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
            } => self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                binds,
                sets,
                body,
                env,
                ctx: SnapCtx::from_ctx(state.context(cx)),
                excepts: Vec::new(),
            })),
        }
    }

    fn eval_except(
        &self,
        f: &'p Expr,
        ups: &'p [(Vec<PathEl>, Expr)],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let mut v = self.eval(f, env, cx)?;
        for (path, x) in ups {
            let keys = path
                .iter()
                .map(|el| match el {
                    PathEl::Field(a) => Ok(Value::Str(self.prog.atom(*a).clone())),
                    PathEl::Idx(ix) => {
                        let vs = ix
                            .iter()
                            .map(|i| self.eval(i, env, cx))
                            .collect::<R<Vec<_>>>()?;
                        if vs.len() == 1 {
                            Ok(vs.into_iter().next().expect("one index"))
                        } else {
                            Value::seq(vs, self.budget())
                        }
                    }
                })
                .collect::<R<Vec<_>>>()?;
            // TLC applies the update through the function it changes, `takeExcept`
            v = self
                .except(&v, &keys, x, env, cx)
                .inspect_err(|f| self.raised_on(&v, f))?;
        }
        Ok(v)
    }

    fn except(&self, v: &Value, keys: &[Value], x: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if keys.is_empty() {
            return Ok(v.clone());
        }
        if matches!(v, Value::LazyFun(_)) {
            let mut cur = v.clone();
            for k in keys {
                let Some(next) = self.select_for_except(&cur, k)? else {
                    return Ok(v.clone());
                };
                cur = next;
            }
            let env2 = push(env, vec![Binding::Val(cur)]);
            let new = self.eval(x, &env2, cx)?;
            return self.take_except_val(v, keys, new);
        }
        let Some((k, rest)) = keys.split_first() else {
            return Ok(v.clone());
        };
        let found = v.apply(k, self.budget()).map_err(|f| v.select_fault(k, f));
        let Some(old) = found? else {
            return match (v, k) {
                (v, k) if v.unbuilt() => Err(v.select_fault(k, Fault::eval(""))),
                // the lookup compared every listed key and none matched, whatever the key's
                // kind; only a tuple, a record or an interval tests the kind itself
                (v, _) if keys_listed(v) => Ok(v.clone()),
                (Value::Seq(..), k) if !matches!(k, Value::Int(_)) => Err(Fault::unsupported(
                    format!("EXCEPT at the key {k}, which is not an integer, of {v}"),
                )),
                (Value::Rec(..), k) if !matches!(k, Value::Str(_)) => Err(Fault::unsupported(
                    format!("EXCEPT at the key {k}, which is not a string, of {v}"),
                )),
                // TLC fails a function it holds on an interval at a key that is no integer,
                // but keeps one it applies lazily, which only tests the key against the
                // interval; the interpreter does not tell the two apart
                (Value::Fun(_, Dom::Interval), k) if !matches!(k, Value::Int(_)) => {
                    Err(Fault::unsupported(format!(
                        "EXCEPT at the key {k}, which is not an integer, of the function on an interval {v}"
                    )))
                }
                _ if !v.is_fcn() => Err(Fault::eval(format!(
                    "Attempted to apply EXCEPT to {} {v}, which is not a function",
                    v.describe()
                ))),
                // TLC holds a function of several bounds unbuilt where it applies it
                // (`[F EXCEPT ![k] = e][a]`), and its select fails a key that is no tuple
                // as long as the bounds where the built one compares it as any other key; the
                // interpreter does not tell the two apart
                (Value::Fun(kv, _), k)
                    if kv.first().is_some_and(|(first, _)| {
                        let Value::Seq(names, _) = first else {
                            return false;
                        };
                        kv.iter().all(
                            |(key, _)| matches!(key, Value::Seq(xs, _) if xs.len() == names.len()),
                        ) && !matches!(k, Value::Seq(xs, _) if xs.len() >= names.len())
                    }) =>
                {
                    Err(Fault::unsupported(format!(
                        "EXCEPT at the key {k}, no tuple as long as its keys, of the function on tuples {v}"
                    )))
                }
                // TLC leaves a function unchanged at a key outside its domain
                _ => Ok(v.clone()),
            };
        };
        let new = if rest.is_empty() {
            let env2 = push(env, vec![Binding::Val(old)]);
            self.eval(x, &env2, cx)?.normalized(self.budget())?
        } else {
            self.except(&old, rest, x, env, cx)?
        };
        replace_at(v, k, new, self.budget())
    }

    /// Whether action `a` has a successor from state `s`
    pub(crate) fn enabled(&self, a: &'p Expr, env: &Env<'p>, s: St<'_>) -> R<bool> {
        let mut found = false;
        crate::action::witnesses(self, a, env, s, &mut |_| {
            found = true;
            Ok(false)
        })?;
        Ok(found)
    }

    /// Walks one step of an `EXCEPT` path on `v` (TLC's `Value.select`), returning `Ok(None)`
    /// when `k` is outside `v`'s domain and TLC leaves the function unchanged
    fn select_for_except(&self, v: &Value, k: &Value) -> R<Option<Value>> {
        if let Value::LazyFun(id) = v {
            return self.lazy_fun_select(*id, k);
        }
        let found = v
            .apply(k, self.budget())
            .map_err(|f| v.select_fault(k, f))?;
        if found.is_some() {
            return Ok(found);
        }
        match (v, k) {
            (v, k) if v.unbuilt() => Err(v.select_fault(k, Fault::eval(""))),
            (v, _) if keys_listed(v) => Ok(None),
            (Value::Seq(..), k) if !matches!(k, Value::Int(_)) => Err(Fault::unsupported(format!(
                "EXCEPT at the key {k}, which is not an integer, of {v}"
            ))),
            (Value::Rec(..), k) if !matches!(k, Value::Str(_)) => Err(Fault::unsupported(format!(
                "EXCEPT at the key {k}, which is not a string, of {v}"
            ))),
            (Value::Fun(_, Dom::Interval), k) if !matches!(k, Value::Int(_)) => {
                Err(Fault::unsupported(format!(
                    "EXCEPT at the key {k}, which is not an integer, of the function on an interval {v}"
                )))
            }
            _ if !v.is_fcn() => Err(Fault::eval(format!(
                "Attempted to apply EXCEPT to {} {v}, which is not a function",
                v.describe()
            ))),
            _ => Ok(None),
        }
    }

    /// Applies an already-evaluated `EXCEPT` update `(keys, new)` to `v` (TLC's `Value.takeExcept`)
    fn take_except_val(&self, v: &Value, keys: &[Value], new: Value) -> R<Value> {
        let Some((k, rest)) = keys.split_first() else {
            return Ok(new);
        };
        if let Value::LazyFun(id) = v {
            let pending = self.lazy_funs.borrow()[id.0 as usize].clone();
            return self.alloc_lazy_fun(pending.update(|entry| {
                entry.excepts.push(LazyExcept {
                    path: keys.to_vec(),
                    value: new,
                })
            }));
        }
        let Some(old) = self.select_for_except(v, k)? else {
            return Ok(v.clone());
        };
        let budget = self.budget();
        let updated = if rest.is_empty() {
            new.normalized(budget)?
        } else {
            self.take_except_val(&old, rest, new)?
        };
        replace_at(v, k, updated, budget)
    }

    /// Matches deferred `EXCEPT` entries on a lazy function at key `k`, returning the latest
    /// full replacement (if any) and all deeper suffix updates in forward order
    fn match_excepts(&self, excepts: &[LazyExcept], k: &Value) -> R<ExceptMatch> {
        if excepts.is_empty() {
            return Ok(ExceptMatch {
                replacement: None,
                suffixes: Vec::new(),
            });
        }
        let budget = self.budget();
        let mut replacement = None;
        let mut suffixes_rev = Vec::new();
        for ex in excepts.iter().rev() {
            budget.tick()?;
            if value::eq(&ex.path[0], k, budget)? {
                if ex.path.len() == 1 {
                    replacement = Some(ex.value.clone());
                    break;
                }
                suffixes_rev.push(LazyExcept {
                    path: ex.path[1..].to_vec(),
                    value: ex.value.clone(),
                });
            }
        }
        suffixes_rev.reverse();
        Ok(ExceptMatch {
            replacement,
            suffixes: suffixes_rev,
        })
    }

    /// Only tuple patterns and multiple parameters destructure an argument
    fn argument_tuple<'a>(&self, arg: &'a Value, destructure: bool) -> R<Cow<'a, Value>> {
        if destructure
            && matches!(arg, Value::LazyFun(_))
            && let Some(xs) = self.to_tuple(arg)?
        {
            return Ok(Cow::Owned(Value::tuple(xs)));
        }
        Ok(Cow::Borrowed(arg))
    }

    /// TLC's FcnLambdaValue.toTuple checks each key before selecting its value.
    /// Materializing the graph first would run bodies past a bad key and before EXCEPT
    pub(crate) fn to_tuple(&self, v: &Value) -> R<Option<Items<Value>>> {
        let id = match v {
            Value::Seq(xs, _) => return Ok(Some(xs.clone())),
            Value::LazyFun(id) => *id,
            _ => return Ok(None),
        };
        // TLC can evaluate the whole body again while printing the rejected argument
        let rejected = || {
            let body = self.lazy_funs.borrow()[id.0 as usize].entry().body;
            if crate::load::diagnostic_has_effects(body, self.prog.hir.ops.defs()) {
                Err(Fault::unsupported(
                    "effects in a function TLC prints in a sequence error",
                ))
            } else {
                Ok(None)
            }
        };
        let domain = {
            let arena = self.lazy_funs.borrow();
            let [set] = arena[id.0 as usize].entry().sets.as_slice() else {
                return rejected();
            };
            set.clone()
        };
        let budget = self.budget();
        if matches!(&domain, Value::Lazy(l) if matches!(&**l, Lazy::Interval(..))) {
            value::tlc_size(&domain, budget)?;
        } else if value::definitely_non_enumerable(&domain, budget)? {
            return Err(Fault::eval(
                r"To convert a function of form [x \in S |-> f(x)] to a tuple, the set S must be enumerable.",
            ));
        }
        let keys = Members::normalized(&domain, budget)?;
        let mut xs = Vec::new();
        for i in 0..keys.len() {
            budget.tick()?;
            let k = keys.get(i, budget)?;
            if !matches!(k, Value::Int(n) if n > 0 && n as u128 == i + 1) {
                return rejected();
            }
            let x = self.lazy_fun_select(id, &k)?.ok_or_else(|| {
                Fault::unsupported("a sequence key outside the function's own domain")
            })?;
            budget.push(&mut xs, x)?;
        }
        budget.items(xs).map(Some)
    }

    /// Evaluates a lazy function's base body at `k` (`Ok(None)` when outside the domain),
    /// matching TLC's `FcnLambdaValue.select` / `apply`
    fn eval_lazy_fun_base(
        &self,
        entry: &LazyFunEntry<'p>,
        k: &Value,
        strict_tuple_len: bool,
    ) -> R<Option<Value>> {
        let _g = self.enter()?;
        let budget = self.budget();
        let names: usize = entry
            .binds
            .iter()
            .map(|b| if b.tuple { 1 } else { b.n as usize })
            .sum();
        let mut inner = entry.env.clone();
        let materialized;
        let mut k = k;
        if entry.binds.len() == 1 {
            if !value::member(k, &entry.sets[0], budget).map_err(Fault::demote_module)? {
                return Ok(None);
            }
            let b = &entry.binds[0];
            materialized = self.argument_tuple(k, b.tuple)?;
            k = materialized.as_ref();
            if b.tuple {
                let Value::Seq(xs, _) = k else {
                    return Err(Fault::eval(format!(
                        "In applying a function, the first argument {k} does not match its formal parameter."
                    )));
                };
                if xs.len() != b.n as usize {
                    return Ok(None);
                }
            }
            inner = push(&inner, destructure_slots(b, k)?);
        } else {
            let Some(xs) = self.to_tuple(k)? else {
                return Err(Fault::eval(format!(
                    "In applying a function, the argument list {k} does not match its formal parameter."
                )));
            };
            if xs.len() > names {
                return Err(Fault::unsupported(format!(
                    "applying a function constructor of {names} bounds at the longer tuple \
                     {k}, whose first components TLC binds"
                )));
            }
            if xs.len() < entry.binds.len() {
                return Err(Fault::eval(format!(
                    "Index {} out of bounds for length {}",
                    xs.len(),
                    xs.len()
                )));
            }
            for ((b, part), set) in entry.binds.iter().zip(xs.iter()).zip(&entry.sets) {
                if !value::member(part, set, budget).map_err(Fault::demote_module)? {
                    return Ok(None);
                }
                let arg = self.argument_tuple(part, b.tuple)?;
                let part = arg.as_ref();
                if b.tuple {
                    let Value::Seq(parts, _) = part else {
                        return Err(Fault::eval(format!(
                            "In applying a function, the argument {part} does not match its formal parameter."
                        )));
                    };
                    if parts.len() != b.n as usize {
                        if strict_tuple_len {
                            return Err(Fault::eval(format!(
                                "In applying a function, the argument {part} does not match its formal parameter."
                            )));
                        }
                        return Ok(None);
                    }
                }
                inner = push(&inner, destructure_slots(b, part)?);
            }
        }
        let cx = entry.ctx.as_ctx();
        let (body, inner) = self.bound_entry(entry.body, &inner, k, &entry.sets)?;
        let res = self.eval(body, &inner, &cx).map_err(Fault::demote_module)?;
        Ok(Some(res))
    }

    /// `f[k]` for a lazy function (TLC's `FcnLambdaValue.select`): `Ok(None)` outside domain
    fn lazy_fun_select(&self, id: value::LazyFunId, k: &Value) -> R<Option<Value>> {
        let pending = self.lazy_funs.borrow()[id.0 as usize].clone();
        let entry = pending.entry();
        let matched = self.match_excepts(&entry.excepts, k)?;
        let mut res = match matched.replacement {
            Some(v) => v,
            None => match self.eval_lazy_fun_base(entry, k, false)? {
                Some(v) => v,
                None => return Ok(None),
            },
        };
        for ex in matched.suffixes {
            res = self.take_except_val(&res, &ex.path, ex.value)?;
        }
        Ok(Some(res))
    }

    /// `f[k]` for a lazy function (TLC's `FcnLambdaValue.apply`): errors outside domain
    fn lazy_fun_apply(&self, id: value::LazyFunId, k: &Value) -> R<Value> {
        let pending = self.lazy_funs.borrow()[id.0 as usize].clone();
        let entry = pending.entry();
        let matched = self.match_excepts(&entry.excepts, k)?;
        let mut res = match matched.replacement {
            Some(v) => v,
            None => match self.eval_lazy_fun_base(entry, k, true)? {
                Some(v) => v,
                None => {
                    let mut ks = String::new();
                    k.write_tla(&mut ks);
                    let ppr_k = crate::formats::ppr(&ks);
                    // TLC raises a function's miss where it is, even for one its replay built
                    return Err(self.evaluator_fault_formatting(&[k], format!(
                        "In applying the function,\nthe first argument is:\n{ppr_k}\nwhich is not in its domain.\n"
                    )));
                }
            },
        };
        for ex in matched.suffixes {
            res = self.take_except_val(&res, &ex.path, ex.value)?;
        }
        Ok(res)
    }
}

impl<'p> value::LazyEval for Machine<'p> {
    fn filter_member(&self, id: value::LazyFilterId, x: &Value) -> R<bool> {
        let _g = self.enter()?;
        let entry = self.lazy_filters.borrow()[id.0 as usize].clone();
        let budget = self.budget();
        if !value::member(x, &entry.set, budget).map_err(Fault::demote_module)? {
            return Ok(false);
        }
        let slots = destructure_slots(entry.bind, x)?;
        let env2 = push(&entry.env, slots);
        let cx = entry.ctx.as_ctx();
        self.bool(entry.body, &env2, &cx)
            .map_err(Fault::demote_module)
    }

    fn filter_base(&self, id: value::LazyFilterId) -> R<Value> {
        Ok(self.lazy_filters.borrow()[id.0 as usize].set.clone())
    }

    fn filter_materialize(&self, id: value::LazyFilterId) -> R<Value> {
        let out = self.filter_walk(id, true)?;
        Value::set_unsized(out, self.budget(), false)
    }

    fn filter_elements(&self, id: value::LazyFilterId) -> R<Items<Value>> {
        let out = self.filter_walk(id, false)?;
        self.budget().items(out)
    }

    fn filter_is_empty(&self, id: value::LazyFilterId) -> R<bool> {
        let _g = self.enter()?;
        let entry = self.lazy_filters.borrow()[id.0 as usize].clone();
        let budget = self.budget();
        let non_enum = match &entry.set {
            Value::Set(_) => false,
            Value::Lazy(l) => matches!(&**l, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_)),
            _ => true,
        };
        if non_enum {
            return Err(Fault::eval(format!(
                "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
                entry.set
            )));
        }
        let members = Members::of(&entry.set, budget)?;
        let cx = entry.ctx.as_ctx();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            let env2 = push(&entry.env, destructure_slots(entry.bind, &x)?);
            if self
                .bool(entry.body, &env2, &cx)
                .map_err(Fault::demote_module)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn fun_domain(&self, id: value::LazyFunId) -> R<Value> {
        let funs = self.lazy_funs.borrow();
        let entry = funs[id.0 as usize].entry();
        if entry.sets.len() == 1 {
            Ok(entry.sets[0].clone())
        } else {
            Ok(Value::Lazy(LazySet::new(Lazy::Product(entry.sets.clone()))))
        }
    }

    fn fun_select(&self, id: value::LazyFunId, k: &Value) -> R<Option<Value>> {
        self.lazy_fun_select(id, k)
    }

    fn fun_materialize(&self, id: value::LazyFunId) -> R<Value> {
        let _g = self.enter()?;
        let pending = self.lazy_funs.borrow()[id.0 as usize].clone();
        pending.materialize(|entry| {
            let budget = self.budget();
            // TLC's `FcnLambdaValue.toFcnRcd` calls `this.params.size()` first, raising a
            // runtime error on non-enumerable domains or 32-bit product overflow
            let mut total = 1u64;
            for set in &entry.sets {
                let sz = value::tlc_size(set, budget)?;
                total = total.saturating_mul(sz);
                if total > *self.prog.integers.range().end() as u64 {
                    if self.prog.integers == crate::IntegerPolicy::Math {
                        return Err(Fault::unsupported(
                            "function domain size exceeds the signed 64-bit range",
                        ));
                    }
                    return Err(Fault::eval(
                        "Overflow when computing the number of elements in a function's domain",
                    ));
                }
            }
            let cx = entry.ctx.as_ctx();
            let mut built = self.build_func_cons_eager(
                entry.binds,
                &entry.sets,
                entry.body,
                &entry.env,
                &cx,
                FunctionBuild::Force,
            )?;
            for ex in entry.excepts {
                built = self.take_except_val(&built, &ex.path, ex.value)?;
            }
            Ok(built)
        })
    }
}

/// Whether `v`, stored as a tuple or a record, is a function TLC built on listed keys: its lookup
/// compares a key with each of them, where a tuple, a record or a function on an interval first
/// tests the key's kind
fn keys_listed(v: &Value) -> bool {
    matches!(v, Value::Seq(..) | Value::Rec(..))
        && v.fcn_spec()
            .is_some_and(|spec| spec.kind == FcnKind::DomainFcn)
}

/// Resets the evaluation depth when an evaluation returns
pub(crate) struct DepthGuard<'a>(&'a Cell<u32>);

impl Drop for DepthGuard<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() - 1);
    }
}

/// The frame of a LET's definitions
pub(crate) fn let_frame<'p>(g: &'p LetGroup, env: &Env<'p>, from: LetFrom) -> Env<'p> {
    push(
        env,
        g.defs
            .iter()
            .map(|d| Binding::Let(d, from, Memo::default()))
            .collect(),
    )
}

impl<'p> Machine<'p> {
    fn function_helper(
        &self,
        body: &'p Expr,
        env: &Env<'p>,
        unbound: usize,
    ) -> Option<EntryHelper<'p>> {
        let suffix = warpspec_syntax::lower::FUNCTION_APP;
        match &body.kind {
            ExprKind::CallLocal(slot, _) => {
                let (Binding::Let(def, ..), frame) = lookup(
                    env,
                    LocalSlot {
                        depth: slot.depth.checked_sub(u32::try_from(unbound).ok()?)?,
                        ..*slot
                    },
                ) else {
                    return None;
                };
                def.name.ends_with(suffix).then(|| EntryHelper {
                    body: &def.body,
                    params: &def.params,
                    scope: Some(frame.clone()),
                    recursive: def.recursive,
                })
            }
            ExprKind::Call(id, _) => {
                let def = &self.prog.hir.ops[*id];
                def.name.ends_with(suffix).then(|| EntryHelper {
                    body: &def.body,
                    params: &def.params,
                    scope: None,
                    recursive: def.rec_dom_owner.is_some(),
                })
            }
            _ => None,
        }
    }

    // only the constructor's own call has already checked its key. A nested
    // constructor may call the same private operator at a different key
    fn bound_entry(
        &self,
        body: &'p Expr,
        inner: &Env<'p>,
        key: &Value,
        sets: &[Value],
    ) -> R<(&'p Expr, Env<'p>)> {
        if let Some(helper) = self.function_helper(body, inner, 0) {
            let owns = |expr: &Expr| matches!(&expr.kind, ExprKind::FuncCons(_, entry) if std::ptr::eq(entry.as_ref(), body));
            let own = match &helper.scope {
                Some(frame) => frame
                    .slots
                    .iter()
                    .any(|binding| matches!(binding, Binding::Let(owner, ..) if owns(&owner.body))),
                None => self.prog.hir.ops.iter().any(|(_, owner)| owns(&owner.body)),
            };
            if own {
                let (leading, _) = self.instance_args(&helper, body, inner)?;
                let domain = helper.recursive.then(|| {
                    Rc::new(Activation {
                        helper: helper.body,
                        sets: sets.to_vec(),
                    })
                });
                return function_entry(helper.body, helper.scope, leading, key.clone(), domain);
            }
        }
        Ok((body, inner.clone()))
    }

    /// Reuses the domain of the active recursive function, including its effects
    pub(crate) fn recursive_entry(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Option<RecursiveEntry<'p>>> {
        let Some(helper) = self
            .function_helper(e, env, 0)
            .filter(|helper| helper.recursive)
        else {
            return Ok(None);
        };
        let mut at = env;
        while let Some(frame) = at {
            if let Some(domain) = &frame.activation
                && std::ptr::eq(domain.helper, helper.body)
                && match (&frame.next, &helper.scope) {
                    (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                    (None, None) => true,
                    _ => false,
                }
            {
                let (leading, arg) = self.instance_args(&helper, e, env)?;
                let key = self.eval(arg, env, cx)?;
                self.check_function_key(&key, &domain.sets)?;
                let state = match &e.kind {
                    ExprKind::Call(id, _) => self
                        .prog
                        .hir
                        .ops
                        .saved_domain_owner(*id)
                        .map_or(EntryState::Use, |owner| self.entry_state(owner)),
                    _ => EntryState::Use,
                };
                let (body, env) = function_entry(
                    helper.body,
                    helper.scope,
                    leading,
                    key,
                    Some(domain.clone()),
                )?;
                return Ok(Some(RecursiveEntry { body, env, state }));
            }
            at = &frame.next;
        }
        Ok(None)
    }

    /// The parameters of the INSTANCE a function belongs to, which its helper takes before the
    /// key, as the entry in `env` holds them, with the key's own expression
    fn instance_args(
        &self,
        helper: &EntryHelper<'p>,
        call: &'p Expr,
        env: &Env<'p>,
    ) -> R<(Vec<Binding<'p>>, &'p Expr)> {
        let (ExprKind::CallLocal(_, args) | ExprKind::Call(_, args)) = &call.kind else {
            return Err(Fault::unsupported("unexpected function entry"));
        };
        let Some((key, leading)) = args
            .split_last()
            .filter(|_| args.len() == helper.params.len())
        else {
            return Err(Fault::unsupported("unexpected recursive function arity"));
        };
        let leading = leading
            .iter()
            .zip(helper.params)
            .map(|(a, &arity)| {
                if arity > 0 {
                    return self.operator_argument(a, env).map(Binding::Op);
                }
                let ExprKind::Local(slot) = a.kind else {
                    return Ok(Binding::Arg(a, env.clone(), Memo::default()));
                };
                Ok(match &lookup(env, slot).0 {
                    Binding::Val(v) => Binding::Val(v.clone()),
                    Binding::Thunk(x, at) => Binding::Thunk(x, at.clone()),
                    // each entry passes the parameter on to the next, so naming the one it was
                    // passed keeps a deep recursion from reading it through every entry
                    Binding::Arg(x, at, _) if matches!(x.kind, ExprKind::Local(_)) => {
                        Binding::Arg(x, at.clone(), Memo::default())
                    }
                    _ => Binding::Arg(a, env.clone(), Memo::default()),
                })
            })
            .collect::<R<_>>()?;
        Ok((leading, key))
    }
}

/// The private operator holding one entry of a function definition (`f!app`)
struct EntryHelper<'p> {
    body: &'p Expr,
    /// The arity of each parameter: those of the INSTANCE the function belongs to, then the key
    params: &'p [u32],
    /// The frame of the LET that defines it, or none for a definition of a module
    scope: Env<'p>,
    recursive: bool,
}

struct Activation<'p> {
    helper: &'p Expr,
    sets: Vec<Value>,
}

fn function_entry<'p>(
    helper: &'p Expr,
    scope: Env<'p>,
    leading: Vec<Binding<'p>>,
    key: Value,
    activation: Option<Rc<Activation<'p>>>,
) -> R<(&'p Expr, Env<'p>)> {
    let result = helper
        .function_result()
        .ok_or_else(|| Fault::unsupported("unexpected function guard"))?;
    let mut slots = leading;
    slots.push(Binding::Val(key));
    let mut frame = Frame::new(slots, scope);
    frame.activation = activation;
    Ok((result, Some(Rc::new(frame))))
}

/// An action application either tests a built entry or walks a lambda's body
pub(crate) enum ActionApplication<'p> {
    Value(Value),
    Walk(&'p Expr, Env<'p>),
}

impl<'p> Machine<'p> {
    /// Function keys are eager, in order, unlike operator arguments
    fn function_key(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        self.beside_target(|| match args {
            [a] => self.eval(a, env, cx),
            _ => Value::seq(
                args.iter()
                    .map(|a| self.eval(a, env, cx))
                    .collect::<R<_>>()?,
                self.budget(),
            ),
        })
    }

    /// Match a function key against a lambda constructor's bounds, refusing over-long tuple keys
    /// whose prefix TLC binds silently
    fn bind_lambda_key(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        fenv: &Env<'p>,
        key: &Value,
        domain_miss: impl FnOnce(&Value) -> Fault,
    ) -> R<(Value, Env<'p>)> {
        // the key's part for each bound: the key itself for one, else its components
        // TLC takes one component of the key for each name, or tuple, it binds
        let names: usize = binds
            .iter()
            .map(|b| if b.tuple { 1 } else { b.n as usize })
            .sum();
        let key = self.argument_tuple(key, names > 1)?;
        let parts: Vec<Value> = match (binds.len(), key.as_ref()) {
            (_, Value::Seq(xs, _)) if names > 1 && xs.len() > names => {
                return Err(Fault::unsupported(format!(
                    "applying a function constructor of {names} bounds at the longer tuple \
                     {key}, whose first components TLC binds"
                )));
            }
            (1, k) => vec![k.clone()],
            (n, Value::Seq(xs, _)) if xs.len() == n => xs.to_vec(),
            _ => return Err(domain_miss(&key)),
        };
        let mut inner = fenv.clone();
        for ((b, part), set) in binds.iter().zip(&parts).zip(sets) {
            if !value::member(part, set, self.budget())? {
                return Err(domain_miss(&key));
            }
            inner = push(
                &inner,
                destructure_slots(b, self.argument_tuple(part, b.tuple)?.as_ref())?,
            );
        }
        Ok((key.into_owned(), inner))
    }

    /// Tool.getInitStatesAppl builds reducible constructors before the key
    /// while getNextStatesApplSwitch requests KeepLazy on the target alone
    pub(crate) fn action_application(
        &self,
        f: &'p Expr,
        control: FunctionTarget,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<ActionApplication<'p>> {
        let _lazy = self.enter_lazy();
        let target = self.action_target(f, env, || match control {
            FunctionTarget::Reduce => self.eval_lazy_mode(f, env, cx, control),
            FunctionTarget::KeepLazy => self.eval_target(f, env, cx),
        })?;
        let (binds, sets, body, fenv) = match target {
            // an action walks the entry on the step being built, not on the function's state
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state: _,
            } => (binds, sets, body, env),
            Callable::Val(Value::LazyFun(id), _)
                if self.lazy_funs.borrow()[id.0 as usize]
                    .entry()
                    .excepts
                    .is_empty() =>
            {
                let LazyFunEntry {
                    binds,
                    sets,
                    body,
                    env,
                    ..
                } = self.lazy_funs.borrow()[id.0 as usize].entry().clone();
                (binds, sets, body, env)
            }
            Callable::Val(ref v, _)
                if v.runtime_class() == RuntimeClass::FcnLambda && self.target_forks(f, env) =>
            {
                return Err(Fault::unsupported(
                    "an action through a stored unbuilt function",
                ));
            }
            Callable::Val(..) => {
                let Callable::Val(v, _) = self.apply_callable(target, args, env, cx, None)? else {
                    unreachable!("a built function returns a value")
                };
                return Ok(ActionApplication::Value(v));
            }
        };
        let arg = self.function_key(args, env, cx)?;
        let (arg, out) = self.bind_lambda_key(binds, &sets, &fenv, &arg, |k| {
            Fault::eval(format!(
                "In applying a function, the argument {k} is not in its domain"
            ))
        })?;
        let (body, inner) = self.bound_entry(body, &out, &arg, &sets)?;
        Ok(ActionApplication::Walk(body, inner))
    }
}

/// The members of a set value in one of TLC's enumeration orders, an interval kept as its
/// ends. [`Members::of`] is TLC's `elements()`, which a membership assignment `x' \in S`
/// walks; [`Members::normalized`] is TLC's `Ordering.NORMALIZED`, which `CHOOSE` and every
/// bounded quantifier walk
pub(crate) enum Members {
    Interval(i64, u128),
    /// `SUBSET` of a listed set, each subset made when it is reached, so a search that stops
    /// at a limit never lists them all
    Subset(Items<Value>, u128),
    /// `[D -> R]` with non-empty sorted `dom` and non-empty `rng`, enumerated lazily without
    /// materializing all `|R|^|D|` functions (last domain key changes fastest). Preserves
    /// repeats and element order when `rng` is an unreduced union (`!rng.sorted()`).
    FunSet {
        dom: Items<Value>,
        dom_form: Dom,
        rng: Box<Members>,
        len: u128,
    },
    /// `[f1 : S1, ...]` with fields sorted by `Atom`, enumerated lazily without materializing
    /// all records (last field changes fastest). Preserves repeats when any field set is
    /// unsorted (`!s.sorted()`).
    RecSet {
        fields: Vec<Atom>,
        sets: Vec<Members>,
        len: u128,
    },
    /// `S1 \X S2 \X ...` enumerated lazily without materializing all tuples (last factor
    /// changes fastest). Preserves raw repeats and order when any factor is unsorted
    /// (`!s.sorted()`), and computes raw length in O(k) time before `-maxSetSize` checks.
    Product {
        sets: Vec<Members>,
        len: u128,
    },
    /// A lazy union `a \cup b` whose sides are enumerated in order without deduplicating, as
    /// TLC's `SetCupValue.Enumerator` does
    Pair(Box<Members>, Box<Members>),
    Listed(Items<Value>),
    /// Members in TLC's `elements()` order, unsorted and with repeats, as a filter,
    /// intersection or difference built over a lazy union meets them
    Walk(Items<Value>),
    /// A lazy filter's prefix of passing members before the element whose predicate raised
    /// `fault`: yields `passed` on demand and raises `fault` only if walked past `passed`
    PrefixFault(value::FilterPrefix),
}

/// Mirrors TLC's `Value.isEmpty()` (`Value.java:150-245`): delegates all non-`Cup`/`Diff`
/// leaf sets to [`value::tlc_is_empty`] so interval bounds, unreduced sets, and failed
/// filters stay owned in one place, while checking `Cup` via `Members::of` + element `0`
/// (matching `SetCupValue$Enumerator.<init>()` + `nextElement() == null`).
fn value_is_empty(v: &Value, budget: value::Budget<'_>) -> R<bool> {
    if let Value::Lazy(l) = v {
        match &**l {
            Lazy::FunSet(d, r) => {
                return Ok(!value_is_empty(d, budget)? && value_is_empty(r, budget)?);
            }
            Lazy::RecSet(fs) => {
                // TLC's `SetOfRcdsValue` sorts fields by `UniqueString` intern order (`Atom::cmp`)
                // on construction, so `isEmpty()` inspects fields in interned order, not written order.
                let mut order: Vec<usize> = (0..fs.len()).collect();
                order.sort_by(|&i, &j| fs[i].0.cmp(&fs[j].0));
                for i in order {
                    if value_is_empty(&fs[i].1, budget)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            Lazy::Product(ss) => {
                for s in ss {
                    if value_is_empty(s, budget)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            Lazy::Cup(..) => {
                let m = Members::of(v, budget)?;
                if m.len() == 0 {
                    return Ok(true);
                }
                let _ = m.get(0, budget)?;
                return Ok(false);
            }
            Lazy::Cap(..) | Lazy::Diff(..) | Lazy::Filter(_) => {
                return Ok(v.members_for_enum(budget)?.is_empty());
            }
            _ => {}
        }
    }
    value::tlc_is_empty(v, budget)
}

impl Members {
    /// The members in TLC's `elements()` order: a lazy union's sides one after the other,
    /// a member of both met twice, and huge `SUBSET` / `[D -> R]` / `[f : S]` / `S \X T`
    /// walked lazily without materializing all members
    pub(crate) fn of(set: &Value, budget: value::Budget<'_>) -> R<Self> {
        Self::walk(set, budget, false)
    }

    fn walk(set: &Value, budget: value::Budget<'_>, fresh_unions: bool) -> R<Self> {
        if let Value::Lazy(l) = set {
            match &**l {
                Lazy::Interval(a, z) => {
                    let len = if z < a {
                        0
                    } else {
                        (*z as i128 - *a as i128 + 1) as u128
                    };
                    return Ok(Self::Interval(*a, len));
                }
                Lazy::Subset(s) => {
                    // `SubsetValue.elementsNormalized` lists its base with `toSetEnum`, whose
                    // growing vector -maxSetSize bounds
                    let base = s.normalized_members(budget).map_err(|f| l.caught(f))?;
                    if base.len() < 63 {
                        let len = 1u128 << base.len();
                        return Ok(Self::Subset(base, len));
                    }
                }
                Lazy::FunSet(d, r) => {
                    // Check `isEmpty()` first (`SetOfFcnsValue.elements()` checks domain then range,
                    // handling `[Nat -> {}]` and `[F -> {}]` without enumerating domain while
                    // raising errors on invalid domains such as `[[1 -> {0}] -> {}]`).
                    if value_is_empty(set, budget)? {
                        return Ok(Self::Listed(Items::small(Vec::new())));
                    }
                    // `SetOfFcnsValue$Enumerator` lists its domain with `toSetEnum`, whose growing
                    // vector -maxSetSize bounds, and walks its range raw
                    let dom = d.normalized_members(budget)?;
                    if dom.is_empty() {
                        return Ok(Self::Listed(Items::small(vec![value::fun_sorted(
                            Vec::new(),
                            Dom::of(d),
                            budget,
                        )?])));
                    }
                    let rng = Self::of(r, budget)?;
                    if rng.len() == 0 {
                        return Ok(Self::Listed(Items::small(Vec::new())));
                    }
                    if rng.has_prefix_fault() {
                        return Err(Fault::unsupported(
                            "enumerating a function set whose range is a lazy filtered set whose \
                             predicate fails, whose lookahead order depends on TLC's enumerator",
                        ));
                    }
                    if let Ok(exp) = u32::try_from(dom.len())
                        && let Some(len) = rng.len().checked_pow(exp)
                    {
                        return Ok(Self::FunSet {
                            dom,
                            dom_form: Dom::of(d),
                            rng: Box::new(rng),
                            len,
                        });
                    }
                }
                Lazy::RecSet(fs) => {
                    if value_is_empty(set, budget)? {
                        return Ok(Self::Listed(Items::small(Vec::new())));
                    }
                    // Sort fields by `UniqueString` intern order before calling `Members::of`,
                    // matching `SetOfRcdsValue$Enumerator.<init>()`.
                    let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
                    ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
                    let mut pairs: Vec<(Atom, Members)> = Vec::with_capacity(ordered.len());
                    for (a, s) in ordered {
                        let m = Self::of(s, budget)?;
                        if m.len() == 0 {
                            return Ok(Self::Listed(Items::small(Vec::new())));
                        }
                        if m.has_prefix_fault() {
                            return Err(Fault::unsupported(
                                "enumerating a record set containing a lazy filtered set whose \
                                 predicate fails, whose lookahead order depends on TLC's enumerator",
                            ));
                        }
                        pairs.push((a.clone(), m));
                    }
                    let len = pairs
                        .iter()
                        .try_fold(1u128, |acc, (_, s)| acc.checked_mul(s.len()));
                    if let Some(len) = len {
                        let (fields, sets) = pairs.into_iter().unzip();
                        return Ok(Self::RecSet { fields, sets, len });
                    }
                }
                Lazy::Cup(a, b, listed) => {
                    if listed.known() {
                        return Ok(Self::Listed(set.members(budget)?));
                    }
                    let ma = Self::walk(a, budget, fresh_unions)?;
                    let mb = Self::walk(b, budget, fresh_unions)?;
                    return Ok(Self::Pair(Box::new(ma), Box::new(mb)));
                }
                Lazy::Product(ss) => {
                    let product = Self::product(l, ss, budget)?;
                    if product.has_prefix_fault() {
                        return Err(Fault::unsupported(
                            "enumerating a Cartesian product containing a lazy filtered set \
                                 whose predicate fails, whose lookahead order depends on TLC's \
                                 enumerator",
                        ));
                    }
                    return Ok(product);
                }
                Lazy::Union(s) => {
                    return Self::of_union(set, s, budget, fresh_unions);
                }
                // TLC sorts an unsorted set enumeration to walk it
                Lazy::Unreduced(_, _, value::Origin::Enum) => {}
                Lazy::Unreduced(xs, value::Walk::Elements, _) => {
                    return Ok(Self::Walk(xs.clone()));
                }
                Lazy::Held(xs, Value::Lazy(hl)) => match &**hl {
                    Lazy::Union(s) => {
                        let raw = Self::of_union(set, s, budget, false)?;
                        if raw.len() != xs.len() as u128 {
                            return Err(value::union_walk_refused(set));
                        }
                        for j in 0..raw.len() {
                            if raw.get(j, budget)? != xs[j as usize] {
                                return Err(value::union_walk_refused(set));
                            }
                        }
                    }
                    Lazy::Cup(a, b, listed) => {
                        if listed.known() {
                            return Ok(Self::Listed(xs.clone()));
                        }
                        let ma = Self::of(a, budget)?;
                        let mb = Self::of(b, budget)?;
                        let total = ma.len().saturating_add(mb.len());
                        let mut same = total == xs.len() as u128;
                        if same {
                            let mut idx = 0usize;
                            for side in [&ma, &mb] {
                                for j in 0..side.len() {
                                    if side.get(j, budget)? != xs[idx] {
                                        same = false;
                                        break;
                                    }
                                    idx += 1;
                                }
                                if !same {
                                    break;
                                }
                            }
                        }
                        if !same {
                            return Err(Fault::unsupported(format!(
                                "the union {set} kept inside a value or state, which TLC \
                                 walks as written and with repeats until it converts it \
                                 in place"
                            )));
                        }
                    }
                    _ => {}
                },
                Lazy::FailedFilter(_, passed, err) => {
                    return Ok(Self::PrefixFault(value::FilterPrefix::new(
                        passed.clone(),
                        err.clone(),
                    )));
                }
                _ => {}
            }
        }
        Ok(Self::Listed(set.members_for_enum(budget)?))
    }

    /// SetOfTuplesValue.elements catches errors opening the factors, including
    /// the first lookup for isEmpty, before nextElement walks them outside the catch
    fn product(product: &LazySet, ss: &[Value], budget: value::Budget<'_>) -> R<Self> {
        if value_is_empty(&Value::Lazy(product.clone()), budget).map_err(|f| product.caught(f))? {
            return Ok(Self::Listed(Items::small(Vec::new())));
        }
        let mut sets = Vec::with_capacity(ss.len());
        for s in ss {
            let m = Self::of(s, budget).map_err(|f| product.caught(f))?;
            if m.len() == 0 {
                return Ok(Self::Listed(Items::small(Vec::new())));
            }
            sets.push(m);
        }
        let len = sets
            .iter()
            .try_fold(1u128, |n, m| n.checked_mul(m.len()))
            .ok_or_else(|| {
                Fault::unsupported("enumerating a Cartesian product larger than u128")
            })?;
        Ok(Self::Product { sets, len })
    }

    /// Walks `UNION s` in TLC's `UnionValue.elements()` order, accepting a strictly sorted
    /// duplicate-free walk unconditionally, a raw walk when `allow_unsorted` is set (freshly
    /// constructed `UNION`), and refusing otherwise because TLC's walk order changes once it
    /// converts the `UnionValue` in place
    fn of_union(
        set: &Value,
        s: &Value,
        budget: value::Budget<'_>,
        allow_unsorted: bool,
    ) -> R<Self> {
        if !value::walkable(s) {
            return Err(Fault::Sourced(format!(
                "Attempted to enumerate the non-enumerable set {set}"
            )));
        }
        let ms = Self::of(s, budget)?;
        if ms.has_prefix_fault() {
            return Err(Fault::unsupported(
                "enumerating UNION over a lazy filtered set whose predicate fails, whose \
                 lookahead order depends on TLC's enumerator",
            ));
        }
        let mut xs = Vec::new();
        for i in 0..ms.len() {
            budget.tick()?;
            let m = ms.get(i, budget)?;
            if !value::walkable(&m) {
                return Err(Fault::Sourced(format!(
                    "Attempted to enumerate {set}, but member {m} is non-enumerable"
                )));
            }
            let mm = Self::of(&m, budget)?;
            if mm.has_prefix_fault() {
                return Err(Fault::unsupported(
                    "enumerating UNION containing a lazy filtered set whose predicate fails, \
                     whose lookahead order depends on TLC's enumerator",
                ));
            }
            let next_total = (xs.len() as u128).saturating_add(mm.len());
            if next_total > value::LIST_LIMIT as u128 {
                return Err(Fault::unsupported(format!(
                    "listing a set of {next_total} members, more than the interpreter lists"
                )));
            }
            for j in 0..mm.len() {
                budget.tick()?;
                budget.push(&mut xs, mm.get(j, budget)?)?;
            }
        }
        if ms.sorted() && value::strictly_sorted(&xs, budget)? {
            return Ok(Self::Listed(budget.items(xs)?));
        }
        if allow_unsorted && ms.sorted() {
            return Ok(Self::Walk(budget.items(xs)?));
        }
        Err(value::union_walk_refused(set))
    }

    /// The members in TLC's `Ordering.NORMALIZED`, sorted and without repeats, as
    /// `CHOOSE`, `\E`, `\A` and `{e : x \in S}` walk them. TLC's `SubsetValue` walks its
    /// subsets in that order and an interval is in it already; any other set it lists with
    /// `toSetEnum`, whose `ValueVec` enforces `-maxSetSize`
    pub(crate) fn normalized(set: &Value, budget: value::Budget<'_>) -> R<Self> {
        if let Value::Lazy(l) = set {
            match &**l {
                Lazy::Interval(..) | Lazy::Subset(_) => return Self::of(set, budget),
                Lazy::Product(ss) => {
                    // toSetEnum walks every tuple before sorting. Asking a union for
                    // its size here would wrap a later predicate error too early
                    let m = Self::product(l, ss, budget)?;
                    if m.has_prefix_fault() {
                        for i in 0..m.len() {
                            budget.tick()?;
                            m.get(i, budget)?;
                            budget.check_set_size((i + 1).min(u64::MAX as u128) as u64)?;
                        }
                    }
                    budget.check_set_size(m.len().min(u64::MAX as u128) as u64)?;
                    if m.sorted() {
                        return Ok(m);
                    }
                }
                Lazy::FunSet(..) | Lazy::RecSet(..) => {
                    // TLC's `toSetEnum` appends raw elements into a `ValueVec` before sorting
                    // and deduplicating, so `-maxSetSize` bounds the raw element count (`m.len()`),
                    // not only the deduplicated `lazy_len`.
                    if let Some(n) = value::lazy_len(l, budget)? {
                        budget.check_set_size(n)?;
                        let m = Self::of(set, budget)?;
                        budget.check_set_size(m.len().min(u64::MAX as u128) as u64)?;
                        if m.sorted() {
                            return Ok(m);
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(Self::Listed(set.normalized_members(budget)?))
    }

    /// The set of `picked`, members taken from these in order: sorted as they are, unless
    /// a union's sides left them unsorted or repeated
    pub(crate) fn subset(&self, picked: Vec<Value>, budget: value::Budget<'_>) -> R<Value> {
        if self.sorted() {
            return Ok(Value::set_sorted(budget.items(picked)?));
        }
        Value::set_unsized(picked, budget, false)
    }

    /// The set TLC keeps lazy of `picked`, members taken from these in order, built from
    /// `origin`, which keeps the order these were met in where they are unsorted
    pub(crate) fn unreduced(
        &self,
        picked: Vec<Value>,
        origin: Origin,
        budget: value::Budget<'_>,
    ) -> R<Value> {
        Ok(Value::unreduced_walk(
            budget.items(picked)?,
            self.sorted(),
            origin,
        ))
    }

    /// Whether this enumeration wraps a lazy failed filter (`PrefixFault`) whose lookahead
    /// advance order inside compound enumerators (`FunSet`, `RecSet`, `Product`) differs from
    /// on-demand single-element indexing
    fn has_prefix_fault(&self) -> bool {
        match self {
            Self::PrefixFault(_) => true,
            Self::Pair(a, b) => a.has_prefix_fault() || b.has_prefix_fault(),
            Self::FunSet { rng, .. } => rng.has_prefix_fault(),
            Self::RecSet { sets, .. } | Self::Product { sets, .. } => {
                sets.iter().any(Self::has_prefix_fault)
            }
            Self::Listed(_) | Self::Walk(_) | Self::Interval(_, _) | Self::Subset(_, _) => false,
        }
    }

    /// Whether the members are in TLC's order without repeats
    fn sorted(&self) -> bool {
        match self {
            Self::Interval(..) | Self::Subset(..) | Self::Listed(_) => true,
            Self::FunSet { rng, .. } => rng.sorted(),
            Self::RecSet { sets, .. } | Self::Product { sets, .. } => sets.iter().all(Self::sorted),
            Self::Pair(..) | Self::Walk(_) | Self::PrefixFault(_) => false,
        }
    }

    pub(crate) fn len(&self) -> u128 {
        match self {
            Self::Interval(_, n)
            | Self::Subset(_, n)
            | Self::FunSet { len: n, .. }
            | Self::RecSet { len: n, .. }
            | Self::Product { len: n, .. } => *n,
            Self::Pair(a, b) => a.len().saturating_add(b.len()),
            Self::Listed(xs) | Self::Walk(xs) => xs.len() as u128,
            Self::PrefixFault(passed) => passed.len() as u128 + 1,
        }
    }

    pub(crate) fn get(&self, i: u128, budget: value::Budget<'_>) -> R<Value> {
        Ok(match self {
            Self::Interval(a, _) => Value::Int(a + i as i64),
            Self::Subset(base, _) => value::subset_at(base, i as u64),
            Self::FunSet {
                dom, dom_form, rng, ..
            } => {
                let dlen = dom.len();
                let rlen = rng.len();
                let mut rem = i;
                let mut indices = vec![0u128; dlen];
                for j in (0..dlen).rev() {
                    indices[j] = rem % rlen;
                    rem /= rlen;
                }
                let mut kv = budget.vec(dlen)?;
                for (k, ri) in dom.iter().zip(indices) {
                    let v = rng.get(ri, budget)?.normalized(budget)?;
                    kv.push((k.clone(), v));
                }
                value::fun_sorted(kv, *dom_form, budget)?
            }
            Self::RecSet { fields, sets, .. } => {
                let flen = fields.len();
                let mut rem = i;
                let mut indices = vec![0u128; flen];
                for j in (0..flen).rev() {
                    let slen = sets[j].len();
                    indices[j] = rem % slen;
                    rem /= slen;
                }
                let mut rec = budget.vec(flen)?;
                for ((a, s), si) in fields.iter().zip(sets).zip(indices) {
                    let v = s.get(si, budget)?.normalized(budget)?;
                    rec.push((a.clone(), v));
                }
                Value::Rec(budget.items(rec)?, warpspec_tlc_value::RecordForm::Record)
            }
            Self::Product { sets, .. } => {
                let plen = sets.len();
                let mut rem = i;
                let mut indices = vec![0u128; plen];
                for j in (0..plen).rev() {
                    let slen = sets[j].len();
                    indices[j] = rem % slen;
                    rem /= slen;
                }
                let mut vals = budget.vec(plen)?;
                for (s, si) in sets.iter().zip(indices) {
                    let v = s.get(si, budget)?.normalized(budget)?;
                    vals.push(v);
                }
                Value::tuple(budget.items(vals)?)
            }
            Self::Pair(a, b) => {
                let n = a.len();
                if i < n {
                    a.get(i, budget)?
                } else {
                    b.get(i - n, budget)?
                }
            }
            Self::Listed(xs) | Self::Walk(xs) => xs[i as usize].clone(),
            Self::PrefixFault(prefix) => prefix.get(i as usize)?,
        })
    }
}

/// Collects pointwise universal predicates `\A e \in E : P(e)` from a filter body over `E`
/// (which is at `LocalSlot { depth: 0, idx: 0 }`). Returns `false` if any conjunct has another form.
fn collect_subset_forall_preds<'p>(e: &'p Expr, out: &mut Vec<(&'p Bind, &'p Expr)>) -> bool {
    match &e.kind {
        ExprKind::And(xs) => xs.iter().all(|x| collect_subset_forall_preds(x, out)),
        ExprKind::Quant(true, binds, body)
            if binds.len() == 1
                && matches!(
                    binds[0].set.kind,
                    ExprKind::Local(LocalSlot { depth: 0, idx: 0 })
                ) =>
        {
            out.push((&binds[0], body));
            true
        }
        _ => false,
    }
}

/// Whether `e` references the local slot at `(target_depth, target_idx)`.
fn references_slot(e: &Expr, target_depth: u32, target_idx: u32) -> bool {
    match &e.kind {
        ExprKind::Local(s) => s.depth == target_depth && s.idx == target_idx,
        ExprKind::CallLocal(s, args) => {
            (s.depth == target_depth && s.idx == target_idx)
                || args
                    .iter()
                    .any(|a| references_slot(a, target_depth, target_idx))
        }
        ExprKind::Let(g, body) => {
            g.defs.iter().any(|d| {
                let extra = 1 + u32::from(!d.params.is_empty());
                references_slot(&d.body, target_depth + extra, target_idx)
            }) || references_slot(body, target_depth + 1, target_idx)
        }
        ExprKind::Lambda(l) => references_slot(&l.body, target_depth + 1, target_idx),
        ExprKind::Quant(_, bs, body)
        | ExprKind::FuncCons(bs, body)
        | ExprKind::SetMap(body, bs) => {
            bs.iter()
                .any(|b| references_slot(&b.set, target_depth, target_idx))
                || references_slot(body, target_depth + bs.len() as u32, target_idx)
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            references_slot(&b.set, target_depth, target_idx)
                || references_slot(body, target_depth + 1, target_idx)
        }
        ExprKind::Except(g, ups) => {
            references_slot(g, target_depth, target_idx)
                || ups.iter().any(|(path, x)| {
                    path.iter().any(|el| match el {
                        PathEl::Idx(ix) => ix
                            .iter()
                            .any(|i| references_slot(i, target_depth, target_idx)),
                        PathEl::Field(_) => false,
                    }) || references_slot(x, target_depth + 1, target_idx)
                })
        }
        _ => {
            let mut found = false;
            e.each_child(&mut |c| {
                if !found && references_slot(c, target_depth, target_idx) {
                    found = true;
                }
            });
            found
        }
    }
}

/// Whether `e` directly invokes an effectful or non-deterministic builtin (does not follow
/// global calls; `Machine::effects` stays set to `Deferred(FilterPredicate)` so any effect
/// inside a called operator still refuses cleanly).
fn expr_has_effects(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Builtin(
            BuiltinId::Print
            | BuiltinId::PrintT
            | BuiltinId::TlcSet
            | BuiltinId::TlcGet
            | BuiltinId::RandomElement
            | BuiltinId::JavaTime,
            _,
        ) => true,
        ExprKind::Builtin(BuiltinId::Java(j), _) if j.reach() != crate::java::Reach::Pure => true,
        _ => {
            let mut found = false;
            e.each_child(&mut |c| {
                if !found && expr_has_effects(c) {
                    found = true;
                }
            });
            found
        }
    }
}

/// The slots one bound binds for member `x`: the member, or a tuple's parts
pub(crate) fn bind_slots<'p>(b: &Bind, x: &Value) -> R<Vec<Binding<'p>>> {
    // ContextEnumerator requires a TupleValue even when a function has keys 1..n
    if b.tuple && !matches!(x, Value::Seq(_, Dom::Tuple)) {
        return Err(Fault::eval("Argument mismatch in operator application.%1"));
    }
    destructure_slots(b, x)
}

fn destructure_slots<'p>(b: &Bind, x: &Value) -> R<Vec<Binding<'p>>> {
    if !b.tuple {
        return Ok(vec![Binding::Val(x.clone())]);
    }
    match x {
        Value::Seq(xs, _) if xs.len() == b.n as usize => {
            Ok(xs.iter().cloned().map(Binding::Val).collect())
        }
        _ => Err(Fault::eval(format!(
            "Attempted to bind a tuple of {} names to {x}",
            b.n
        ))),
    }
}

/// `f[k]`, an error outside the domain
pub(crate) fn apply(f: &Value, k: &Value, budget: value::Budget<'_>) -> R<Value> {
    f.select(k, budget)
}

/// Function `f` with the value at key `k`, which is in its domain, replaced by `new`, its
/// domain kept in the form it was built in, as TLC's `EXCEPT` keeps it
pub(crate) fn replace_at(f: &Value, k: &Value, new: Value, budget: value::Budget<'_>) -> R<Value> {
    Ok(match f {
        Value::Seq(xs, dom) => {
            let i = k.as_int()? as usize - 1;
            let mut v = budget.vec_of(xs)?;
            v[i] = new;
            Value::Seq(xs.updated(v, budget)?, *dom)
        }
        Value::Rec(fs, form) => {
            let Value::Str(a) = k else {
                unreachable!("a record's key is a string")
            };
            let mut v = budget.vec_of(fs)?;
            if let Some(slot) = v.iter_mut().find(|(n, _)| n == a) {
                slot.1 = new;
            }
            Value::Rec(fs.updated(v, budget)?, *form)
        }
        Value::Fun(kv, dom) => {
            let mut v = budget.vec_of(kv)?;
            for slot in v.iter_mut() {
                if value::eq(&slot.0, k, budget)? {
                    slot.1 = new;
                    break;
                }
            }
            Value::Fun(kv.updated(v, budget)?, *dom)
        }
        _ => unreachable!("only a function has a key in its domain"),
    })
}

/// Refuses a call the resolver built with another number of arguments than the operator takes,
/// before a cached, folded or saved value could answer it
fn check_arity(op: &OpDef, args: &[Expr]) -> R<()> {
    match args.len() == op.params.len() {
        true => Ok(()),
        false => Err(Fault::unsupported(format!(
            "{} applied to {} arguments",
            op.name,
            args.len()
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_sema::hir::Literal;

    #[test]
    fn a_memo_serves_no_key_an_evaluation_would_normalize() {
        let b = value::Budget::TLC32_TEST;
        let names = value::Interner::default();
        let (a, z) = (names.atom("a"), names.atom("z"));
        let written = || {
            Value::insertion_record(
                vec![(z.clone(), Value::Int(1)), (a.clone(), Value::Int(2))],
                b,
            )
            .unwrap()
        };
        let sorted = Value::insertion_record(
            vec![(a.clone(), Value::Int(2)), (z.clone(), Value::Int(1))],
            b,
        )
        .unwrap();
        let memo = StateMemo::new(vec![VarId::from_index(0)], MemoShape::Map);
        let key = |v: &Value| {
            let state = [Value::Set(b.items(vec![v.clone()]).unwrap()), Value::Int(0)];
            MemoKey::capture(&memo, &Ctx::succ(None, St::Full(&state))).expect("a strict key")
        };
        let served = |v: &Value| matches!(memo.lookup(&key(v)), Some(StateResult::Value(_)));

        // a value kept for a record as written serves the same record as written, which the
        // kept evaluation left as it was
        let rec = written();
        memo.put(key(&rec), &Value::Int(7));
        assert!(served(&rec));
        // and that record once normalized in place, which nothing can normalize again
        rec.normalize_order_in(value::Budget::TLC32_TEST).unwrap();
        assert_eq!(key(&rec).stamp.pending(), 0);
        assert!(served(&rec));

        // a value kept for a sorted record never serves an equal record still held as
        // written, which an evaluation could normalize where the kept one could not
        memo.put(key(&sorted), &Value::Int(7));
        assert!(served(&sorted));
        let pending = written();
        assert_eq!(key(&pending).stamp.pending(), 1);
        assert!(!served(&pending));
        pending
            .normalize_order_in(value::Budget::TLC32_TEST)
            .unwrap();
        assert!(served(&pending));

        // an evaluation that normalizes a key keeps nothing
        let memo = StateMemo::new(vec![VarId::from_index(0)], MemoShape::Quantifier);
        let fresh = written();
        let state = [fresh.clone(), Value::Int(0)];
        let before = MemoKey::capture(&memo, &Ctx::succ(None, St::Full(&state))).unwrap();
        assert_eq!(before.stamp.pending(), 1);
        fresh.normalize_order_in(value::Budget::TLC32_TEST).unwrap();
        memo.put(before, &Value::TRUE);
        assert!(memo.last.borrow().is_none());
    }

    #[test]
    fn except_preserves_insertion_order_without_sharing_normalization() {
        let b = value::Budget::TLC32_TEST;
        let f = Value::insertion_function(
            vec![
                (Value::Int(4), Value::Int(1)),
                (Value::Int(2), Value::Int(3)),
            ],
            b,
        )
        .unwrap();
        let updated = replace_at(&f, &Value::Int(2), Value::Int(9), b).unwrap();
        assert_eq!(
            updated.snapshot(b).unwrap().unwrap(),
            vec![
                (Value::Int(4), Value::Int(1)),
                (Value::Int(2), Value::Int(9))
            ]
        );
        updated
            .normalize_order_in(value::Budget::TLC32_TEST)
            .unwrap();
        assert_eq!(updated.insertion_order(), None);
        assert_eq!(f.insertion_order(), Some([1, 0].as_slice()));
    }

    #[test]
    fn except_keeps_non_name_keys_quoted() {
        let names = value::Interner::default();
        let budget = value::Budget::TLC32_TEST;
        let key = Value::Str(names.atom(""));
        let f = Value::fun(
            vec![
                (key.clone(), Value::Int(0)),
                (Value::Str(names.atom("$x")), Value::Int(0)),
            ],
            Dom::Listed,
            budget,
        )
        .unwrap();
        let updated = replace_at(&f, &key, Value::Int(1), budget).unwrap();
        assert_eq!(updated.to_string(), r#"("" :> 1 @@ "$x" :> 0)"#);
    }

    #[test]
    fn normalized_union_walk_keeps_the_predicate_exception() {
        let budget = value::Budget::TLC32_TEST;
        let fault = TlcError::Assert("predicate".into());
        let filter = Value::Lazy(LazySet::new(Lazy::FailedFilter(
            Value::Lazy(LazySet::new(Lazy::Interval(1, 2))),
            Items::small(vec![Value::Int(1)]),
            fault.clone(),
        )));
        let union = Value::Lazy(LazySet::new(Lazy::cup(filter, Value::empty_set())));
        let walk = Members::of(&union, budget).unwrap();
        assert_eq!(walk.get(0, budget).unwrap(), Value::Int(1));
        assert_eq!(walk.get(1, budget).unwrap_err(), fault.to_fault());
        assert!(matches!(Members::normalized(&union, budget), Err(f) if f == fault.to_fault()));
    }

    fn dummy_let_group() -> LetGroup {
        LetGroup {
            defs: vec![LetDef {
                name: "f".into(),
                literal_body: true,
                params: Vec::new(),
                body: Expr::new(ExprKind::Lit(Literal::Int(0))),
                memo: true,
                uses_cfg_replace: false,
                recursive: false,
                instance: Default::default(),
            }],
        }
    }

    #[test]
    fn memo_cached_lambda_breaks_direct_and_nested_rc_cycles() {
        let g_outer = dummy_let_group();
        let g_inner = dummy_let_group();
        let binds: Vec<Bind> = Vec::new();
        let body = Expr::new(ExprKind::Lit(Literal::Int(0)));
        let cyclic: RefCell<Vec<Weak<Frame<'_>>>> = RefCell::new(Vec::new());

        // 1. Direct self-frame cycle: Memo stores CachedEnv::SelfFrame (not recorded in cyclic),
        // stays intact across clear_cyclic_lambda, and drops with strong_count == 0.
        let weak_direct = {
            let env = let_frame(&g_outer, &None, LetFrom::Expression);
            let frame = env.as_ref().expect("let frame");
            if let Binding::Let(_, _, memo) = &frame.slots[0] {
                let lam = Callable::Lambda {
                    binds: &binds,
                    sets: Vec::new(),
                    body: &body,
                    env: env.clone(),
                    state: EntryState::Use,
                };
                memo.put_callable(&Ctx::CONSTANT, &lam, Some(frame), &cyclic);
                assert!(cyclic.borrow().is_empty());
                memo.clear_cyclic_lambda(frame);
                assert!(matches!(
                    memo.get_callable(&Ctx::CONSTANT, value::Budget::TLC32_TEST, Some(frame)),
                    Some(Callable::Lambda { env: Some(ref e), .. }) if Rc::ptr_eq(e, frame)
                ));
            }
            Rc::downgrade(frame)
        };
        assert_eq!(weak_direct.strong_count(), 0);

        // 2. Indirect nested-frame cycle: outer frame memo holds inner frame whose `next` points
        // back to outer frame; `put_callable` records outer in `cyclic`, stays cached while the
        // enclosing lazy evaluation is active, and draining `cyclic` breaks the cycle.
        let (weak_outer, weak_inner) = {
            let outer = let_frame(&g_outer, &None, LetFrom::Expression);
            let inner = let_frame(&g_inner, &outer, LetFrom::Expression);
            let outer_frame = outer.as_ref().expect("outer frame");
            let inner_frame = inner.as_ref().expect("inner frame");
            if let Binding::Let(_, _, memo) = &outer_frame.slots[0] {
                let lam = Callable::Lambda {
                    binds: &binds,
                    sets: Vec::new(),
                    body: &body,
                    env: inner.clone(),
                    state: EntryState::Use,
                };
                memo.put_callable(&Ctx::CONSTANT, &lam, Some(outer_frame), &cyclic);
                assert_eq!(cyclic.borrow().len(), 1);
                assert!(matches!(
                    memo.get_callable(&Ctx::CONSTANT, value::Budget::TLC32_TEST, Some(outer_frame)),
                    Some(Callable::Lambda { env: Some(ref e), .. }) if Rc::ptr_eq(e, inner_frame)
                ));
            }
            let w_outer = Rc::downgrade(outer_frame);
            let w_inner = Rc::downgrade(inner_frame);
            for weak in std::mem::take(&mut *cyclic.borrow_mut()) {
                if let Some(frame) = weak.upgrade() {
                    for slot in &frame.slots {
                        if let Binding::Let(_, _, memo) = slot {
                            memo.clear_cyclic_lambda(&frame);
                        }
                    }
                }
            }
            (w_outer, w_inner)
        };
        assert_eq!(weak_outer.strong_count(), 0);
        assert_eq!(weak_inner.strong_count(), 0);
    }
}
