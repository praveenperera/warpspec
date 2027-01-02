//! Which body an application enters and how deep a recursive one goes
//!
//! TLC keeps `[x \in S |-> e]` unbuilt, so applying one tests the key and evaluates that one
//! entry. The function an application names is followed through labels, arguments and
//! definitions to such a constructor, and only its entry is entered; any other function is
//! evaluated and applied as a value.
//!
//! A recursive definition is unfolded. Where the argument its calls shrink is known, so is the
//! depth; otherwise the stored forms bound it, and a call past that many levels is a trap

#![deny(clippy::wildcard_enum_match_arm)]

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, OpDef, OpId};
use warpspec_sema::startup::Definition;

use super::deep::Call;
use super::entries::Evaluated;
use super::env::{Bound, Callable, Env, lookup};
use super::expansion::Written;
use super::sets::{SetVal, TupleWidth};
use super::value::Demand;
use super::{Halt, MAX_UNFOLD, R, Spec, St, static_bool, unsupported};
use crate::pipeline::analysis::{KeptAs, LoopShape, ProvenShape, RecursionPlan, kept, kept_domain};
use crate::pipeline::core_ir::{ArenaOp, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Sort};
use crate::pipeline::types::DeclineReason;

pub(super) enum TupleUse {
    SingleFormal,
    /// The formals take the first parts of a longer key
    FirstParts,
    /// The graph of a built function has no longer key
    WholeKey,
    /// The formals or the graph read the key, as the function is built or not
    Unsettled,
    /// An update TLC keeps for a function it has not built
    Clause,
    Binding(TupleWidth),
}

/// The constructor a function expression stands for
pub(super) struct Constructor<'a> {
    pub binds: &'a [Bind],
    pub body: &'a Expr,
    pub env: Env<'a>,
    /// Whether TLC constructs it where it is applied, so that no earlier use built it
    pub anew: bool,
    /// The definition startup evaluated it for, where the expression names one
    kept: Option<OpId>,
    /// How the definition that holds it recurses
    plan: Option<RecursionPlan>,
    /// A recursive constructor stays lazy independently of its unfolding plan
    pub recursive: bool,
}

impl<'a> Constructor<'a> {
    pub(super) fn fresh_at(&self, expr: &Expr, env: &Env<'a>) -> bool {
        self.anew
            || matches!(&expr.kind, ExprKind::Local(slot)
            if matches!(lookup(env, *slot), Some((Bound::Let(def), Some(frame)))
                if frame.evaluates_per_use() && matches!(def.body.kind, ExprKind::FuncCons(..))))
    }

    /// This where a tuple, record or name holds the function for more than one use
    pub(super) fn shared(self) -> Self {
        Self {
            anew: false,
            kept: None,
            ..self
        }
    }

    /// A lowered LET function calls its own private helper with the checked key.
    /// Enter its result directly so its CASE guard cannot force the domain again
    fn checked_result(&self) -> Option<&'a Expr> {
        let ExprKind::CallLocal(slot, args) = &self.body.kind else {
            return None;
        };
        if slot.depth as usize != self.binds.len() || args.len() != 1 {
            return None;
        }
        let frame = self.env.as_ref()?;
        let Bound::Let(helper) = frame.slots.get(slot.idx as usize)? else {
            return None;
        };
        // only the defining constructor has checked this key. Calls from a
        // nested constructor or a recursive step still need their own guard
        let owner = helper.name.strip_suffix("!app")?;
        if helper.recursive || helper.params != [0] || !frame.slots.iter().any(|bound| {
            matches!(bound, Bound::Let(def) if def.name == owner
                && matches!(&def.body.kind, ExprKind::FuncCons(_, call) if call.id() == self.body.id()))
        }) {
            return None;
        }
        helper.body.function_result()
    }
}

/// What an applied expression stands for while TLC holds it unbuilt
pub(super) enum Receiver<'a> {
    One(Constructor<'a>),
    /// The arm of an `IF` or `CASE` that TLC takes
    Chosen(ChosenArm<'a>),
    /// Any other expression, in the names it is written in, which TLC evaluates to a function
    Other(&'a Expr, Env<'a>),
}

/// The arms of the `IF` or `CASE` written at `at`, tested in turn
pub(super) struct ChosenArm<'a> {
    pub at: &'a Expr,
    pub env: Env<'a>,
    pub arms: Vec<(&'a Expr, Receiver<'a>)>,
    /// What TLC takes where no test holds
    pub rest: Option<Box<Receiver<'a>>>,
}

impl Receiver<'_> {
    /// The same, which a name's first use evaluated and TLC keeps
    fn kept(self) -> Self {
        match self {
            Self::One(c) => Self::One(Constructor { anew: false, ..c }),
            Self::Chosen(c) => Self::Chosen(ChosenArm {
                arms: (c.arms.into_iter())
                    .map(|(test, arm)| (test, arm.kept()))
                    .collect(),
                rest: c.rest.map(|rest| Box::new(rest.kept())),
                ..c
            }),
            Self::Other(..) => self,
        }
    }

    /// The same, held by the definition `op` where the expression names one
    fn held_by(self, op: Option<OpId>) -> Self {
        match self {
            Self::One(c) => Self::One(Constructor { kept: op, ..c }),
            Self::Chosen(c) => Self::Chosen(ChosenArm {
                arms: (c.arms.into_iter())
                    .map(|(test, arm)| (test, arm.held_by(op)))
                    .collect(),
                rest: c.rest.map(|rest| Box::new(rest.held_by(op))),
                ..c
            }),
            Self::Other(..) => self,
        }
    }
}

/// The one body an application enters
pub(super) struct Entry<'a> {
    pub body: &'a Expr,
    pub env: Env<'a>,
    plan: Option<RecursionPlan>,
    /// As [`Call::constant`]
    constant: bool,
}

/// A recursive definition being unfolded
pub(super) struct Level {
    body: ExprId,
    /// How many more calls the stored forms allow, none where its argument is known
    left: Option<u32>,
    /// How many calls deep the values in `seen` are counted from
    calls: u32,
    /// The values each argument had in those calls, where they are what bounds them
    seen: Vec<Option<ProvenShape>>,
}

impl Level {
    /// The call that enters `body` and may make `left` more
    fn entered(body: ExprId, left: Option<u32>) -> Self {
        Self {
            body,
            left,
            calls: 0,
            seen: Vec::new(),
        }
    }
}

/// What is known of the argument a recursive call shrinks
pub(super) enum Argument {
    /// Its value
    Known(ProvenShape),
    /// One of these, which a definition that shrinks no argument takes once each
    Among(ProvenShape),
    /// How many more calls its stored form allows
    Bounded(u32),
    /// Nothing that ends the calls
    Open,
    /// It is an operator, or evaluating it ends the path
    Stops,
}

impl<'a> Spec<'a> {
    /// The constructor `f` stands for, where it is one TLC holds unbuilt
    pub(super) fn constructor(&mut self, f: &'a Expr, env: &Env<'a>) -> Option<Constructor<'a>> {
        match self.receiver(f, env)? {
            Receiver::One(c) => Some(c),
            Receiver::Chosen(_) | Receiver::Other(..) => None,
        }
    }

    /// What TLC holds of the function of `c` at the operation `at`
    pub(super) fn kept_as(&self, c: &Constructor<'a>, at: Option<ExprId>) -> KeptAs {
        match c.kept {
            _ if c.anew => KeptAs::Unbuilt,
            Some(op) => self.facts.held_functions.at(op, at),
            None => KeptAs::Either,
        }
    }

    /// What the applied `f` stands for, where TLC holds it unbuilt
    pub(super) fn receiver(&mut self, f: &'a Expr, env: &Env<'a>) -> Option<Receiver<'a>> {
        self.receiver_at(f, env, None, 32)
    }

    fn receiver_at(
        &mut self,
        f: &'a Expr,
        env: &Env<'a>,
        plan: Option<RecursionPlan>,
        depth: u32,
    ) -> Option<Receiver<'a>> {
        let next = depth.checked_sub(1)?;
        if let ExprKind::FuncCons(binds, body) = &f.kind {
            return Some(Receiver::One(Constructor {
                binds,
                body,
                env: env.clone(),
                anew: true,
                kept: None,
                plan,
                recursive: self.facts.recursion.recursive_function(f.id()),
            }));
        }
        // the plan of a recursive definition bounds the calls of one body, not of an arm
        if plan.is_none() && self.target == FunctionTarget::KeepLazy {
            if let ExprKind::If(test, yes, no) = &f.kind {
                return self.choice((f, vec![(&**test, &**yes)], Some(&**no)), env, next);
            }
            if let ExprKind::Case(arms, other) = &f.kind {
                let tests = arms.iter().map(|(test, e)| (test, e)).collect();
                return self.choice((f, tests, other.as_deref()), env, next);
            }
        }
        if let ExprKind::Label(x) = &f.kind {
            return self.receiver_at(x, env, plan, next);
        }
        if let ExprKind::Let(g, body) = &f.kind {
            let inner = self.let_env(g, env);
            return self.receiver_at(body, &inner, plan, next);
        }
        if let ExprKind::Local(slot) = &f.kind {
            let shared = match lookup(env, *slot)? {
                (Bound::Lazy(scoped), _) => self.receiver_at(scoped.expr, &scoped.env, None, next),
                (Bound::Let(def), at)
                    if def.params.is_empty() && !self.facts.effects.at(def.body.id()).any() =>
                {
                    let plan = self.facts.recursion.local(def);
                    self.receiver_at(&def.body, &at, plan, next)
                }
                (Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _) => None,
            }?;
            // TLC keeps what a name's first use evaluated
            return Some(shared.kept());
        }
        if let ExprKind::CallLocal(slot, args) = &f.kind {
            let callee = match lookup(env, *slot)? {
                (Bound::Let(def), at) if !def.params.is_empty() => Callable::Let(def, at),
                (Bound::Op(callee), _) => callee,
                (Bound::Let(_) | Bound::Lazy(_) | Bound::Val(_), _) => return None,
            };
            return self.returned(&callee, args, env, next);
        }
        if let ExprKind::Call(op, args) = &f.kind
            && (!args.is_empty() || !kept(self.input, *op))
        {
            let def = &self.input.program.ops[*op];
            // TLC evaluates a constant once, at startup
            let fresh = !args.is_empty() || (!def.constant && !def.startup_reads_state);
            let made = self.returned(&Callable::Global(*op), args, env, next)?;
            let made = made.held_by(args.is_empty().then_some(*op));
            return Some(if fresh { made } else { made.kept() });
        }
        None
    }

    /// The `IF` or `CASE` at `at`, where TLC holds the function of an arm unbuilt
    fn choice(
        &mut self,
        (at, tests, rest): (&'a Expr, Vec<(&'a Expr, &'a Expr)>, Option<&'a Expr>),
        env: &Env<'a>,
        depth: u32,
    ) -> Option<Receiver<'a>> {
        let mut unbuilt = false;
        let mut arm = |e: &'a Expr| match self.receiver_at(e, env, None, depth) {
            Some(receiver) => {
                unbuilt = true;
                receiver
            }
            None => Receiver::Other(e, env.clone()),
        };
        let arms = tests.into_iter().map(|(test, e)| (test, arm(e))).collect();
        let rest = rest.map(|e| Box::new(arm(e)));
        unbuilt.then(|| {
            Receiver::Chosen(ChosenArm {
                at,
                env: env.clone(),
                arms,
                rest,
            })
        })
    }

    /// What calling `callee` returns unbuilt
    fn returned(
        &mut self,
        callee: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        depth: u32,
    ) -> Option<Receiver<'a>> {
        let (effects, wraps) = match callee {
            Callable::Global(op) => {
                let def = &self.input.program.ops[*op];
                let wraps = !def.params.is_empty() && !def.rec_fn;
                (self.facts.effects.op(*op).any(), wraps)
            }
            Callable::Let(def, _) => (self.facts.effects.at(def.body.id()).any(), true),
            Callable::Lambda(l, _) => (self.facts.effects.at(l.body.id()).any(), true),
        };
        // a nonrecursive wrapper can build the entire function in eager mode. Only follow its
        // result when the caller keeps it lazy
        if effects || (wraps && self.target != FunctionTarget::KeepLazy) {
            return None;
        }
        let plan = self.recursion_plan(callee);
        let (body, outer) = self.call_frame(callee, args, env).ok()?;
        self.receiver_at(body, &outer, plan, depth)
    }

    /// The domain of each bound of `c`, none where a name shares the set of the one before it
    pub(super) fn bound_domains(
        &mut self,
        c: &Constructor<'a>,
        target: FunctionTarget,
        st: &St,
    ) -> R<Vec<Option<SetVal<'a>>>> {
        let mut domains = Vec::with_capacity(c.binds.len());
        for b in c.binds {
            if b.shares_set && !domains.is_empty() {
                domains.push(None);
                continue;
            }
            domains.push(Some(match self.kept_domains.get(&b.set.id()) {
                Some(kept) => SetVal::Value(CoreVal::Static(kept.clone())),
                None => self.with_target(target, |s| s.set_val(&b.set, &c.env, st))?,
            }));
        }
        Ok(domains)
    }

    /// The entry of `c` at `args`, written in `env`: TLC's domains first, then the key, then
    /// its test against them
    pub(super) fn entry(
        &mut self,
        c: Constructor<'a>,
        target: FunctionTarget,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Entry<'a>> {
        let mut domains = self.bound_domains(&c, target, st)?;
        let key = self.key(args, env, st, id)?;
        let key = if let [arg] = args
            && (c.recursive || (c.anew && target == FunctionTarget::KeepLazy))
        {
            self.bound_key(key, arg, env, st)
        } else {
            key.value.into()
        };
        let mut last = None;
        let mut inner = c.env.clone();
        if let [b] = c.binds {
            let domain = domains.pop().flatten().expect("one bound has one domain");
            self.in_domain(key.value.clone(), &domain, st, id)?;
            let slots = if b.tuple {
                self.bind_tuple(&key.value, b.n as usize, TupleUse::SingleFormal, id)?
            } else {
                vec![Bound::Val(key.clone())]
            };
            inner = self.push_env(&inner, slots);
        } else {
            let usage = match self.kept_as(&c, id) {
                KeptAs::Unbuilt => TupleUse::FirstParts,
                KeptAs::Built => TupleUse::WholeKey,
                KeptAs::Either => TupleUse::Unsettled,
            };
            self.check_tuple_width(&key.value, c.binds.len(), usage, id)?;
            let mut parts = Vec::with_capacity(c.binds.len());
            for (i, domain) in domains.into_iter().enumerate() {
                let at = self.int(i + 1)?;
                let part = self.apply(key.value.clone(), at, id)?;
                last = domain.or(last);
                let domain = last.as_ref().expect("the first bound has a domain");
                self.in_domain(part.clone(), domain, st, id)?;
                parts.push(part);
            }
            for (b, part) in c.binds.iter().zip(parts) {
                let slots = self.bind_member(b, part, TupleWidth::Exact, id)?;
                inner = self.push_env(&inner, slots);
            }
        }
        if let Some(body) = c.checked_result() {
            return Ok(Entry {
                body,
                env: self.push_env(&c.env, vec![Bound::Val(key)]),
                plan: c.plan,
                constant: false,
            });
        }
        Ok(Entry {
            body: c.body,
            env: inner,
            plan: c.plan,
            constant: false,
        })
    }

    /// The entry `body` of the recursive function `owner` at `key`, tested against the one
    /// domain startup kept
    pub(super) fn kept_entry(
        &mut self,
        (op, owner): (OpId, OpId),
        key: &'a Expr,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Entry<'a>> {
        // TLC evaluates the domain once for every call the function makes to itself
        let domain = match kept_domain(self.input, owner) {
            Some(domain) => SetVal::Value(CoreVal::Static(domain)),
            None => match &self.input.program.ops[owner] {
                OpDef {
                    params,
                    constant: true,
                    body:
                        Expr {
                            kind: ExprKind::FuncCons(binds, _),
                            ..
                        },
                    ..
                } if params.is_empty() && binds.len() == 1 && !binds[0].tuple => {
                    self.set_val(&binds[0].set, &None, st)?
                }
                _ => {
                    return unsupported(
                        DeclineRule::UnsupportedSyntax,
                        "a recursive function without one constant domain",
                    );
                }
            },
        };
        let evaluated = self.evaluated(key, env, st, Demand::Value)?;
        let key = self.bound_key(evaluated, key, env, st);
        self.in_domain(key.value.clone(), &domain, st, id)?;
        Ok(Entry {
            body,
            env: self.push_env(&None, vec![Bound::Val(key)]),
            plan: self.facts.recursion.op(op),
            constant: self.constant_call(op),
        })
    }

    /// Only a member that converts to a tuple of the wrong width produces
    /// Java null. Nonmembers and failed tuple conversions raise ordinary errors.
    pub(super) fn check_tuple_width(
        &mut self,
        key: &CoreVal,
        width: usize,
        usage: TupleUse,
        id: Option<ExprId>,
    ) -> R<()> {
        let wrong = "Attempted to bind a value that is no tuple of as many parts";
        let len = match key {
            CoreVal::Static(c) => {
                let Some(parts) = super::tuple_parts(c) else {
                    return self.fail(FaultCause::EvalError, wrong.into(), id);
                };
                self.int(parts.len())?
            }
            CoreVal::Dynamic(_, Sort::Tuple(xs)) => self.int(xs.len())?,
            CoreVal::Dynamic(_, Sort::Seq(_)) => {
                self.bind(CoreExpr::Unary(CoreUnOp::Len, key.clone()), Sort::Int)
            }
            CoreVal::Dynamic(_, Sort::Dynamic) => {
                self.on_arena(ArenaOp::TupleLen, [key.clone()], id)?
            }
            CoreVal::Dynamic(
                _,
                Sort::Bool | Sort::Int | Sort::Str | Sort::Model | Sort::Symbol | Sort::Set(_),
            ) => return self.fail(FaultCause::EvalError, wrong.into(), id),
            CoreVal::Dynamic(..) => {
                return unsupported(DeclineRule::OperandSort, "a key of parts that is no tuple");
            }
        };
        let want = self.int(width)?;
        let extra = match usage {
            TupleUse::Unsettled => Some((
                self.compare(CoreBinOp::Le, len.clone(), want.clone(), id)?,
                "a key longer than the bounds of a function that another operation may have built",
            )),
            TupleUse::Clause => Some((
                self.eq(len.clone(), want.clone(), id)?,
                "an EXCEPT at a tuple of another width than the function's bounds",
            )),
            TupleUse::Binding(TupleWidth::Unsettled) => Some((
                self.compare(CoreBinOp::Le, len.clone(), want.clone(), id)?,
                "a tuple of names bound to more parts, which TLC reads or refuses by its form",
            )),
            TupleUse::SingleFormal
            | TupleUse::FirstParts
            | TupleUse::WholeKey
            | TupleUse::Binding(TupleWidth::Exact | TupleWidth::AtLeast) => None,
        };
        if let Some((fits, why)) = extra {
            if static_bool(&fits) == Some(false)
                && matches!(usage, TupleUse::Unsettled | TupleUse::Clause)
            {
                return unsupported(DeclineRule::LazyValue, why);
            }
            self.trap_unless(
                fits,
                crate::pipeline::types::TrapReason::Unsupported,
                why,
                id,
            )?;
        }
        let valid = match usage {
            TupleUse::FirstParts | TupleUse::Binding(TupleWidth::AtLeast) => {
                self.compare(CoreBinOp::Ge, len, want, id)?
            }
            TupleUse::SingleFormal
            | TupleUse::WholeKey
            | TupleUse::Unsettled
            | TupleUse::Clause
            | TupleUse::Binding(TupleWidth::Exact | TupleWidth::Unsettled) => {
                self.eq(len, want, id)?
            }
        };
        match usage {
            TupleUse::SingleFormal => self.trap_unless(
                valid,
                crate::pipeline::types::TrapReason::Unsupported,
                "a tuple member of the wrong width makes a lazy function return Java null",
                id,
            ),
            TupleUse::Binding(_)
            | TupleUse::FirstParts
            | TupleUse::WholeKey
            | TupleUse::Clause
            | TupleUse::Unsettled => self.check(valid, FaultCause::EvalError, wrong.into(), id),
        }
    }

    /// The names bound `b` gives the member `x`, a tuple bound's one per part
    pub(super) fn bind_member(
        &mut self,
        b: &Bind,
        x: CoreVal,
        width: TupleWidth,
        id: Option<ExprId>,
    ) -> R<Vec<Bound<'a>>> {
        if !b.tuple {
            return Ok(vec![Bound::value(x)]);
        }
        self.bind_tuple(&x, b.n as usize, TupleUse::Binding(width), id)
    }

    fn bind_tuple(
        &mut self,
        key: &CoreVal,
        width: usize,
        usage: TupleUse,
        id: Option<ExprId>,
    ) -> R<Vec<Bound<'a>>> {
        self.check_tuple_width(key, width, usage, id)?;
        (1..=width)
            .map(|i| self.apply(key.clone(), self.int(i)?, id).map(Bound::value))
            .collect()
    }

    /// Runs `f` in the body of `entry`
    pub(super) fn entered<T>(
        &mut self,
        entry: &Entry<'a>,
        st: &St,
        f: impl FnOnce(&mut Self, &'a Expr, &Env<'a>) -> R<T>,
    ) -> R<T> {
        self.recurse(entry.plan, entry.body, &entry.env, st, f)
    }

    /// The value of the body of `entry`
    pub(super) fn entry_value(&mut self, entry: Entry<'a>, st: &St, d: Demand) -> R<Evaluated> {
        let Entry {
            body,
            env,
            plan,
            constant,
        } = entry;
        match plan {
            Some(plan) => {
                let call = Call {
                    plan,
                    body,
                    env,
                    constant,
                    operator: false,
                };
                self.recursive_value(&call, st, d)
            }
            None => self.unfold(|s| s.evaluated(body, &env, st, d)),
        }
    }

    /// Runs `f` in the body of `c` applied to `args`, which are written in `env`
    pub(super) fn called<T>(
        &mut self,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        f: impl FnOnce(&mut Self, &'a Expr, &Env<'a>) -> R<T>,
    ) -> R<T> {
        let (body, inner) = self.call_frame(c, args, env)?;
        let plan = self.recursion_plan(c);
        self.recurse(plan, body, &inner, st, f)
    }

    pub(super) fn recursion_plan(&self, c: &Callable<'a>) -> Option<RecursionPlan> {
        match c {
            Callable::Global(op) => self.facts.recursion.op(*op),
            Callable::Let(def, _) => self.facts.recursion.local(def),
            Callable::Lambda(..) => None,
        }
    }

    pub(super) fn recurse<T>(
        &mut self,
        plan: Option<RecursionPlan>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        f: impl FnOnce(&mut Self, &'a Expr, &Env<'a>) -> R<T>,
    ) -> R<T> {
        let Some(plan) = plan else {
            return self.unfold(|s| f(s, body, env));
        };
        self.enter_level(plan, body.id(), env, st)?;
        let r = self.unfold(|s| f(s, body, env));
        self.levels.pop();
        r
    }

    /// The operator most of the calls now open belong to
    pub(super) fn most_nested(&self) -> Option<Definition> {
        let calls = |body| self.levels.iter().filter(|l| l.body == body).count();
        let most = self
            .levels
            .iter()
            .map(|l| l.body)
            .max_by_key(|&b| calls(b))?;
        self.input.definitions.definition(most)
    }

    /// Counts the call that enters the body `id` with the arguments in `env`
    fn enter_level(&mut self, plan: RecursionPlan, id: ExprId, env: &Env<'a>, st: &St) -> R<()> {
        let level = self.next_level(plan, id, env, st)?;
        self.levels.push(level);
        Ok(())
    }

    /// Whether the definition with the body `id` is being unfolded
    pub(super) fn unfolding(&self, id: ExprId) -> bool {
        self.nested(id) > 0
    }

    /// How many calls of the definition with the body `id` are around this point
    pub(super) fn nested(&self, id: ExprId) -> usize {
        self.levels.iter().filter(|l| l.body == id).count()
    }

    /// The refusal of a call of the definition with the body `id` that nothing ends
    fn too_deep<T>(&self, id: ExprId, why: &str) -> R<T> {
        Err(Halt::from(DeclineReason::UnboundedRecursion {
            operator: self.input.definitions.definition(id),
            why: why.into(),
        }))
    }

    /// How many more calls the body `id` may make, entered now with the arguments in `env`
    fn next_level(&mut self, plan: RecursionPlan, id: ExprId, env: &Env<'a>, st: &St) -> R<Level> {
        let counts_on = match plan {
            RecursionPlan::General { .. } => self.written != Written::Shallow,
            RecursionPlan::Shrinking { .. } | RecursionPlan::Loop(_) => false,
        };
        let outer = self.levels.iter().rev().find(|l| l.body == id);
        if !counts_on && let Some(Some(left)) = outer.map(|l| l.left) {
            return match left.checked_sub(1) {
                Some(left) => Ok(Level::entered(id, Some(left))),
                None => {
                    // the values of the first call alone may not be all
                    if matches!(plan, RecursionPlan::General { .. }) {
                        self.has_no_end();
                    }
                    self.too_deep(id, "a call past the levels a stored form bounds")
                }
            };
        }
        let slots = env.as_ref().map(|f| f.slots.clone()).unwrap_or_default();
        let param = match plan {
            RecursionPlan::Shrinking { param, .. }
            | RecursionPlan::Loop(LoopShape { param, .. }) => param,
            RecursionPlan::General { kept, .. } => {
                return self.repeated(plan, kept, id, slots, st);
            }
        };
        if self.unfolds_many(id) {
            let mut all_known = true;
            for slot in &slots {
                let now = self.argument(slot.clone(), plan, st)?;
                all_known &= matches!(now, Argument::Known(_) | Argument::Stops);
            }
            if !all_known {
                self.has_no_end();
                return self.too_deep(id, "a call a loop may run");
            }
        }
        let left = match slots.into_iter().nth(param) {
            None => None,
            Some(slot) => match self.argument(slot, plan, st)? {
                Argument::Known(_) | Argument::Stops => None,
                Argument::Bounded(n) if n < MAX_UNFOLD && !self.rather_loops(id, n) => Some(n),
                Argument::Bounded(_) | Argument::Among(_) | Argument::Open => {
                    // the body may end or fail before it calls itself
                    (!self.unfolds_open(plan, id)).then_some(0)
                }
            },
        };
        Ok(Level::entered(id, left))
    }

    /// Whether a loop is tried for the calls of `id` before they are unfolded `levels` deep.
    /// Unfolded, each raises its own errors, so only a body that doubles at each level is not
    fn rather_loops(&self, id: ExprId, levels: u32) -> bool {
        let tried = self.unfolded.as_ref().filter(|u| u.body == id);
        tried.is_some_and(|u| levels >= if u.once { MAX_UNFOLD } else { 7 })
    }

    /// Counts a call of the body `id`, and says whether so many were unfolded that a loop is
    /// tried: what is known at compile time does not end them soon
    fn unfolds_many(&mut self, id: ExprId) -> bool {
        match &mut self.unfolded {
            Some(u) if u.body == id => {
                u.calls += 1;
                let many = match u.once {
                    true => MAX_UNFOLD,
                    false => 64,
                };
                u.calls > many
            }
            Some(_) | None => false,
        }
    }

    /// Whether a recursion whose arguments bound no depth is unfolded as deep as any may be,
    /// where a run that goes on stops without an answer. Each level of a chain adds the same
    fn unfolds_open(&mut self, plan: RecursionPlan, id: ExprId) -> bool {
        if self.unfolded.as_ref().is_some_and(|u| u.body == id) {
            self.has_no_end();
            return false;
        }
        let open = plan.is_chain() && self.written != Written::Shallow;
        self.deepens |= open;
        open
    }

    /// [`Self::next_level`] where no argument shrinks. Each call of a path that ends has
    /// arguments no call around it has, so there are no more than the values the arguments of
    /// all of them may have. A value read from data, or one argument in the place of another,
    /// shows in the first few calls. What still grows after them, such as `n + 1`, would have
    /// no end and counts no further. A body that calls itself more than once doubles at each
    /// level, so a program that outgrows the compiler counts the values of the first call alone
    /// ([`Written::Shallow`])
    fn repeated(
        &mut self,
        plan: RecursionPlan,
        kept: u64,
        id: ExprId,
        slots: Vec<Bound<'a>>,
        st: &St,
    ) -> R<Level> {
        let outer = (self.levels.iter().rev().find(|l| l.body == id))
            .map(|l| (l.left.is_some(), l.calls, l.seen.clone()));
        let counted = matches!(outer, Some((true, ..)));
        let calls = match &outer {
            Some((true, calls, _)) => calls.saturating_add(1),
            Some((false, ..)) | None => 0,
        };
        let settled = usize::try_from(calls).is_ok_and(|calls| calls > slots.len());
        // an argument known at compile time may still end it
        let mut known = false;
        let mut all_known = true;
        let mut bounded = true;
        // whether the values counted so far may not be all
        let mut grows = false;
        let mut seen = Vec::with_capacity(slots.len());
        for (i, slot) in slots.into_iter().enumerate() {
            let before = (outer.iter()).find_map(|(_, _, seen)| seen.get(i).copied().flatten());
            let now = self.argument(slot, plan, st)?;
            all_known &= matches!(now, Argument::Known(_) | Argument::Stops);
            let now = match now {
                Argument::Known(x) => {
                    known = true;
                    Some(x)
                }
                Argument::Stops => None,
                // the same at every level
                _ if i < 64 && kept >> i & 1 == 1 => None,
                Argument::Among(x) => Some(x),
                Argument::Bounded(_) | Argument::Open => {
                    bounded = false;
                    None
                }
            };
            seen.push(match (before, now) {
                (before, now) if settled => {
                    grows |= match (before, now) {
                        (Some(a), Some(b)) => self.shapes.join(a, b) != a,
                        (None, Some(_)) => true,
                        (_, None) => false,
                    };
                    before
                }
                (Some(a), Some(b)) => {
                    let all = self.shapes.join(a, b);
                    self.deepens |= all != a;
                    Some(all)
                }
                (a, b) => a.or(b),
            });
        }
        let most = (seen.iter().flatten())
            .try_fold(1u64, |n, x| n.checked_mul(self.shapes.count(*x)?))
            .filter(|n| bounded && *n < u64::from(MAX_UNFOLD));
        let most = most.and_then(|n| u32::try_from(n).ok());
        let many = !all_known && self.unfolds_many(id);
        if many || !known && self.rather_loops(id, most.unwrap_or(MAX_UNFOLD)) {
            self.has_no_end();
            return self.too_deep(id, "a call a loop may run");
        }
        match most {
            // not counted on, so the calls that reach a value the first has not are allowed for
            Some(n) if n > 1 && self.written == Written::Shallow => Ok(Level::entered(id, Some(n))),
            Some(n) if counted || n > 1 => match n.checked_sub(calls + 1) {
                Some(left) => Ok(Level {
                    body: id,
                    left: Some(left),
                    calls,
                    seen,
                }),
                // counted again from the values of this call
                None if grows && self.unfolds_open(plan, id) => Ok(Level::entered(id, None)),
                None => self.too_deep(id, "a call past as many as its arguments have values"),
            },
            Some(_) | None if outer.is_none() || known => Ok(Level::entered(id, None)),
            Some(_) | None if self.unfolds_open(plan, id) => Ok(Level::entered(id, None)),
            Some(_) | None => {
                self.too_deep(id, "a call whose arguments are all known only at run time")
            }
        }
    }

    /// What a trial walk, which leaves nothing behind, finds of the argument `slot`
    pub(super) fn argument(
        &mut self,
        slot: Bound<'a>,
        plan: RecursionPlan,
        st: &St,
    ) -> R<Argument> {
        let of = |s: &mut Self, v: &CoreVal| match (v, plan) {
            (CoreVal::Static(_), _) => Argument::Known(s.shape(v)),
            (CoreVal::Dynamic(..), RecursionPlan::General { .. }) => Argument::Among(s.shape(v)),
            (CoreVal::Dynamic(..), RecursionPlan::Shrinking { .. } | RecursionPlan::Loop(_)) => {
                s.levels(plan, v).map_or(Argument::Open, Argument::Bounded)
            }
        };
        match slot {
            Bound::Val(v) => Ok(of(self, &v.value)),
            Bound::Op(_) | Bound::Let(_) => Ok(Argument::Stops),
            Bound::Lazy(scoped) => {
                match self.trial(|s| s.value(scoped.expr, &scoped.env, st).map(|v| of(s, &v))) {
                    Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(Argument::Stops),
                    r @ (Ok(_) | Err(Halt::Halted(_))) => r,
                }
            }
        }
    }
}
