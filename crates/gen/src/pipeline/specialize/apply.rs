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

use super::env::{Bound, Callable, Env, lookup};
use super::sets::{SetVal, TupleWidth};
use super::value::Demand;
use super::{Halt, MAX_UNFOLD, R, Spec, St, static_bool, unsupported};
use crate::pipeline::analysis::{Held, LoopShape, RecursionPlan, kept, kept_domain};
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

/// The one body an application enters
pub(super) struct Entry<'a> {
    pub body: &'a Expr,
    pub env: Env<'a>,
    plan: Option<RecursionPlan>,
}

/// A recursive definition being unfolded
pub(super) struct Level {
    body: ExprId,
    /// How many more calls the stored forms allow, none where its argument is known
    left: Option<u32>,
}

/// What is known of the argument a recursive call shrinks
enum Argument {
    /// Its value
    Known,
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
        self.constructor_at(f, env, None, 32)
    }

    /// What TLC holds of the function of `c` at the operation `at`
    pub(super) fn held(&self, c: &Constructor<'a>, at: Option<ExprId>) -> Held {
        match c.kept {
            _ if c.anew => Held::Unbuilt,
            Some(op) => self.facts.held_functions.at(op, at),
            None => Held::Either,
        }
    }

    fn constructor_at(
        &mut self,
        f: &'a Expr,
        env: &Env<'a>,
        plan: Option<RecursionPlan>,
        depth: u32,
    ) -> Option<Constructor<'a>> {
        let next = depth.checked_sub(1)?;
        if let ExprKind::FuncCons(binds, body) = &f.kind {
            return Some(Constructor {
                binds,
                body,
                env: env.clone(),
                anew: true,
                kept: None,
                plan,
                recursive: self.facts.recursion.recursive_function(f.id()),
            });
        }
        if let ExprKind::Label(x) = &f.kind {
            return self.constructor_at(x, env, plan, next);
        }
        if let ExprKind::Let(g, body) = &f.kind {
            let inner = self.let_env(g, env);
            return self.constructor_at(body, &inner, plan, next);
        }
        if let ExprKind::Local(slot) = &f.kind {
            let effects = self.effects_of(f, env).any();
            let shared = match lookup(env, *slot)? {
                (Bound::Lazy(scoped), _) => {
                    self.constructor_at(scoped.expr, &scoped.env, None, next)
                }
                (Bound::Let(def), at) if def.params.is_empty() => {
                    let plan = self.facts.recursion.local(def);
                    self.constructor_at(&def.body, &at, plan, next)
                }
                (Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _) => None,
            }?;
            // evaluating the constructor evaluates its domains alone, once for the name, and each
            // application evaluates the body
            if effects && (shared.binds.iter()).any(|b| self.effects_of(&b.set, &shared.env).any())
            {
                return None;
            }
            // TLC keeps what a name's first use evaluated
            return Some(Constructor {
                anew: false,
                ..shared
            });
        }
        if let ExprKind::Call(op, args) = &f.kind
<<<<<<< HEAD
            && (!args.is_empty() || !kept(self.input, *op))
            && !self.facts.effects.op(*op).any()
||||||| 3e86a7b80
            && (!args.is_empty()
                || !matches!(self.input.startup.memos.get(op.index()), Some(Some(_))))
            && !self.facts.effects.op(*op).any()
=======
            && (!args.is_empty()
                || !matches!(self.input.startup.memos.get(op.index()), Some(Some(_))))
            && !self.effects_of(f, env).any()
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        {
            let def = &self.input.program.ops[*op];
            let plan = self.facts.recursion.op(*op);
            // a nonrecursive wrapper can build the entire function in eager
            // mode. Only follow its result when the caller keeps it lazy
            if !def.params.is_empty() && !def.rec_fn && self.target != FunctionTarget::KeepLazy {
                return None;
            }
            let (body, outer) = self.call_frame(&Callable::Global(*op), args, env).ok()?;
            let c = self.constructor_at(body, &outer, plan, next)?;
            // TLC evaluates a constant once, at startup
            let anew = c.anew && (!args.is_empty() || (!def.constant && !def.startup_reads_state));
            let kept = args.is_empty().then_some(*op);
            return Some(Constructor { anew, kept, ..c });
        }
        None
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
        st: &St<'a>,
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
            let usage = match self.held(&c, id) {
                Held::Unbuilt => TupleUse::FirstParts,
                Held::Built => TupleUse::WholeKey,
                Held::Either => TupleUse::Unsettled,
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
            });
        }
        Ok(Entry {
            body: c.body,
            env: inner,
            plan: c.plan,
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
        st: &St<'a>,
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
        st: &St<'a>,
        f: impl FnOnce(&mut Self, &'a Expr, &Env<'a>) -> R<T>,
    ) -> R<T> {
        self.recurse(entry.plan, entry.body, &entry.env, st, f)
    }

    /// Runs `f` in the body of `c` applied to `args`, which are written in `env`
    pub(super) fn called<T>(
        &mut self,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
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

    fn recurse<T>(
        &mut self,
        plan: Option<RecursionPlan>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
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
    fn enter_level(
        &mut self,
        plan: RecursionPlan,
        id: ExprId,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<()> {
        let left = self.next_level(plan, id, env, st)?;
        self.levels.push(Level { body: id, left });
        Ok(())
    }

    /// How many more calls the body `id` may make, entered now with the arguments in `env`
    fn next_level(
        &mut self,
        plan: RecursionPlan,
        id: ExprId,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Option<u32>> {
        let deep = |why: &str| {
            Err(Halt::from(DeclineReason::UnboundedRecursion {
                operator: self.input.definitions.definition(id),
                why: why.into(),
            }))
        };
        let outer = (self.levels.iter().rev().find(|l| l.body == id)).map(|l| l.left);
        if let Some(Some(left)) = outer {
            return match left.checked_sub(1) {
                Some(left) => Ok(Some(left)),
                None => deep("a call past the levels its stored argument can need"),
            };
        }
        let slots = env.as_ref().map(|f| f.slots.clone()).unwrap_or_default();
        let param = match plan {
            RecursionPlan::Shrinking { param, .. }
            | RecursionPlan::Loop(LoopShape { param, .. }) => param,
            RecursionPlan::General { kept } => {
                // arguments known at compile time may still end it
                let mut known = false;
                let mut levels = Some(1u64);
                for (i, slot) in slots.into_iter().enumerate() {
                    match self.argument(slot, plan, st)? {
                        Argument::Known => known = true,
                        Argument::Stops => {}
                        // the same at every level
                        _ if i < 64 && kept >> i & 1 == 1 => {}
                        Argument::Bounded(n) => {
                            levels = levels.and_then(|m| m.checked_mul(n.into()));
                        }
                        Argument::Open => levels = None,
                    }
                }
                return match levels {
                    Some(n @ 2..) if n < u64::from(MAX_UNFOLD) => Ok(u32::try_from(n).ok()),
                    _ if outer.is_none() || known => Ok(None),
                    _ => deep("a call whose arguments are all known only at run time"),
                };
            }
        };
        let Some(slot) = slots.into_iter().nth(param) else {
            return Ok(None);
        };
        match self.argument(slot, plan, st)? {
            Argument::Known | Argument::Stops => Ok(None),
            Argument::Bounded(n) if n < MAX_UNFOLD => Ok(Some(n)),
            Argument::Bounded(_) | Argument::Open => {
                deep("a call whose shrinking argument no stored form bounds")
            }
        }
    }

    /// What a trial walk, which leaves nothing behind, finds of the argument `slot`
    fn argument(&mut self, slot: Bound<'a>, plan: RecursionPlan, st: &St<'a>) -> R<Argument> {
        let of = |s: &mut Self, v: &CoreVal| match v {
            CoreVal::Static(_) => Argument::Known,
            CoreVal::Dynamic(..) => match match plan {
                RecursionPlan::General { .. } => s.values(v).and_then(|n| u32::try_from(n).ok()),
                RecursionPlan::Shrinking { .. } | RecursionPlan::Loop(_) => s.levels(plan, v),
            } {
                Some(n) => Argument::Bounded(n),
                None => Argument::Open,
            },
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
