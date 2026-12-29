//! `TLCEval(e)`, which TLC computes once for the whole run where it takes `e` for a constant
//!
//! TLC's `TLCEval` hands `e` to `tlcEvalConst` where SANY levels `e` as a constant and TLC's
//! `Context` binds nothing: it evaluates `e` with no state and keeps the value on the node.
//! SANY levels a call by the operator's TLA+ definition, and `Naturals` defines `a*b` as
//! `TRUE`, so `2*x` is a constant to it although it reads `x`. TLC then fails to find `x`, and
//! `TLCEval(TLCGet("distinct"))` keeps the first count it read. Everywhere else TLC evaluates
//! `e` in place at each call
//!
//! An expression is *detached* here where that shows: SANY levels it as a constant, and yet it
//! reads a variable or something else that changes or is seen during the run

use std::rc::Rc;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, LetDef, OpDef, OpId};

use crate::error::R;
use crate::eval::{Binding, CacheKey, Ctx, Env, Frame, LetFrom, Machine, push, reentered};
use crate::level::{self, Level, LevelSemantics, Outer, Scoped};
use crate::value::{self, Budget, Value};

/// What a definition's body needs to know of TLC's `Context` where the definition is used
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum ContextUse {
    /// The body reaches no detached `TLCEval` that an empty context decides
    #[default]
    Unread,
    /// The body reaches one, and has the context of its caller: TLC binds nothing for a
    /// definition without parameters
    Caller,
    /// The body reaches one, and an INSTANCE's substitutions around it are in the context
    Substituted,
}

/// How a machine computes one `TLCEval` where TLC's context binds nothing
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Placement {
    /// SANY's level of the argument is not constant: in place, at each call
    InPlace,
    /// Without a state. The value is the same at every call, so none is kept
    Constant,
    /// Without a state and once for the run, as a second evaluation would show
    Once,
}

/// Which definitions and expressions reach a detached `TLCEval` that TLC may compute with an
/// empty context
pub(crate) struct Detached<'p> {
    ops: &'p [OpDef],
    /// Whether each operator reads a variable or does or sees more than a value, by its id's
    /// index
    reads: Vec<bool>,
    /// Whether each operator without parameters reaches one with the context of its caller
    reached: Vec<bool>,
    wrapped: Vec<bool>,
}

/// What an expression reaches where TLC's context binds nothing
#[derive(Default)]
struct Reach {
    /// Whether a detached `TLCEval` is in the expression itself
    here: bool,
    /// The definitions it uses with its own context
    uses: Vec<OpId>,
}

impl Reach {
    /// Whether one is in the expression or in a definition `reached` says reaches one
    fn detached(&self, reached: &[bool]) -> bool {
        self.here || self.uses.iter().any(|id| reached[id.index()])
    }
}

impl<'p> Detached<'p> {
    /// The analysis of `ops`, none where no operator nor any of `roots` calls `TLCEval`.
    /// `wrapped` says which bodies an INSTANCE's substitutions surround
    pub(crate) fn new(
        ops: &'p [OpDef],
        roots: &[&'p Expr],
        wrapped: impl Fn(OpId) -> bool,
    ) -> Option<Self> {
        let calls = |e: &Expr| {
            mentions(e, &mut |e| {
                matches!(e.kind, ExprKind::Builtin(BuiltinId::TlcEval, _))
            })
        };
        if !ops.iter().any(|op| calls(&op.body)) && !roots.iter().any(|e| calls(e)) {
            return None;
        }
        let reads = least(ops.len(), |i, reads| {
            mentions(&ops[i].body, &mut |e| reads_run(e, reads))
        });
        let mut detached = Self {
            ops,
            reads,
            reached: Vec::new(),
            wrapped: (0..ops.len())
                .map(|i| wrapped(OpId::from_index(i)))
                .collect(),
        };
        let bodies: Vec<_> = ops
            .iter()
            .map(|op| match op.params.is_empty() {
                true => detached.reach(&op.body),
                false => Reach::default(),
            })
            .collect();
        detached.reached = least(ops.len(), |i, reached| bodies[i].detached(reached));
        Some(detached)
    }

    /// What operator `id`'s body needs to know of the context
    pub(crate) fn context_use(&self, id: OpId) -> ContextUse {
        let op = &self.ops[id.index()];
        if !op.params.is_empty() || !self.reached[id.index()] {
            ContextUse::Unread
        } else if self.wrapped[id.index()] {
            ContextUse::Substituted
        } else {
            ContextUse::Caller
        }
    }

    /// Whether evaluating `e` where TLC's context binds nothing reaches one there. A LET counts
    /// as binding nothing, as in TLC's walk of Init, an action or a temporal formula
    pub(crate) fn expr(&self, e: &'p Expr) -> bool {
        self.reach(e).detached(&self.reached)
    }

    fn reach(&self, e: &'p Expr) -> Reach {
        let mut reach = Reach::default();
        self.walk(&Scoped::top(self.ops, e), &mut reach);
        reach
    }

    fn walk(&self, at: &Scoped<'p>, reach: &mut Reach) {
        if at.binds_name() {
            return;
        }
        let children = at.children();
        match &at.expr().kind {
            ExprKind::Builtin(BuiltinId::TlcEval, _) => {
                reach.here |= children.iter().any(|argument| self.detaches(argument));
            }
            ExprKind::Call(id, _) | ExprKind::OpRef(id)
                if self.ops[id.index()].params.is_empty() && !self.wrapped[id.index()] =>
            {
                reach.uses.push(*id);
            }
            _ => {}
        }
        children.iter().for_each(|c| self.walk(c, reach));
    }

    /// Whether the argument `at` is a constant to SANY and yet reads more than constants
    fn detaches(&self, at: &Scoped<'p>) -> bool {
        self.reads(at) && at.sany_level() == Level::Constant
    }

    fn reads(&self, at: &Scoped<'p>) -> bool {
        // a LET definition's body may read anything
        at.names_let()
            || reads_run(at.expr(), &self.reads)
            || at.children().iter().any(|c| self.reads(c))
    }
}

/// The least answers for `n` definitions that `holds` agrees with, given what it says of the
/// others. Definitions that use each other get theirs together: one asked for alone would
/// depend on which of them the walk met first
fn least(n: usize, holds: impl Fn(usize, &[bool]) -> bool) -> Vec<bool> {
    let mut known = vec![false; n];
    loop {
        let mut changed = false;
        for i in 0..n {
            if !known[i] && holds(i, &known) {
                known[i] = true;
                changed = true;
            }
        }
        if !changed {
            return known;
        }
    }
}

/// Whether `found` holds of `e` or an expression in it
fn mentions(e: &Expr, found: &mut dyn FnMut(&Expr) -> bool) -> bool {
    let mut hit = found(e);
    e.each_child(&mut |c| hit = hit || mentions(c, found));
    hit
}

/// Whether `e` itself reads a variable, or does or sees more than a value, where `reads` says
/// so of each operator
fn reads_run(e: &Expr, reads: &[bool]) -> bool {
    match &e.kind {
        ExprKind::Var(_)
        | ExprKind::Fresh(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Unchanged(_)
        | ExprKind::Enabled(_) => true,
        ExprKind::Builtin(bi, _) => bi.facts().observes_run(),
        ExprKind::Call(id, _) | ExprKind::OpRef(id) => reads[id.index()],
        _ => false,
    }
}

/// `v` as TLC forces it (`TLCEval.convert`): an unbuilt function is built, and a set is
/// converted with `toSetEnum` ([`value::to_set_enum`]), normalized where TLC computed it as a
/// constant
fn convert(v: Value, constant: bool, budget: Budget<'_>) -> R<Value> {
    if let Value::LazyFun(_) = v {
        return Ok(crate::eval::concrete_function(&v, budget)?.into_owned());
    }
    value::to_set_enum(v, constant, budget)
}

/// Whether TLC's `Context` binds nothing in the frames `env` (`Context.isDeepEmpty`): a
/// quantifier's or operator's binding is in it, and so is each definition without parameters
/// of an expression's LET (`Tool.evalImplLetInKind`)
fn context_is_empty(env: &Env<'_>) -> bool {
    let mut frame = env.as_deref();
    while let Some(f) = frame {
        if f.slots.iter().any(|b| match b {
            Binding::Let(d, from, _) => d.params.is_empty() && from.in_tlc_context(),
            Binding::Val(_) | Binding::Thunk(..) | Binding::Arg(..) | Binding::Op(_) => true,
        }) {
            return false;
        }
        frame = f.next.as_deref();
    }
    true
}

impl<'p> Machine<'p> {
    /// `TLCEval(e)`
    pub(crate) fn tlc_eval(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let placement = match context_is_empty(env) {
            true => self.placement(e, env),
            false => Placement::InPlace,
        };
        match placement {
            Placement::InPlace => convert(self.eval(e, env, cx)?, false, self.budget()),
            Placement::Constant => self.eval_constant(e, env),
            Placement::Once => {
                self.once_per_run(CacheKey::Eval(e.id()), || self.eval_constant(e, env))
            }
        }
    }

    fn eval_constant(&self, e: &'p Expr, env: &Env<'p>) -> R<Value> {
        convert(self.eval(e, env, &Ctx::CONSTANT)?, true, self.budget())
    }

    /// How TLC computes `TLCEval(e)` where its context binds nothing, the same at every call
    fn placement(&self, e: &'p Expr, env: &Env<'p>) -> Placement {
        *self
            .tlc_cache
            .placements
            .borrow_mut()
            .entry(e.id())
            .or_insert_with(|| {
                let sany = level::expr_level(
                    self.prog.hir.ops.defs(),
                    e,
                    env,
                    LevelSemantics::SanyLexical,
                    Outer::Formal,
                );
                if sany != Level::Constant {
                    Placement::InPlace
                } else if self.prog.uses.scoped(e, env).is_pure() {
                    Placement::Constant
                } else {
                    Placement::Once
                }
            })
    }

    /// The frames TLC's context gives the body of `id`, a definition without parameters used in
    /// the frames `env`: none, save a mark that the context binds something where the body
    /// reads that
    pub(crate) fn definition_env(&self, id: OpId, env: &Env<'p>) -> Env<'p> {
        let bound = match self.prog.cache_plan[id.index()].context {
            ContextUse::Unread => false,
            ContextUse::Caller => !context_is_empty(env),
            ContextUse::Substituted => true,
        };
        if bound {
            push(&None, vec![Binding::Val(Value::Bool(true))])
        } else {
            None
        }
    }

    /// The frames of the body of `d`, a definition without parameters of the LET that entered
    /// `frame` as `from` says. TLC's context there binds the definitions without parameters
    /// before it, where the context holds the LET at all, and what an INSTANCE substitutes
    pub(crate) fn let_env(&self, d: &'p LetDef, from: LetFrom, frame: &Rc<Frame<'p>>) -> Env<'p> {
        if !self.prog.detached_evals {
            return Some(frame.clone());
        }
        let bound = d.instance.is_wrapped() || from.in_tlc_context() && follows_value(d, frame);
        if bound == from.in_tlc_context() {
            return Some(frame.clone());
        }
        let from = if bound {
            LetFrom::Enabled
        } else {
            LetFrom::Action
        };
        reentered(frame, from)
    }
}

/// Whether a definition without parameters stands before `d` in the LET of `frame`
fn follows_value(d: &LetDef, frame: &Frame<'_>) -> bool {
    frame
        .slots
        .iter()
        .map_while(|b| match b {
            Binding::Let(other, ..) if !std::ptr::eq(*other, d) => Some(other),
            _ => None,
        })
        .any(|other| other.params.is_empty())
}
