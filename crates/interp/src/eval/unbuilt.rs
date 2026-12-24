//! The functions TLC still holds unbuilt when an action applies them
//!
//! `Tool.getNextStates` evaluates the target of `f[k]` with `KeepLazy`, and where the target is
//! a `FcnLambdaValue` nothing has built it walks the entry at `k` as an action, so an entry with
//! alternatives generates a state for each. Every other use reads the entry as one value.
//! Startup holds a constant function over a set TLC does not reduce, such as a powerset, unbuilt
//! too, while the interpreter builds it: a target reads such a constant in the form TLC holds it
//! in instead, computed once. TLC builds the function in place when another use compares or
//! fingerprints it, and walks no entry of it from then on, so a constant any other expression may
//! share is refused rather than answered by when that happened

use std::collections::HashSet;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, OpId, Ops};

use super::{Binding, Ctx, Deferral, Effects, Env, Machine, lookup};
use crate::error::{Fault, R};
use crate::java::Reach;
use crate::load::PropPart;
use crate::par::value_holds_opaque;
use crate::value::{Lazy, Value};

/// How an action's target reads a definition startup computed
#[derive(Clone, Debug, Default)]
pub(crate) enum ActionForm {
    /// No target has read it
    #[default]
    Unread,
    /// As startup computed it, holding no function TLC leaves unbuilt
    Computed,
    /// With the functions TLC leaves unbuilt, which only applications use
    Unbuilt(Value),
    /// Another expression may have built its functions by now
    Shared,
}

/// One selection an expression makes from a value
#[derive(Clone, Copy)]
enum Step {
    /// `f[k]` or `r.a`, the value of an entry
    Entry,
    /// `DOMAIN f`, which builds nothing
    Domain,
}

impl<'p> Machine<'p> {
    /// Runs `target`, the evaluation of the function target `f` of an application in an
    /// action, leaving each function TLC leaves unbuilt so if one of its entries may fork
    pub(super) fn action_target<T>(
        &self,
        f: &'p Expr,
        env: &Env<'p>,
        target: impl FnOnce() -> R<T>,
    ) -> R<T> {
        let was = self.unbuilt.replace(self.target_forks(f, env));
        let target = target();
        self.unbuilt.set(was);
        target
    }

    /// Runs `f` outside the target it is written in: a key or a domain, which TLC evaluates as
    /// a value
    pub(super) fn beside_target<T>(&self, f: impl FnOnce() -> T) -> T {
        let was = self.unbuilt.replace(false);
        let v = f();
        self.unbuilt.set(was);
        v
    }

    /// Whether some entry of the function `f` gives may take several alternatives as an action
    pub(super) fn target_forks(&self, f: &'p Expr, env: &Env<'p>) -> bool {
        match &f.kind {
            // a state holds no unbuilt function
            ExprKind::Var(_) | ExprKind::Primed(_) => false,
            ExprKind::Label(x) => self.target_forks(x, env),
            ExprKind::Local(s) => match lookup(env, *s) {
                (Binding::Thunk(x, at) | Binding::Arg(x, at, _), _) => self.target_forks(x, at),
                (Binding::Let(d, ..), frame) if d.params.is_empty() => {
                    self.target_forks(&d.body, &Some(frame.clone()))
                }
                (Binding::Val(v), _) => value_holds_opaque(v),
                (Binding::Let(..) | Binding::Op(_), _) => true,
            },
            _ => {
                if let Some(&forks) = self.forking.borrow().get(&f.id()) {
                    return forks;
                }
                let mut scan = Scan {
                    ops: &self.prog.hir.ops,
                    targets: HashSet::new(),
                    actions: HashSet::new(),
                };
                let forks = scan.target(f);
                self.forking.borrow_mut().insert(f.id(), forks);
                forks
            }
        }
    }

    /// The definition `id`, whose value `computed` startup kept, as the expression being
    /// evaluated reads it
    pub(super) fn held_form(&self, id: OpId, computed: Value) -> R<Value> {
        if !self.unbuilt.get() {
            return Ok(computed);
        }
        let form = self.prog.cache(id).action_form.borrow().clone();
        let form = match form {
            ActionForm::Unread => {
                let form = self.action_form(id)?;
                *self.prog.cache(id).action_form.borrow_mut() = form.clone();
                form
            }
            known => known,
        };
        match form {
            ActionForm::Unbuilt(v) => Ok(v),
            ActionForm::Shared => Err(Fault::unsupported(format!(
                "an action applies the constant function {}, which another expression shares, \
                 and TLC walks its entries as actions only until some use has built it",
                self.prog.hir.ops[id].name
            ))),
            ActionForm::Computed | ActionForm::Unread => Ok(computed),
        }
    }

    fn action_form(&self, id: OpId) -> R<ActionForm> {
        let body = &self.prog.hir.ops[id].body;
        // startup already performed the definition's effects, which a second pass may not
        let was = self
            .effects
            .replace(Effects::Deferred(Deferral::FunctionEntries));
        let v = self.fold(id, || self.eval(body, &None, &Ctx::CONSTANT));
        self.effects.set(was);
        let v = v?;
        Ok(if !value_holds_opaque(&v) {
            ActionForm::Computed
        } else if self.shares(id, &v) {
            ActionForm::Shared
        } else {
            ActionForm::Unbuilt(v)
        })
    }

    /// Whether some use of the constant `id`, whose unbuilt form is `v`, may hand one of its
    /// functions to an operation that builds it
    fn shares(&self, id: OpId, v: &Value) -> bool {
        let prog = self.prog;
        (prog.hir.ops.iter().map(|(_, op)| &op.body))
            .chain(prog.plan.checked_exprs())
            .chain(prog.plan.assumes.iter().map(|(_, e)| e))
            .chain(prog.prop_parts.iter().map(PropPart::expr))
            .any(|e| shared_in(e, id, v))
    }
}

/// Whether some use of `id` within `e` may share one of the functions `v` holds
fn shared_in(e: &Expr, id: OpId, v: &Value) -> bool {
    let mut path = Vec::new();
    let mut at = e;
    let mut keys = Vec::new();
    loop {
        match &at.kind {
            ExprKind::App(f, args) => {
                path.push(Step::Entry);
                keys.extend(args.iter());
                at = f;
            }
            ExprKind::Field(r, _) => {
                path.push(Step::Entry);
                at = r;
            }
            ExprKind::Builtin(BuiltinId::Domain, args) if args.len() == 1 => {
                path.push(Step::Domain);
                at = &args[0];
            }
            ExprKind::Label(x) => at = x,
            _ => break,
        }
    }
    let used = match &at.kind {
        ExprKind::Call(op, args) => {
            (*op == id && args.is_empty() && reaches_function(v, &path))
                || args.iter().any(|a| shared_in(a, id, v))
        }
        ExprKind::OpRef(op) => *op == id,
        _ => {
            let mut any = false;
            at.each_child(&mut |c| any = any || shared_in(c, id, v));
            any
        }
    };
    used || keys.into_iter().any(|k| shared_in(k, id, v))
}

/// Whether selecting `path` (outermost last to first) from `v` gives a value holding one of
/// `v`'s own unbuilt functions, which an entry computed for the selection is not
fn reaches_function(v: &Value, path: &[Step]) -> bool {
    let Some((step, rest)) = path.split_last() else {
        return value_holds_opaque(v);
    };
    match (step, v) {
        (Step::Domain, _) | (_, Value::LazyFun(_)) => false,
        (Step::Entry, Value::Seq(xs, _)) => xs.iter().any(|x| reaches_function(x, rest)),
        (Step::Entry, Value::Rec(fs, _)) => {
            fs.snapshot_iter().any(|(_, x)| reaches_function(x, rest))
        }
        (Step::Entry, Value::Fun(kv, _)) => {
            kv.snapshot_iter().any(|(_, x)| reaches_function(x, rest))
        }
        (Step::Entry, Value::Lazy(l)) if matches!(&**l, Lazy::Interval(..)) => false,
        (Step::Entry, _) => value_holds_opaque(v),
    }
}

/// Finds whether the entries of a function may fork, in the program's text alone. An operator
/// reached again adds nothing its first visit does not find
struct Scan<'a> {
    ops: &'a Ops,
    targets: HashSet<OpId>,
    actions: HashSet<OpId>,
}

impl Scan<'_> {
    /// Whether a function within the value of `e` may have an entry that forks
    fn target(&mut self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Var(_) | ExprKind::Primed(_) | ExprKind::Lit(_) => false,
            // what a parameter or a definition around the text stands for is not in it
            ExprKind::Local(_) | ExprKind::CallLocal(..) | ExprKind::OpRef(_) => true,
            // nor is what a register was set to or an evaluation around this one kept
            ExprKind::Builtin(BuiltinId::TlcGet, _) => true,
            ExprKind::Builtin(BuiltinId::Java(j), _)
                if matches!(j.reach(), Reach::Registers | Reach::State) =>
            {
                true
            }
            ExprKind::FuncCons(_, body) => self.action(body) || self.target(body),
            ExprKind::Call(id, args) => {
                let ops = self.ops;
                (self.targets.insert(*id) && self.target(&ops[*id].body))
                    || args.iter().any(|a| self.target(a))
            }
            _ => self.any_child(e, Self::target),
        }
    }

    /// Whether `e` walked as an action may take several alternatives
    fn action(&mut self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Or(_)
            | ExprKind::Quant(false, ..)
            | ExprKind::SquareAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Local(_)
            | ExprKind::CallLocal(..) => true,
            ExprKind::And(xs) => xs.iter().any(|x| self.action(x)),
            ExprKind::Label(x) | ExprKind::Let(_, x) | ExprKind::Quant(true, _, x) => {
                self.action(x)
            }
            ExprKind::If(_, a, b) => self.action(a) || self.action(b),
            ExprKind::Case(arms, other) => {
                arms.iter().any(|(_, x)| self.action(x))
                    || other.as_deref().is_some_and(|x| self.action(x))
            }
            ExprKind::Implies(_, x) | ExprKind::AngleAct(x, _) => self.action(x),
            ExprKind::App(f, _) => self.target(f),
            ExprKind::Call(id, args) => {
                let ops = self.ops;
                (self.actions.insert(*id) && self.action(&ops[*id].body))
                    || args.iter().any(|a| self.action(a))
            }
            // an assignment's right side forks nothing here, as a set `\in` ranges over would
            ExprKind::In(..) | ExprKind::Builtin(BuiltinId::Subseteq, _) => reads_primed(e),
            _ => false,
        }
    }

    fn any_child(&mut self, e: &Expr, test: fn(&mut Self, &Expr) -> bool) -> bool {
        let mut any = false;
        e.each_child(&mut |c| any = any || test(self, c));
        any
    }
}

/// Whether `e` may name a variable a step assigns
fn reads_primed(e: &Expr) -> bool {
    if matches!(
        e.kind,
        ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Local(_)
            | ExprKind::Call(..)
    ) {
        return true;
    }
    let mut any = false;
    e.each_child(&mut |c| any = any || reads_primed(c));
    any
}
