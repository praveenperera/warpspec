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
use warpspec_tlc_value::RuntimeClass;

use super::function::LazyFunSlot;
use super::{Binding, Ctx, Deferral, Env, Machine, lookup};
use crate::error::{Fault, R};
use crate::java::Reach;
use crate::load::PropPart;
use crate::par::value_holds_opaque;
use crate::value::{Lazy, Origin, Value};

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
    /// action, leaving each function TLC leaves unbuilt so if its entry may fork or was
    /// updated by `EXCEPT`
    pub(super) fn action_target<T>(
        &self,
        f: &'p Expr,
        env: &Env<'p>,
        target: impl FnOnce() -> R<T>,
    ) -> R<T> {
        let was = self.lazy.unbuilt.replace(self.target_needs_unbuilt(f, env));
        let target = target();
        self.lazy.unbuilt.set(was);
        target
    }

    /// Runs `f` outside the target it is written in: a key or a domain, which TLC evaluates as
    /// a value
    pub(super) fn beside_target<T>(&self, f: impl FnOnce() -> T) -> T {
        let was = self.lazy.unbuilt.replace(false);
        let v = f();
        self.lazy.unbuilt.set(was);
        v
    }

    /// Whether the target `f` of an action application may yield an unbuilt function whose
    /// action walk differs from value evaluation (an entry that may fork, or an `EXCEPT`
    /// update which TLC's action walk ignores on an unbuilt `FcnLambdaValue`)
    pub(super) fn target_needs_unbuilt(&self, f: &'p Expr, env: &Env<'p>) -> bool {
        match &f.kind {
            // a state variable being built (or omitted from VIEW) may still hold an unbuilt
            // function
            ExprKind::Var(_) | ExprKind::Primed(_) => true,
            ExprKind::Label(x) => self.target_needs_unbuilt(x, env),
            ExprKind::Local(s) => match lookup(env, *s) {
                (Binding::Thunk(x, at) | Binding::Arg(x, at, _), _) => {
                    self.target_needs_unbuilt(x, at)
                }
                (Binding::Let(d, ..), frame) if d.params.is_empty() => {
                    self.target_needs_unbuilt(&d.body, &Some(frame.clone()))
                }
                (Binding::Val(v), _) => value_holds_unbuilt(v),
                (Binding::Let(..) | Binding::Op(_), _) => true,
            },
            _ => {
                if let Some(&needs) = self.lazy.forking.borrow().get(&f.id()) {
                    return needs;
                }
                let mut scan = Scan {
                    ops: &self.prog.hir.ops,
                    targets: HashSet::new(),
                    actions: HashSet::new(),
                };
                let needs = scan.target(f);
                self.lazy.forking.borrow_mut().insert(f.id(), needs);
                needs
            }
        }
    }

    /// The definition `id`, whose value `computed` startup kept, as the expression being
    /// evaluated reads it
    pub(super) fn held_form(&self, id: OpId, computed: Value) -> R<Value> {
        if !self.lazy.unbuilt.get() || !value_holds_unbuilt(&computed) {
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
        // startup evaluates constant definitions with `EvalControl.Clear` (never `KeepLazy`),
        // and already performed their effects, which a second pass may not
        let _defer = self.defer_as(Deferral::FunctionEntries);
        let was_keep = self.lazy.keep.replace(false);
        let v = self.fold(id, || self.eval(body, &None, &Ctx::CONSTANT));
        self.lazy.keep.set(was_keep);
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
            .any(|e| self.shared_in(e, id, v))
    }

    /// Whether some use of `id` within `e` may share one of the functions `v` holds
    fn shared_in(&self, e: &Expr, id: OpId, v: &Value) -> bool {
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
                (*op == id && args.is_empty() && self.reaches_function(v, &path))
                    || args.iter().any(|a| self.shared_in(a, id, v))
            }
            ExprKind::OpRef(op) => *op == id,
            _ => {
                let mut any = false;
                at.each_child(&mut |c| any = any || self.shared_in(c, id, v));
                any
            }
        };
        used || keys.into_iter().any(|k| self.shared_in(k, id, v))
    }

    /// Whether selecting `path` (outermost last to first) from `v` gives a value holding one
    /// of `v`'s own unbuilt functions, which an entry computed for the selection is not
    fn reaches_function(&self, v: &Value, path: &[Step]) -> bool {
        let Some((step, rest)) = path.split_last() else {
            return value_holds_opaque(v);
        };
        match (step, v) {
            (Step::Domain, Value::Fun(kv, _)) => kv
                .snapshot_iter()
                .any(|(k, _)| self.reaches_function(k, rest)),
            (Step::Domain, Value::LazyFun(id)) => match self.lazy_fun_slot(*id) {
                LazyFunSlot::Built(built) => self.reaches_function(&built, path),
                LazyFunSlot::Pending(pending) => pending
                    .entry()
                    .sets
                    .iter()
                    .any(|set| self.reaches_function(set, rest)),
            },
            (Step::Domain, _) | (Step::Entry, Value::LazyFun(_)) => false,
            (Step::Entry, Value::Seq(xs, _)) => xs.iter().any(|x| self.reaches_function(x, rest)),
            (Step::Entry, Value::Rec(fs, _)) => fs
                .snapshot_iter()
                .any(|(_, x)| self.reaches_function(x, rest)),
            (Step::Entry, Value::Fun(kv, _)) => kv
                .snapshot_iter()
                .any(|(_, x)| self.reaches_function(x, rest)),
            (Step::Entry, Value::Lazy(l)) if matches!(&**l, Lazy::Interval(..)) => false,
            (Step::Entry, _) => value_holds_opaque(v),
        }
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
            // expressions whose result cannot be or hold a function
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Quant(..)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => false,
            // a state variable being built (or omitted from VIEW), parameter, or local may
            // hold an unbuilt function
            ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Fresh(_)
            | ExprKind::Local(_)
            | ExprKind::CallLocal(..)
            | ExprKind::OpRef(_) => true,
            // EXCEPT on an unbuilt FcnLambdaValue is ignored by TLC's action walk
            ExprKind::Except(..) => true,
            ExprKind::Label(x) | ExprKind::Prime(x) | ExprKind::Field(x, _) => self.target(x),
            ExprKind::Lambda(l) => self.target(&l.body),
            ExprKind::Let(_, body) => self.target(body),
            ExprKind::If(_, a, b) => self.target(a) || self.target(b),
            ExprKind::Case(arms, other) => {
                arms.iter().any(|(_, x)| self.target(x))
                    || other.as_deref().is_some_and(|x| self.target(x))
            }
            ExprKind::App(f, _) => self.target(f),
            ExprKind::Choose(b, _) | ExprKind::SetFilter(b, _) => self.target(&b.set),
            ExprKind::SetMap(body, _) => self.target(body),
            ExprKind::FuncCons(bs, body) => {
                bs.iter().any(|b| self.target(&b.set)) || self.action(body) || self.target(body)
            }
            ExprKind::FuncSet(dom, cod) => self.target(dom) || self.target(cod),
            ExprKind::Record(fields) | ExprKind::RecordSet(fields) => {
                fields.iter().any(|(_, x)| self.target(x))
            }
            ExprKind::SetEnum(xs) | ExprKind::Tuple(xs) | ExprKind::Product(xs) => {
                xs.iter().any(|x| self.target(x))
            }
            ExprKind::Builtin(b, args) => self.builtin_target(*b, args),
            ExprKind::Call(id, _) => self.targets.insert(*id) && self.target(&self.ops[*id].body),
        }
    }

    /// Whether the result of builtin `b` applied to `args` may be or contain an unbuilt
    /// function
    fn builtin_target(&mut self, b: BuiltinId, args: &[Expr]) -> bool {
        match b {
            // what a register was set to or an evaluation around this one kept is not in the
            // text
            BuiltinId::TlcGet => true,
            BuiltinId::Java(j) if matches!(j.reach(), Reach::Registers | Reach::State) => true,
            BuiltinId::Plus
            | BuiltinId::Minus
            | BuiltinId::Times
            | BuiltinId::Div
            | BuiltinId::Mod
            | BuiltinId::Pow
            | BuiltinId::Lt
            | BuiltinId::Gt
            | BuiltinId::Le
            | BuiltinId::Ge
            | BuiltinId::Range
            | BuiltinId::Neg
            | BuiltinId::Nat
            | BuiltinId::IntSet
            | BuiltinId::Real
            | BuiltinId::Subseteq
            | BuiltinId::Boolean
            | BuiltinId::Strings
            | BuiltinId::Len
            | BuiltinId::IsFiniteSet
            | BuiltinId::Cardinality
            | BuiltinId::PrintT
            | BuiltinId::Assert
            | BuiltinId::JavaTime
            | BuiltinId::TlcSet
            | BuiltinId::Any
            | BuiltinId::ToString
            | BuiltinId::Quantify
            | BuiltinId::SelectInSeq
            | BuiltinId::SelectInSubSeq
            | BuiltinId::SelectLastInSeq
            | BuiltinId::SelectLastInSubSeq
            | BuiltinId::DotDiGraph => false,
            BuiltinId::Print => args.get(1).is_some_and(|v| self.target(v)),
            BuiltinId::SelectSeq | BuiltinId::SortSeq | BuiltinId::RemoveFirstMatch => {
                args.first().is_some_and(|s| self.target(s))
            }
            BuiltinId::BagMethod(_)
            | BuiltinId::Domain
            | BuiltinId::ColonGt
            | BuiltinId::Union
            | BuiltinId::Intersect
            | BuiltinId::SetMinus
            | BuiltinId::Subset
            | BuiltinId::BigUnion
            | BuiltinId::Seq
            | BuiltinId::Concat
            | BuiltinId::Append
            | BuiltinId::Head
            | BuiltinId::Tail
            | BuiltinId::SubSeq
            | BuiltinId::AtAt
            | BuiltinId::Permutations
            | BuiltinId::RandomElement
            | BuiltinId::TlcEval
            | BuiltinId::FoldSet
            | BuiltinId::FoldFunction
            | BuiltinId::FoldSeq
            | BuiltinId::FoldFunctionOnSet
            | BuiltinId::FoldLeft
            | BuiltinId::FoldRight
            | BuiltinId::FoldLeftDomain
            | BuiltinId::FoldRightDomain
            | BuiltinId::FoldBag
            | BuiltinId::Java(_) => args.iter().any(|a| self.target(a)),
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
}

/// Whether `v` holds any unbuilt function (either a lazy closure handle or a function whose
/// domain TLC keeps as a `FcnLambdaValue`)
fn value_holds_unbuilt(v: &Value) -> bool {
    if v.runtime_class() == RuntimeClass::FcnLambda {
        return true;
    }
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
        Value::LazyFun(_) => true,
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(value_holds_unbuilt),
        Value::Rec(fs, _) => fs.snapshot_iter().any(|(_, x)| value_holds_unbuilt(x)),
        Value::Fun(kv, _) => kv
            .snapshot_iter()
            .any(|(k, x)| value_holds_unbuilt(k) || value_holds_unbuilt(x)),
        Value::Lazy(l) => match &**l {
            Lazy::Filter(_) => true,
            Lazy::Unreduced(xs, _, origin) => {
                xs.iter().any(value_holds_unbuilt)
                    || match origin {
                        Origin::Filter(s, _) => value_holds_unbuilt(s),
                        Origin::Cap(a, b) | Origin::Diff(a, b) => {
                            value_holds_unbuilt(a) || value_holds_unbuilt(b)
                        }
                        Origin::Enum => false,
                    }
            }
            Lazy::Held(xs, held) => value_holds_unbuilt(held) || xs.iter().any(value_holds_unbuilt),
            Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => {
                value_holds_unbuilt(s)
            }
            Lazy::FunSet(a, b) | Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                value_holds_unbuilt(a) || value_holds_unbuilt(b)
            }
            Lazy::RecSet(fs) => fs.iter().any(|(_, s)| value_holds_unbuilt(s)),
            Lazy::Product(ss) => ss.iter().any(value_holds_unbuilt),
            Lazy::FailedFilter(s, passed, _) => {
                value_holds_unbuilt(s) || passed.iter().any(value_holds_unbuilt)
            }
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => false,
        },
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
