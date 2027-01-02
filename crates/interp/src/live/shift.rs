//! When a cycle of views whose states only grow goes on for ever
//!
//! Under a VIEW a cycle can close in the view alone. Logs that share a growing prefix, which the
//! VIEW drops, never meet a state again, and a trip that ran once, or 64 times, proves no next
//! one: a guard may read how long the logs are. This module proves the next trip.
//!
//! Write `P ++ s` for the state `s` with the sequence `P` before each of its logs, the variables
//! that hold a sequence, or a function whose values are all sequences, and that the trip
//! changed. The trip went from `P ++ w` to `P ++ u ++ w`: it put `u` behind the prefix and left
//! the rest. [`Rules::kind`] gives an expression a [`Kind`] only where its value under `P ++ s`
//! follows from its value under `s` in the same way for every `P`, errors included. Where Next's
//! actions and every atom of the liveness checks have the kind of a value `P` does not change,
//! Next has the step `P ++ s` to `P ++ t` for one `P` only if it has it for every `P`, with the
//! same atoms. So the trip from `w` leads to `u ++ w`, the same trip from there to `u ++ u ++ w`,
//! and so on, and every trip has the atoms of the one that was checked
//!
//! An expression with no kind proves nothing, so the check is refused. `Len(log) < 300` has
//! none: it compares a length with a number that does not grow. Nor does a trip under a
//! CONSTRAINT or ACTION_CONSTRAINT prove anything, as the replay runs Next without them

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use super::graph::Recorder;
use crate::eval::{Binding, Env, Machine};
use crate::value::Value;
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprKind, JavaNative, LetDef, Literal, LocalSlot, PathEl,
};
use warpspec_tableau::frontend::AtomKind;

/// Expressions one proof may read, as it reads an operator's body again at each call
const FUEL: u32 = 1 << 20;

/// How a value depends on the prefix `P` before each log
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// It does not. The number it is, where it is a literal
    Fixed(Option<i64>),
    /// `Len(P) + k`, with the least `k` known for it
    Length(Option<i64>),
    /// `P` before a sequence `P` does not change
    Log,
    /// A function whose domain `P` does not change and whose values are all [`Self::Log`]
    Logs,
}

const FIXED: Option<Kind> = Some(Kind::Fixed(None));

impl Kind {
    fn is_fixed(self) -> bool {
        matches!(self, Self::Fixed(_))
    }

    /// Whether `self` and `other` change with `P` alike, so `P` cannot change how two such
    /// values compare
    fn alike(self, other: Self) -> bool {
        std::mem::discriminant(&self) == std::mem::discriminant(&other)
    }

    /// The kind of a value that is one of the two
    fn either(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Fixed(a), Self::Fixed(b)) => Some(Self::Fixed(a.filter(|_| a == b))),
            (Self::Length(a), Self::Length(b)) => {
                Some(Self::Length(a.zip(b).map(|(a, b)| a.min(b))))
            }
            (a, b) => a.alike(b).then_some(a),
        }
    }
}

/// The proof that a trip around a cycle of views can be taken again and again
pub(super) struct Growth<'a, 'p> {
    m: &'a Machine<'p>,
    g: &'a Recorder<'p>,
    /// Whether the model is [`uniform`] for the kinds last asked about, which the trips of one
    /// walk share
    typed: RefCell<Option<(Vec<Kind>, bool)>>,
}

impl<'a, 'p> Growth<'a, 'p> {
    pub(super) fn new(m: &'a Machine<'p>, g: &'a Recorder<'p>) -> Self {
        Self {
            m,
            g,
            typed: RefCell::new(None),
        }
    }

    /// Whether the trip from `s` to `t`, two states of one view, repeats for ever: it put the
    /// same values behind one prefix of every log it changed, and neither Next nor an atom of
    /// the checks can tell how long that prefix is
    pub(super) fn repeats(&self, s: &[Value], t: &[Value]) -> bool {
        // TLC's replay, which the trip is, steps through states a constraint prunes
        let constraints = self.m.constraints();
        if constraints.prunes_states() || constraints.prunes_steps() {
            return false;
        }
        let Some(vars) = grown(s, t) else {
            return false;
        };
        let mut typed = self.typed.borrow_mut();
        match &*typed {
            Some((known, answer)) if *known == vars => *answer,
            _ => {
                let answer = uniform(self.m, self.g, vars.clone());
                *typed = Some((vars, answer));
                answer
            }
        }
    }
}

/// The elements of `v` where it is a sequence
fn sequence(v: &Value) -> Option<&[Value]> {
    match v {
        Value::Seq(xs, _) => Some(xs),
        _ => None,
    }
}

/// The kind of each variable over the trip from `s` to `t`, or None where the trip did more than
/// put the same values behind one prefix of every log it changed
fn grown(s: &[Value], t: &[Value]) -> Option<Vec<Kind>> {
    let mut kinds = Vec::with_capacity(s.len());
    let mut logs: Vec<(&[Value], &[Value])> = Vec::new();
    for (a, b) in s.iter().zip(t) {
        if a == b {
            kinds.push(Kind::Fixed(None));
            continue;
        }
        let before = logs.len();
        let nested = match (a, b) {
            (Value::Fun(a, _), Value::Fun(b, _)) => {
                for ((key, x), (k, y)) in a.iter().zip(b.iter()) {
                    if key != k {
                        return None;
                    }
                    logs.push((sequence(x)?, sequence(y)?));
                }
                a.len() == b.len()
            }
            (Value::Rec(a, _), Value::Rec(b, _)) => {
                for ((key, x), (k, y)) in a.iter().zip(b.iter()) {
                    if key != k {
                        return None;
                    }
                    logs.push((sequence(x)?, sequence(y)?));
                }
                a.len() == b.len()
            }
            // a function on 1..n
            (Value::Seq(a, _), Value::Seq(b, _)) if a.len() == b.len() => {
                for (x, y) in a.iter().zip(b.iter()) {
                    logs.push((sequence(x)?, sequence(y)?));
                }
                true
            }
            (Value::Seq(a, _), Value::Seq(b, _)) => {
                logs.push((a, b));
                kinds.push(Kind::Log);
                continue;
            }
            _ => return None,
        };
        if !nested || logs.len() == before {
            return None;
        }
        kinds.push(Kind::Logs);
    }
    let (&(first, last), rest) = logs.split_first()?;
    let more = last.len().checked_sub(first.len())?;
    let prefix = rest.iter().fold(first.len(), |n, (a, _)| {
        let shared = a.iter().zip(first).take_while(|(x, y)| x == y).count();
        n.min(shared)
    });
    let put = last.get(..prefix + more)?;
    let grew = |&(a, b): &(&[Value], &[Value])| {
        b.len() == a.len() + more
            && b[..prefix] == a[..prefix]
            && b[..prefix + more] == *put
            && b[prefix + more..] == a[prefix..]
    };
    logs.iter().all(grew).then_some(kinds)
}

/// Whether neither an action of Next nor an atom of `g`'s checks depends on the prefix, where
/// the variables are of the kinds `vars`
fn uniform<'p>(m: &Machine<'p>, g: &Recorder<'p>, vars: Vec<Kind>) -> bool {
    let Ok(actions) = m.next_actions() else {
        return false;
    };
    let uses = &m.prog.uses;
    let rules = Rules {
        m,
        vars,
        fuel: Cell::new(FUEL),
    };
    // what an effect or a register gives can differ on the next trip
    let fixed = |e: &'p Expr, env: &Env<'p>| {
        uses.scoped(e, env).is_pure()
            && rules.kind(e, &rules.scope(env)).is_some_and(Kind::is_fixed)
    };
    let read = |e: &'p Expr, env: &Env<'p>| {
        uses.scoped(e, env).is_pure() && rules.changes(e, &rules.scope(env)).is_some()
    };
    let plan = &g.plan;
    actions.iter().all(|a| {
        let (pred, env) = a.predicate();
        fixed(pred, env)
    }) && plan.state.iter().chain(&plan.step).all(|a| match a.kind {
        AtomKind::Pred(e) | AtomKind::Bare(e) => fixed(e, &a.env),
        AtomKind::Enabled { act, sub }
        | AtomKind::Angle { act, sub, .. }
        | AtomKind::Square { act, sub }
        | AtomKind::Implied { act, sub } => fixed(act, &a.env) && read(sub, &a.env),
    })
}

/// What a local name stands for
enum Slot<'p> {
    /// A value, or None where its kind is not known, which only a use of it refuses
    Is(Option<Kind>),
    Def(&'p LetDef),
}

struct Frame<'p> {
    slots: Vec<Slot<'p>>,
    next: Scope<'p>,
}

type Scope<'p> = Option<Rc<Frame<'p>>>;

fn push<'p>(scope: &Scope<'p>, slots: Vec<Slot<'p>>) -> Scope<'p> {
    Some(Rc::new(Frame {
        slots,
        next: scope.clone(),
    }))
}

struct Rules<'a, 'p> {
    m: &'a Machine<'p>,
    /// The kind of each variable, in the state a step leaves and in the one it reaches
    vars: Vec<Kind>,
    fuel: Cell<u32>,
}

impl<'p> Rules<'_, 'p> {
    /// The names of the environment startup left an action or an atom in
    fn scope(&self, env: &Env<'p>) -> Scope<'p> {
        let frame = env.as_ref()?;
        let slots = frame.slots.iter().map(|b| match b {
            Binding::Val(Value::Int(n)) => Slot::Is(Some(Kind::Fixed(Some(*n)))),
            Binding::Val(_) => Slot::Is(FIXED),
            Binding::Thunk(e, env) | Binding::Arg(e, env, _) => {
                Slot::Is(self.kind(e, &self.scope(env)))
            }
            Binding::Let(def, ..) => Slot::Def(def),
            Binding::Op(_) => Slot::Is(None),
        });
        Some(Rc::new(Frame {
            slots: slots.collect(),
            next: self.scope(&frame.next),
        }))
    }

    /// The kind of `e`'s value, or None where none is known
    fn kind(&self, e: &'p Expr, scope: &Scope<'p>) -> Option<Kind> {
        self.fuel.set(self.fuel.get().checked_sub(1)?);
        let kind = |e| self.kind(e, scope);
        match &e.kind {
            ExprKind::Lit(Literal::Int(n)) => Some(Kind::Fixed(Some(*n))),
            ExprKind::Lit(Literal::Str(_) | Literal::Bool(_)) | ExprKind::Const(_) => FIXED,
            ExprKind::Local(slot) => self.local(*slot, &[], scope),
            ExprKind::Label(e) | ExprKind::Prime(e) => kind(e),
            ExprKind::Var(v) | ExprKind::Primed(v) => self.vars.get(v.index()).copied(),
            ExprKind::Call(id, args) => {
                let op = &self.m.prog.hir.ops[*id];
                // startup keeps one value of it, whatever the state
                if op.startup_reads_state {
                    return None;
                }
                let kinds: Vec<_> = args.iter().map(kind).collect();
                // the same value from the same arguments, however it is computed
                if op.constant && kinds.iter().all(|k| k.is_some_and(Kind::is_fixed)) {
                    return FIXED;
                }
                if op.recursive || op.params.iter().any(|&arity| arity > 0) {
                    return None;
                }
                let args = kinds.into_iter().map(Slot::Is).collect();
                self.kind(&op.body, &push(&None, args))
            }
            ExprKind::CallLocal(slot, args) => self.local(*slot, args, scope),
            ExprKind::Builtin(id, args) => self.builtin(*id, args, scope),
            ExprKind::And(xs)
            | ExprKind::Or(xs)
            | ExprKind::SetEnum(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Product(xs) => self.fixed(xs, scope),
            ExprKind::Not(e) | ExprKind::Field(e, _) | ExprKind::Enabled(e) => {
                self.fixed([&**e], scope)
            }
            ExprKind::Implies(a, b)
            | ExprKind::Equiv(a, b)
            | ExprKind::In(a, b)
            | ExprKind::NotIn(a, b)
            | ExprKind::FuncSet(a, b) => self.fixed([&**a, &**b], scope),
            // a variable Next has not assigned takes the other side, which is of its kind
            ExprKind::Eq(a, b) | ExprKind::Neq(a, b) => {
                kind(a)?.alike(kind(b)?).then_some(Kind::Fixed(None))
            }
            ExprKind::If(test, a, b) => {
                self.fixed([&**test], scope)?;
                kind(a)?.either(kind(b)?)
            }
            ExprKind::Case(arms, other) => {
                self.fixed(arms.iter().map(|(test, _)| test), scope)?;
                let mut values = arms
                    .iter()
                    .map(|(_, e)| e)
                    .chain(other.as_deref())
                    .map(kind);
                let first = values.next()??;
                values.try_fold(first, |a, b| a.either(b?))
            }
            ExprKind::Let(group, body) => {
                let defs = group.defs.iter().map(Slot::Def).collect();
                self.kind(body, &push(scope, defs))
            }
            ExprKind::Quant(_, binds, body) | ExprKind::SetMap(body, binds) => {
                self.fixed([&**body], &self.bind(binds, scope)?)
            }
            ExprKind::Choose(bind, body) | ExprKind::SetFilter(bind, body) => {
                self.fixed([&**body], &self.bind(std::slice::from_ref(&**bind), scope)?)
            }
            ExprKind::FuncCons(binds, body) => match self.kind(body, &self.bind(binds, scope)?)? {
                Kind::Fixed(_) => FIXED,
                Kind::Log => Some(Kind::Logs),
                Kind::Length(_) | Kind::Logs => None,
            },
            ExprKind::Record(fields) | ExprKind::RecordSet(fields) => {
                self.fixed(fields.iter().map(|(_, e)| e), scope)
            }
            ExprKind::Except(f, updates) => {
                let (whole, entry) = match kind(f)? {
                    Kind::Fixed(_) => (Kind::Fixed(None), Kind::Fixed(None)),
                    Kind::Logs => (Kind::Logs, Kind::Log),
                    Kind::Length(_) | Kind::Log => return None,
                };
                for (path, e) in updates {
                    // an update inside a log reads the log by its position
                    if whole == Kind::Logs && path.len() != 1 {
                        return None;
                    }
                    for el in path {
                        match el {
                            PathEl::Idx(at) => self.fixed(at, scope)?,
                            PathEl::Field(_) => Kind::Fixed(None),
                        };
                    }
                    let at = push(scope, vec![Slot::Is(Some(entry))]);
                    if !self.kind(e, &at)?.alike(entry) {
                        return None;
                    }
                }
                Some(whole)
            }
            ExprKind::App(f, args) => {
                self.fixed(args, scope)?;
                match kind(f)? {
                    Kind::Fixed(_) => FIXED,
                    Kind::Logs => Some(Kind::Log),
                    Kind::Length(_) | Kind::Log => None,
                }
            }
            ExprKind::Unchanged(e) => self.changes(e, scope),
            ExprKind::SquareAct(a, v) | ExprKind::AngleAct(a, v) => {
                self.fixed([&**a], scope)?;
                self.changes(v, scope)
            }
            ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Fresh(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Compose(..)
            | ExprKind::Temporal(..) => None,
        }
    }

    /// The fixed kind of a value computed from `parts` alone, where each of them is fixed
    fn fixed(&self, parts: impl IntoIterator<Item = &'p Expr>, scope: &Scope<'p>) -> Option<Kind> {
        parts
            .into_iter()
            .all(|e| self.kind(e, scope).is_some_and(Kind::is_fixed))
            .then_some(Kind::Fixed(None))
    }

    /// The fixed kind of whether a step changes `e`. Each side has the kinds of the other, part
    /// by part, so `e` may hold logs in a tuple, as `vars` does
    fn changes(&self, e: &'p Expr, scope: &Scope<'p>) -> Option<Kind> {
        match &e.kind {
            ExprKind::Tuple(parts) => {
                let all = parts.iter().all(|e| self.changes(e, scope).is_some());
                all.then_some(Kind::Fixed(None))
            }
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.m.prog.hir.ops[*id];
                let plain = !op.recursive && !op.startup_reads_state;
                plain.then(|| self.changes(&op.body, &None))?
            }
            _ => self.kind(e, scope).map(|_| Kind::Fixed(None)),
        }
    }

    /// The scope of a body under `binds`, whose sets read the scope outside and hold values `P`
    /// does not change
    fn bind(&self, binds: &'p [Bind], scope: &Scope<'p>) -> Option<Scope<'p>> {
        self.fixed(binds.iter().map(|b| &b.set), scope)?;
        Some(binds.iter().fold(scope.clone(), |scope, b| {
            push(&scope, (0..b.n).map(|_| Slot::Is(FIXED)).collect())
        }))
    }

    /// The kind of the local name `slot`, applied to `args`
    fn local(&self, slot: LocalSlot, args: &'p [Expr], scope: &Scope<'p>) -> Option<Kind> {
        let mut at = scope;
        for _ in 0..slot.depth {
            at = &at.as_ref()?.next;
        }
        match at.as_ref()?.slots.get(slot.idx as usize)? {
            Slot::Is(kind) => kind.filter(|_| args.is_empty()),
            Slot::Def(def) => {
                if def.recursive || def.params.iter().any(|&arity| arity > 0) {
                    return None;
                }
                if def.params.is_empty() {
                    return self.kind(&def.body, at);
                }
                let args = args.iter().map(|a| Slot::Is(self.kind(a, scope))).collect();
                self.kind(&def.body, &push(at, args))
            }
        }
    }

    /// The kind of a built-in operator's value. One that reads a log has a rule here, and the
    /// value of any other follows from its arguments alone
    fn builtin(&self, id: BuiltinId, args: &'p [Expr], scope: &Scope<'p>) -> Option<Kind> {
        use BuiltinId as B;
        use Kind::{Fixed, Length, Log};
        let kinds = args
            .iter()
            .map(|a| self.kind(a, scope))
            .collect::<Option<Vec<_>>>()?;
        let sum =
            |least: Option<i64>, n: Option<i64>| least.zip(n).and_then(|(a, b)| a.checked_add(b));
        match (id, kinds.as_slice()) {
            (_, all) if all.iter().all(|k| k.is_fixed()) => FIXED,
            (B::Len, [Log]) => Some(Length(Some(0))),
            (B::Concat | B::Append, [Log, Fixed(_)]) => Some(Log),
            // from past the prefix
            (B::SubSeq, [Log, Length(Some(1..)), Length(_)]) => FIXED,
            // all of the prefix
            (B::SubSeq, [Log, Fixed(Some(1)), Length(Some(0..))]) => Some(Log),
            (B::Plus, &[Length(k), Fixed(n)] | &[Fixed(n), Length(k)]) => Some(Length(sum(k, n))),
            (B::Minus, &[Length(k), Fixed(n)]) => {
                Some(Length(sum(k, n.and_then(i64::checked_neg))))
            }
            (B::Minus | B::Lt | B::Gt | B::Le | B::Ge, [Length(_), Length(_)]) => FIXED,
            (B::Java(JavaNative::IsPrefix), [Log, Log]) => FIXED,
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::Budget;

    fn sequence_of(xs: impl Iterator<Item = Value>) -> Value {
        Value::seq(xs.collect(), Budget::TLC32_TEST).expect("a sequence")
    }

    fn log(entries: &[i64]) -> Value {
        sequence_of(entries.iter().copied().map(Value::Int))
    }

    fn logs(all: &[&[i64]]) -> Value {
        sequence_of(all.iter().map(|entries| log(entries)))
    }

    #[test]
    fn a_trip_puts_the_same_entries_behind_one_prefix_of_every_log_it_changes() {
        let n = Value::Int(7);
        // 1 2 before both logs, and the trip put 3 there
        let s = [logs(&[&[1, 2, 9], &[1, 2]]), n.clone()];
        let t = [logs(&[&[1, 2, 3, 9], &[1, 2, 3]]), n.clone()];
        let kinds = vec![Kind::Logs, Kind::Fixed(None)];
        assert_eq!(grown(&s, &t), Some(kinds));
        let (s, t) = ([log(&[1, 9])], [log(&[1, 2, 1, 9])]);
        assert_eq!(grown(&s, &t), None, "the whole log is the prefix");
        let (s, t) = ([log(&[1])], [log(&[1, 2])]);
        assert_eq!(grown(&s, &t), Some(vec![Kind::Log]));
    }

    #[test]
    fn any_other_change_is_no_growth() {
        let s = logs(&[&[1, 9], &[1]]);
        for t in [
            // the entries after the prefix changed
            logs(&[&[1, 2, 8], &[1, 2]]),
            // one log grew by more, by another entry, or not at all
            logs(&[&[1, 2, 2, 9], &[1, 2]]),
            logs(&[&[1, 2, 9], &[1, 3]]),
            logs(&[&[1, 2, 9], &[1]]),
            // a log was cut, or the prefix was
            logs(&[&[1], &[]]),
            logs(&[&[2, 2, 9], &[2, 2]]),
            Value::Int(1),
        ] {
            assert_eq!(grown(std::slice::from_ref(&s), &[t]), None);
        }
        assert_eq!(
            grown(std::slice::from_ref(&s), std::slice::from_ref(&s)),
            None
        );
        assert_eq!(grown(&[Value::Int(1)], &[Value::Int(2)]), None);
    }
}
