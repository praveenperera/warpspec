//! Whether an action that applies a function takes one path however TLC holds the function
//!
//! An action steps through the body of a function TLC still holds unbuilt, one path for each
//! alternative in it, where a built function only gives the value its entry has. Which of the
//! two TLC holds may rest on every earlier use of the function, which nothing here follows. So
//! an action applies a function only where TLC is sure to have built it, where it is
//! constructed anew right there, or where its body has a single path either way

use std::rc::Rc;

use warpspec_sema::evaluation::Entry;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, Literal, LocalSlot, VarId};
use warpspec_sema::startup::ConstantForm;

use super::apply::Constructor;
use super::env::{Bound, Callable, Env, Source, lookup};
use super::sets::member_frames;
use super::{Halt, Mode, R, Spec, St};
use crate::pipeline::admission::Decline;
use crate::pipeline::analysis::{Application, OperatorCall, ShapeFrames, application};
use crate::pipeline::types::DeclineReason;

/// How many expressions one answer may visit
const VISITS: u32 = 4096;

/// Which application could change the number of action paths
enum Uncertain {
    Application(ExprId),
    StoredGuard(ExprId),
    RecursiveCall(ExprId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Question {
    Action,
    Applied(u32),
}

enum Inputs<'a> {
    Operator(Env<'a>, &'a [Expr]),
    KeptDomain(Option<&'a Expr>),
    Expression,
}

impl Inputs<'_> {
    fn repeats(&self, outer: &Self) -> bool {
        match (self, outer) {
            (Self::Operator(scope, args), Self::Operator(previous, _)) => {
                let same_scope = match (scope, previous) {
                    (None, None) => true,
                    (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                    _ => false,
                };
                same_scope && !args.is_empty() && args.iter().all(scalar_argument)
            }
            (Self::KeptDomain(Some(key)), Self::KeptDomain(_)) => scalar_argument(key),
            _ => false,
        }
    }
}

fn scalar_argument(e: &Expr) -> bool {
    use BuiltinId as B;
    matches!(
        e.kind,
        ExprKind::Lit(_)
            | ExprKind::Builtin(
                B::Plus
                    | B::Minus
                    | B::Times
                    | B::Div
                    | B::Mod
                    | B::Pow
                    | B::Neg
                    | B::Lt
                    | B::Gt
                    | B::Le
                    | B::Ge
                    | B::Len
                    | B::Cardinality
                    | B::IsFiniteSet,
                _
            )
    )
}

struct Active<'a> {
    body: ExprId,
    question: Question,
    inputs: Inputs<'a>,
}

struct Paths<'s, 'a> {
    spec: &'s Spec<'a>,
    st: &'s St<'a>,
    active: Vec<Active<'a>>,
    left: u32,
    uncertain: Uncertain,
}

impl<'a> Spec<'a> {
    /// Declines an action that applies `f`, written in `env`, where how TLC holds the function
    /// decides its steps. `built` is the constructor the application enters, if any
    pub(super) fn applied_once(
        &self,
        f: &'a Expr,
        env: &Env<'a>,
        built: Option<&Constructor<'a>>,
        st: &St<'a>,
    ) -> R<()> {
        let anew = st.mode.action() && built.is_some_and(|c| c.fresh_at(f, env));
        self.one_path(f.id(), st, |p| anew || p.applied(f, env, 0))
    }

    /// Declines an action that enters the entry `body` of a recursive function startup kept
    /// the domain of, which every use shares
    pub(super) fn kept_once(&self, body: &'a Expr, st: &St<'a>) -> R<()> {
        self.one_path(body.id(), st, |p| {
            p.ask(
                body,
                Question::Action,
                Inputs::KeptDomain(None),
                &Env::global(),
            )
        })
    }

    fn one_path(
        &self,
        at: ExprId,
        st: &St<'a>,
        holds: impl FnOnce(&mut Paths<'_, 'a>) -> bool,
    ) -> R<()> {
        let mut paths = Paths {
            spec: self,
            st,
            active: Vec::new(),
            left: VISITS,
            uncertain: Uncertain::Application(at),
        };
        if holds(&mut paths) {
            return Ok(());
        }
        let reason = |expr, why: &str| DeclineReason::IdentitySensitive {
            op: None,
            expr: Some(expr),
            why: why.into(),
        };
        Err(match paths.uncertain {
            Uncertain::Application(expr) => Halt::from(reason(
                expr,
                "an action applies a function TLC may or may not have built",
            )),
            // a runtime trap cannot recover paths lost when the action was compiled
            Uncertain::StoredGuard(expr) => Halt::Decline(Decline::check(reason(
                expr,
                "VIEW may leave a stored action function unbuilt",
            ))),
            Uncertain::RecursiveCall(expr) => Halt::Decline(Decline::check(reason(
                expr,
                "a recursive call can change the action paths",
            ))),
        })
    }
}

/// What a name stands for, as far as the paths through it go
enum Name<'a> {
    /// An unevaluated argument or a definition of no arguments
    Alias(&'a Expr, Env<'a>),
    /// A member of the set, or a part of one
    Member(&'a Expr, Env<'a>),
    /// Any other value
    Value,
    Operator,
}

fn name<'a>(env: &Env<'a>, slot: LocalSlot) -> Name<'a> {
    match lookup(env, slot) {
        Some((Bound::Lazy(scoped), _)) => return Name::Alias(scoped.expr, scoped.env),
        Some((Bound::Let(def), at)) if def.params.is_empty() && !def.recursive => {
            return Name::Alias(&def.body, at);
        }
        Some((Bound::Let(_) | Bound::Op(_), _)) => return Name::Operator,
        // the frames of an entry no key was given hold no values
        Some((Bound::Held(_) | Bound::Val(_), _)) | None => {}
    }
    let frame = (0..slot.depth).try_fold(env, |at, _| at.as_ref().map(|frame| &frame.next));
    match frame.and_then(Option::as_ref).map(|frame| &frame.from) {
        Some(Source::MemberOf(scoped)) => Name::Member(scoped.expr, scoped.env.clone()),
        Some(Source::Startup | Source::PartOf(..) | Source::Unknown) | None => Name::Value,
    }
}

impl<'a> Paths<'_, 'a> {
    fn visit(&mut self) -> bool {
        self.left = self.left.saturating_sub(1);
        self.left > 0
    }

    /// Whether applying what `depth` further applications of `f` give takes one path
    fn applied(&mut self, f: &'a Expr, env: &Env<'a>, depth: u32) -> bool {
        if !self.visit() {
            return false;
        }
        match &f.kind {
            ExprKind::Label(x) => self.applied(x, env, depth),
            ExprKind::Let(g, body) => self.applied(body, &env.let_group(g), depth),
            ExprKind::If(_, a, b) => self.applied(a, env, depth) && self.applied(b, env, depth),
            ExprKind::Case(arms, other) => (arms.iter().map(|(_, x)| x))
                .chain(other.as_deref())
                .all(|x| self.applied(x, env, depth)),
            ExprKind::App(g, _) | ExprKind::Field(g, _) => self.applied(g, env, depth + 1),
            ExprKind::FuncCons(binds, body) => {
                let inner = member_frames(binds, env);
                let question = depth
                    .checked_sub(1)
                    .map_or(Question::Action, Question::Applied);
                self.ask(body, question, Inputs::Expression, &inner)
            }
            // an action reads an entry of a tuple or record as a value
            ExprKind::Tuple(xs) => match depth.checked_sub(1) {
                Some(depth) => xs.iter().all(|x| self.applied(x, env, depth)),
                None => true,
            },
            ExprKind::Record(xs) => match depth.checked_sub(1) {
                Some(depth) => xs.iter().all(|(_, x)| self.applied(x, env, depth)),
                None => true,
            },
            ExprKind::Except(g, _) => depth == 0 && self.built(g, env),
            ExprKind::Var(v) if self.st.mode.action() && self.spec.input.plan.view.is_some() => {
                // only a direct frozen constructor can use its body alone as
                // evidence. An extracted lambda can have pending EXCEPT updates
                (depth == 0
                    && (self.spec.facts.forms.built_functions(*v)
                        || self
                            .spec
                            .active_frozen()
                            .and_then(|vars| vars.init_expr(*v))
                            .is_some_and(|rhs| {
                                matches!(rhs.kind, ExprKind::FuncCons(..))
                                    && self.applied(rhs, &Env::global(), 0)
                            })))
                    || self.built(f, env)
            }
            ExprKind::Const(c) => matches!(
                self.spec.input.startup.cfg.form(*c),
                ConstantForm::Scalar | ConstantForm::ScalarSet
            ),
            ExprKind::Call(op, args) => {
                let body =
                    match application(self.spec.input, &self.spec.facts.effects, f, Entry::Value) {
                        Ok(Application::KeptDomain { body, .. }) => body,
                        Ok(_) => &self.spec.input.program.ops[*op].body,
                        Err(_) => return false,
                    };
                self.ask(
                    body,
                    Question::Applied(depth),
                    Inputs::Operator(Env::global(), args),
                    env,
                )
            }
            ExprKind::Local(slot) => match name(env, *slot) {
                Name::Alias(x, at) => {
                    self.ask(x, Question::Applied(depth), Inputs::Expression, &at)
                }
                Name::Member(set, at) => self.member(set, &at, depth),
                Name::Value | Name::Operator => false,
            },
            _ => self.built(f, env),
        }
    }

    /// [`Self::applied`] for every member of `set`
    fn member(&mut self, set: &'a Expr, env: &Env<'a>, depth: u32) -> bool {
        match &set.kind {
            ExprKind::SetEnum(xs) => xs.iter().all(|x| self.applied(x, env, depth)),
            _ => self.built(set, env),
        }
    }

    /// Whether the fingerprint includes the entire stored value
    fn built(&mut self, e: &'a Expr, env: &Env<'a>) -> bool {
        if !self.visit() {
            return false;
        }
        match &e.kind {
            // TLC builds no function of the state a composition's first action leads to
            ExprKind::Var(v) if self.st.mode.action() && self.spec.intermediate.is_some() => {
                self.spec.facts.forms.built_functions(*v)
            }
            // permutation comparisons can stop before reaching a field omitted by VIEW
            ExprKind::Var(v) if self.st.mode.action() => {
                if let Some(view) = &self.spec.input.plan.view
                    && !self.includes(view, &Env::global(), *v)
                {
                    self.uncertain = Uncertain::StoredGuard(e.id());
                    return false;
                }
                true
            }
            ExprKind::Label(x) | ExprKind::App(x, _) | ExprKind::Field(x, _) => self.built(x, env),
            ExprKind::Local(slot) => match name(env, *slot) {
                Name::Alias(x, at) => self.built(x, &at),
                Name::Member(set, at) => self.built(set, &at),
                Name::Value | Name::Operator => false,
            },
            _ => false,
        }
    }

    /// Whether fingerprinting this coordinate must visit the entire stored value
    fn includes(&mut self, view: &'a Expr, env: &Env<'a>, v: VarId) -> bool {
        if !self.visit() {
            return false;
        }
        match &view.kind {
            ExprKind::Var(id) => *id == v,
            ExprKind::Label(x) => self.includes(x, env, v),
            ExprKind::Tuple(xs) => xs.iter().any(|x| self.includes(x, env, v)),
            ExprKind::Record(xs) => xs.iter().any(|(_, x)| self.includes(x, env, v)),
            ExprKind::Let(g, body) => self.includes(body, &env.let_group(g), v),
            ExprKind::Local(slot) => env
                .alias(*slot)
                .is_some_and(|(x, at)| self.includes(x, &at, v)),
            ExprKind::Call(op, args) => {
                let def = &self.spec.input.program.ops[*op];
                !def.recursive && self.includes(&def.body, &Env::global().arguments(args, env), v)
            }
            ExprKind::CallLocal(slot, args) => {
                matches!(lookup(env, *slot), Some((Bound::Let(def), at))
                    if !def.recursive && self.includes(&def.body, &at.arguments(args, env), v))
            }
            ExprKind::If(c, a, b) => {
                // a listed key can select a specific field of a function-valued VIEW
                if let ExprKind::Eq(l, r) = &c.kind
                    && let (Some(x), Some(y)) = (literal(l, env), literal(r, env))
                {
                    return self.includes(if x == y { a } else { b }, env, v);
                }
                self.includes(a, env, v) && self.includes(b, env, v)
            }
            ExprKind::FuncCons(binds, body) => {
                let [bind] = binds.as_slice() else {
                    return false;
                };
                if bind.tuple || bind.n != 1 {
                    return false;
                }
                // one guaranteed entry suffices. An empty domain fingerprints no body
                let keys = match &bind.set.kind {
                    ExprKind::SetEnum(xs) => xs,
                    ExprKind::Builtin(BuiltinId::Range, xs)
                        if matches!(xs.as_slice(), [lo, hi]
                            if matches!((literal(lo, env), literal(hi, env)),
                                (Some(Literal::Int(l)), Some(Literal::Int(h))) if l <= h)) =>
                    {
                        xs
                    }
                    _ => return false,
                };
                keys.iter().any(|key| {
                    self.includes(body, &env.arguments(std::slice::from_ref(key), env), v)
                })
            }
            _ => false,
        }
    }

    /// Whether the action `e` takes one path, which goes on exactly where `e` is true
    fn once(&mut self, e: &'a Expr, env: &Env<'a>) -> bool {
        if !self.visit() {
            return false;
        }
        let entry = match self.st.mode {
            Mode::Init => Entry::Init,
            _ => Entry::PartialNext,
        };
        match application(self.spec.input, &self.spec.facts.effects, e, entry) {
            Ok(Application::Predicate | Application::Kept(_) | Application::Builtin(..)) => {
                return true;
            }
            Ok(Application::Function(f, _)) => return self.applied(f, env, 0),
            Ok(Application::KeptDomain { body, key, .. }) => {
                return self.ask(body, Question::Action, Inputs::KeptDomain(Some(key)), env);
            }
            Ok(Application::Operator(OperatorCall::Global(op, args))) => {
                let body = &self.spec.input.program.ops[op].body;
                return self.ask(
                    body,
                    Question::Action,
                    Inputs::Operator(Env::global(), args),
                    env,
                );
            }
            Ok(Application::Operator(OperatorCall::Local(slot, args))) => {
                return match lookup(env, slot) {
                    Some((Bound::Let(def), at) | (Bound::Op(Callable::Let(def, at)), _)) => {
                        self.ask(&def.body, Question::Action, Inputs::Operator(at, args), env)
                    }
                    Some((Bound::Lazy(scoped), _)) => self.ask(
                        scoped.expr,
                        Question::Action,
                        Inputs::Expression,
                        &scoped.env,
                    ),
                    Some((Bound::Val(_), _)) => true,
                    Some((Bound::Held(_) | Bound::Op(_), _)) | None => false,
                };
            }
            Ok(Application::Walk) => {}
            Ok(Application::Value) | Err(_) => return false,
        }
        match &e.kind {
            ExprKind::And(xs) => xs.iter().all(|x| self.once(x, env)),
            ExprKind::Label(x) => self.once(x, env),
            ExprKind::Let(g, body) => self.once(body, &env.let_group(g)),
            ExprKind::If(_, a, b) => self.once(a, env) && self.once(b, env),
            ExprKind::Case(arms, other) => (arms.iter().map(|(_, x)| x))
                .chain(other.as_deref())
                .all(|x| self.once(x, env)),
            ExprKind::Implies(_, b) => self.once(b, env),
            ExprKind::Quant(true, binds, body) => self.once(body, &member_frames(binds, env)),
            ExprKind::Local(slot) => match name(env, *slot) {
                Name::Alias(x, at) => self.ask(x, Question::Action, Inputs::Expression, &at),
                Name::Member(..) | Name::Value => true,
                Name::Operator => false,
            },
            ExprKind::Eq(x, _) | ExprKind::In(x, _) => self.tests(x, env),
            ExprKind::Builtin(_, args) => args.first().is_some_and(|x| self.tests(x, env)),
            _ => false,
        }
    }

    /// Whether a comparison with `x` on its left assigns no variable
    fn tests(&self, x: &'a Expr, env: &Env<'a>) -> bool {
        matches!(self.spec.target(x, env, self.st), Ok(None))
    }

    fn ask(
        &mut self,
        body: &'a Expr,
        question: Question,
        inputs: Inputs<'a>,
        caller: &Env<'a>,
    ) -> bool {
        if let Some(outer) = self.active.iter().find(|a| a.body == body.id()) {
            if question == outer.question && inputs.repeats(&outer.inputs) {
                return true;
            }
            self.uncertain = Uncertain::RecursiveCall(body.id());
            return false;
        }
        let env = match &inputs {
            Inputs::Operator(scope, args) => scope.arguments(args, caller),
            Inputs::KeptDomain(_) => Env::global().values(),
            Inputs::Expression => caller.clone(),
        };
        self.active.push(Active {
            body: body.id(),
            question,
            inputs,
        });
        let answer = match question {
            Question::Action => self.once(body, &env),
            Question::Applied(depth) => self.applied(body, &env, depth),
        };
        self.active.pop();
        answer
    }
}

/// A literal or the literal bound to a projection parameter
fn literal<'a>(e: &'a Expr, env: &Env<'a>) -> Option<&'a Literal> {
    let e = match e.kind {
        ExprKind::Local(slot) => env.alias(slot)?.0,
        _ => e,
    };
    match &e.kind {
        ExprKind::Lit(value) => Some(value),
        _ => None,
    }
}
