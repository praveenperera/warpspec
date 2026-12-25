//! Whether an action that applies a function takes one path however TLC holds the function
//!
//! An action steps through the body of a function TLC still holds unbuilt, one path for each
//! alternative in it, where a built function only gives the value its entry has. Which of the
//! two TLC holds may rest on every earlier use of the function, which nothing here follows. So
//! an action applies a function only where TLC is sure to have built it, where it is
//! constructed anew right there, or where its body has a single path either way

use warpspec_sema::evaluation::Entry;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, LocalSlot};

use super::apply::Constructor;
use super::env::{Bound, Callable, Env, Source, lookup};
use super::sets::member_frames;
use super::{Halt, Mode, R, Spec, St};
use crate::pipeline::analysis::{
    Application, OperatorCall, ShapeFrames, application, built_at_startup,
};
use crate::pipeline::types::DeclineReason;

/// How many expressions one answer may visit
const VISITS: u32 = 4096;

/// One question about a body, which ends at the bodies it is already inside
struct Paths<'s, 'a> {
    spec: &'s Spec<'a>,
    st: &'s St,
    /// The function bodies being followed: a call back into one adds no path of its own
    entries: Vec<ExprId>,
    /// The operator bodies being followed, whose arguments may differ from call to call
    calls: Vec<ExprId>,
    left: u32,
}

impl<'a> Spec<'a> {
    /// Declines an action that applies `f`, written in `env`, where how TLC holds the function
    /// decides its steps. `built` is the constructor the application enters, if any
    pub(super) fn applied_once(
        &self,
        f: &'a Expr,
        env: &Env<'a>,
        built: Option<&Constructor<'a>>,
        st: &St,
    ) -> R<()> {
        let anew = st.mode == Mode::Next && built.is_some_and(|c| c.anew);
        self.one_path(f.id(), st, |p| anew || p.applied(f, env, 0))
    }

    /// Declines an action that enters the entry `body` of a recursive function startup kept
    /// the domain of, which every use shares
    pub(super) fn kept_once(&self, body: &'a Expr, st: &St) -> R<()> {
        self.one_path(body.id(), st, |p| {
            p.within(body, |p| p.once(body, &Env::global().values()))
        })
    }

    fn one_path(
        &self,
        at: ExprId,
        st: &St,
        holds: impl FnOnce(&mut Paths<'_, 'a>) -> bool,
    ) -> R<()> {
        let mut paths = Paths {
            spec: self,
            st,
            entries: Vec::new(),
            calls: Vec::new(),
            left: VISITS,
        };
        if holds(&mut paths) {
            return Ok(());
        }
        Err(Halt::from(DeclineReason::IdentitySensitive {
            op: None,
            expr: Some(at),
            why: "an action applies a function TLC may or may not have built".into(),
        }))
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
        Some((Bound::Lazy(x, at), _)) => return Name::Alias(x, at),
        Some((Bound::Let(def), at)) if def.params.is_empty() => return Name::Alias(&def.body, at),
        Some((Bound::Let(_) | Bound::Op(_), _)) => return Name::Operator,
        // the frames of an entry no key was given hold no values
        Some((Bound::Val(_), _)) | None => {}
    }
    let frame = (0..slot.depth).try_fold(env, |at, _| at.as_ref().map(|frame| &frame.next));
    match frame.and_then(Option::as_ref).map(|frame| &frame.from) {
        Some(Source::MemberOf(set, at)) => Name::Member(set, at.clone()),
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
                match depth.checked_sub(1) {
                    Some(depth) => self.applied(body, &inner, depth),
                    None => self.within(body, |p| p.once(body, &inner)),
                }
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
            ExprKind::Const(_) => true,
            ExprKind::Call(op, args) => {
                // a constant startup built eagerly is already a concrete function value
                if args.is_empty()
                    && !self.spec.input.program.as_written.holds(f.id())
                    && built_at_startup(self.spec.input, &self.spec.facts.effects, *op)
                {
                    return true;
                }
                let def = &self.spec.input.program.ops[*op];
                self.called(&def.body, args, |p| {
                    p.applied(&def.body, &Env::global().arguments(args, env), depth)
                })
            }
            ExprKind::Local(slot) => match name(env, *slot) {
                Name::Alias(x, at) => self.applied(x, &at, depth),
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

    /// Whether `e` is part of a current state, all of which TLC built to fingerprint it
    fn built(&mut self, e: &'a Expr, env: &Env<'a>) -> bool {
        if !self.visit() {
            return false;
        }
        match &e.kind {
            ExprKind::Var(_) => self.st.mode == Mode::Next,
            ExprKind::Label(x) | ExprKind::App(x, _) | ExprKind::Field(x, _) => self.built(x, env),
            ExprKind::Local(slot) => match name(env, *slot) {
                Name::Alias(x, at) => self.built(x, &at),
                Name::Member(set, at) => self.built(set, &at),
                Name::Value | Name::Operator => false,
            },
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
            Ok(Application::KeptDomain { body, .. }) => {
                return self.within(body, |p| p.once(body, &Env::global().values()));
            }
            Ok(Application::Operator(OperatorCall::Global(op, args))) => {
                let body = &self.spec.input.program.ops[op].body;
                let inner = Env::global().arguments(args, env);
                return self.called(body, args, |p| p.once(body, &inner));
            }
            Ok(Application::Operator(OperatorCall::Local(slot, args))) => {
                return match lookup(env, slot) {
                    Some((Bound::Let(def), at) | (Bound::Op(Callable::Let(def, at)), _)) => self
                        .called(&def.body, args, |p| {
                            p.once(&def.body, &at.arguments(args, env))
                        }),
                    Some((Bound::Lazy(x, at), _)) => self.once(x, &at),
                    Some((Bound::Val(_), _)) => true,
                    Some((Bound::Op(_), _)) | None => false,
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
                Name::Alias(x, at) => self.called(x, &[], |p| p.once(x, &at)),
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

    /// `f` inside the function entry `body`, true where the question is already inside it
    fn within(&mut self, body: &'a Expr, f: impl FnOnce(&mut Self) -> bool) -> bool {
        if self.entries.contains(&body.id()) {
            return true;
        }
        self.entries.push(body.id());
        let r = f(self);
        self.entries.pop();
        r
    }

    /// `f` inside the operator `body` called with `args`. A call back into it adds no path of
    /// its own where the arguments are values no path runs through
    fn called(
        &mut self,
        body: &'a Expr,
        args: &'a [Expr],
        f: impl FnOnce(&mut Self) -> bool,
    ) -> bool {
        if self.calls.contains(&body.id()) {
            let plain = |x: &Expr| matches!(x.kind, ExprKind::Lit(_) | ExprKind::Builtin(..));
            return !args.is_empty() && args.iter().all(plain);
        }
        self.calls.push(body.id());
        let r = f(self);
        self.calls.pop();
        r
    }
}
