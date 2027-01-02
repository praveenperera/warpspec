//! What the calls of one question give it, so a definition that names another more than once
//! costs the question one visit and not one for each path to it

use std::cell::RefCell;
use std::collections::HashMap;

use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Expr, ExprId, ExprKind};

use super::{Asked, DEPTH, Forms, FuncKind, SetClass, ShapeFrames};

/// What is asked of the value a call gives
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Question {
    Class,
    DomainClass,
    Settled(Asked),
    FuncKind,
    MemberFuncKind,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Answer {
    Class(SetClass),
    Kind(FuncKind),
    Holds(bool),
}

/// One call as a question meets it. Its body reads no name but its arguments, each told by the
/// expression it stands for and the frame that is read in
#[derive(PartialEq, Eq)]
struct Call {
    question: Question,
    target: FunctionTarget,
    args: Vec<(ExprId, usize)>,
}

/// Keeps the frames a call was told by, so no later frame takes their place in memory
trait Kept {}

impl<T> Kept for T {}

/// Each call's answer, by the body the call runs and how much deeper it may be followed
type Answers = HashMap<(ExprId, u32), Vec<(Call, Answer)>>;

/// The calls one question has asked about
#[derive(Default)]
pub(super) struct Calls<'a> {
    answers: RefCell<Answers>,
    frames: RefCell<Vec<Box<dyn Kept + 'a>>>,
}

impl<'a> Forms<'a, '_> {
    /// What `ask` gives for `e`, which `frames` holds the names of and `body` stands for. A
    /// call asked the same before gives the same again
    pub(super) fn remembered<F: ShapeFrames<'a>>(
        &self,
        question: Question,
        (e, body): (&'a Expr, &'a Expr),
        frames: &F,
        depth: u32,
        ask: impl FnOnce() -> Answer,
    ) -> Answer {
        let ExprKind::Call(_, args) = &e.kind else {
            return ask();
        };
        let mut held = Vec::with_capacity(args.len());
        let args = (args.iter())
            .map(|arg| {
                let (expr, at) = named(arg, frames);
                let told = (expr.id(), at.address());
                held.push(at);
                told
            })
            .collect();
        let call = Call {
            question,
            target: self.vars.target,
            args,
        };
        let key = (body.id(), depth);
        if let Some(calls) = self.calls.answers.borrow().get(&key)
            && let Some((_, answer)) = calls.iter().find(|(c, _)| *c == call)
        {
            return *answer;
        }
        let answer = ask();
        // one that ran out of steps tells nothing of the next question
        if self.steps.get() > 0 {
            self.calls.frames.borrow_mut().push(Box::new(held));
            let mut answers = self.calls.answers.borrow_mut();
            answers.entry(key).or_default().push((call, answer));
        }
        answer
    }
}

/// Whether `a` and `b`, written in `frames`, are one call of a definition on the same arguments
pub(crate) fn same_call<'a, F: ShapeFrames<'a>>(a: &'a Expr, b: &'a Expr, frames: &F) -> bool {
    let (ExprKind::Call(f, xs), ExprKind::Call(g, ys)) = (&a.kind, &b.kind) else {
        return false;
    };
    let same = |x: &'a Expr, y: &'a Expr| {
        let ((x, at), (y, other)) = (named(x, frames), named(y, frames));
        match (&x.kind, &y.kind) {
            (ExprKind::Lit(x), ExprKind::Lit(y)) => x == y,
            _ => x.id() == y.id() && at.address() == other.address(),
        }
    };
    f == g && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(x, y))
}

/// The expression the argument `arg` stands for, through the names that only pass it on
fn named<'a, F: ShapeFrames<'a>>(arg: &'a Expr, frames: &F) -> (&'a Expr, F) {
    let mut at = (arg, frames.clone());
    for _ in 0..DEPTH {
        let ExprKind::Local(slot) = &at.0.kind else {
            break;
        };
        let Some(next) = at.1.alias(*slot) else {
            break;
        };
        at = next;
    }
    at
}
