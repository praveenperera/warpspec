//! What the calls of one question give it, so a definition that names another more than once
//! costs the question one visit and not one for each path to it

use std::cell::RefCell;
use std::collections::HashMap;

use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};

use super::{Asked, DEPTH, Forms, FuncKind, ShapeFrames, ValueClass};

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
    Class(ValueClass),
    Kind(FuncKind),
    Holds(bool),
}

/// What tells one argument of a call from another
#[derive(PartialEq, Eq)]
enum Argument {
    /// A sum or another number an operator gives. None holds a set or a function, so no
    /// question on a call that takes one has another answer for the next
    Number,
    /// The expression it stands for and the frame that is read in
    Written(ExprId, usize),
}

/// One call as a question meets it. Its body reads no name but its arguments
#[derive(PartialEq, Eq)]
struct Call {
    question: Question,
    target: FunctionTarget,
    args: Vec<Argument>,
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
                if numeric(expr).is_some() {
                    return Argument::Number;
                }
                let told = Argument::Written(expr.id(), at.address());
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

/// The operands of `e` where it is arithmetic, which gives a number or an error
fn numeric(e: &Expr) -> Option<(BuiltinId, &[Expr])> {
    use BuiltinId as B;
    match &e.kind {
        ExprKind::Builtin(
            op @ (B::Plus | B::Minus | B::Times | B::Div | B::Mod | B::Pow | B::Neg),
            operands,
        ) => Some((*op, operands)),
        _ => None,
    }
}

/// Whether `a` and `b`, written in `frames`, are one call of a definition on the same arguments
pub(crate) fn same_call<'a, F: ShapeFrames<'a>>(a: &'a Expr, b: &'a Expr, frames: &F) -> bool {
    let (ExprKind::Call(f, xs), ExprKind::Call(g, ys)) = (&a.kind, &b.kind) else {
        return false;
    };
    f == g && all_same(xs, ys, frames)
}

fn all_same<'a, F: ShapeFrames<'a>>(xs: &'a [Expr], ys: &'a [Expr], frames: &F) -> bool {
    xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(x, y, frames))
}

/// Whether `x` and `y` are written alike: as one literal, one name, or one sum of such. The
/// names arithmetic reads are compared as they stand in `frames`
fn same<'a, F: ShapeFrames<'a>>(x: &'a Expr, y: &'a Expr, frames: &F) -> bool {
    if let (Some((f, xs)), Some((g, ys))) = (numeric(x), numeric(y)) {
        return f == g && all_same(xs, ys, frames);
    }
    if let (ExprKind::Local(x), ExprKind::Local(y)) = (&x.kind, &y.kind)
        && x == y
    {
        return true;
    }
    let ((x, at), (y, other)) = (named(x, frames), named(y, frames));
    match (&x.kind, &y.kind) {
        (ExprKind::Lit(x), ExprKind::Lit(y)) => x == y,
        _ => x.id() == y.id() && at.address() == other.address(),
    }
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
