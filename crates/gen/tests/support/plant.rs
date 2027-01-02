//! Compiler faults planted in a lowered module, which is then verified and optimized as the
//! compiler's own output is

use warpspec_lir::VerifiedModule;
use warpspec_lir::ir::{Arg, Block, Expr, ExprKind, Module, Place, Stmt};
use warpspec_lir::opt::optimize_lowered;
use warpspec_lir::verify;

/// A part of a function's body, handed to a rewrite once its own parts have been
pub enum Node<'a> {
    Expr(&'a mut Expr),
    Block(&'a mut Block),
}

/// `raw` with `rewrite` run over the functions `wanted` names, raw and optimized. `rewrite`
/// answers whether it changed the node, and must change `count` of them: a lowering that no
/// longer writes the node would otherwise plant nothing
#[track_caller]
pub fn plant(
    raw: &VerifiedModule,
    wanted: impl Fn(&str) -> bool,
    count: usize,
    mut rewrite: impl FnMut(Node<'_>) -> bool,
) -> [VerifiedModule; 2] {
    let mut m = raw.clone().into_module();
    let mut changed = 0;
    for func in m.funcs.iter_mut().filter(|f| wanted(&f.name)) {
        block(&mut func.body, &mut |node| {
            changed += usize::from(rewrite(node));
        });
    }
    assert_eq!(changed, count, "the nodes the fault changes");
    let verified = |m: Module| verify(m).expect("a planted module is well typed");
    let optimized = optimize_lowered(m.clone());
    [verified(m), verified(optimized)]
}

fn block(b: &mut Block, on: &mut impl FnMut(Node<'_>)) {
    for s in &mut b.stmts {
        stmt(s, on);
    }
    on(Node::Block(b));
}

fn stmt(s: &mut Stmt, on: &mut impl FnMut(Node<'_>)) {
    match s {
        Stmt::Let { init: e, .. } | Stmt::Expr(e) => expr(e, on),
        Stmt::LetRef { place: p, .. } => place(p, on),
        Stmt::Assign { place: p, value } => {
            place(p, on);
            expr(value, on);
        }
        Stmt::If { cond, then, els } => {
            expr(cond, on);
            block(then, on);
            if let Some(els) = els {
                block(els, on);
            }
        }
        Stmt::While { cond, body } => {
            expr(cond, on);
            block(body, on);
        }
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => block(body, on),
        Stmt::Return(value) | Stmt::Exit { value, .. } => {
            if let Some(value) = value {
                expr(value, on);
            }
        }
        Stmt::Switch { scrutinee, arms } => {
            expr(scrutinee, on);
            for arm in arms {
                block(&mut arm.body, on);
            }
        }
        Stmt::Break | Stmt::Continue => {}
    }
}

fn place(p: &mut Place, on: &mut impl FnMut(Node<'_>)) {
    match p {
        Place::Local(_) => {}
        Place::Index(base, i) => {
            place(base, on);
            expr(i, on);
        }
        Place::Field(base, _) => place(base, on),
    }
}

fn expr(e: &mut Expr, on: &mut impl FnMut(Node<'_>)) {
    match &mut e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => {}
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            expr(x, on)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            expr(a, on);
            expr(b, on);
        }
        ExprKind::Select(c, a, b) => {
            expr(c, on);
            expr(a, on);
            expr(b, on);
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs.iter_mut().for_each(|x| expr(x, on)),
        ExprKind::Sink(sink) => {
            for x in sink.operands_mut() {
                expr(x, on);
            }
        }
        ExprKind::Call { args, .. } => {
            for arg in args {
                match arg {
                    Arg::Value(x) => expr(x, on),
                    Arg::Place(p) => place(p, on),
                }
            }
        }
        ExprKind::Block { body, .. } => block(body, on),
    }
    on(Node::Expr(e));
}
