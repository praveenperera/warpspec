//! Facts about a module that every backend lowering it to registers and memory needs
//!
//! [`in_memory`] finds which locals a register-based backend must keep in memory: those
//! written or read through an index not known when compiling. Cranelift and the direct PTX
//! emitter keep every other local in registers, one per scalar leaf

use std::collections::HashMap;

use crate::ir::{
    Arg, BinOp, Block, Expr, ExprKind, Func, Int, Intrinsic, Local, Module, Pass, Place, SinkCall,
    Stmt, Ty,
};

/// Scalar leaves in a value of type `t`
pub fn leaf_count(t: &Ty) -> u64 {
    match t {
        Ty::Bool | Ty::Int(_) => 1,
        Ty::Unit => 0,
        Ty::Array(e, n) => leaf_count(e).saturating_mul(*n),
        Ty::Tuple(ts) => ts.iter().map(leaf_count).sum(),
    }
}

/// Per function, per local, whether it must live in memory, found through calls to a fixed
/// point: a local is in memory when a place rooted at it has an index not known at compile
/// time, or an expression reads it through one over an array of more than `pick_limit`
/// scalars (a backend picks from a smaller one with selects), or it is passed by reference to
/// a parameter that is in memory
pub fn in_memory(m: &Module, pick_limit: u64) -> HashMap<&str, Vec<bool>> {
    let funcs: HashMap<&str, &Func> = m.funcs.iter().map(|f| (f.name.as_str(), f)).collect();
    let funcs = &funcs;
    let mut mem: HashMap<&str, Vec<bool>> = m
        .funcs
        .iter()
        .map(|f| (f.name.as_str(), vec![false; f.locals.len()]))
        .collect();
    loop {
        let mut changed = false;
        for f in &m.funcs {
            let cur = mem[f.name.as_str()].clone();
            let mut a = Analysis {
                pick_limit,
                all: &mem,
                funcs,
                alias: (0..f.locals.len()).collect(),
                cur,
            };
            a.block(&f.body);
            if a.cur != mem[f.name.as_str()] {
                let cur = a.cur;
                mem.insert(f.name.as_str(), cur);
                changed = true;
            }
        }
        if !changed {
            return mem;
        }
    }
}

struct Analysis<'a, 'm> {
    pick_limit: u64,
    all: &'a HashMap<&'m str, Vec<bool>>,
    funcs: &'a HashMap<&'m str, &'m Func>,
    /// The local each reference local names, itself for the rest
    alias: Vec<usize>,
    cur: Vec<bool>,
}

/// Whether an index is a literal
pub fn is_const_index(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Int(_))
}

/// Whether `a[i]` can never panic: `i` a literal within the length of `a`, an array; a literal
/// out of range still panics whenever it runs, so it is no more safe to speculate or drop
pub fn index_in_bounds(a: &Expr, i: &Expr) -> bool {
    match (&i.kind, a.ty.array()) {
        (ExprKind::Int(k), Some((_, n))) => (0..i128::from(n)).contains(k),
        _ => false,
    }
}

impl Analysis<'_, '_> {
    fn root(&self, l: Local) -> usize {
        let mut x = l.0 as usize;
        while let Some(&a) = self.alias.get(x) {
            if a == x {
                break;
            }
            x = a;
        }
        x
    }

    fn mark(&mut self, l: Local) {
        let r = self.root(l);
        if let Some(c) = self.cur.get_mut(r) {
            *c = true;
        }
    }

    /// The place's root local, marked when an index on the way is not a constant
    fn place(&mut self, p: &Place) -> Local {
        let (root, dynamic) = self.place_root(p);
        if dynamic {
            self.mark(root);
        }
        root
    }

    fn place_root(&mut self, p: &Place) -> (Local, bool) {
        match p {
            Place::Local(l) => (*l, false),
            Place::Index(b, i) => {
                self.expr(i);
                let (r, d) = self.place_root(b);
                (r, d || !is_const_index(i))
            }
            Place::Field(b, _) => self.place_root(b),
        }
    }

    /// The root local of a place-like expression, and whether it reads through an unknown
    /// index over a large array
    fn expr_root(&self, e: &Expr) -> Option<(Local, bool)> {
        match &e.kind {
            ExprKind::Local(l) => Some((*l, false)),
            ExprKind::Index(a, i) => {
                let (r, d) = self.expr_root(a)?;
                let big = !is_const_index(i) && leaf_count(&a.ty) > self.pick_limit;
                Some((r, d || big))
            }
            ExprKind::Field(b, _) => self.expr_root(b),
            _ => None,
        }
    }

    fn block(&mut self, b: &Block) {
        b.stmts.iter().for_each(|s| self.stmt(s));
    }

    fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Let { init, .. } => self.expr(init),
            Stmt::LetRef { local, place, .. } => {
                let r = self.place(place);
                let root = self.root(r);
                if let Some(a) = self.alias.get_mut(local.0 as usize) {
                    *a = root;
                }
            }
            Stmt::Assign { place, value } => {
                self.expr(value);
                self.place(place);
            }
            Stmt::Expr(e) => self.expr(e),
            Stmt::If { cond, then, els } => {
                self.expr(cond);
                self.block(then);
                if let Some(e) = els {
                    self.block(e);
                }
            }
            Stmt::While { cond, body } => {
                self.expr(cond);
                self.block(body);
            }
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                self.block(body)
            }
            Stmt::Break | Stmt::Continue => {}
            Stmt::Return(v) | Stmt::Exit { value: v, .. } => {
                if let Some(v) = v {
                    self.expr(v);
                }
            }
            Stmt::Switch { scrutinee, arms } => {
                self.expr(scrutinee);
                arms.iter().for_each(|a| self.block(&a.body));
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => {}
            ExprKind::Index(a, i) => {
                if let Some((r, true)) = self.expr_root(e) {
                    self.mark(r);
                }
                self.expr(a);
                self.expr(i);
            }
            ExprKind::Field(b, _) => self.expr(b),
            ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Fill(x) => self.expr(x),
            ExprKind::Binary(_, l, r) => {
                self.expr(l);
                self.expr(r);
            }
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter().for_each(|x| self.expr(x)),
            ExprKind::Select(c, a, b) => {
                self.expr(c);
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Sink(SinkCall::Emit(x) | SinkCall::Pruned(x)) => self.expr(x),
            ExprKind::Sink(_) => {}
            ExprKind::Block { body, .. } => self.block(body),
            ExprKind::Call { func, args, .. } => {
                let callee = self.funcs.get(func.as_str()).copied();
                for (k, a) in args.iter().enumerate() {
                    match a {
                        Arg::Value(x) => self.expr(x),
                        Arg::Place(p) => {
                            let r = self.place(p);
                            let param_mem = callee.and_then(|c| {
                                let p = c.params.get(k)?;
                                let m = self.all.get(c.name.as_str())?;
                                Some(p.pass != Pass::Value && m[p.local.0 as usize])
                            });
                            if param_mem == Some(true) {
                                self.mark(r);
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Whether evaluating `e` can neither panic nor act (call, emit, run a block that may assign),
/// so it may be computed where Rust would not have, or not at all, with nothing observable
/// changing; `budget` bounds the nodes looked at, and running out answers no
pub fn pure_within(e: &Expr, budget: &mut u32) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => true,
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Fill(x) | ExprKind::Field(x, _) => {
            pure_within(x, budget)
        }
        ExprKind::Binary(BinOp::Div | BinOp::Rem, l, r) => {
            safe_divisor(r, l.ty.int()) && pure_within(l, budget)
        }
        ExprKind::Binary(_, l, r) => pure_within(l, budget) && pure_within(r, budget),
        ExprKind::Intrinsic(Intrinsic::DivEuclid | Intrinsic::RemEuclid, xs) => {
            xs.len() == 2 && safe_divisor(&xs[1], xs[0].ty.int()) && pure_within(&xs[0], budget)
        }
        ExprKind::Intrinsic(_, xs) | ExprKind::Array(xs) | ExprKind::Tuple(xs) => {
            xs.iter().all(|x| pure_within(x, budget))
        }
        // an index not known at compile time may be out of bounds
        ExprKind::Index(a, i) => index_in_bounds(a, i) && pure_within(a, budget),
        ExprKind::Select(c, a, b) => {
            pure_within(c, budget) && pure_within(a, budget) && pure_within(b, budget)
        }
        // a runtime call prints or reads and sets the registers
        ExprKind::Call { .. }
        | ExprKind::Host(..)
        | ExprKind::Arena(..)
        | ExprKind::Sink(_)
        | ExprKind::Block { .. } => false,
    }
}

/// A literal divisor that is neither zero nor, for a signed type, -1 (`MIN / -1` overflows)
fn safe_divisor(d: &Expr, i: Option<Int>) -> bool {
    match (&d.kind, i) {
        (ExprKind::Int(v), Some(i)) => *v != 0 && !(i.signed() && *v == -1),
        _ => false,
    }
}
