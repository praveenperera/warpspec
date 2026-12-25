//! How much memory compiling a module's functions takes
//!
//! The CPU's code generator holds a value for each scalar of each local at each branch point of
//! the function it is compiling, with every call it writes out in place of a call, so a function
//! takes memory by its scalars times its branch points, not by its length

use std::collections::HashMap;

use warpspec_lir::analysis::{CallMode, call_modes, in_memory, leaf_count};
use warpspec_lir::ir::{Arg, BinOp, Block, Expr, ExprKind, Func, Module, Pass, Place, Stmt};

/// Scalars of an array up to which the code generator keeps a local read through an index
/// known only at run time out of memory
const PICKED: u64 = 16;

/// Scalars times branch points of a function past which another form of the program is tried
const LIGHT: u64 = 16 << 20;

/// Those past which none is compiled, some gigabytes of memory
const HEAVY: u64 = 128 << 20;

/// The scalars and branch points of the function of a module that takes the most memory
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Weight {
    scalars: u64,
    points: u64,
}

impl Weight {
    /// The heaviest function of `m`
    pub fn of(m: &Module) -> Self {
        let modes = call_modes(m);
        let memory = in_memory(m, PICKED);
        let mut weigher = Weigher {
            modes: &modes,
            memory: &memory,
            funcs: m.funcs.iter().map(|f| (f.name.as_str(), f)).collect(),
            known: HashMap::new(),
        };
        (m.all_funcs())
            .map(|f| weigher.func(f))
            .max_by_key(|w| w.cells())
            .unwrap_or_default()
    }

    /// The values held at once while the function is compiled
    fn cells(self) -> u64 {
        self.scalars.saturating_mul(self.points)
    }

    /// Whether compiling it takes little enough memory for no other form to be tried
    pub fn light(self) -> bool {
        self.cells() <= LIGHT
    }

    /// Whether compiling it takes more memory than any model may
    pub fn heavy(self) -> bool {
        self.cells() > HEAVY
    }

    /// Whether it takes less than `other`
    pub fn under(self, other: Self) -> bool {
        self.cells() < other.cells()
    }

    fn add(&mut self, scalars: u64, points: u64) {
        self.scalars = self.scalars.saturating_add(scalars);
        self.points = self.points.saturating_add(points);
    }
}

struct Weigher<'m> {
    modes: &'m HashMap<&'m str, CallMode>,
    memory: &'m HashMap<&'m str, Vec<bool>>,
    funcs: HashMap<&'m str, &'m Func>,
    known: HashMap<&'m str, Weight>,
}

impl<'m> Weigher<'m> {
    fn func(&mut self, f: &'m Func) -> Weight {
        let name = f.name.as_str();
        if let Some(w) = self.known.get(name) {
            return *w;
        }
        // a function that calls itself is never written out inside itself
        self.known.insert(name, Weight::default());
        let mut w = Weight::default();
        w.add(leaf_count(&f.ret), 2);
        let memory = self.memory.get(name);
        for (i, local) in f.locals.iter().enumerate() {
            let named = (f.params.iter()).any(|p| p.local.0 as usize == i && p.pass != Pass::Value);
            if !named && !memory.is_some_and(|m| m.get(i).is_some_and(|m| *m)) {
                w.add(leaf_count(&local.ty), 0);
            }
        }
        self.block(&f.body, &mut w);
        self.known.insert(name, w);
        w
    }

    fn block(&mut self, b: &'m Block, w: &mut Weight) {
        b.stmts.iter().for_each(|s| self.stmt(s, w));
    }

    fn stmt(&mut self, s: &'m Stmt, w: &mut Weight) {
        match s {
            Stmt::Let { init: e, .. } | Stmt::Expr(e) => self.expr(e, w),
            Stmt::LetRef { place, .. } => self.place(place, w),
            Stmt::Assign { place, value } => {
                self.place(place, w);
                self.expr(value, w);
            }
            Stmt::If { cond, then, els } => {
                w.add(0, 2 + u64::from(els.is_some()));
                self.expr(cond, w);
                self.block(then, w);
                els.iter().for_each(|b| self.block(b, w));
            }
            Stmt::While { cond, body } => {
                w.add(0, 3);
                self.expr(cond, w);
                self.block(body, w);
            }
            Stmt::Loop { body } => {
                w.add(0, 2);
                self.block(body, w);
            }
            Stmt::Labeled { body, .. } => {
                w.add(0, 1);
                self.block(body, w);
            }
            Stmt::Block(body) => self.block(body, w),
            // what follows a jump is a block nothing reaches
            Stmt::Break | Stmt::Continue => w.add(0, 1),
            Stmt::Return(e) | Stmt::Exit { value: e, .. } => {
                w.add(0, 1);
                e.iter().for_each(|e| self.expr(e, w));
            }
            Stmt::Switch { scrutinee, arms } => {
                self.expr(scrutinee, w);
                for arm in arms {
                    w.add(0, 1);
                    self.block(&arm.body, w);
                }
            }
        }
    }

    fn place(&mut self, p: &'m Place, w: &mut Weight) {
        match p {
            Place::Local(_) => {}
            Place::Index(of, i) => {
                self.place(of, w);
                self.expr(i, w);
            }
            Place::Field(of, _) => self.place(of, w),
        }
    }

    fn expr(&mut self, e: &'m Expr, w: &mut Weight) {
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => {}
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => self.expr(x, w),
            ExprKind::Binary(op, x, y) => {
                if matches!(op, BinOp::And | BinOp::Or) && y.has_call() {
                    w.add(1, 2);
                }
                self.expr(x, w);
                self.expr(y, w);
            }
            ExprKind::Index(x, i) => {
                self.expr(x, w);
                self.expr(i, w);
            }
            ExprKind::Select(c, x, y) => {
                if x.has_call() || y.has_call() {
                    w.add(leaf_count(&e.ty), 3);
                }
                [c, x, y].into_iter().for_each(|x| self.expr(x, w));
            }
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs) => xs.iter().for_each(|x| self.expr(x, w)),
            ExprKind::Sink(call) => call.operands().into_iter().for_each(|x| self.expr(x, w)),
            ExprKind::Block { body, .. } => {
                w.add(leaf_count(&e.ty), 1);
                self.block(body, w);
            }
            ExprKind::Call { func, args, .. } => {
                for arg in args {
                    match arg {
                        Arg::Value(x) => self.expr(x, w),
                        Arg::Place(p) => self.place(p, w),
                    }
                }
                let Some(f) = self.funcs.get(func.as_str()).copied() else {
                    return;
                };
                if self.modes.get(func.as_str()) == Some(&CallMode::Inline) {
                    let callee = self.func(f);
                    w.add(callee.scalars, callee.points);
                }
            }
        }
    }
}
