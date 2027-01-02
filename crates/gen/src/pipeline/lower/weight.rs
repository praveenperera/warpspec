//! How much memory compiling a module's functions takes
//!
//! Cranelift indexes each scalar’s definitions by block number. Charge a scalar through
//! the end of its declaring scope, including earlier blocks whose indices the table spans.
//! Later sibling scopes cannot access that scalar. Inline calls extend the same numbering.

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
    nested_scalars: u64,
    nested_cells: u64,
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
            frame_memory: &[],
        };
        (m.all_funcs())
            .map(|f| weigher.func(f))
            .max_by_key(|w| w.cells())
            .unwrap_or_default()
    }

    /// The values held at once while the function is compiled
    fn cells(self) -> u64 {
        self.nested_cells
            .saturating_add(self.scalars.saturating_mul(self.points))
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

    /// A nested scope starts after all block numbers this scope has allocated so far.
    fn append(&mut self, child: Self) {
        let count = child.scalars.saturating_add(child.nested_scalars);
        self.nested_cells = self
            .nested_cells
            .saturating_add(child.cells())
            .saturating_add(count.saturating_mul(self.points));
        self.nested_scalars = self.nested_scalars.saturating_add(count);
        self.add(0, child.points);
    }
}

struct Weigher<'m> {
    modes: &'m HashMap<&'m str, CallMode>,
    memory: &'m HashMap<&'m str, Vec<bool>>,
    funcs: HashMap<&'m str, &'m Func>,
    known: HashMap<&'m str, Weight>,
    frame_memory: &'m [bool],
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
        // The optimizer can leave declarations behind when it removes a let.
        // Cranelift allocates registers only for value parameters and surviving lets.
        for p in &f.params {
            let i = p.local.0 as usize;
            if p.pass == Pass::Value && !memory.is_some_and(|m| m[i]) {
                w.add(leaf_count(&f.locals[i].ty), 0);
            }
        }
        let parent = std::mem::replace(&mut self.frame_memory, memory.map_or(&[], Vec::as_slice));
        self.block(&f.body, &mut w);
        self.frame_memory = parent;
        self.known.insert(name, w);
        w
    }

    fn block(&mut self, b: &'m Block, w: &mut Weight) {
        let mut child = Weight::default();
        b.stmts.iter().for_each(|s| self.stmt(s, &mut child));
        w.append(child);
    }

    fn stmt(&mut self, s: &'m Stmt, w: &mut Weight) {
        match s {
            Stmt::Let { local, init } => {
                if !self
                    .frame_memory
                    .get(local.0 as usize)
                    .copied()
                    .unwrap_or(false)
                {
                    w.add(leaf_count(&init.ty), 0);
                }
                self.expr(init, w);
            }
            Stmt::Expr(e) => self.expr(e, w),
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
                w.add(0, 2 + arms.len() as u64);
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
                    w.append(callee);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{HEAVY, Weight};

    #[test]
    fn weighs_switch_locals_by_scope_and_storage() {
        use warpspec_lir::build::{ModuleBuilder, StagedVal};
        use warpspec_lir::ir::{Int, LocalDecl, Pass, Ty};

        let scalar = Ty::Int(Int::U64);
        let mut builder = ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
        builder
            .func("select", scalar.clone(), false, |f| {
                let index = f.param("index", scalar.clone(), Pass::Value)?;
                f.body().switch(index.get(), |switch| {
                    switch.arm(&[0], |arm| {
                        let table = arm.let_val("table", StagedVal::fill(StagedVal::u64(0), 32))?;
                        let first = arm.let_val("first", StagedVal::u64(1))?;
                        arm.assign(table.place().index(index.get())?, first.get())?;
                        arm.ret(first.get())
                    })?;
                    switch.default(|arm| {
                        let second = arm.let_val("second", StagedVal::u64(2))?;
                        arm.ret(second.get())
                    })
                })
            })
            .unwrap();
        let mut module = builder.finish().unwrap();
        module.funcs[0].locals.push(LocalDecl {
            name: "removed".into(),
            ty: Ty::Array(Box::new(scalar), 32),
        });
        let weight = Weight::of(&module);
        assert_eq!(weight.points, 10);
        // The argument and return span the full function. Each arm's register local
        // pays through its own return. The array and removed declaration cost no cells.
        assert_eq!(weight.cells(), 2 * 10 + 8 + 10);
    }

    #[test]
    fn sibling_scopes_pay_for_preceding_block_numbers_only() {
        let mut parent = Weight::default();
        parent.add(2, 3);
        let mut arm = Weight::default();
        arm.add(10, 4);
        parent.append(arm);
        parent.append(arm);
        parent.add(0, 5);
        assert_eq!(parent.cells(), 2 * 16 + 10 * 7 + 10 * 11);
    }

    #[test]
    fn nested_and_inline_weights_saturate_at_the_hard_limit() {
        let mut parent = Weight::default();
        parent.add(0, 1);
        let mut child = Weight::default();
        child.add(HEAVY, 1);
        assert!(!child.heavy());
        parent.append(child);
        assert!(parent.heavy());
        parent.add(u64::MAX, 1);
        assert_eq!(parent.cells(), u64::MAX);
    }
}
