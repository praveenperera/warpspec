//! Facts about a module that every backend lowering it to registers and memory needs
//!
//! [`in_memory`] finds which locals a register-based backend must keep in memory: those
//! written or read through an index not known when compiling. Cranelift and the direct PTX
//! emitter keep every other local in registers, one per scalar leaf
//!
//! `analysis/arith.rs` owns what the checked integer operations trap on and compute

#![deny(clippy::struct_excessive_bools, clippy::too_many_lines)]

mod arith;

use std::collections::HashMap;

use crate::ir::{
    BinOp, Expr, ExprKind, Func, Intrinsic, Local, Module, Param, Pass, Place, Stmt, Ty,
};
use crate::walk::{Access, Node, Walk};

pub(crate) use arith::{Bounds, bits_of, may_trap};
pub use arith::{Division, DivisionOp, Shift, ShiftDirection, Trap, TrapTest, index_in_bounds};

/// Scalar leaves in a value of type `t`
pub fn leaf_count(t: &Ty) -> u64 {
    match t {
        Ty::Bool | Ty::Int(_) => 1,
        Ty::Unit => 0,
        Ty::Array(e, n) => leaf_count(e).saturating_mul(*n),
        Ty::Tuple(ts) => ts.iter().map(leaf_count).fold(0, u64::saturating_add),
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
            a.analyze(Node::Block(&f.body));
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

/// Per function, per parameter, whether the body may change what it was given: it assigns to a
/// part of it, borrows one mutably or hands one to a call that takes it by mutable reference
pub fn written_params(m: &Module) -> HashMap<&str, Vec<bool>> {
    let passes: HashMap<&str, &Func> = m.funcs.iter().map(|f| (f.name.as_str(), f)).collect();
    let written = |f: &Func| {
        let mut locals = vec![false; f.locals.len()];
        Node::Block(&f.body).visit(Walk::All, |n| {
            let Node::Place(p, access) = n else { return };
            let writes = match access {
                Access::Assign | Access::MutableBorrow => true,
                Access::Shared => false,
                Access::Argument { function, index } => (passes.get(function))
                    .and_then(|f| f.params.get(index))
                    .is_none_or(|p| p.pass == Pass::RefMut),
            };
            if writes && let Some(w) = locals.get_mut(p.root().0 as usize) {
                *w = true;
            }
        });
        let of = |p: &Param| locals.get(p.local.0 as usize).copied().unwrap_or(true);
        f.params.iter().map(of).collect()
    };
    m.funcs
        .iter()
        .map(|f| (f.name.as_str(), written(f)))
        .collect()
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
                self.analyze(Node::Expr(i));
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

    fn analyze(&mut self, node: Node<'_>) {
        match node {
            Node::Stmt(Stmt::LetRef { local, place, .. }) => {
                let r = self.place(place);
                let root = self.root(r);
                if let Some(a) = self.alias.get_mut(local.0 as usize) {
                    *a = root;
                }
                return;
            }
            Node::Stmt(Stmt::Assign { place, value }) => {
                self.analyze(Node::Expr(value));
                self.place(place);
                return;
            }
            Node::Place(p, access) => {
                let r = self.place(p);
                if let Access::Argument { function, index } = access
                    && let Some(c) = self.funcs.get(function)
                    && let Some(param) = c.params.get(index)
                    && param.pass != Pass::Value
                    && self
                        .all
                        .get(function)
                        .is_some_and(|m| m[param.local.0 as usize])
                {
                    self.mark(r);
                }
                return;
            }
            Node::Expr(e) => {
                if matches!(e.kind, ExprKind::Index(..))
                    && let Some((r, true)) = self.expr_root(e)
                {
                    self.mark(r);
                }
            }
            Node::Stmt(_) | Node::Block(_) => {}
        }
        let Ok(()) = node.children(Walk::All, |child| {
            self.analyze(child);
            Ok::<_, std::convert::Infallible>(())
        });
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
    if e.acts() || may_trap(e) {
        return false;
    }
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => true,
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Fill(x) | ExprKind::Field(x, _) => {
            pure_within(x, budget)
        }
        // the other operand is the literal that proves the operation cannot trap
        ExprKind::Binary(BinOp::Div | BinOp::Rem, x, _) | ExprKind::Index(x, _) => {
            pure_within(x, budget)
        }
        ExprKind::Intrinsic(Intrinsic::DivEuclid | Intrinsic::RemEuclid, xs) => {
            pure_within(&xs[0], budget)
        }
        ExprKind::Binary(_, l, r) => pure_within(l, budget) && pure_within(r, budget),
        ExprKind::Intrinsic(_, xs) | ExprKind::Array(xs) | ExprKind::Tuple(xs) => {
            xs.iter().all(|x| pure_within(x, budget))
        }
        ExprKind::Select(c, a, b) => {
            pure_within(c, budget) && pure_within(a, budget) && pure_within(b, budget)
        }
        ExprKind::Call { .. }
        | ExprKind::Host(..)
        | ExprKind::Arena(..)
        | ExprKind::Sink(_)
        | ExprKind::Block { .. } => false,
    }
}

/// How a register backend enters a model function
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallMode {
    /// Bind references to the caller's places and expand the body in the caller
    Inline,
    /// Compile one private function with a value ABI
    Outlined,
}

/// Choose call boundaries from expression counts, call sites and recursive components
///
/// A shared reference in a recursive call can be read after argument evaluation.
/// Mutable references must stay aliases. A cycle with no value boundary is refused
/// when lowering reaches a repeated inline frame
pub fn call_modes(m: &Module) -> HashMap<&str, CallMode> {
    let index: HashMap<_, _> = m
        .funcs
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();
    let n = m.funcs.len();
    let mut edges = vec![Vec::new(); n];
    let mut callers = vec![Vec::new(); n];
    let mut size = vec![0usize; n];
    for (i, f) in m.funcs.iter().enumerate() {
        Walk::All.expressions(&f.body, |e| {
            size[i] += 1;
            if let ExprKind::Call { func, .. } = &e.kind
                && let Some(&j) = index.get(func.as_str())
            {
                edges[i].push(j);
                callers[j].push(i);
            }
        });
    }

    // visit the reverse graph in decreasing finish order to find mutual recursion
    let mut seen = vec![false; n];
    let mut order = Vec::new();
    for root in 0..n {
        let mut todo = vec![(root, false)];
        while let Some((i, done)) = todo.pop() {
            if done {
                order.push(i);
            } else if !seen[i] {
                seen[i] = true;
                todo.push((i, true));
                todo.extend(edges[i].iter().map(|&j| (j, false)));
            }
        }
    }
    let mut modes = HashMap::new();
    for root in order.into_iter().rev() {
        if !seen[root] {
            continue;
        }
        let mut component = Vec::new();
        let mut todo = vec![root];
        while let Some(i) = todo.pop() {
            if seen[i] {
                seen[i] = false;
                component.push(i);
                todo.extend(&callers[i]);
            }
        }
        let recursive = component.len() > 1 || edges[root].contains(&root);
        for i in component {
            let f = &m.funcs[i];
            // avoid call overhead for small arithmetic helpers even on hot shared paths
            let large = size[i] >= 128 || (size[i] >= 32 && callers[i].len() > 1);
            let values = f.params.iter().all(|p| p.pass == Pass::Value);
            let read_only = f.params.iter().all(|p| p.pass != Pass::RefMut);
            let mode = if recursive && read_only || large && values {
                CallMode::Outlined
            } else {
                CallMode::Inline
            };
            modes.insert(f.name.as_str(), mode);
        }
    }
    modes
}
