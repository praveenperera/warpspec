//! Optimizations over the IR that a backend runs before translating it, each keeping the
//! module's meaning exactly: every value, every sink call in order, and every panic of a
//! release build ([`crate::interp`] gives the same result before and after)
//!
//! [`simplify`] does what the generated models leave for a compiler to do: it folds
//! operations on literals (through the interpreter's own arithmetic, so a fold is what a run
//! computes, and an operation that would panic stays), reads scalar module constants as
//! literals, forwards a single-assignment local holding a literal or a copy of another such
//! local to where it is read, drops algebraic identities (`x + 0`, `x & !0`, `true && x`, a
//! cast to the same type) and `if`s and `while`s on a constant, and removes what nothing
//! reads and cannot panic or act, and code after a jump. Each round also turns comparisons
//! of bit-fields of fixed words into masked tests and joins the tests of one word under `&`
//! or `|` into one ([`masks`]), which keeps a step's `UNCHANGED` atoms from holding each
//! field in a register of its own. [`truth_tables`] turns a boolean of a few small
//! bit-fields into a lookup ([`table`]). [`optimize`] runs both
//!
//! A local is single-assignment when one `let` (or its parameter binding) is all that writes
//! it: no assignment to any place in it, no mutable reference to it and no place argument of
//! a call naming it. Locals are unique within a function and scoped as in the Rust they came
//! from, so every read of such a local follows its `let` and sees the value it bound

mod masks;
mod table;

use std::collections::HashMap;

use crate::analysis::index_in_bounds;
use crate::build::{reachable_stmts, visit_reachable};
use crate::interp::{self, Value};
use crate::ir::{
    Arg, BinOp, Block, ConstVal, Expr, ExprKind, Func, Int, Intrinsic, Local, Module, Pass, Place,
    Stmt, Ty, UnOp,
};

pub use table::truth_tables;

/// Rounds of [`simplify`]'s passes at most; each round's folds enable the next one's, and the
/// models settle in two or three
const ROUNDS: usize = 8;

/// [`simplify`], then [`truth_tables`]
pub fn optimize(m: &Module) -> Module {
    let out = truth_tables(&simplify(m));
    // dead checks still have externally visible site numbers and slot identities
    debug_assert_eq!(out.meta, m.meta);
    out
}

/// [`optimize`] over the functions `roots` call, directly or through others, alone: a backend
/// that compiles only `roots` and their callees gets the same code, without optimizing the
/// rest of a large model, such as the whole safety search for a liveness atom. A module
/// [`optimize_lowered`] already optimized is only pruned to them
pub fn optimize_reachable(m: &Module, roots: &[&str]) -> Module {
    let mut keep: std::collections::HashSet<&str> = roots.iter().copied().collect();
    let mut todo: Vec<&str> = roots.to_vec();
    let funcs: HashMap<&str, &Func> = m.funcs.iter().map(|f| (f.name.as_str(), f)).collect();
    while let Some(name) = todo.pop() {
        let Some(f) = funcs.get(name) else { continue };
        let mut follow = |e: &Expr| {
            if let ExprKind::Call { func, .. } = &e.kind
                && let Some((&callee, _)) = funcs.get_key_value(func.as_str())
                && keep.insert(callee)
            {
                todo.push(callee);
            }
        };
        if m.meta.optimized {
            // without a sweep, even a dead call in previously optimized IR needs its definition
            on_exprs(&f.body, follow);
        } else {
            visit_reachable(&f.body, &mut follow);
        }
    }
    let pruned = Module {
        funcs: m
            .funcs
            .iter()
            .filter(|f| keep.contains(f.name.as_str()))
            .cloned()
            .collect(),
        ..m.clone()
    };
    if m.meta.optimized {
        pruned
    } else {
        optimize(&pruned)
    }
}

/// `m` with its functions and its liveness atoms [`optimize`]d, marked so
/// ([`crate::ir::Meta::optimized`]): what the generator writes for the CPU JIT, which then
/// compiles it without optimizing it again on every check
pub fn optimize_lowered(m: &Module) -> Module {
    if m.meta.optimized {
        return m.clone();
    }
    let mut out = optimize(m);
    if let crate::ir::Liveness::Lowered(live) = &mut out.live {
        // the atoms call the model's functions, so they are optimized beside them
        let names: std::collections::HashSet<&str> =
            live.funcs.iter().map(|f| f.name.as_str()).collect();
        let with = Module {
            funcs: m.funcs.iter().chain(&live.funcs).cloned().collect(),
            live: crate::ir::Liveness::Off,
            pruned_trace: None,
            ..m.clone()
        };
        live.funcs = optimize(&with)
            .funcs
            .into_iter()
            .filter(|f| names.contains(f.name.as_str()))
            .collect();
    }
    out.meta.optimized = true;
    out
}

/// The module with literal operations folded, single-assignment literals and copies forwarded,
/// identities, constant branches and dead code removed
pub fn simplify(m: &Module) -> Module {
    let consts: HashMap<&str, Expr> = m
        .consts
        .iter()
        .filter_map(|c| {
            let kind = match (&c.ty, &c.value) {
                (Ty::Int(i), ConstVal::Int(v)) if i.wrap(*v) == *v => ExprKind::Int(*v),
                (Ty::Bool, ConstVal::Bool(b)) => ExprKind::Bool(*b),
                _ => return None,
            };
            Some((
                c.name.as_str(),
                Expr {
                    kind,
                    ty: c.ty.clone(),
                },
            ))
        })
        .collect();
    let mut out = m.clone();
    for f in &mut out.funcs {
        for _ in 0..ROUNDS {
            let before = f.body.clone();
            let info = Info::of(f);
            let mut fw = Forward {
                consts: &consts,
                info: &info,
                tys: &info.tys,
                subst: HashMap::new(),
            };
            fw.block(&mut f.body);
            masks::masked_tests(f);
            let reads = reads(f);
            sweep(&mut f.body, &info, &reads);
            if f.body == before {
                break;
            }
        }
    }
    out
}

/// How each local of a function is bound and written
struct Info {
    /// Bound by a `let` or a parameter passed by value, and written by nothing else
    fixed: Vec<bool>,
    /// Bound by a `let` or a parameter passed by value: its own storage, whose writes nothing
    /// else sees
    owned: Vec<bool>,
    /// Each local's type
    tys: Vec<Ty>,
}

impl Info {
    fn of(f: &Func) -> Self {
        let n = f.locals.len();
        let mut defs = vec![0u32; n];
        let mut written = vec![false; n];
        let mut owned = vec![false; n];
        for p in &f.params {
            let k = p.local.0 as usize;
            defs[k] += 1;
            match p.pass {
                Pass::Value => owned[k] = true,
                Pass::Ref => {}
                Pass::RefMut => written[k] = true,
            }
        }
        on_stmts(&f.body, |s| match s {
            Stmt::Let { local, .. } => {
                defs[local.0 as usize] += 1;
                owned[local.0 as usize] = true;
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                defs[local.0 as usize] += 1;
                // a reference is not its own storage, and a mutable one writes its target
                written[local.0 as usize] = true;
                if *mutable {
                    written[place.root().0 as usize] = true;
                }
            }
            Stmt::Assign { place, .. } => written[place.root().0 as usize] = true,
            _ => {}
        });
        on_exprs(&f.body, |e| {
            if let ExprKind::Call { args, .. } = &e.kind {
                for a in args {
                    if let Arg::Place(p) = a {
                        written[p.root().0 as usize] = true;
                    }
                }
            }
        });
        let fixed = (0..n)
            .map(|k| owned[k] && defs[k] == 1 && !written[k])
            .collect();
        Info {
            fixed,
            owned,
            tys: f.locals.iter().map(|l| l.ty.clone()).collect(),
        }
    }
}

/// The forwarding and folding pass, in program order
struct Forward<'a> {
    consts: &'a HashMap<&'a str, Expr>,
    info: &'a Info,
    /// Each local's type
    tys: &'a [Ty],
    /// What a read of each forwarded local becomes: a literal or another local
    subst: HashMap<u32, Expr>,
}

impl Forward<'_> {
    fn block(&mut self, b: &mut Block) {
        let stmts = std::mem::take(&mut b.stmts);
        for mut s in stmts {
            self.stmt(&mut s);
            match s {
                Stmt::If {
                    cond:
                        Expr {
                            kind: ExprKind::Bool(c),
                            ..
                        },
                    then,
                    els,
                } => {
                    if c {
                        b.stmts.push(Stmt::Block(then));
                    } else if let Some(e) = els {
                        b.stmts.push(Stmt::Block(e));
                    }
                }
                Stmt::While {
                    cond:
                        Expr {
                            kind: ExprKind::Bool(false),
                            ..
                        },
                    ..
                } => {}
                s => b.stmts.push(s),
            }
        }
    }

    fn stmt(&mut self, s: &mut Stmt) {
        match s {
            Stmt::Let { local, init } => {
                self.expr(init);
                let k = local.0 as usize;
                if self.info.fixed[k] && init.ty == self.tys[k] {
                    let fwd = match &init.kind {
                        ExprKind::Int(_) | ExprKind::Bool(_) => true,
                        ExprKind::Local(b) => self.info.fixed[b.0 as usize] && b.0 as usize != k,
                        _ => false,
                    };
                    if fwd {
                        self.subst.insert(local.0, init.clone());
                    }
                }
            }
            Stmt::LetRef { place, .. } => self.place(place),
            Stmt::Assign { place, value } => {
                self.place(place);
                self.expr(value);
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
            Stmt::Return(e) | Stmt::Exit { value: e, .. } => {
                if let Some(e) = e {
                    self.expr(e);
                }
            }
            Stmt::Break | Stmt::Continue => {}
            Stmt::Switch { scrutinee, arms } => {
                self.expr(scrutinee);
                for a in arms {
                    self.block(&mut a.body);
                }
            }
        }
    }

    fn place(&mut self, p: &mut Place) {
        match p {
            Place::Local(_) => {}
            Place::Index(b, i) => {
                self.place(b);
                self.expr(i);
            }
            Place::Field(b, _) => self.place(b),
        }
    }

    fn expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) => {}
            ExprKind::Local(l) => {
                if let Some(v) = self.subst.get(&l.0) {
                    *e = v.clone();
                }
            }
            ExprKind::Const(name) => {
                if let Some(v) = self.consts.get(name.as_str()) {
                    *e = v.clone();
                }
            }
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => self.expr(x),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Select(c, a, b) => {
                self.expr(c);
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter_mut().for_each(|x| self.expr(x)),
            ExprKind::Call { args, .. } => {
                for a in args {
                    match a {
                        Arg::Value(x) => self.expr(x),
                        Arg::Place(p) => self.place(p),
                    }
                }
            }
            ExprKind::Sink(s) => s.operands_mut().into_iter().for_each(|x| self.expr(x)),
            ExprKind::Block { body, .. } => self.block(body),
        }
        if let Some(v) = fold(e) {
            *e = v;
        }
    }
}

fn lit(e: &Expr) -> Option<Value> {
    match (&e.kind, &e.ty) {
        (ExprKind::Int(v), Ty::Int(i)) => Some(Value::Int(*i, *v)),
        (ExprKind::Bool(b), _) => Some(Value::Bool(*b)),
        _ => None,
    }
}

fn of_value(v: Value, ty: &Ty) -> Option<Expr> {
    let kind = match (&v, ty) {
        (Value::Int(i, x), Ty::Int(j)) if i == j => ExprKind::Int(*x),
        (Value::Bool(b), Ty::Bool) => ExprKind::Bool(*b),
        _ => return None,
    };
    Some(Expr {
        kind,
        ty: ty.clone(),
    })
}

fn is_int(e: &Expr, v: i128) -> bool {
    matches!(e.kind, ExprKind::Int(x) if x == v)
}

/// Whether `e` of type `i` has every bit set
fn all_ones(e: &Expr, i: Int) -> bool {
    matches!(e.kind, ExprKind::Int(x) if x == i.wrap(-1))
}

/// What `e`, its operands already folded, folds to, if anything
fn fold(e: &Expr) -> Option<Expr> {
    let ty = &e.ty;
    match &e.kind {
        ExprKind::Unary(op, x) => {
            if let Some(v) = lit(x) {
                return of_value(interp::unary(*op, v).ok()?, ty);
            }
            // each is its own inverse
            match &x.kind {
                ExprKind::Unary(inner, y) if inner == op => Some((**y).clone()),
                _ => None,
            }
        }
        ExprKind::Cast(x) => {
            if &x.ty == ty {
                return Some((**x).clone());
            }
            let v = lit(x)?;
            of_value(interp::cast(ty.int()?, v).ok()?, ty)
        }
        ExprKind::Intrinsic(k, xs) => {
            let vs: Vec<Value> = xs.iter().map(lit).collect::<Option<_>>()?;
            of_value(interp::intrinsic(*k, &vs).ok()?, ty)
        }
        ExprKind::Select(c, a, b) => match c.kind {
            // only the branch taken is evaluated
            ExprKind::Bool(true) => Some((**a).clone()),
            ExprKind::Bool(false) => Some((**b).clone()),
            _ => None,
        },
        ExprKind::Binary(op, a, b) => binary(*op, a, b, ty),
        _ => None,
    }
}

fn binary(op: BinOp, a: &Expr, b: &Expr, ty: &Ty) -> Option<Expr> {
    let keep = |x: &Expr| Some(x.clone());
    match op {
        // short-circuit: the right operand runs only when the left does not decide
        BinOp::And | BinOp::Or => {
            let decides = op == BinOp::Or;
            return match (&a.kind, &b.kind) {
                (ExprKind::Bool(x), _) if *x == decides => keep(a),
                (ExprKind::Bool(_), _) => keep(b),
                (_, ExprKind::Bool(y)) if *y != decides => keep(a),
                (_, ExprKind::Bool(_)) if droppable(a) => keep(b),
                _ => None,
            };
        }
        _ => {}
    }
    if let (Some(x), Some(y)) = (lit(a), lit(b)) {
        return of_value(interp::binary(op, x, y).ok()?, ty);
    }
    if let Ty::Bool = ty
        && a.ty == Ty::Bool
    {
        // `x == true`, `x != false` and the like
        let not = |x: &Expr| {
            Some(Expr {
                kind: ExprKind::Unary(UnOp::Not, Box::new(x.clone())),
                ty: Ty::Bool,
            })
        };
        return match (op, &a.kind, &b.kind) {
            (BinOp::Eq, _, ExprKind::Bool(true)) | (BinOp::Ne, _, ExprKind::Bool(false)) => keep(a),
            (BinOp::Eq, ExprKind::Bool(true), _) | (BinOp::Ne, ExprKind::Bool(false), _) => keep(b),
            (BinOp::Eq, _, ExprKind::Bool(false)) | (BinOp::Ne, _, ExprKind::Bool(true)) => not(a),
            (BinOp::Eq, ExprKind::Bool(false), _) | (BinOp::Ne, ExprKind::Bool(true), _) => not(b),
            (BinOp::BitAnd, _, ExprKind::Bool(true)) | (BinOp::BitOr, _, ExprKind::Bool(false)) => {
                keep(a)
            }
            (BinOp::BitAnd, ExprKind::Bool(true), _) | (BinOp::BitOr, ExprKind::Bool(false), _) => {
                keep(b)
            }
            _ => None,
        };
    }
    let i = ty.int()?;
    let drop_other = |x: &Expr, v: &Expr| droppable(x).then(|| v.clone());
    match op {
        BinOp::Add | BinOp::BitOr | BinOp::BitXor if is_int(b, 0) => keep(a),
        BinOp::Add | BinOp::BitOr | BinOp::BitXor if is_int(a, 0) => keep(b),
        BinOp::Sub if is_int(b, 0) => keep(a),
        BinOp::Mul if is_int(b, 1) => keep(a),
        BinOp::Mul if is_int(a, 1) => keep(b),
        BinOp::Div if is_int(b, 1) => keep(a),
        BinOp::BitAnd if all_ones(b, i) => keep(a),
        BinOp::BitAnd if all_ones(a, i) => keep(b),
        BinOp::Mul | BinOp::BitAnd if is_int(b, 0) => drop_other(a, b),
        BinOp::Mul | BinOp::BitAnd if is_int(a, 0) => drop_other(b, a),
        BinOp::BitOr if all_ones(b, i) => drop_other(a, b),
        BinOp::BitOr if all_ones(a, i) => drop_other(b, a),
        // a shift by a multiple of the width is masked to none
        BinOp::Shl | BinOp::Shr => match b.kind {
            ExprKind::Int(n) if (n as u32) & (i.bits() - 1) == 0 => keep(a),
            _ => None,
        },
        _ => None,
    }
}

/// Whether evaluating `e` can be skipped: it calls nothing, runs no block and cannot panic
fn droppable(e: &Expr) -> bool {
    !e.any(&|x| match &x.kind {
        // a runtime call prints or reads and sets the registers
        ExprKind::Call { .. }
        | ExprKind::Host(..)
        | ExprKind::Arena(..)
        | ExprKind::Sink(_)
        | ExprKind::Block { .. } => true,
        ExprKind::Binary(BinOp::Div | BinOp::Rem, a, d) => !safe_divisor(a, d),
        ExprKind::Intrinsic(Intrinsic::DivEuclid | Intrinsic::RemEuclid, xs) => {
            !matches!(xs.as_slice(), [a, d] if safe_divisor(a, d))
        }
        ExprKind::Index(a, i) => !index_in_bounds(a, i),
        _ => false,
    })
}

/// Whether `a / d` cannot panic: `d` a literal neither 0 nor, for a signed type, -1
fn safe_divisor(a: &Expr, d: &Expr) -> bool {
    match (&d.kind, a.ty.int()) {
        (ExprKind::Int(v), Some(i)) => *v != 0 && !(i.signed() && *v == -1),
        _ => false,
    }
}

/// How many times each local is read: as a value, or as the root of a place a reference or a
/// call argument names
fn reads(f: &Func) -> Vec<u32> {
    let mut n = vec![0u32; f.locals.len()];
    on_exprs(&f.body, |e| match &e.kind {
        ExprKind::Local(l) => n[l.0 as usize] += 1,
        ExprKind::Call { args, .. } => {
            for a in args {
                if let Arg::Place(p) = a {
                    n[p.root().0 as usize] += 1;
                }
            }
        }
        _ => {}
    });
    on_stmts(&f.body, |s| {
        if let Stmt::LetRef { place, .. } = s {
            n[place.root().0 as usize] += 1;
        }
    });
    n
}

/// Removes `let`s and assignments of owned locals nothing reads, whose values (and indices)
/// can be skipped, expression statements that can be, and code after a jump
fn sweep(b: &mut Block, info: &Info, reads: &[u32]) {
    let dead = |l: Local| info.owned[l.0 as usize] && reads[l.0 as usize] == 0;
    b.stmts.truncate(reachable_stmts(b).len());
    b.stmts.retain_mut(|s| {
        match s {
            // only a local nothing else writes, so no assignment is left without its `let`
            Stmt::Let { local, init }
                if info.fixed[local.0 as usize] && dead(*local) && droppable(init) =>
            {
                return false;
            }
            Stmt::Assign { place, value }
                if dead(place.root())
                    && droppable(value)
                    && in_bounds(place, &info.tys).is_some() =>
            {
                return false;
            }
            Stmt::Expr(e) if droppable(e) => return false,
            Stmt::If { then, els, .. } => {
                sweep(then, info, reads);
                if let Some(e) = els {
                    sweep(e, info, reads);
                }
            }
            Stmt::While { body, .. }
            | Stmt::Loop { body }
            | Stmt::Labeled { body, .. }
            | Stmt::Block(body) => sweep(body, info, reads),
            Stmt::Switch { arms, .. } => arms
                .iter_mut()
                .for_each(|a| sweep(&mut a.body, info, reads)),
            _ => {}
        }
        // expression blocks inside statements are swept where their statements are visited
        sweep_exprs(s, info, reads);
        true
    });
}

/// The type of `p` when naming it cannot panic, as writing a dead store to it must not:
/// every index a literal within its array's length, at every level; `tys` are the locals'
fn in_bounds<'t>(p: &Place, tys: &'t [Ty]) -> Option<&'t Ty> {
    match p {
        Place::Local(l) => tys.get(l.0 as usize),
        Place::Index(b, i) => {
            let (elem, n) = in_bounds(b, tys)?.array()?;
            match i.kind {
                ExprKind::Int(k) if (0..i128::from(n)).contains(&k) => Some(elem),
                _ => None,
            }
        }
        Place::Field(b, j) => match in_bounds(b, tys)? {
            Ty::Tuple(ts) => ts.get(*j as usize),
            _ => None,
        },
    }
}

/// Sweeps the blocks of the expression blocks in `s`'s own expressions
fn sweep_exprs(s: &mut Stmt, info: &Info, reads: &[u32]) {
    let f = |e: &mut Expr| sweep_expr(e, info, reads);
    match s {
        Stmt::Assign { place, value } => {
            sweep_place(place, info, reads);
            f(value);
        }
        Stmt::LetRef { place, .. } => sweep_place(place, info, reads),
        Stmt::Let { init: e, .. }
        | Stmt::Expr(e)
        | Stmt::If { cond: e, .. }
        | Stmt::While { cond: e, .. }
        | Stmt::Switch { scrutinee: e, .. } => f(e),
        Stmt::Return(Some(e)) | Stmt::Exit { value: Some(e), .. } => f(e),
        _ => {}
    }
}

fn sweep_place(p: &mut Place, info: &Info, reads: &[u32]) {
    match p {
        Place::Local(_) => {}
        Place::Field(base, _) => sweep_place(base, info, reads),
        Place::Index(base, index) => {
            sweep_place(base, info, reads);
            sweep_expr(index, info, reads);
        }
    }
}

fn sweep_expr(e: &mut Expr, info: &Info, reads: &[u32]) {
    match &mut e.kind {
        ExprKind::Block { body, .. } => sweep(body, info, reads),
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            sweep_expr(x, info, reads)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            sweep_expr(a, info, reads);
            sweep_expr(b, info, reads);
        }
        ExprKind::Select(c, a, b) => {
            sweep_expr(c, info, reads);
            sweep_expr(a, info, reads);
            sweep_expr(b, info, reads);
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs.iter_mut().for_each(|x| sweep_expr(x, info, reads)),
        ExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    Arg::Value(x) => sweep_expr(x, info, reads),
                    Arg::Place(p) => sweep_place(p, info, reads),
                }
            }
        }
        ExprKind::Sink(s) => s
            .operands_mut()
            .into_iter()
            .for_each(|x| sweep_expr(x, info, reads)),
        _ => {}
    }
}

/// What a traversal does at each statement and each expression
trait Visit {
    fn stmt(&mut self, _: &Stmt) {}
    fn expr(&mut self, _: &Expr) {}
}

/// A traversal from two closures
struct Fns<S, E>(S, E);

impl<S: FnMut(&Stmt), E: FnMut(&Expr)> Visit for Fns<S, E> {
    fn stmt(&mut self, s: &Stmt) {
        (self.0)(s)
    }
    fn expr(&mut self, e: &Expr) {
        (self.1)(e)
    }
}

fn on_stmts(b: &Block, f: impl FnMut(&Stmt)) {
    visit_block(b, &mut Fns(f, |_: &Expr| {}));
}

pub(crate) fn on_exprs(b: &Block, f: impl FnMut(&Expr)) {
    visit_block(b, &mut Fns(|_: &Stmt| {}, f));
}

/// Visits every statement and expression in `b`, at every depth: nested statements, the
/// statements of expression blocks and the index expressions of places
fn visit_block(b: &Block, v: &mut impl Visit) {
    for s in &b.stmts {
        visit_stmt(s, v, visit_block);
    }
}

fn visit_stmt<V: Visit>(s: &Stmt, v: &mut V, child: fn(&Block, &mut V)) {
    v.stmt(s);
    match s {
        Stmt::Let { init: e, .. } | Stmt::Expr(e) => visit_expr(e, v),
        Stmt::Assign { place, value } => {
            visit_place(place, v);
            visit_expr(value, v);
        }
        Stmt::LetRef { place, .. } => visit_place(place, v),
        Stmt::If { cond, then, els } => {
            visit_expr(cond, v);
            child(then, v);
            if let Some(e) = els {
                child(e, v);
            }
        }
        Stmt::While { cond, body } => {
            visit_expr(cond, v);
            child(body, v);
        }
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => child(body, v),
        Stmt::Return(e) | Stmt::Exit { value: e, .. } => {
            if let Some(e) = e {
                visit_expr(e, v);
            }
        }
        Stmt::Break | Stmt::Continue => {}
        Stmt::Switch { scrutinee, arms } => {
            visit_expr(scrutinee, v);
            for a in arms {
                child(&a.body, v);
            }
        }
    }
}

fn visit_place(p: &Place, v: &mut impl Visit) {
    match p {
        Place::Local(_) => {}
        Place::Index(b, i) => {
            visit_place(b, v);
            visit_expr(i, v);
        }
        Place::Field(b, _) => visit_place(b, v),
    }
}

fn visit_expr(e: &Expr, v: &mut impl Visit) {
    v.expr(e);
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => {}
        ExprKind::Sink(s) => s.operands().into_iter().for_each(|x| visit_expr(x, v)),
        ExprKind::Block { body, .. } => visit_block(body, v),
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            visit_expr(x, v)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            visit_expr(a, v);
            visit_expr(b, v);
        }
        ExprKind::Select(c, a, b) => {
            visit_expr(c, v);
            visit_expr(a, v);
            visit_expr(b, v);
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs.iter().for_each(|x| visit_expr(x, v)),
        ExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    Arg::Value(x) => visit_expr(x, v),
                    Arg::Place(p) => visit_place(p, v),
                }
            }
        }
    }
}

/// Count all expression and statement nodes, including nested blocks and place indices
pub fn node_counts(m: &Module) -> (usize, usize) {
    let (mut exprs, mut stmts) = (0usize, 0usize);
    let decoders = m
        .pruned_trace
        .as_ref()
        .and_then(|r| r.as_ref().ok())
        .into_iter()
        .flat_map(|t| &t.funcs);
    for f in m.all_funcs().chain(decoders) {
        visit_block(
            &f.body,
            &mut Fns(|_: &Stmt| stmts += 1, |_: &Expr| exprs += 1),
        );
    }
    (exprs, stmts)
}

/// Child blocks paid as they were built. Expression blocks can be copied, so each use pays again
pub(crate) fn statement_cost(s: &Stmt) -> u64 {
    let (mut exprs, mut stmts) = (0u64, 0u64);
    visit_stmt(
        s,
        &mut Fns(
            |_: &Stmt| stmts = stmts.saturating_add(1),
            |_: &Expr| exprs = exprs.saturating_add(1),
        ),
        |_, _| {},
    );
    exprs.saturating_add(stmts)
}
