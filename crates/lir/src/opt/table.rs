//! A boolean computed from a few small bit-fields becomes a lookup in its truth table
//!
//! The generated models spell many guards and invariants as long sums of products over
//! fields of a few bits, `(v == 0) & (w == 2) | (v == 1) & (w == 2) | ...`, each term its own
//! `let`. LLVM factors those through its known-bits and range reasoning; Cranelift and the
//! direct PTX emitter translate them term by term. Here a boolean `let` whose value depends, through other single-assignment
//! `let`s, only on "atoms" of at most [`MAX_BITS`] bits in all is evaluated for every value of
//! its atoms at compile time, and its initializer becomes a shift of the resulting table by the
//! atoms packed into an index. An atom is a value with a known small range, such as a
//! single-assignment local holding `(x >> k) & mask`, or a comparison on values without one
//!
//! Every value an atom reads is fixed once computed (single-assignment locals, parameters never
//! assigned, constants and the state behind an immutable reference), so reading the atoms where
//! the table is used gives the values the original expression read

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

use crate::analysis::index_in_bounds;
use crate::ir::{
    Arg, BinOp, Block, Expr, ExprKind, Func, Int, Local, Module, Pass, Place, Stmt, Ty, UnOp,
};

/// Index bits up to which a truth table is built, so a table fits one u64 immediate; a wider
/// one gained no search time on the models and doubled the compile time of the largest
const MAX_BITS: u32 = 6;

/// The model with its eligible boolean `let`s rewritten as truth-table lookups
pub fn truth_tables(m: &Module) -> Module {
    let mut out = m.clone();
    for (k, f) in m.funcs.iter().enumerate() {
        out.funcs[k].body = FnCx::new(f).block(&f.body);
    }
    out
}

/// Hashes an expression's address or an atom's index, which need no SipHash
#[derive(Default)]
struct PtrHasher(u64);

impl Hasher for PtrHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(8) ^ u64::from(b)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        }
    }

    fn write_usize(&mut self, x: usize) {
        self.0 = (x as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
}

type PtrMap<V> = HashMap<*const Expr, V, BuildHasherDefault<PtrHasher>>;

/// A value a truth table is indexed by
#[derive(Clone)]
struct Atom {
    expr: Expr,
    bits: u32,
}

/// The atoms an expression depends on, and how many operations it takes outright
#[derive(Clone)]
struct Support {
    atoms: Vec<usize>,
    ops: u32,
}

struct FnCx<'a> {
    f: &'a Func,
    /// Initializers of the locals bound once by a `let` and never written
    defs: HashMap<u32, &'a Expr>,
    /// By-value parameters never written, and every by-reference one (the borrow keeps it
    /// fixed)
    stable_params: HashSet<u32>,
    bits_memo: HashMap<u32, Option<u32>>,
    sup_memo: HashMap<u32, Option<Support>>,
    atoms: Vec<Atom>,
    atom_local: HashMap<u32, usize>,
    atom_expr: PtrMap<usize>,
    /// For each local, the def locals whose initializers read it
    users: HashMap<u32, Vec<u32>>,
    /// Locals read outside the initializers of def locals
    escapes: HashSet<u32>,
    /// [`Eval`]'s buffers, kept from one table to the next, so that a table costs its own
    /// evaluation rather than the size of the function, whose locals the memo has one entry
    /// each for
    scratch: RefCell<Scratch>,
}

/// What [`FnCx::truth_table`] evaluates in: each atom's value, all 0 between tables, and each
/// def local's memo with the round it was stamped in, every round after the last table's
#[derive(Default)]
struct Scratch {
    vals: Vec<i128>,
    memo: Vec<(u32, i128)>,
    round: u32,
}

impl<'a> FnCx<'a> {
    fn new(f: &'a Func) -> Self {
        let mut written = HashSet::new();
        let mut lets: HashMap<u32, Vec<&'a Expr>> = HashMap::new();
        collect_block(&f.body, &mut written, &mut lets);
        let mut defs = HashMap::new();
        for (l, inits) in lets {
            if inits.len() == 1 && !written.contains(&l) {
                defs.insert(l, inits[0]);
            }
        }
        let stable_params = f
            .params
            .iter()
            .filter(|p| p.pass == Pass::Ref || !written.contains(&p.local.0))
            .map(|p| p.local.0)
            .collect();
        let mut cx = FnCx {
            f,
            defs,
            stable_params,
            bits_memo: HashMap::new(),
            sup_memo: HashMap::new(),
            atoms: Vec::new(),
            atom_local: HashMap::new(),
            atom_expr: PtrMap::default(),
            users: HashMap::new(),
            escapes: HashSet::new(),
            scratch: RefCell::default(),
        };
        cx.uses_block(&f.body);
        cx
    }

    fn ty(&self, l: u32) -> &'a Ty {
        &self.f.locals[l as usize].ty
    }

    fn uses_block(&mut self, b: &Block) {
        for s in &b.stmts {
            self.uses_stmt(s);
        }
    }

    fn uses_stmt(&mut self, s: &Stmt) {
        let escape = |cx: &mut Self, e: &Expr| {
            let mut read = Vec::new();
            reads(e, &mut read);
            cx.escapes.extend(read);
        };
        match s {
            Stmt::Let { local, init } if self.defs.contains_key(&local.0) => {
                let mut read = Vec::new();
                reads(init, &mut read);
                for r in read {
                    self.users.entry(r).or_default().push(local.0);
                }
            }
            Stmt::If { cond, then, els } => {
                escape(self, cond);
                self.uses_block(then);
                if let Some(e) = els {
                    self.uses_block(e);
                }
            }
            Stmt::While { cond, body } => {
                escape(self, cond);
                self.uses_block(body);
            }
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                self.uses_block(body)
            }
            Stmt::Switch { scrutinee, arms } => {
                escape(self, scrutinee);
                for a in arms {
                    self.uses_block(&a.body);
                }
            }
            other => {
                let mut read = Vec::new();
                stmt_reads(other, &mut read);
                self.escapes.extend(read);
            }
        }
    }

    /// Whether reading `e` where a dependent value is used gives what it gave where that
    /// value was computed
    fn stable(&self, e: &Expr) -> bool {
        let mut ok = true;
        walk(e, &mut |x| {
            match &x.kind {
                ExprKind::Local(l) => {
                    ok &= self.defs.contains_key(&l.0) || self.stable_params.contains(&l.0)
                }
                // an index out of range must keep its panic, which no table reproduces
                ExprKind::Index(a, i) => ok &= index_in_bounds(a, i),
                ExprKind::Int(_)
                | ExprKind::Bool(_)
                | ExprKind::Const(_)
                | ExprKind::Field(..)
                | ExprKind::Unary(..)
                | ExprKind::Cast(_)
                | ExprKind::Select(..)
                | ExprKind::Array(_)
                | ExprKind::Tuple(_)
                | ExprKind::Fill(_) => {}
                ExprKind::Binary(op, _, r) => {
                    if matches!(op, BinOp::Div | BinOp::Rem) {
                        ok &= matches!(r.kind, ExprKind::Int(v) if v != 0 && v != -1);
                    }
                }
                ExprKind::Intrinsic(..)
                | ExprKind::Call { .. }
                | ExprKind::Host(..)
                | ExprKind::Arena(..)
                | ExprKind::Sink(_)
                | ExprKind::Block { .. } => ok = false,
            }
            ok
        });
        ok
    }

    /// `b` such that `e` is always in `[0, 2^b)`, if known
    fn bits(&mut self, e: &Expr) -> Option<u32> {
        let int = match &e.ty {
            Ty::Bool => return Some(1),
            Ty::Int(i) => *i,
            _ => return None,
        };
        let w = int.bits();
        if w > 64 {
            return None;
        }
        // the widest non-negative value the type holds
        let fit = |b: u32| -> Option<u32> {
            let max = if int.signed() { w - 1 } else { w };
            (b <= max).then_some(b)
        };
        match &e.kind {
            ExprKind::Int(v) => (*v >= 0).then(|| 128 - v.leading_zeros()),
            ExprKind::Local(l) => {
                if let Some(b) = self.bits_memo.get(&l.0) {
                    return *b;
                }
                let b = match self.defs.get(&l.0) {
                    Some(init) => self.bits(init),
                    None if self.stable_params.contains(&l.0) && !int.signed() => Some(w),
                    None => None,
                };
                self.bits_memo.insert(l.0, b);
                b
            }
            ExprKind::Cast(x) => {
                let b = self.bits(x)?;
                if !int.signed() {
                    Some(b.min(w))
                } else {
                    fit(b)
                }
            }
            ExprKind::Binary(op, l, r) => match op {
                BinOp::BitAnd => match (self.bits(l), self.bits(r)) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                },
                BinOp::BitOr | BinOp::BitXor => {
                    let (a, b) = (self.bits(l)?, self.bits(r)?);
                    Some(a.max(b))
                }
                BinOp::Shr => {
                    let a = self.bits(l)?;
                    let k = const_shift(r, w)?;
                    Some(a.saturating_sub(k))
                }
                BinOp::Shl => {
                    let a = self.bits(l)?;
                    let k = const_shift(r, w)?;
                    fit(a + k)
                }
                BinOp::Add | BinOp::Sub if matches!(r.kind, ExprKind::Int(0)) => self.bits(l),
                BinOp::Add => {
                    let (a, b) = (self.bits(l)?, self.bits(r)?);
                    fit(a.max(b) + 1)
                }
                _ => None,
            },
            ExprKind::Select(_, a, b) => {
                let (a, b) = (self.bits(a)?, self.bits(b)?);
                Some(a.max(b))
            }
            _ => None,
        }
    }

    fn atom(&mut self, expr: Expr, bits: u32) -> usize {
        // a local is an atom once, through atom_local; only expressions need a search
        if !matches!(expr.kind, ExprKind::Local(_))
            && let Some(k) = self
                .atoms
                .iter()
                .position(|a| a.bits == bits && a.expr == expr)
        {
            return k;
        }
        self.atoms.push(Atom { expr, bits });
        self.atoms.len() - 1
    }

    /// The atoms `l`'s value depends on, expanding the def locals it reads
    fn sup_local(&mut self, l: u32, ty: &Ty) -> Option<Support> {
        if let Some(&k) = self.atom_local.get(&l) {
            return Some(Support {
                atoms: vec![k],
                ops: 0,
            });
        }
        if let Some(s) = self.sup_memo.get(&l) {
            return s.clone();
        }
        let local_expr = Expr {
            kind: ExprKind::Local(Local(l)),
            ty: ty.clone(),
        };
        let small = match ty {
            Ty::Int(_) => self.bits(&local_expr).filter(|&b| b <= MAX_BITS),
            _ => None,
        };
        let stable = self.defs.contains_key(&l) || self.stable_params.contains(&l);
        let s = if let (Some(b), true) = (small, stable) {
            // a small integer local is an atom whole, however it was computed
            let k = self.atom(local_expr, b);
            self.atom_local.insert(l, k);
            Some(Support {
                atoms: vec![k],
                ops: 0,
            })
        } else if let Some(init) = self.defs.get(&l).copied() {
            match self.sup(init) {
                Some(s) => Some(s),
                None if *ty == Ty::Bool => {
                    let k = self.atom(local_expr, 1);
                    self.atom_local.insert(l, k);
                    Some(Support {
                        atoms: vec![k],
                        ops: 0,
                    })
                }
                None => None,
            }
        } else if *ty == Ty::Bool && stable {
            let k = self.atom(local_expr, 1);
            self.atom_local.insert(l, k);
            Some(Support {
                atoms: vec![k],
                ops: 0,
            })
        } else {
            None
        };
        self.sup_memo.insert(l, s.clone());
        s
    }

    /// The atoms `e` depends on, or `None` when it reads something unbounded or unstable
    fn sup(&mut self, e: &Expr) -> Option<Support> {
        let p = e as *const Expr;
        if let Some(&k) = self.atom_expr.get(&p) {
            return Some(Support {
                atoms: vec![k],
                ops: 0,
            });
        }
        // the parts' atoms in the order they first appear; a set finds them in a wide support,
        // which a search of the list would take time quadratic in
        let merge = |parts: &[Support], extra: u32| -> Option<Support> {
            let all: usize = parts.iter().map(|s| s.atoms.len()).sum();
            let mut atoms: Vec<usize> = Vec::with_capacity(all);
            let wide = all > 16;
            let mut seen: HashSet<usize, BuildHasherDefault<PtrHasher>> = if wide {
                HashSet::with_capacity_and_hasher(all, BuildHasherDefault::default())
            } else {
                HashSet::default()
            };
            let mut ops = extra;
            for s in parts {
                for &a in &s.atoms {
                    let new = if wide {
                        seen.insert(a)
                    } else {
                        !atoms.contains(&a)
                    };
                    if new {
                        atoms.push(a);
                    }
                }
                ops = ops.saturating_add(s.ops);
            }
            Some(Support { atoms, ops })
        };
        let as_atom = |cx: &mut Self, bits: u32| -> Option<Support> {
            let k = cx.atom(e.clone(), bits);
            cx.atom_expr.insert(p, k);
            Some(Support {
                atoms: vec![k],
                ops: 0,
            })
        };
        // a small, stable integer expression other than a local is an atom whole
        if let Ty::Int(_) = e.ty
            && !matches!(e.kind, ExprKind::Local(_) | ExprKind::Int(_))
            && let Some(b) = self.bits(e).filter(|&b| b <= MAX_BITS)
            && self.stable(e)
        {
            return as_atom(self, b);
        }
        let r = match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) => merge(&[], 0),
            ExprKind::Local(l) => {
                let ty = self.ty(l.0).clone();
                self.sup_local(l.0, &ty)
            }
            ExprKind::Unary(_, x) | ExprKind::Cast(x) => {
                let s = self.sup(x)?;
                merge(&[s], 1)
            }
            ExprKind::Binary(op, l, r) if !matches!(op, BinOp::Div | BinOp::Rem) => {
                let a = self.sup(l);
                let b = self.sup(r);
                match (a, b) {
                    (Some(a), Some(b)) => merge(&[a, b], 1),
                    _ => None,
                }
            }
            ExprKind::Select(c, a, b) => {
                let (c, a, b) = (self.sup(c), self.sup(a), self.sup(b));
                merge(&[c?, a?, b?], 1)
            }
            _ => None,
        };
        match r {
            Some(s) => Some(s),
            // a comparison on values with no small range is an atom of one bit
            None if e.ty == Ty::Bool && self.stable(e) => as_atom(self, 1),
            None => None,
        }
    }

    /// Whether `l`, a boolean def local, gets a truth table: its atoms fit, the table saves
    /// work, and no reader of it gets a table that would cover it
    fn table_root(&mut self, l: u32) -> bool {
        if !self.support(l).is_some_and(|s| worth(&s)) {
            return false;
        }
        let users = self.users.get(&l).cloned().unwrap_or_default();
        let covered = !self.escapes.contains(&l)
            && !users.is_empty()
            && users
                .iter()
                .all(|&u| self.support(u).is_some_and(|s| worth(&s)));
        !covered
    }

    /// The atoms of boolean def local `l`, when they fit in a table
    fn support(&mut self, l: u32) -> Option<Support> {
        if *self.ty(l) != Ty::Bool || !self.defs.contains_key(&l) {
            return None;
        }
        let init = self.defs[&l];
        let s = self.sup(init)?;
        let bits: u32 = s.atoms.iter().map(|&a| self.atoms[a].bits).sum();
        (bits <= MAX_BITS).then_some(s)
    }

    /// The truth table of `e` over `atoms`, bit `i` its value when the atoms are packed into
    /// `i`, or `None` when evaluation meets something it does not model
    fn truth_table(&self, e: &Expr, atoms: &[usize]) -> Option<u64> {
        let bits: u32 = atoms.iter().map(|&a| self.atoms[a].bits).sum();
        let n = 1usize << bits;
        let mut s = self.scratch.take();
        // the atoms made since the last table start at 0, as every atom but this table's is
        s.vals.resize(self.atoms.len(), 0);
        // the rounds go on from the last table's, so none of its memo holds, and start over
        // with a cleared memo once they would wrap
        if s.memo.len() != self.f.locals.len() || s.round > u32::MAX - (1 << MAX_BITS) {
            s.memo = vec![(0, 0); self.f.locals.len()];
            s.round = 0;
        }
        let mut ev = Eval {
            cx: self,
            vals: std::mem::take(&mut s.vals),
            memo: std::mem::take(&mut s.memo),
            round: s.round,
        };
        let mut table = Some(0u64);
        for i in 0..n {
            let mut off = 0;
            for &a in atoms {
                let b = self.atoms[a].bits;
                ev.vals[a] = ((i >> off) & ((1 << b) - 1)) as i128;
                off += b;
            }
            ev.round += 1;
            match ev.eval(e) {
                Some(0) => {}
                Some(_) => table = table.map(|t| t | 1 << i),
                None => {
                    table = None;
                    break;
                }
            }
        }
        for &a in atoms {
            ev.vals[a] = 0;
        }
        *self.scratch.borrow_mut() = Scratch {
            vals: ev.vals,
            memo: ev.memo,
            round: ev.round,
        };
        table
    }

    /// The table lookup that replaces boolean `init` over `atoms`
    fn lookup(&self, table: u64, s: &Support) -> Expr {
        let u64t = Ty::Int(Int::U64);
        let lit = |v: i128, t: &Ty| Expr {
            kind: ExprKind::Int(v),
            ty: t.clone(),
        };
        let bin = |op, l: Expr, r: Expr, t: &Ty| Expr {
            kind: ExprKind::Binary(op, Box::new(l), Box::new(r)),
            ty: t.clone(),
        };
        let mut idx: Option<Expr> = None;
        let mut off = 0u32;
        for &a in &s.atoms {
            let atom = &self.atoms[a];
            let mut x = atom.expr.clone();
            if x.ty != u64t {
                x = Expr {
                    kind: ExprKind::Cast(Box::new(x)),
                    ty: u64t.clone(),
                };
            }
            if off > 0 {
                x = bin(
                    BinOp::Shl,
                    x,
                    lit(i128::from(off), &Ty::Int(Int::U32)),
                    &u64t,
                );
            }
            idx = Some(match idx {
                None => x,
                Some(i) => bin(BinOp::BitOr, i, x, &u64t),
            });
            off += atom.bits;
        }
        let Some(idx) = idx else {
            return Expr {
                kind: ExprKind::Bool(table & 1 != 0),
                ty: Ty::Bool,
            };
        };
        let word = lit(i128::from(table), &u64t);
        let bit = bin(
            BinOp::BitAnd,
            bin(
                BinOp::Shr,
                word,
                bin(BinOp::BitAnd, idx, lit(63, &u64t), &u64t),
                &u64t,
            ),
            lit(1, &u64t),
            &u64t,
        );
        bin(BinOp::Ne, bit, lit(0, &u64t), &Ty::Bool)
    }

    fn block(&mut self, b: &Block) -> Block {
        Block {
            stmts: b.stmts.iter().map(|s| self.stmt(s)).collect(),
        }
    }

    fn stmt(&mut self, s: &Stmt) -> Stmt {
        let blk = |cx: &mut Self, b: &Block| cx.block(b);
        match s {
            Stmt::Let { local, init } => {
                let Some(sup) = self.support(local.0) else {
                    return s.clone();
                };
                // a table worth building that a reader's table covers is never evaluated; a
                // cheap one is, to find a constant
                let root = worth(&sup) && self.table_root(local.0);
                if worth(&sup) && !root {
                    return s.clone();
                }
                let Some(table) = self.truth_table(init, &sup.atoms) else {
                    return s.clone();
                };
                let bits: u32 = sup.atoms.iter().map(|&a| self.atoms[a].bits).sum();
                let n = 1usize << bits;
                let ones = (table & (u64::MAX >> (64 - n))).count_ones() as usize;
                let init = if ones == 0 || ones == n {
                    // a value the fields' ranges decide, as LLVM's known bits would find
                    Expr {
                        kind: ExprKind::Bool(ones == n),
                        ty: Ty::Bool,
                    }
                } else if root {
                    self.lookup(table, &sup)
                } else {
                    return s.clone();
                };
                Stmt::Let {
                    local: *local,
                    init,
                }
            }
            Stmt::If { cond, then, els } => Stmt::If {
                cond: cond.clone(),
                then: blk(self, then),
                els: els.as_ref().map(|e| blk(self, e)),
            },
            Stmt::While { cond, body } => Stmt::While {
                cond: cond.clone(),
                body: blk(self, body),
            },
            Stmt::Loop { body } => Stmt::Loop {
                body: blk(self, body),
            },
            Stmt::Labeled { label, body } => Stmt::Labeled {
                label: *label,
                body: blk(self, body),
            },
            Stmt::Block(b) => Stmt::Block(blk(self, b)),
            Stmt::Switch { scrutinee, arms } => Stmt::Switch {
                scrutinee: scrutinee.clone(),
                arms: arms
                    .iter()
                    .map(|a| crate::ir::Arm {
                        cases: a.cases.clone(),
                        default: a.default,
                        body: blk(self, &a.body),
                    })
                    .collect(),
            },
            other => other.clone(),
        }
    }
}

fn const_shift(r: &Expr, w: u32) -> Option<u32> {
    match r.kind {
        ExprKind::Int(k) if k >= 0 => Some((k as u32) & (w - 1)),
        _ => None,
    }
}

/// Evaluates an expression at compile time, its atoms given
struct Eval<'c, 'a> {
    cx: &'c FnCx<'a>,
    /// Each atom's value, by atom
    vals: Vec<i128>,
    /// Each def local's value, by local, valid when stamped with this round
    memo: Vec<(u32, i128)>,
    round: u32,
}

impl Eval<'_, '_> {
    fn eval(&mut self, e: &Expr) -> Option<i128> {
        if let Some(&k) = self.cx.atom_expr.get(&(e as *const Expr)) {
            return Some(self.vals[k]);
        }
        let int = e.ty.int();
        let wrap = |v: i128| match int {
            Some(i) => i.wrap(v),
            None => v,
        };
        Some(match &e.kind {
            ExprKind::Int(v) => *v,
            ExprKind::Bool(b) => i128::from(*b),
            ExprKind::Local(l) => {
                if let Some(&k) = self.cx.atom_local.get(&l.0) {
                    return Some(self.vals[k]);
                }
                let (round, v) = self.memo[l.0 as usize];
                if round == self.round {
                    return Some(v);
                }
                let init = *self.cx.defs.get(&l.0)?;
                let v = self.eval(init)?;
                self.memo[l.0 as usize] = (self.round, v);
                v
            }
            ExprKind::Unary(op, x) => {
                let v = self.eval(x)?;
                match op {
                    UnOp::Not => i128::from(v == 0),
                    UnOp::BitNot => wrap(!v),
                    UnOp::Neg => wrap(v.wrapping_neg()),
                }
            }
            ExprKind::Cast(x) => {
                let v = self.eval(x)?;
                wrap(v)
            }
            ExprKind::Select(c, a, b) => {
                if self.eval(c)? != 0 {
                    self.eval(a)?
                } else {
                    self.eval(b)?
                }
            }
            ExprKind::Binary(op, l, r) => {
                let (a, b) = (self.eval(l)?, self.eval(r)?);
                let w = l.ty.int().map(|i| i.bits());
                if w.is_some_and(|w| w > 64) {
                    return None;
                }
                match op {
                    BinOp::Add => wrap(a.wrapping_add(b)),
                    BinOp::Sub => wrap(a.wrapping_sub(b)),
                    BinOp::Mul => wrap(a.wrapping_mul(b)),
                    BinOp::BitAnd => wrap(a & b),
                    BinOp::BitOr => wrap(a | b),
                    BinOp::BitXor => wrap(a ^ b),
                    BinOp::Shl | BinOp::Shr => {
                        let w = w?;
                        let n = (b as u32) & (w - 1);
                        let i = l.ty.int()?;
                        if *op == BinOp::Shl {
                            wrap(a << n)
                        } else if i.signed() {
                            a >> n
                        } else {
                            // unsigned values are held non-negative
                            a >> n
                        }
                    }
                    BinOp::Eq => i128::from(a == b),
                    BinOp::Ne => i128::from(a != b),
                    // signed values are held signed and unsigned ones non-negative, so i128
                    // order is the type's
                    BinOp::Lt => i128::from(a < b),
                    BinOp::Le => i128::from(a <= b),
                    BinOp::Gt => i128::from(a > b),
                    BinOp::Ge => i128::from(a >= b),
                    BinOp::And => i128::from(a != 0 && b != 0),
                    BinOp::Or => i128::from(a != 0 || b != 0),
                    BinOp::Div | BinOp::Rem => return None,
                }
            }
            _ => return None,
        })
    }
}

/// Whether a table over `s` costs less than computing it outright: packing the index takes
/// about two operations an atom, the lookup four
fn worth(s: &Support) -> bool {
    s.ops > 2 * s.atoms.len() as u32 + 4
}

/// Walks `e` and its subexpressions, outside nested blocks' statements, while `f` says to go on
fn walk(e: &Expr, f: &mut impl FnMut(&Expr) -> bool) {
    if !f(e) {
        return;
    }
    match &e.kind {
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Fill(x) | ExprKind::Field(x, _) => {
            walk(x, f)
        }
        ExprKind::Binary(_, l, r) | ExprKind::Index(l, r) => {
            walk(l, f);
            walk(r, f);
        }
        ExprKind::Select(c, a, b) => {
            walk(c, f);
            walk(a, f);
            walk(b, f);
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs.iter().for_each(|x| walk(x, f)),
        ExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    Arg::Value(x) => walk(x, f),
                    Arg::Place(p) => walk_place(p, f),
                }
            }
        }
        ExprKind::Sink(s) => s.operands().into_iter().for_each(|x| walk(x, f)),
        _ => {}
    }
}

fn walk_place(p: &Place, f: &mut impl FnMut(&Expr) -> bool) {
    match p {
        Place::Local(_) => {}
        Place::Index(b, i) => {
            walk_place(b, f);
            walk(i, f);
        }
        Place::Field(b, _) => walk_place(b, f),
    }
}

fn place_root(p: &Place) -> u32 {
    match p {
        Place::Local(l) => l.0,
        Place::Index(b, _) | Place::Field(b, _) => place_root(b),
    }
}

/// The locals `e` reads directly, nested blocks included
fn reads(e: &Expr, out: &mut Vec<u32>) {
    walk(e, &mut |x| {
        match &x.kind {
            ExprKind::Local(l) => out.push(l.0),
            ExprKind::Call { args, .. } => {
                for a in args {
                    if let Arg::Place(p) = a {
                        out.push(place_root(p));
                    }
                }
            }
            ExprKind::Block { body, .. } => block_reads(body, out),
            _ => {}
        }
        true
    });
}

fn block_reads(b: &Block, out: &mut Vec<u32>) {
    for s in &b.stmts {
        stmt_reads(s, out);
    }
}

fn stmt_reads(s: &Stmt, out: &mut Vec<u32>) {
    match s {
        Stmt::Let { init, .. } => reads(init, out),
        Stmt::LetRef { place, .. } => {
            out.push(place_root(place));
            let mut f = |x: &Expr| {
                reads(x, out);
                false
            };
            walk_place(place, &mut f);
        }
        Stmt::Assign { place, value } => {
            reads(value, out);
            out.push(place_root(place));
            let mut f = |x: &Expr| {
                reads(x, out);
                false
            };
            walk_place(place, &mut f);
        }
        Stmt::Expr(e) => reads(e, out),
        Stmt::If { cond, then, els } => {
            reads(cond, out);
            block_reads(then, out);
            if let Some(e) = els {
                block_reads(e, out);
            }
        }
        Stmt::While { cond, body } => {
            reads(cond, out);
            block_reads(body, out);
        }
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
            block_reads(body, out)
        }
        Stmt::Return(v) | Stmt::Exit { value: v, .. } => {
            if let Some(v) = v {
                reads(v, out);
            }
        }
        Stmt::Switch { scrutinee, arms } => {
            reads(scrutinee, out);
            arms.iter().for_each(|a| block_reads(&a.body, out));
        }
        Stmt::Break | Stmt::Continue => {}
    }
}

/// Every local written (assigned, referenced mutably or passed by place) and every `let`
fn collect_block<'a>(
    b: &'a Block,
    written: &mut HashSet<u32>,
    lets: &mut HashMap<u32, Vec<&'a Expr>>,
) {
    for s in &b.stmts {
        collect_stmt(s, written, lets);
    }
}

fn collect_expr<'a>(
    e: &'a Expr,
    written: &mut HashSet<u32>,
    lets: &mut HashMap<u32, Vec<&'a Expr>>,
) {
    match &e.kind {
        // nested blocks hold statements too
        ExprKind::Block { body, .. } => collect_block(body, written, lets),
        ExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    Arg::Place(p) => collect_place(p, written, lets),
                    Arg::Value(x) => collect_expr(x, written, lets),
                }
            }
        }
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Fill(x) | ExprKind::Field(x, _) => {
            collect_expr(x, written, lets)
        }
        ExprKind::Binary(_, l, r) | ExprKind::Index(l, r) => {
            collect_expr(l, written, lets);
            collect_expr(r, written, lets);
        }
        ExprKind::Select(c, a, b) => {
            collect_expr(c, written, lets);
            collect_expr(a, written, lets);
            collect_expr(b, written, lets);
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs.iter().for_each(|x| collect_expr(x, written, lets)),
        ExprKind::Sink(s) => s
            .operands()
            .into_iter()
            .for_each(|x| collect_expr(x, written, lets)),
        _ => {}
    }
}

/// A place written or borrowed: its root, and whatever its index expressions write, as in
/// `t[bump(&mut i)] = 5`
fn collect_place<'a>(
    p: &'a Place,
    written: &mut HashSet<u32>,
    lets: &mut HashMap<u32, Vec<&'a Expr>>,
) {
    written.insert(place_root(p));
    let mut q = p;
    loop {
        match q {
            Place::Local(_) => break,
            Place::Index(b, i) => {
                collect_expr(i, written, lets);
                q = b;
            }
            Place::Field(b, _) => q = b,
        }
    }
}

fn collect_stmt<'a>(
    s: &'a Stmt,
    written: &mut HashSet<u32>,
    lets: &mut HashMap<u32, Vec<&'a Expr>>,
) {
    match s {
        Stmt::Let { local, init } => {
            lets.entry(local.0).or_default().push(init);
            collect_expr(init, written, lets);
        }
        Stmt::LetRef { local, place, .. } => {
            // a reference names a place that may change; the place may change through it
            written.insert(local.0);
            collect_place(place, written, lets);
        }
        Stmt::Assign { place, value } => {
            collect_place(place, written, lets);
            collect_expr(value, written, lets);
        }
        Stmt::Expr(e) => collect_expr(e, written, lets),
        Stmt::If { cond, then, els } => {
            collect_expr(cond, written, lets);
            collect_block(then, written, lets);
            if let Some(e) = els {
                collect_block(e, written, lets);
            }
        }
        Stmt::While { cond, body } => {
            collect_expr(cond, written, lets);
            collect_block(body, written, lets);
        }
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
            collect_block(body, written, lets)
        }
        Stmt::Return(v) | Stmt::Exit { value: v, .. } => {
            if let Some(v) = v {
                collect_expr(v, written, lets);
            }
        }
        Stmt::Switch { scrutinee, arms } => {
            collect_expr(scrutinee, written, lets);
            arms.iter()
                .for_each(|a| collect_block(&a.body, written, lets));
        }
        Stmt::Break | Stmt::Continue => {}
    }
}
