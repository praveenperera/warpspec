//! A comparison of bit-fields of fixed words becomes a masked test of the words, and tests of
//! one word joined by `&` (or, negated, by `|`) become one test
//!
//! The generated models compare a field of the next state with the same field of the current
//! one, `((t[0] >> 16) & 7) as i64 == ((s[0] >> 16) & 7) as i64`, for each UNCHANGED variable
//! of each disjunct of an action, and join the results with `&`. LLVM folds such a chain into a
//! few masked compares of the two words. Cranelift computes every field on its own and keeps
//! each one live from its first use to its last, so a long step atom spills most of them. Here
//!
//! - `(x >> k) & m == (y >> k) & m` becomes `(x ^ y) & (m << k) == 0`,
//! - `(x >> k) & m == c` becomes `x & (m << k) == c << k`,
//! - `x & a == c & x & b == d` becomes `x & (a | b) == c | d`, and `!=` tests joined by `|`
//!   likewise, where `x` is one word or the xor of two,
//!
//! each through injective casts (to a type at least as wide) and through the single-assignment
//! locals that hold the fields and the tests. A word is an unsigned integer that cannot change
//! while the function runs: a single-assignment local, a parameter behind a shared reference,
//! or an element of one at a literal index within its length, so the test reads at its own
//! place what the fields read at theirs. Neither form can panic, and the dead fields are left
//! for [`super::simplify`]'s sweep

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::analysis::index_in_bounds;
use crate::interp::{self, Value};
use crate::ir::{BinOp, Block, Expr, ExprKind, Func, Int, Pass, Stmt, Ty, UnOp};

/// Local lookups a field or a test is followed through, so a pathological chain cannot recurse
/// without bound
const MAX_DEPTH: u32 = 32;

/// The most operands, and locals flattened, a chain is followed through, so a chain whose
/// locals share subchains cannot make the pass slower than the code it reads; a longer chain
/// is left as it is
const MAX_LEAVES: usize = 256;

/// A word a test reads, and the key that orders and compares it
#[derive(Clone)]
struct Word {
    expr: Expr,
    /// The local and the element index (`u64::MAX` for the whole local)
    key: (u32, u64),
    ty: Int,
}

/// `(word >> shift) & mask`, seen through `casts` (each the type cast to, innermost first)
struct Field {
    word: Word,
    shift: u32,
    mask: u128,
    casts: Vec<Int>,
}

/// What a masked test reads: one word, or the xor of two of the same type, ordered by key
#[derive(Clone)]
enum Subject {
    One(Word),
    Xor(Word, Word),
}

impl Subject {
    fn key(&self) -> ((u32, u64), Option<(u32, u64)>) {
        match self {
            Subject::One(w) => (w.key, None),
            Subject::Xor(a, b) => (a.key, Some(b.key)),
        }
    }

    fn ty(&self) -> Int {
        match self {
            Subject::One(w) | Subject::Xor(w, _) => w.ty,
        }
    }

    fn expr(&self) -> Expr {
        match self {
            Subject::One(w) => w.expr.clone(),
            Subject::Xor(a, b) => Expr {
                kind: ExprKind::Binary(
                    BinOp::BitXor,
                    Box::new(a.expr.clone()),
                    Box::new(b.expr.clone()),
                ),
                ty: Ty::Int(a.ty),
            },
        }
    }
}

/// `(subject & mask == value) == eq`, with `value` within `mask`
struct Test {
    subject: Subject,
    mask: u128,
    value: u128,
    eq: bool,
}

impl Test {
    fn expr(&self) -> Expr {
        let ty = Ty::Int(self.subject.ty());
        let int = |v: u128| Expr {
            kind: ExprKind::Int(v as i128),
            ty: ty.clone(),
        };
        let masked = Expr {
            kind: ExprKind::Binary(
                BinOp::BitAnd,
                Box::new(self.subject.expr()),
                Box::new(int(self.mask)),
            ),
            ty: ty.clone(),
        };
        let op = if self.eq { BinOp::Eq } else { BinOp::Ne };
        Expr {
            kind: ExprKind::Binary(op, Box::new(masked), Box::new(int(self.value))),
            ty: Ty::Bool,
        }
    }

    /// The test both `self` and `other` hold in (`all`), or either does (not `all`), as one
    /// test, when both read the same subject and the result is one test
    fn join(&self, other: &Test, all: bool) -> Option<Test> {
        // `&` joins `==` tests, `|` joins `!=` tests, De Morgan's twin of the same join
        if self.eq != all || other.eq != all || self.subject.key() != other.subject.key() {
            return None;
        }
        // where both masks cover a bit, both values must agree on it, else the `&` is false
        // and the `|` true, which this leaves to the code as it is
        if self.value & other.mask != other.value & self.mask {
            return None;
        }
        Some(Test {
            subject: self.subject.clone(),
            mask: self.mask | other.mask,
            value: self.value | other.value,
            eq: all,
        })
    }
}

/// Rewrites `f`'s field comparisons and joins of tests as masked tests, in place
pub(super) fn masked_tests(f: &mut Func) {
    let stable = stable_locals(f);
    let mut cx = Cx {
        stable,
        defs: HashMap::new(),
        kept_whole: RefCell::new(HashSet::new()),
    };
    let mut body = std::mem::take(&mut f.body);
    cx.block(&mut body);
    f.body = body;
}

/// The locals a word may be read from anywhere they are in scope with one value: bound once
/// and never written, by a `let`, a by-value parameter, or a shared reference parameter
fn stable_locals(f: &Func) -> Vec<bool> {
    let n = f.locals.len();
    let mut defs = vec![0u32; n];
    let mut written = vec![false; n];
    for p in &f.params {
        let k = p.local.0 as usize;
        defs[k] += 1;
        if p.pass == Pass::RefMut {
            written[k] = true;
        }
    }
    super::on_stmts(&f.body, |s| match s {
        Stmt::Let { local, .. } => defs[local.0 as usize] += 1,
        Stmt::LetRef {
            local,
            place,
            mutable,
        } => {
            defs[local.0 as usize] += 1;
            // a reference names another place, which this pass does not follow
            written[local.0 as usize] = true;
            if *mutable {
                written[place.root().0 as usize] = true;
            }
        }
        Stmt::Assign { place, .. } => written[place.root().0 as usize] = true,
        _ => {}
    });
    super::on_exprs(&f.body, |e| {
        if let ExprKind::Call { args, .. } = &e.kind {
            for a in args {
                if let crate::ir::Arg::Place(p) = a {
                    written[p.root().0 as usize] = true;
                }
            }
        }
    });
    (0..n).map(|k| defs[k] == 1 && !written[k]).collect()
}

struct Cx {
    stable: Vec<bool>,
    /// The initializers, as rewritten, of the stable locals bound by a `let` so far
    defs: HashMap<u32, Expr>,
    /// The locals whose chains a flatten has already left whole: each is read as one operand
    /// from then on, so a chain that reaches one by many paths descends into it at most once in
    /// the pass. Keeping a local whole is always sound, so the set need not be exact
    kept_whole: RefCell<HashSet<u32>>,
}

impl Cx {
    fn block(&mut self, b: &mut Block) {
        for s in &mut b.stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &mut Stmt) {
        match s {
            Stmt::Let { local, init } => {
                self.expr(init);
                if self.stable[local.0 as usize] {
                    self.defs.insert(local.0, init.clone());
                }
            }
            Stmt::LetRef { .. } | Stmt::Break | Stmt::Continue => {}
            Stmt::Assign { value: e, .. } | Stmt::Expr(e) => self.expr(e),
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
            Stmt::Switch { scrutinee, arms } => {
                self.expr(scrutinee);
                for a in arms {
                    self.block(&mut a.body);
                }
            }
        }
    }

    /// Rewrites `e`'s operands, then `e` itself where it is a field comparison or a join of
    /// two tests
    fn expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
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
                    if let crate::ir::Arg::Value(x) = a {
                        self.expr(x);
                    }
                }
            }
            ExprKind::Sink(crate::ir::SinkCall::Emit(x) | crate::ir::SinkCall::Pruned(x)) => {
                self.expr(x)
            }
            ExprKind::Block { body, .. } => self.block(body),
            _ => {}
        }
        if let Some(r) = self.rewrite(e) {
            *e = r;
        }
    }

    /// `e` rewritten, when it is a field comparison that is not a masked test already, or a
    /// chain of `&` (or `|`) in which two tests of one word join
    fn rewrite(&self, e: &Expr) -> Option<Expr> {
        match &e.kind {
            ExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne), a, b) if a.ty.int().is_some() => {
                if self.as_test(e).is_some() {
                    return None;
                }
                Some(self.compare(*op == BinOp::Eq, a, b)?.expr())
            }
            ExprKind::Binary(op @ (BinOp::BitAnd | BinOp::And | BinOp::BitOr | BinOp::Or), ..)
                if e.ty == Ty::Bool =>
            {
                self.chain(*op, e)
            }
            _ => None,
        }
    }

    /// The chain of `op` that `e` is, its tests of each word joined into one: the other
    /// operands keep their order and the joined tests follow them. A test cannot panic or act,
    /// so where it is evaluated is unseen; a short-circuit chain is rewritten only when none of
    /// its operands can, so that evaluating all of them is unseen too
    fn chain(&self, op: BinOp, e: &Expr) -> Option<Expr> {
        let mut leaves = Vec::new();
        if !self.leaves(op, e, 0, &mut Vec::new(), &mut leaves) {
            return None;
        }
        if matches!(op, BinOp::And | BinOp::Or) && !leaves.iter().all(super::droppable) {
            return None;
        }
        let all = matches!(op, BinOp::BitAnd | BinOp::And);
        // each group: the leaves it took and the test they join to
        let mut groups: Vec<(Vec<usize>, Test)> = Vec::new();
        let mut others = Vec::new();
        'leaf: for (k, leaf) in leaves.iter().enumerate() {
            if let Some(t) = self.test(leaf, 0).filter(|t| t.eq == all) {
                for (taken, g) in &mut groups {
                    if let Some(j) = g.join(&t, all) {
                        taken.push(k);
                        *g = j;
                        continue 'leaf;
                    }
                }
                groups.push((vec![k], t));
            } else {
                others.push(k);
            }
        }
        if groups.iter().all(|(taken, _)| taken.len() < 2) {
            return None;
        }
        let parts = others
            .into_iter()
            .map(|k| leaves[k].clone())
            .chain(groups.into_iter().map(|(taken, t)| {
                if taken.len() == 1 {
                    leaves[taken[0]].clone()
                } else {
                    t.expr()
                }
            }));
        parts.reduce(|a, b| Expr {
            kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
            ty: Ty::Bool,
        })
    }

    /// The operands of the chain of `op` at `e`, in order, through the locals that hold such
    /// chains of tests and locals only, which read the same values where `e` is. `seen` holds
    /// the locals already flattened into `out`: their operands are there, and as each is pure
    /// and `op` is idempotent on Booleans, a second copy adds nothing, so a chain whose locals
    /// share subchains costs its distinct operands, not its paths, and a local left whole once is
    /// not descended into again (`kept_whole`). False when the chain has
    /// more than [`MAX_LEAVES`] operands or flattened locals
    fn leaves(
        &self,
        op: BinOp,
        e: &Expr,
        depth: u32,
        seen: &mut Vec<u32>,
        out: &mut Vec<Expr>,
    ) -> bool {
        match &e.kind {
            ExprKind::Binary(o, a, b) if *o == op && e.ty == Ty::Bool => {
                return self.leaves(op, a, depth, seen, out)
                    && self.leaves(op, b, depth, seen, out);
            }
            ExprKind::Local(l) if seen.contains(&l.0) => return true,
            ExprKind::Local(l) if depth < MAX_DEPTH && !self.kept_whole.borrow().contains(&l.0) => {
                if let Some(
                    def @ Expr {
                        kind: ExprKind::Binary(o, ..),
                        ..
                    },
                ) = self.defs.get(&l.0)
                    && *o == op
                {
                    let mark = seen.len();
                    let mut inner = Vec::new();
                    if !self.leaves(op, def, depth + 1, seen, &mut inner) {
                        return false;
                    }
                    // a stable local holds where `e` is what it held where the chain read it
                    let copyable = |x: &Expr| match x.kind {
                        ExprKind::Local(m) => {
                            self.stable.get(m.0 as usize).copied().unwrap_or(false)
                        }
                        ExprKind::Bool(_) => true,
                        _ => self.as_test(x).is_some(),
                    };
                    if inner.iter().all(copyable) {
                        seen.push(l.0);
                        out.extend(inner);
                        return out.len() <= MAX_LEAVES && seen.len() <= MAX_LEAVES;
                    }
                    // the local stays whole, so the operands under it are not in `out`
                    seen.truncate(mark);
                    self.kept_whole.borrow_mut().insert(l.0);
                }
            }
            _ => {}
        }
        out.push(e.clone());
        out.len() <= MAX_LEAVES
    }

    /// `a == b` (`eq`) or `a != b` as a masked test
    fn compare(&self, eq: bool, a: &Expr, b: &Expr) -> Option<Test> {
        let fa = self.field(a, 0);
        let fb = self.field(b, 0);
        match (fa, fb) {
            (Some(x), Some(y)) => {
                // equal fields of the same type, seen through the same casts: the cast values
                // are equal exactly where the fields are
                if x.word.ty != y.word.ty
                    || x.shift != y.shift
                    || x.mask != y.mask
                    || x.casts != y.casts
                    || x.word.key == y.word.key
                {
                    return None;
                }
                let (p, q) = if x.word.key <= y.word.key {
                    (x.word, y.word)
                } else {
                    (y.word, x.word)
                };
                Some(Test {
                    subject: Subject::Xor(p, q),
                    mask: x.mask << x.shift,
                    value: 0,
                    eq,
                })
            }
            (Some(x), None) => literal_test(x, b, eq),
            (None, Some(y)) => literal_test(y, a, eq),
            (None, None) => None,
        }
    }

    /// `e` as a test: a masked test, one negated, or a local holding either
    fn test(&self, e: &Expr, depth: u32) -> Option<Test> {
        if depth > MAX_DEPTH {
            return None;
        }
        match &e.kind {
            ExprKind::Local(l) => self.test(self.defs.get(&l.0)?, depth + 1),
            ExprKind::Unary(UnOp::Not, x) => {
                let t = self.test(x, depth + 1)?;
                Some(Test { eq: !t.eq, ..t })
            }
            _ => self.as_test(e),
        }
    }

    /// `e` as `subject & mask == value` (or `!=`), each a literal but the subject
    fn as_test(&self, e: &Expr) -> Option<Test> {
        let ExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne), l, r) = &e.kind else {
            return None;
        };
        let ExprKind::Binary(BinOp::BitAnd, s, m) = &l.kind else {
            return None;
        };
        let (ExprKind::Int(mask), ExprKind::Int(value)) = (&m.kind, &r.kind) else {
            return None;
        };
        let subject = match &s.kind {
            ExprKind::Binary(BinOp::BitXor, x, y) => {
                let (x, y) = (self.word(x)?, self.word(y)?);
                (x.ty == y.ty && x.key < y.key).then_some(Subject::Xor(x, y))?
            }
            _ => Subject::One(self.word(s)?),
        };
        let (mask, value) = (u128::try_from(*mask).ok()?, u128::try_from(*value).ok()?);
        (value & !mask == 0).then_some(Test {
            subject,
            mask,
            value,
            eq: *op == BinOp::Eq,
        })
    }

    /// `e` as a field of a word, through locals and injective casts
    fn field(&self, e: &Expr, depth: u32) -> Option<Field> {
        if depth > MAX_DEPTH {
            return None;
        }
        let ty = e.ty.int()?;
        match &e.kind {
            ExprKind::Local(l) if !self.word_local(l.0, ty) => {
                self.field(self.defs.get(&l.0)?, depth + 1)
            }
            ExprKind::Cast(x) => {
                let from = x.ty.int()?;
                // a cast to a type at least as wide loses no value, so equal casts are equal
                // fields
                if ty.bits() < from.bits() {
                    return None;
                }
                let mut f = self.field(x, depth + 1)?;
                f.casts.push(ty);
                Some(f)
            }
            ExprKind::Binary(BinOp::BitAnd, a, b) => {
                let (x, m) = match (&a.kind, &b.kind) {
                    (_, ExprKind::Int(m)) => (a, *m),
                    (ExprKind::Int(m), _) => (b, *m),
                    _ => return None,
                };
                let (word, shift) = match &x.kind {
                    ExprKind::Binary(BinOp::Shr, w, k) => (self.word(w)?, shift_of(k, ty)?),
                    _ => (self.word(x)?, 0),
                };
                Some(Field {
                    mask: u128::try_from(m).ok()? & low_bits(ty.bits() - shift),
                    word,
                    shift,
                    casts: Vec::new(),
                })
            }
            ExprKind::Binary(BinOp::Shr, w, k) => {
                let shift = shift_of(k, ty)?;
                Some(Field {
                    word: self.word(w)?,
                    shift,
                    mask: low_bits(ty.bits() - shift),
                    casts: Vec::new(),
                })
            }
            _ => None,
        }
        .filter(|f| f.word.ty == ty || !f.casts.is_empty())
    }

    /// Whether local `l`, of type `ty`, is itself a word rather than a field to look through
    fn word_local(&self, l: u32, ty: Int) -> bool {
        self.stable.get(l as usize).copied().unwrap_or(false)
            && word_type(ty)
            && !self.defs.get(&l).is_some_and(is_field_shape)
    }

    /// `e` as a word: an unsigned integer that is fixed while the function runs
    fn word(&self, e: &Expr) -> Option<Word> {
        let ty = e.ty.int().filter(|&i| word_type(i))?;
        match &e.kind {
            ExprKind::Local(l) if self.stable.get(l.0 as usize).copied().unwrap_or(false) => {
                Some(Word {
                    expr: e.clone(),
                    key: (l.0, u64::MAX),
                    ty,
                })
            }
            ExprKind::Index(a, i) => match (&a.kind, &i.kind) {
                (ExprKind::Local(l), ExprKind::Int(k))
                    if self.stable.get(l.0 as usize).copied().unwrap_or(false)
                        && index_in_bounds(a, i) =>
                {
                    Some(Word {
                        expr: e.clone(),
                        key: (l.0, u64::try_from(*k).ok()?),
                        ty,
                    })
                }
                _ => None,
            },
            _ => None,
        }
    }
}

/// Whether `e` is a field's shape, `(x >> k) & m` or `x >> k`, so a local holding it is
/// looked through rather than taken as a word
fn is_field_shape(e: &Expr) -> bool {
    matches!(
        &e.kind,
        ExprKind::Binary(BinOp::BitAnd | BinOp::Shr, ..) | ExprKind::Cast(_)
    )
}

/// The unsigned types a word may have, whose masks and values fit a u64
fn word_type(i: Int) -> bool {
    !i.signed() && i.bits() <= 64
}

/// The literal shift `k` below the width of `ty`
fn shift_of(k: &Expr, ty: Int) -> Option<u32> {
    match k.kind {
        ExprKind::Int(v) if (0..i128::from(ty.bits())).contains(&v) => Some(v as u32),
        _ => None,
    }
}

/// The `n` low bits set
fn low_bits(n: u32) -> u128 {
    if n >= 128 {
        u128::MAX
    } else {
        (1u128 << n) - 1
    }
}

/// `f == c` (`eq`) or `f != c` for the literal `c`, as a test of `f`'s word; none when no field
/// value casts to `c`, where the comparison is constant and left as it is
fn literal_test(f: Field, c: &Expr, eq: bool) -> Option<Test> {
    let ExprKind::Int(mut v) = c.kind else {
        return None;
    };
    // undo each cast, outermost first: the value of the inner type that casts to `v`
    let mut outer = *f.casts.last().unwrap_or(&f.word.ty);
    if c.ty != Ty::Int(outer) {
        return None;
    }
    for &inner in f
        .casts
        .iter()
        .rev()
        .skip(1)
        .chain(std::iter::once(&f.word.ty))
    {
        let back = inner.wrap(v);
        if interp::cast(outer, Value::Int(inner, back)).ok()? != Value::Int(outer, v) {
            return None;
        }
        v = back;
        outer = inner;
    }
    let field = u128::try_from(v).ok()?;
    (field & !f.mask == 0).then_some(Test {
        subject: Subject::One(f.word),
        mask: f.mask << f.shift,
        value: field << f.shift,
        eq,
    })
}
