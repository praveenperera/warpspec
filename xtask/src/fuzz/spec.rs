//! Random TLA+ specs for `cargo xtask fuzz diff`, as a typed syntax tree that renders to a
//! module and a cfg and that the minimizer shrinks node by node
//!
//! FuzzTLA's generator draws from TLA+ at large; this one draws from what warpspec checks
//! and the newer features FuzzTLA reaches rarely or never: records and variant records,
//! sequences (`Append`, `Tail`, `Head`, `SubSeq`, `SelectSeq`, `\o`), functions and `EXCEPT`,
//! `CHOOSE`, bounded quantifiers, `LET`, `LOCAL` definitions, `div` and `%` on negative
//! values, nondeterministic `Init` and updates, action parameters, `CONSTRAINT` and
//! `ACTION_CONSTRAINT`. Every spec bounds its variables with a `TypeOK` invariant, from
//! which warpspec infers its encoding, and a `Bounds` constraint, which keeps the state space
//! finite for TLC as well
//!
//! The generator steers clear of evaluation errors (a zero divisor, an index outside a
//! sequence, a `CHOOSE` with no witness, a field of the other variant), since TLC reports
//! those as failures that warpspec reports as encoding stops, which are never compared

use std::collections::BTreeSet;
use std::fmt::Write as _;

/// A small deterministic generator (SplitMix64), so a seed names a spec on every platform
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A value in `0..n`, for `n > 0`
    pub fn below(&mut self, n: u64) -> u64 {
        self.next_u64() % n
    }

    /// A value in `lo..=hi`
    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo + 1) as u64) as i64
    }

    /// True `num` times in `den`
    pub fn chance(&mut self, num: u64, den: u64) -> bool {
        self.below(den) < num
    }

    pub fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len() as u64) as usize]
    }
}

/// The seed of the `index`th spec of a campaign seeded with `seed`
pub fn spec_seed(seed: u64, index: u64) -> u64 {
    Rng::new(seed ^ index.wrapping_mul(0xd1b5_4a32_d192_ed03)).next_u64()
}

/// The type of an expression
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Ty {
    Int,
    Bool,
    /// `[a : Int, b : BOOLEAN]`
    Rec,
    /// `[tag : {"A"}, n : Int] \cup [tag : {"B"}, ok : BOOLEAN]`
    Variant,
    /// A sequence of integers
    Seq,
    /// A function from `1..n` to integers
    Fun(u8),
}

/// What a variable holds; its integers lie in the variable's `lo..hi`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Int,
    Bool,
    Rec,
    Variant,
    Seq { max: u8 },
    Fun { n: u8 },
}

impl Kind {
    pub fn ty(self) -> Ty {
        match self {
            Kind::Int => Ty::Int,
            Kind::Bool => Ty::Bool,
            Kind::Rec => Ty::Rec,
            Kind::Variant => Ty::Variant,
            Kind::Seq { .. } => Ty::Seq,
            Kind::Fun { n } => Ty::Fun(n),
        }
    }

    fn prefix(self) -> &'static str {
        match self {
            Kind::Int => "i",
            Kind::Bool => "b",
            Kind::Rec => "r",
            Kind::Variant => "v",
            Kind::Seq { .. } => "s",
            Kind::Fun { .. } => "f",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Arith {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cmp {
    Lt,
    Le,
    Eq,
    Ne,
    Ge,
    Gt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Quant {
    Forall,
    Exists,
}

/// An expression; it renders fully parenthesized, so precedence never decides its meaning
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    Int(i64),
    Bool(bool),
    Str(&'static str),
    /// A variable by index, primed or not
    Var(usize, bool),
    /// A name bound by a quantifier, `CHOOSE`, a function literal, `LET`, an action's
    /// parameter or a definition's
    Bound(String),
    Arith(Arith, Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    Cmp(Cmp, Box<Expr>, Box<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    Not(Box<Expr>),
    Implies(Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Let(String, Box<Expr>, Box<Expr>),
    Quant(Quant, String, Box<Expr>, Box<Expr>),
    Choose(String, Box<Expr>, Box<Expr>),
    Range(Box<Expr>, Box<Expr>),
    BoolSet,
    SetLit(Vec<Expr>),
    In(Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
    Field(Box<Expr>, &'static str),
    RecLit(Vec<(&'static str, Expr)>),
    ExceptField(Box<Expr>, &'static str, Box<Expr>),
    ExceptIndex(Box<Expr>, Box<Expr>, Box<Expr>),
    Apply(Box<Expr>, Box<Expr>),
    FunLit(String, Box<Expr>, Box<Expr>),
    SeqLit(Vec<Expr>),
    Len(Box<Expr>),
    Append(Box<Expr>, Box<Expr>),
    Tail(Box<Expr>),
    Head(Box<Expr>),
    SubSeq(Box<Expr>, Box<Expr>, Box<Expr>),
    SelectSeq(Box<Expr>, String),
    Concat(Box<Expr>, Box<Expr>),
    Domain(Box<Expr>),
}

fn b(e: Expr) -> Box<Expr> {
    Box::new(e)
}

impl Expr {
    /// Its direct subexpressions, in a fixed order [`Expr::children_mut`] shares
    pub fn children(&self) -> Vec<&Expr> {
        use Expr::*;
        match self {
            Int(_) | Bool(_) | Str(_) | Var(..) | Bound(_) | BoolSet => vec![],
            Neg(a)
            | Not(a)
            | Field(a, _)
            | Len(a)
            | Tail(a)
            | Head(a)
            | SelectSeq(a, _)
            | Domain(a) => vec![a],
            Arith(_, a, c)
            | Cmp(_, a, c)
            | Implies(a, c)
            | Let(_, a, c)
            | Quant(_, _, a, c)
            | Choose(_, a, c)
            | Range(a, c)
            | In(a, c)
            | ExceptField(a, _, c)
            | Apply(a, c)
            | FunLit(_, a, c)
            | Append(a, c)
            | Concat(a, c) => vec![a, c],
            If(a, c, d) | ExceptIndex(a, c, d) | SubSeq(a, c, d) => vec![a, c, d],
            And(v) | Or(v) | SetLit(v) | Call(_, v) | SeqLit(v) => v.iter().collect(),
            RecLit(v) => v.iter().map(|(_, e)| e).collect(),
        }
    }

    pub fn children_mut(&mut self) -> Vec<&mut Expr> {
        use Expr::*;
        match self {
            Int(_) | Bool(_) | Str(_) | Var(..) | Bound(_) | BoolSet => vec![],
            Neg(a)
            | Not(a)
            | Field(a, _)
            | Len(a)
            | Tail(a)
            | Head(a)
            | SelectSeq(a, _)
            | Domain(a) => vec![a],
            Arith(_, a, c)
            | Cmp(_, a, c)
            | Implies(a, c)
            | Let(_, a, c)
            | Quant(_, _, a, c)
            | Choose(_, a, c)
            | Range(a, c)
            | In(a, c)
            | ExceptField(a, _, c)
            | Apply(a, c)
            | FunLit(_, a, c)
            | Append(a, c)
            | Concat(a, c) => vec![a, c],
            If(a, c, d) | ExceptIndex(a, c, d) | SubSeq(a, c, d) => vec![a, c, d],
            And(v) | Or(v) | SetLit(v) | Call(_, v) | SeqLit(v) => v.iter_mut().collect(),
            RecLit(v) => v.iter_mut().map(|(_, e)| e).collect(),
        }
    }

    /// The name child `i` sees bound, with its type, beyond what the expression itself sees
    pub fn binds(&self, i: usize, env: &Env) -> Option<(String, Ty)> {
        match self {
            Expr::Quant(_, n, set, _) | Expr::Choose(n, set, _) if i == 1 => {
                Some((n.clone(), set_elem(set, env)))
            }
            Expr::FunLit(n, _, _) if i == 1 => Some((n.clone(), Ty::Int)),
            Expr::Let(n, d, _) if i == 1 => Some((n.clone(), d.ty(env)?)),
            _ => None,
        }
    }

    /// Nodes in the tree
    pub fn size(&self) -> usize {
        let lit = match self {
            Expr::Int(n) => n.unsigned_abs() as usize,
            _ => 0,
        };
        1 + lit + self.children().iter().map(|c| c.size()).sum::<usize>()
    }

    /// Calls `f` on this node and every node under it
    pub fn walk(&self, f: &mut impl FnMut(&Expr)) {
        f(self);
        for c in self.children() {
            c.walk(f);
        }
    }

    pub fn walk_mut(&mut self, f: &mut impl FnMut(&mut Expr)) {
        f(self);
        for c in self.children_mut() {
            c.walk_mut(f);
        }
    }

    /// Whether it reads variable `v`, primed or not
    pub fn mentions_var(&self, v: usize) -> bool {
        let mut found = false;
        self.walk(&mut |e| found |= matches!(e, Expr::Var(i, _) if *i == v));
        found
    }

    fn mentions_any_var(&self, primed: bool) -> bool {
        let mut found = false;
        self.walk(&mut |e| found |= matches!(e, Expr::Var(_, p) if *p == primed));
        found
    }

    /// Whether it calls definition `name`, or passes it to `SelectSeq`
    pub fn mentions_def(&self, name: &str) -> bool {
        let mut found = false;
        self.walk(&mut |e| {
            found |= matches!(e, Expr::Call(n, _) | Expr::SelectSeq(_, n) if n == name)
        });
        found
    }

    /// The bound names it reads that it does not bind itself
    pub fn free_bound(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        self.collect_free(&mut Vec::new(), &mut out);
        out
    }

    fn collect_free(&self, scope: &mut Vec<String>, out: &mut BTreeSet<String>) {
        if let Expr::Bound(n) = self
            && !scope.contains(n)
        {
            out.insert(n.clone());
        }
        for (i, c) in self.children().into_iter().enumerate() {
            let bound = match self {
                Expr::Quant(_, n, ..)
                | Expr::Choose(n, ..)
                | Expr::FunLit(n, ..)
                | Expr::Let(n, ..)
                    if i == 1 =>
                {
                    Some(n.clone())
                }
                _ => None,
            };
            let pushed = bound.is_some();
            if let Some(n) = bound {
                scope.push(n);
            }
            c.collect_free(scope, out);
            if pushed {
                scope.pop();
            }
        }
    }

    /// Its type, where `env` knows every name it reads
    pub fn ty(&self, env: &Env) -> Option<Ty> {
        use Expr::*;
        Some(match self {
            Int(_) | Arith(..) | Neg(_) | Len(_) | Head(_) => Ty::Int,
            Bool(_) | Cmp(..) | And(_) | Or(_) | Not(_) | Implies(..) | Quant(..) | In(..) => {
                Ty::Bool
            }
            Str(_) | Range(..) | BoolSet | SetLit(_) | Domain(_) => return None,
            Var(i, _) => env.vars.get(*i)?.ty(),
            Bound(n) => env.bound.iter().rev().find(|(m, _)| m == n)?.1,
            If(_, a, _) => a.ty(env)?,
            Let(n, d, body) => {
                let t = d.ty(env)?;
                let mut inner = env.clone();
                inner.bound.push((n.clone(), t));
                body.ty(&inner)?
            }
            Choose(_, set, _) => set_elem(set, env),
            Call(n, _) => env.defs.iter().find(|(m, _)| m == n)?.1,
            Field(r, f) => match (r.ty(env)?, *f) {
                (Ty::Rec, "a") | (Ty::Variant, "n") => Ty::Int,
                (Ty::Rec, "b") | (Ty::Variant, "ok") => Ty::Bool,
                _ => return None,
            },
            RecLit(fields) => {
                if fields.iter().any(|(f, _)| *f == "tag") {
                    Ty::Variant
                } else {
                    Ty::Rec
                }
            }
            ExceptField(r, ..) | ExceptIndex(r, ..) => r.ty(env)?,
            Apply(f, _) => match f.ty(env)? {
                Ty::Fun(_) | Ty::Seq => Ty::Int,
                _ => return None,
            },
            FunLit(_, dom, _) => match dom.as_ref() {
                Range(lo, hi) => match (lo.as_ref(), hi.as_ref()) {
                    (Int(1), Int(n)) => Ty::Fun(u8::try_from(*n).ok()?),
                    _ => return None,
                },
                _ => return None,
            },
            SeqLit(_) | Append(..) | Tail(_) | SubSeq(..) | SelectSeq(..) | Concat(..) => Ty::Seq,
        })
    }

    /// Renders the expression as TLA+
    pub fn render(&self, vars: &[Var]) -> String {
        let mut out = String::new();
        self.render_into(vars, &mut out);
        out
    }

    fn render_into(&self, vars: &[Var], o: &mut String) {
        use Expr::*;
        let r = |e: &Expr| e.render(vars);
        let list = |v: &[Expr], sep: &str| v.iter().map(r).collect::<Vec<_>>().join(sep);
        let s = match self {
            Int(n) if *n < 0 => format!("(-{})", n.unsigned_abs()),
            Int(n) => n.to_string(),
            Bool(true) => "TRUE".into(),
            Bool(false) => "FALSE".into(),
            Str(s) => format!("\"{s}\""),
            Var(i, primed) => {
                let name = vars.get(*i).map_or("UNKNOWN_VAR", |v| v.name.as_str());
                if *primed {
                    format!("{name}'")
                } else {
                    name.to_string()
                }
            }
            Bound(n) => n.clone(),
            Arith(op, a, c) => {
                let op = match op {
                    self::Arith::Add => "+",
                    self::Arith::Sub => "-",
                    self::Arith::Mul => "*",
                    self::Arith::Div => "\\div",
                    self::Arith::Mod => "%",
                };
                format!("({} {op} {})", r(a), r(c))
            }
            Neg(a) => format!("(-{})", r(a)),
            Cmp(op, a, c) => {
                let op = match op {
                    self::Cmp::Lt => "<",
                    self::Cmp::Le => "<=",
                    self::Cmp::Eq => "=",
                    self::Cmp::Ne => "#",
                    self::Cmp::Ge => ">=",
                    self::Cmp::Gt => ">",
                };
                format!("({} {op} {})", r(a), r(c))
            }
            And(v) if v.is_empty() => "TRUE".into(),
            Or(v) if v.is_empty() => "FALSE".into(),
            And(v) => format!("({})", list(v, " /\\ ")),
            Or(v) => format!("({})", list(v, " \\/ ")),
            Not(a) => format!("(~{})", r(a)),
            Implies(a, c) => format!("({} => {})", r(a), r(c)),
            If(c, a, e) => format!("(IF {} THEN {} ELSE {})", r(c), r(a), r(e)),
            Let(n, d, body) => format!("(LET {n} == {} IN {})", r(d), r(body)),
            Quant(q, n, set, body) => {
                let q = if *q == self::Quant::Forall {
                    "\\A"
                } else {
                    "\\E"
                };
                format!("({q} {n} \\in {} : {})", r(set), r(body))
            }
            Choose(n, set, body) => format!("(CHOOSE {n} \\in {} : {})", r(set), r(body)),
            Range(a, c) => format!("({}..{})", r(a), r(c)),
            BoolSet => "BOOLEAN".into(),
            SetLit(v) => format!("{{{}}}", list(v, ", ")),
            In(a, set) => format!("({} \\in {})", r(a), r(set)),
            Call(n, args) if args.is_empty() => n.clone(),
            Call(n, args) => format!("{n}({})", list(args, ", ")),
            Field(rec, f) => format!("{}.{f}", r(rec)),
            RecLit(fields) => format!(
                "[{}]",
                fields
                    .iter()
                    .map(|(f, e)| format!("{f} |-> {}", r(e)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ExceptField(rec, f, v) => format!("[{} EXCEPT !.{f} = {}]", r(rec), r(v)),
            ExceptIndex(f, k, v) => format!("[{} EXCEPT ![{}] = {}]", r(f), r(k), r(v)),
            Apply(f, k) => format!("{}[{}]", r(f), r(k)),
            FunLit(n, dom, body) => format!("[{n} \\in {} |-> {}]", r(dom), r(body)),
            SeqLit(v) => format!("<<{}>>", list(v, ", ")),
            Len(a) => format!("Len({})", r(a)),
            Append(a, e) => format!("Append({}, {})", r(a), r(e)),
            Tail(a) => format!("Tail({})", r(a)),
            Head(a) => format!("Head({})", r(a)),
            SubSeq(a, m, n) => format!("SubSeq({}, {}, {})", r(a), r(m), r(n)),
            SelectSeq(a, op) => format!("SelectSeq({}, {op})", r(a)),
            Concat(a, c) => format!("({} \\o {})", r(a), r(c)),
            Domain(a) => format!("(DOMAIN {})", r(a)),
        };
        o.push_str(&s);
    }
}

/// The element type of a set expression
fn set_elem(set: &Expr, env: &Env) -> Ty {
    match set {
        Expr::BoolSet => Ty::Bool,
        Expr::SetLit(v) => v.first().and_then(|e| e.ty(env)).unwrap_or(Ty::Int),
        _ => Ty::Int,
    }
}

/// The names an expression may read: the variables, the definitions' result types and the
/// bound names in scope
#[derive(Clone, Debug, Default)]
pub struct Env {
    pub vars: Vec<Kind>,
    pub defs: Vec<(String, Ty)>,
    pub bound: Vec<(String, Ty)>,
}

/// A state variable
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Var {
    pub name: String,
    pub kind: Kind,
    /// The bounds of its integers, which `TypeOK` states
    pub lo: i64,
    pub hi: i64,
    pub init: Init,
}

impl Var {
    pub fn ty(&self) -> Ty {
        self.kind.ty()
    }

    /// The set its integers lie in, `lo..hi` widened by `slack` on each side
    fn domain(&self, slack: i64) -> String {
        let ints = format!("{}..{}", lit(self.lo - slack), lit(self.hi + slack));
        match self.kind {
            Kind::Int => ints,
            Kind::Bool => "BOOLEAN".into(),
            Kind::Rec => format!("[a : {ints}, b : BOOLEAN]"),
            Kind::Variant => {
                format!("([tag : {{\"A\"}}, n : {ints}] \\cup [tag : {{\"B\"}}, ok : BOOLEAN])")
            }
            Kind::Seq { .. } => format!("Seq({ints})"),
            Kind::Fun { n } => format!("[1..{n} -> {ints}]"),
        }
    }

    fn type_ok(&self, slack: i64) -> String {
        let mut s = format!("({} \\in {})", self.name, self.domain(slack));
        if let Kind::Seq { max } = self.kind {
            let _ = write!(s, " /\\ (Len({}) <= {max})", self.name);
        }
        s
    }
}

fn lit(n: i64) -> String {
    Expr::Int(n).render(&[])
}

/// A variable's initial value: one value, or any element of a set
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Init {
    Eq(Expr),
    In(Expr),
}

impl Init {
    fn expr(&self) -> &Expr {
        match self {
            Init::Eq(e) | Init::In(e) => e,
        }
    }

    fn expr_mut(&mut self) -> &mut Expr {
        match self {
            Init::Eq(e) | Init::In(e) => e,
        }
    }
}

/// A variable's next value in an action
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Update {
    Unchanged,
    Eq(Expr),
    In(Expr),
}

/// A user definition: `[LOCAL] Name(params) == body`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Def {
    pub name: String,
    pub local: bool,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub body: Expr,
}

/// One disjunct of Next, optionally under `\E p \in lo..hi`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action {
    pub name: String,
    pub param: Option<(String, i64, i64)>,
    pub guards: Vec<Expr>,
    /// One entry per variable
    pub updates: Vec<Update>,
}

/// A generated spec: one module and its cfg
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub vars: Vec<Var>,
    pub defs: Vec<Def>,
    pub actions: Vec<Action>,
    pub invariants: Vec<Expr>,
    /// Whether the cfg checks `TypeOK`
    pub type_ok: bool,
    /// How far `TypeOK` widens each variable's `lo..hi`. A wide `TypeOK` leaves warpspec an
    /// encoding with room for the values an action computes past `Bounds`, which TLC checks
    /// the invariants on before the constraint prunes them; a tight one (0) makes `TypeOK`
    /// itself fail there
    pub type_slack: i64,
    /// Whether the cfg's `CONSTRAINT Bounds` keeps every variable inside its `lo..hi`
    pub bounds: bool,
    pub constraints: Vec<Expr>,
    pub action_constraints: Vec<Expr>,
    pub check_deadlock: bool,
}

/// The module name every generated spec uses
pub const MODULE: &str = "Fuzz";

impl Spec {
    pub fn env(&self) -> Env {
        Env {
            vars: self.vars.iter().map(|v| v.kind).collect(),
            defs: self.defs.iter().map(|d| (d.name.clone(), d.ret)).collect(),
            bound: vec![],
        }
    }

    /// The module text
    pub fn module(&self) -> String {
        let vars = &self.vars;
        let r = |e: &Expr| e.render(vars);
        let mut o = String::new();
        let _ = writeln!(o, "---- MODULE {MODULE} ----");
        o.push_str("EXTENDS Integers, Sequences, FiniteSets, TLC\n");
        let names: Vec<&str> = vars.iter().map(|v| v.name.as_str()).collect();
        let _ = writeln!(o, "VARIABLES {}", names.join(", "));
        let _ = writeln!(o, "vars == <<{}>>", names.join(", "));
        for d in &self.defs {
            let local = if d.local { "LOCAL " } else { "" };
            let params = if d.params.is_empty() {
                String::new()
            } else {
                let p: Vec<&str> = d.params.iter().map(|(n, _)| n.as_str()).collect();
                format!("({})", p.join(", "))
            };
            let _ = writeln!(o, "{local}{}{params} == {}", d.name, r(&d.body));
        }
        let conj = |parts: Vec<String>| {
            if parts.is_empty() {
                "TRUE".to_string()
            } else {
                parts.join(" /\\ ")
            }
        };
        let _ = writeln!(
            o,
            "TypeOK == {}",
            conj(vars.iter().map(|v| v.type_ok(self.type_slack)).collect())
        );
        if self.bounds {
            let _ = writeln!(
                o,
                "Bounds == {}",
                conj(vars.iter().map(|v| v.type_ok(0)).collect())
            );
        }
        let init = vars.iter().map(|v| match &v.init {
            Init::Eq(e) => format!("({} = {})", v.name, r(e)),
            Init::In(e) => format!("({} \\in {})", v.name, r(e)),
        });
        let _ = writeln!(o, "Init == {}", conj(init.collect()));
        for a in &self.actions {
            let head = match &a.param {
                Some((p, ..)) => format!("{}({p})", a.name),
                None => a.name.clone(),
            };
            let mut parts: Vec<String> = a.guards.iter().map(r).collect();
            let mut unchanged = Vec::new();
            for (v, u) in vars.iter().zip(&a.updates) {
                match u {
                    Update::Unchanged => unchanged.push(v.name.as_str()),
                    Update::Eq(e) => parts.push(format!("({}' = {})", v.name, r(e))),
                    Update::In(e) => parts.push(format!("({}' \\in {})", v.name, r(e))),
                }
            }
            if !unchanged.is_empty() {
                parts.push(format!("UNCHANGED <<{}>>", unchanged.join(", ")));
            }
            let _ = writeln!(o, "{head} == {}", conj(parts));
        }
        let next: Vec<String> = self
            .actions
            .iter()
            .map(|a| match &a.param {
                Some((p, lo, hi)) => {
                    format!(
                        "(\\E {p} \\in {}..{} : {}({p}))",
                        lit(*lo),
                        lit(*hi),
                        a.name
                    )
                }
                None => a.name.clone(),
            })
            .collect();
        let next = if next.is_empty() {
            "FALSE".to_string()
        } else {
            next.join(" \\/ ")
        };
        let _ = writeln!(o, "Next == {next}");
        o.push_str("Spec == Init /\\ [][Next]_vars\n");
        for (i, e) in self.invariants.iter().enumerate() {
            let _ = writeln!(o, "Inv{} == {}", i + 1, r(e));
        }
        for (i, e) in self.constraints.iter().enumerate() {
            let _ = writeln!(o, "Con{} == {}", i + 1, r(e));
        }
        for (i, e) in self.action_constraints.iter().enumerate() {
            let _ = writeln!(o, "ACon{} == {}", i + 1, r(e));
        }
        o.push_str("====\n");
        o
    }

    /// The cfg text
    pub fn cfg(&self) -> String {
        let mut o = String::from("SPECIFICATION Spec\n");
        if self.type_ok {
            o.push_str("INVARIANT TypeOK\n");
        }
        for i in 0..self.invariants.len() {
            let _ = writeln!(o, "INVARIANT Inv{}", i + 1);
        }
        if self.bounds {
            o.push_str("CONSTRAINT Bounds\n");
        }
        for i in 0..self.constraints.len() {
            let _ = writeln!(o, "CONSTRAINT Con{}", i + 1);
        }
        for i in 0..self.action_constraints.len() {
            let _ = writeln!(o, "ACTION_CONSTRAINT ACon{}", i + 1);
        }
        let _ = writeln!(
            o,
            "CHECK_DEADLOCK {}",
            if self.check_deadlock { "TRUE" } else { "FALSE" }
        );
        o
    }

    /// The features the spec exercises, for the campaign's coverage counts
    pub fn features(&self) -> BTreeSet<&'static str> {
        let mut f = BTreeSet::new();
        for v in &self.vars {
            f.insert(match v.kind {
                Kind::Int => "int_var",
                Kind::Bool => "bool_var",
                Kind::Rec => "record",
                Kind::Variant => "variant_record",
                Kind::Seq { .. } => "sequence",
                Kind::Fun { .. } => "function",
            });
            if matches!(v.init, Init::In(_)) {
                f.insert("nondet_init");
            }
            if v.lo < 0 {
                f.insert("negative_range");
            }
        }
        if self.defs.iter().any(|d| d.local) {
            f.insert("local_def");
        }
        if !self.constraints.is_empty() {
            f.insert("constraint");
        }
        if !self.action_constraints.is_empty() {
            f.insert("action_constraint");
        }
        if self.check_deadlock {
            f.insert("check_deadlock");
        }
        if self.type_ok && self.type_slack == 0 {
            f.insert("tight_type_ok");
        }
        for a in &self.actions {
            if a.param.is_some() {
                f.insert("action_param");
            }
            if a.updates.iter().any(|u| matches!(u, Update::In(_))) {
                f.insert("nondet_update");
            }
        }
        self.for_each_expr(|e| {
            e.walk(&mut |e| {
                let name = match e {
                    Expr::Arith(Arith::Div, ..) => "div",
                    Expr::Arith(Arith::Mod, ..) => "mod",
                    Expr::Int(n) if *n < 0 => "negative_literal",
                    Expr::Choose(..) => "choose",
                    Expr::Quant(Quant::Forall, ..) => "forall",
                    Expr::Quant(Quant::Exists, ..) => "exists",
                    Expr::Let(..) => "let",
                    Expr::Append(..) => "append",
                    Expr::Tail(..) => "tail",
                    Expr::Head(..) => "head",
                    Expr::SubSeq(..) => "subseq",
                    Expr::SelectSeq(..) => "selectseq",
                    Expr::Concat(..) => "concat",
                    Expr::ExceptField(..) | Expr::ExceptIndex(..) => "except",
                    Expr::FunLit(..) => "function_literal",
                    Expr::Domain(..) => "domain",
                    _ => return,
                };
                f.insert(name);
            })
        });
        f
    }

    fn for_each_expr(&self, mut f: impl FnMut(&Expr)) {
        for k in self.sites() {
            f(self.site(k));
        }
    }

    /// Every place an expression sits
    pub fn sites(&self) -> Vec<Site> {
        let mut out = Vec::new();
        out.extend((0..self.vars.len()).map(Site::Init));
        out.extend((0..self.defs.len()).map(Site::Def));
        for (a, act) in self.actions.iter().enumerate() {
            out.extend((0..act.guards.len()).map(|g| Site::Guard(a, g)));
            for (v, u) in act.updates.iter().enumerate() {
                if !matches!(u, Update::Unchanged) {
                    out.push(Site::Update(a, v));
                }
            }
        }
        out.extend((0..self.invariants.len()).map(Site::Inv));
        out.extend((0..self.constraints.len()).map(Site::Con));
        out.extend((0..self.action_constraints.len()).map(Site::ACon));
        out
    }

    pub fn site(&self, k: Site) -> &Expr {
        match k {
            Site::Init(v) => self.vars[v].init.expr(),
            Site::Def(d) => &self.defs[d].body,
            Site::Guard(a, g) => &self.actions[a].guards[g],
            Site::Update(a, v) => match &self.actions[a].updates[v] {
                Update::Eq(e) | Update::In(e) => e,
                Update::Unchanged => unreachable!("sites() lists no unchanged update"),
            },
            Site::Inv(i) => &self.invariants[i],
            Site::Con(i) => &self.constraints[i],
            Site::ACon(i) => &self.action_constraints[i],
        }
    }

    pub fn site_mut(&mut self, k: Site) -> &mut Expr {
        match k {
            Site::Init(v) => self.vars[v].init.expr_mut(),
            Site::Def(d) => &mut self.defs[d].body,
            Site::Guard(a, g) => &mut self.actions[a].guards[g],
            Site::Update(a, v) => match &mut self.actions[a].updates[v] {
                Update::Eq(e) | Update::In(e) => e,
                Update::Unchanged => unreachable!("sites() lists no unchanged update"),
            },
            Site::Inv(i) => &mut self.invariants[i],
            Site::Con(i) => &mut self.constraints[i],
            Site::ACon(i) => &mut self.action_constraints[i],
        }
    }

    /// The names a site sees: the action's parameter or the definition's
    pub fn site_env(&self, k: Site) -> Env {
        let mut env = self.env();
        match k {
            Site::Def(d) => {
                env.defs.truncate(d);
                env.bound.extend(self.defs[d].params.iter().cloned());
            }
            Site::Guard(a, _) | Site::Update(a, _) => {
                if let Some((p, ..)) = &self.actions[a].param {
                    env.bound.push((p.clone(), Ty::Int));
                }
            }
            _ => {}
        }
        env
    }

    /// Whether anything but variable `v`'s own initial value and updates reads it
    pub fn var_is_read(&self, v: usize) -> bool {
        self.sites().into_iter().any(|k| {
            let own = matches!(k, Site::Init(i) | Site::Update(_, i) if i == v);
            !own && self.site(k).mentions_var(v)
        })
    }

    /// Removes variable `v`, which nothing else reads, renumbering the later ones
    pub fn remove_var(&mut self, v: usize) {
        self.vars.remove(v);
        for a in &mut self.actions {
            a.updates.remove(v);
        }
        for k in self.sites() {
            self.site_mut(k).walk_mut(&mut |e| {
                if let Expr::Var(i, _) = e
                    && *i > v
                {
                    *i -= 1;
                }
            });
        }
    }

    /// A size the minimizer drives down: nodes, literal magnitudes, range widths and parts
    pub fn size(&self) -> usize {
        let mut n = 0;
        self.for_each_expr(|e| n += e.size());
        n += self.vars.len() * 4;
        n += self
            .vars
            .iter()
            .map(|v| (v.hi - v.lo) as usize + v.lo.unsigned_abs() as usize)
            .sum::<usize>();
        n += self.actions.len() * 3 + self.defs.len() * 2;
        n += self
            .actions
            .iter()
            .filter_map(|a| a.param.as_ref())
            .map(|(_, lo, hi)| 1 + (hi - lo) as usize)
            .sum::<usize>();
        n += usize::from(self.type_ok) + usize::from(self.bounds);
        n += self.type_slack as usize;
        n += usize::from(self.check_deadlock);
        // a lower cap is a smaller spec, or the minimizer's size filter drops that shrink
        n += self
            .vars
            .iter()
            .map(|v| match v.kind {
                Kind::Seq { max } => max as usize,
                _ => 0,
            })
            .sum::<usize>();
        n
    }
}

/// Where an expression sits in a [`Spec`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    Init(usize),
    Def(usize),
    Guard(usize, usize),
    Update(usize, usize),
    Inv(usize),
    Con(usize),
    ACon(usize),
}

/// The plainest value of a type, with integers inside `lo..hi`
pub fn default_value(ty: Ty, lo: i64, hi: i64) -> Expr {
    let int = Expr::Int(0.clamp(lo, hi));
    match ty {
        Ty::Int => int,
        Ty::Bool => Expr::Bool(false),
        Ty::Rec => Expr::RecLit(vec![("a", int), ("b", Expr::Bool(false))]),
        Ty::Variant => Expr::RecLit(vec![("tag", Expr::Str("B")), ("ok", Expr::Bool(false))]),
        Ty::Seq => Expr::SeqLit(vec![]),
        Ty::Fun(n) => Expr::FunLit(
            "k".into(),
            b(Expr::Range(b(Expr::Int(1)), b(Expr::Int(n.into())))),
            b(int),
        ),
    }
}

/// Generates the spec a seed names
pub fn generate(seed: u64) -> Spec {
    Gen::new(seed).spec()
}

struct Gen {
    rng: Rng,
    vars: Vec<Var>,
    defs: Vec<Def>,
    bound: Vec<(String, Ty)>,
    fresh: u32,
    /// Whether primed variables may appear (an ACTION_CONSTRAINT)
    primed: bool,
}

impl Gen {
    fn new(seed: u64) -> Self {
        Self {
            rng: Rng::new(seed),
            vars: vec![],
            defs: vec![],
            bound: vec![],
            fresh: 0,
            primed: false,
        }
    }

    fn spec(mut self) -> Spec {
        let nvars = self.rng.range(1, 3) as usize;
        // one cap for every sequence, which guarded appends and concatenations respect
        let seq_max = self.rng.range(1, 2) as u8;
        for i in 0..nvars {
            let kind = match self.rng.below(9) {
                0 | 1 => Kind::Int,
                2 => Kind::Bool,
                3 => Kind::Rec,
                4 => Kind::Variant,
                5 | 6 => Kind::Seq { max: seq_max },
                _ => Kind::Fun {
                    n: self.rng.range(1, 2) as u8,
                },
            };
            let lo = self.rng.range(-3, 0);
            let width = if matches!(kind, Kind::Int) { 5 } else { 3 };
            let hi = lo + self.rng.range(1, width);
            self.vars.push(Var {
                name: format!("{}{}", kind.prefix(), i + 1),
                kind,
                lo,
                hi,
                init: Init::Eq(Expr::Bool(false)),
            });
        }
        for i in 0..nvars {
            let (kind, lo, hi) = (self.vars[i].kind, self.vars[i].lo, self.vars[i].hi);
            let init = match kind {
                Kind::Int if self.rng.chance(1, 3) => {
                    let a = self.rng.range(lo, hi);
                    let c = self.rng.range(a, hi);
                    Init::In(Expr::Range(b(Expr::Int(a)), b(Expr::Int(c))))
                }
                Kind::Bool if self.rng.chance(1, 3) => Init::In(Expr::BoolSet),
                _ => Init::Eq(self.value(kind.ty(), lo, hi)),
            };
            self.vars[i].init = init;
        }

        // definitions first, so later expressions can call them
        for _ in 0..self.rng.below(3) {
            let local = self.rng.chance(2, 3);
            let (ret, param_ty) = match self.rng.below(3) {
                0 => (Ty::Bool, Ty::Int),
                _ => (Ty::Int, Ty::Int),
            };
            let param = format!("a{}", self.defs.len() + 1);
            self.bound.push((param.clone(), param_ty));
            let body = self.expr(ret, 2);
            self.bound.pop();
            // a SelectSeq in the body may have defined its test first
            self.defs.push(Def {
                name: format!("D{}", self.defs.len() + 1),
                local,
                params: vec![(param, param_ty)],
                ret,
                body,
            });
        }

        let nactions = self.rng.range(1, 3) as usize;
        let mut actions = Vec::new();
        for a in 0..nactions {
            let param = self
                .rng
                .chance(1, 3)
                .then(|| ("p".to_string(), self.rng.range(-1, 0), self.rng.range(0, 2)));
            if let Some((p, ..)) = &param {
                self.bound.push((p.clone(), Ty::Int));
            }
            let guards = (0..self.rng.below(3))
                .map(|_| self.expr(Ty::Bool, 2))
                .collect();
            let mut updates = Vec::new();
            for v in 0..nvars {
                let kind = self.vars[v].kind;
                let u = if self.rng.chance(1, 3) {
                    Update::Unchanged
                } else if kind == Kind::Int && self.rng.chance(1, 4) {
                    let e = self.expr(Ty::Int, 1);
                    Update::In(Expr::Range(
                        b(e.clone()),
                        b(Expr::Arith(Arith::Add, b(e), b(Expr::Int(1)))),
                    ))
                } else if kind == Kind::Bool && self.rng.chance(1, 4) {
                    Update::In(Expr::BoolSet)
                } else {
                    Update::Eq(self.expr(kind.ty(), 2))
                };
                updates.push(u);
            }
            if param.is_some() {
                self.bound.pop();
            }
            actions.push(Action {
                name: format!("A{}", a + 1),
                param,
                guards,
                updates,
            });
        }

        let mut invariants = Vec::new();
        for _ in 0..self.rng.range(0, 2) {
            let e = self.expr(Ty::Bool, 2);
            invariants.push(self.state_level(e, false));
        }
        let constraints = if self.rng.chance(1, 5) {
            let e = self.expr(Ty::Bool, 2);
            vec![self.state_level(e, false)]
        } else {
            vec![]
        };
        let action_constraints = if self.rng.chance(1, 4) {
            self.primed = true;
            let e = self.expr(Ty::Bool, 2);
            self.primed = false;
            vec![self.state_level(e, true)]
        } else {
            vec![]
        };
        Spec {
            vars: self.vars,
            defs: self.defs,
            actions,
            invariants,
            type_ok: true,
            type_slack: if self.rng.chance(7, 10) { 12 } else { 0 },
            bounds: true,
            constraints,
            action_constraints,
            check_deadlock: self.rng.chance(1, 4),
        }
    }

    /// `e` made to read a variable (a primed one when `primed`), so TLC treats it as a
    /// state or action predicate rather than a constant it rejects when FALSE
    fn state_level(&mut self, e: Expr, primed: bool) -> Expr {
        if e.mentions_any_var(primed) {
            return e;
        }
        let v = self.rng.below(self.vars.len() as u64) as usize;
        let x = Expr::Var(v, primed);
        Expr::And(vec![Expr::Cmp(Cmp::Eq, b(x.clone()), b(x)), e])
    }

    fn fresh(&mut self) -> String {
        self.fresh += 1;
        format!("q{}", self.fresh)
    }

    fn lit(&mut self) -> Expr {
        Expr::Int(self.rng.range(-4, 4))
    }

    /// A constant value of `ty`, its integers inside `lo..hi`
    fn value(&mut self, ty: Ty, lo: i64, hi: i64) -> Expr {
        let int = |g: &mut Self| Expr::Int(g.rng.range(lo, hi));
        match ty {
            Ty::Int => int(self),
            Ty::Bool => Expr::Bool(self.rng.chance(1, 2)),
            Ty::Rec => Expr::RecLit(vec![
                ("a", int(self)),
                ("b", Expr::Bool(self.rng.chance(1, 2))),
            ]),
            Ty::Variant => {
                if self.rng.chance(1, 2) {
                    Expr::RecLit(vec![("tag", Expr::Str("A")), ("n", int(self))])
                } else {
                    Expr::RecLit(vec![
                        ("tag", Expr::Str("B")),
                        ("ok", Expr::Bool(self.rng.chance(1, 2))),
                    ])
                }
            }
            Ty::Seq => Expr::SeqLit((0..self.rng.below(2)).map(|_| int(self)).collect()),
            Ty::Fun(n) => {
                if self.rng.chance(1, 2) {
                    let k = self.fresh();
                    Expr::FunLit(
                        k,
                        b(Expr::Range(b(Expr::Int(1)), b(Expr::Int(n.into())))),
                        b(int(self)),
                    )
                } else {
                    // a function over 1..n is the sequence of its values
                    let mut v = Expr::FunLit(
                        "k".into(),
                        b(Expr::Range(b(Expr::Int(1)), b(Expr::Int(n.into())))),
                        b(int(self)),
                    );
                    for i in 1..=n {
                        if self.rng.chance(1, 2) {
                            v = Expr::ExceptIndex(b(v), b(Expr::Int(i.into())), b(int(self)));
                        }
                    }
                    v
                }
            }
        }
    }

    fn vars_of(&self, ty: Ty) -> Vec<usize> {
        (0..self.vars.len())
            .filter(|&i| self.vars[i].ty() == ty)
            .collect()
    }

    fn var(&mut self, ty: Ty) -> Option<Expr> {
        let vs = self.vars_of(ty);
        if vs.is_empty() {
            return None;
        }
        let v = *self.rng.pick(&vs);
        let primed = self.primed && self.rng.chance(1, 2);
        Some(Expr::Var(v, primed))
    }

    fn bound_of(&mut self, ty: Ty) -> Option<Expr> {
        let names: Vec<String> = self
            .bound
            .iter()
            .filter(|(_, t)| *t == ty)
            .map(|(n, _)| n.clone())
            .collect();
        (!names.is_empty()).then(|| Expr::Bound(self.rng.pick(&names).clone()))
    }

    fn defs_of(&self, ret: Ty) -> Vec<usize> {
        (0..self.defs.len())
            .filter(|&i| self.defs[i].ret == ret)
            .collect()
    }

    fn expr(&mut self, ty: Ty, depth: u32) -> Expr {
        match ty {
            Ty::Int => self.int(depth),
            Ty::Bool => self.boolean(depth),
            Ty::Rec => self.record(depth),
            Ty::Variant => self.variant(depth),
            Ty::Seq => self.seq(depth),
            Ty::Fun(n) => self.fun(n, depth),
        }
    }

    /// A seq-typed source: a variable when there is one, else a literal
    fn seq_source(&mut self) -> Expr {
        self.var(Ty::Seq)
            .unwrap_or_else(|| Expr::SeqLit(vec![Expr::Int(self.rng.range(-2, 2))]))
    }

    /// Picks the domain size of a function-typed variable, if one exists
    fn fun_var_domain(&mut self) -> Option<u8> {
        let domains: Vec<u8> = self
            .vars
            .iter()
            .filter_map(|v| match v.ty() {
                Ty::Fun(n) => Some(n),
                _ => None,
            })
            .collect();
        (!domains.is_empty()).then(|| *self.rng.pick(&domains))
    }

    fn int_leaf(&mut self) -> Expr {
        for _ in 0..4 {
            let e = match self.rng.below(9) {
                0 | 1 => Some(self.lit()),
                2 | 3 => self.var(Ty::Int),
                4 => self.bound_of(Ty::Int),
                5 => self.var(Ty::Rec).map(|r| Expr::Field(b(r), "a")),
                6 => self.var(Ty::Variant).map(|v| {
                    let tag = Expr::Cmp(
                        Cmp::Eq,
                        b(Expr::Field(b(v.clone()), "tag")),
                        b(Expr::Str("A")),
                    );
                    Expr::If(b(tag), b(Expr::Field(b(v), "n")), b(self.lit()))
                }),
                7 => self.fun_var_domain().and_then(|n| {
                    let k = Expr::Int(self.rng.range(1, n.into()));
                    self.var(Ty::Fun(n)).map(|f| Expr::Apply(b(f), b(k)))
                }),
                _ => self.var(Ty::Seq).map(|s| Expr::Len(b(s))),
            };
            if let Some(e) = e {
                return e;
            }
        }
        self.lit()
    }

    fn int(&mut self, depth: u32) -> Expr {
        if depth == 0 || self.rng.chance(1, 3) {
            return self.int_leaf();
        }
        let d = depth - 1;
        match self.rng.below(12) {
            0 => Expr::Arith(Arith::Add, b(self.int(d)), b(self.int(d))),
            1 => Expr::Arith(Arith::Sub, b(self.int(d)), b(self.int(d))),
            2 => Expr::Arith(Arith::Mul, b(self.int(d)), b(self.lit())),
            3 => {
                // a nonzero divisor of either sign: TLC's \div floors toward -infinity
                let mut k = self.rng.range(-3, 3);
                if k == 0 {
                    k = 2;
                }
                Expr::Arith(Arith::Div, b(self.int(d)), b(Expr::Int(k)))
            }
            4 => {
                // TLC's % needs a positive divisor and gives a result in 0..k-1
                let k = self.rng.range(1, 4);
                Expr::Arith(Arith::Mod, b(self.int(d)), b(Expr::Int(k)))
            }
            5 => Expr::Neg(b(self.int(d))),
            6 => Expr::If(b(self.boolean(d)), b(self.int(d)), b(self.int(d))),
            7 => {
                // CHOOSE with a witness: hi always satisfies the predicate
                let lo = self.rng.range(-3, 0);
                let hi = lo + self.rng.range(0, 4);
                let q = self.fresh();
                self.bound.push((q.clone(), Ty::Int));
                let p = self.boolean(d);
                self.bound.pop();
                let body = Expr::Or(vec![
                    p,
                    Expr::Cmp(Cmp::Eq, b(Expr::Bound(q.clone())), b(Expr::Int(hi))),
                ]);
                Expr::Choose(q, b(range(lo, hi)), b(body))
            }
            8 => {
                let defs = self.defs_of(Ty::Int);
                if defs.is_empty() {
                    return self.int_leaf();
                }
                let name = self.defs[*self.rng.pick(&defs)].name.clone();
                Expr::Call(name, vec![self.int(d)])
            }
            9 => {
                let q = self.fresh();
                let def = self.int(d);
                self.bound.push((q.clone(), Ty::Int));
                let body = self.int(d);
                self.bound.pop();
                Expr::Let(q, b(def), b(body))
            }
            10 => {
                let s = self.seq_source();
                let fallback = self.lit();
                Expr::If(
                    b(Expr::Cmp(Cmp::Eq, b(s.clone()), b(Expr::SeqLit(vec![])))),
                    b(fallback),
                    b(Expr::Head(b(s))),
                )
            }
            _ => {
                // an index into a sequence, guarded
                let s = self.seq_source();
                let k = self.rng.range(1, 2);
                let fallback = self.lit();
                Expr::If(
                    b(Expr::Cmp(
                        Cmp::Ge,
                        b(Expr::Len(b(s.clone()))),
                        b(Expr::Int(k)),
                    )),
                    b(Expr::Apply(b(s), b(Expr::Int(k)))),
                    b(fallback),
                )
            }
        }
    }

    fn boolean(&mut self, depth: u32) -> Expr {
        let cmp = |g: &mut Self, d: u32| {
            let op = *g
                .rng
                .pick(&[Cmp::Lt, Cmp::Le, Cmp::Eq, Cmp::Ne, Cmp::Ge, Cmp::Gt]);
            Expr::Cmp(op, b(g.int(d)), b(g.int(d)))
        };
        if depth == 0 || self.rng.chance(1, 4) {
            return match self.rng.below(5) {
                0 => self.var(Ty::Bool).unwrap_or_else(|| cmp(self, 0)),
                1 => self
                    .var(Ty::Rec)
                    .map(|r| Expr::Field(b(r), "b"))
                    .unwrap_or_else(|| cmp(self, 0)),
                2 => self.bound_of(Ty::Bool).unwrap_or_else(|| cmp(self, 0)),
                _ => cmp(self, 0),
            };
        }
        let d = depth - 1;
        match self.rng.below(13) {
            0 | 1 => cmp(self, d),
            2 => Expr::And(vec![self.boolean(d), self.boolean(d)]),
            3 => Expr::Or(vec![self.boolean(d), self.boolean(d)]),
            4 => Expr::Not(b(self.boolean(d))),
            5 => Expr::Implies(b(self.boolean(d)), b(self.boolean(d))),
            6 | 7 => {
                let q = self.fresh();
                let kind = if self.rng.chance(1, 2) {
                    Quant::Forall
                } else {
                    Quant::Exists
                };
                let set = match self.rng.below(3) {
                    0 => self.var(Ty::Seq).map(|s| Expr::Domain(b(s))),
                    1 => self
                        .fun_var_domain()
                        .and_then(|n| self.var(Ty::Fun(n)).map(|f| Expr::Domain(b(f)))),
                    _ => None,
                };
                let set = set.unwrap_or_else(|| {
                    let lo = self.rng.range(-3, 1);
                    range(lo, lo + self.rng.range(0, 3))
                });
                // a domain's element indexes the sequence or function it came from
                let indexed = match &set {
                    Expr::Domain(s) => Some((**s).clone()),
                    _ => None,
                };
                self.bound.push((q.clone(), Ty::Int));
                let body = match indexed {
                    Some(s) if self.rng.chance(2, 3) => {
                        let op = *self.rng.pick(&[Cmp::Lt, Cmp::Le, Cmp::Ne, Cmp::Ge]);
                        Expr::Cmp(
                            op,
                            b(Expr::Apply(b(s), b(Expr::Bound(q.clone())))),
                            b(self.int(d)),
                        )
                    }
                    _ => self.boolean(d),
                };
                self.bound.pop();
                Expr::Quant(kind, q, b(set), b(body))
            }
            8 => {
                let lo = self.rng.range(-3, 1);
                let hi = lo + self.rng.range(0, 3);
                Expr::In(b(self.int(d)), b(range(lo, hi)))
            }
            9 => {
                let defs = self.defs_of(Ty::Bool);
                if defs.is_empty() {
                    return cmp(self, d);
                }
                let name = self.defs[*self.rng.pick(&defs)].name.clone();
                Expr::Call(name, vec![self.int(d)])
            }
            10 => match self.var(Ty::Variant) {
                Some(v) => Expr::Cmp(
                    Cmp::Eq,
                    b(Expr::Field(b(v), "tag")),
                    b(Expr::Str(if self.rng.chance(1, 2) { "A" } else { "B" })),
                ),
                None => cmp(self, d),
            },
            _ => {
                // equality of a composite value, against a literal or another expression
                let tys: Vec<Ty> = self
                    .vars
                    .iter()
                    .map(|v| v.ty())
                    .filter(|t| !matches!(t, Ty::Int | Ty::Bool))
                    .collect();
                if tys.is_empty() {
                    return cmp(self, d);
                }
                let t = *self.rng.pick(&tys);
                let op = if self.rng.chance(1, 2) {
                    Cmp::Eq
                } else {
                    Cmp::Ne
                };
                Expr::Cmp(op, b(self.expr(t, d)), b(self.expr(t, d)))
            }
        }
    }

    fn record(&mut self, depth: u32) -> Expr {
        let leaf = |g: &mut Self| match g.var(Ty::Rec) {
            Some(v) => v,
            None => g.value(Ty::Rec, -2, 2),
        };
        if depth == 0 || self.rng.chance(1, 4) {
            return leaf(self);
        }
        let d = depth - 1;
        match self.rng.below(4) {
            0 => Expr::RecLit(vec![("a", self.int(d)), ("b", self.boolean(d))]),
            1 => Expr::ExceptField(b(leaf(self)), "a", b(self.int(d))),
            2 => Expr::ExceptField(b(leaf(self)), "b", b(self.boolean(d))),
            _ => Expr::If(b(self.boolean(d)), b(self.record(d)), b(self.record(d))),
        }
    }

    fn variant(&mut self, depth: u32) -> Expr {
        let leaf = |g: &mut Self| match g.var(Ty::Variant) {
            Some(v) => v,
            None => g.value(Ty::Variant, -2, 2),
        };
        if depth == 0 || self.rng.chance(1, 4) {
            return leaf(self);
        }
        let d = depth - 1;
        match self.rng.below(4) {
            0 => Expr::RecLit(vec![("tag", Expr::Str("A")), ("n", self.int(d))]),
            1 => Expr::RecLit(vec![("tag", Expr::Str("B")), ("ok", self.boolean(d))]),
            2 => {
                // only an A variant has n
                let v = leaf(self);
                let tag = Expr::Cmp(
                    Cmp::Eq,
                    b(Expr::Field(b(v.clone()), "tag")),
                    b(Expr::Str("A")),
                );
                Expr::If(
                    b(tag),
                    b(Expr::ExceptField(b(v.clone()), "n", b(self.int(d)))),
                    b(v),
                )
            }
            _ => Expr::If(b(self.boolean(d)), b(self.variant(d)), b(self.variant(d))),
        }
    }

    /// The longest sequence any sequence variable may hold
    fn seq_cap(&self) -> i64 {
        self.vars
            .iter()
            .filter_map(|v| match v.kind {
                Kind::Seq { max } => Some(i64::from(max)),
                _ => None,
            })
            .max()
            .unwrap_or(2)
    }

    fn seq(&mut self, depth: u32) -> Expr {
        if depth == 0 || self.rng.chance(1, 4) {
            return match self.var(Ty::Seq) {
                Some(s) if self.rng.chance(3, 4) => s,
                _ => {
                    let n = self.rng.below(3);
                    Expr::SeqLit((0..n).map(|_| self.int(0)).collect())
                }
            };
        }
        let d = depth - 1;
        let cap = self.seq_cap();
        match self.rng.below(7) {
            0 | 1 => {
                // append only below the cap, so the state space stays finite
                let s = self.seq(d);
                let e = self.int(d);
                Expr::If(
                    b(Expr::Cmp(
                        Cmp::Lt,
                        b(Expr::Len(b(s.clone()))),
                        b(Expr::Int(cap)),
                    )),
                    b(Expr::Append(b(s.clone()), b(e))),
                    b(s),
                )
            }
            2 => {
                let s = self.seq(d);
                Expr::If(
                    b(Expr::Cmp(Cmp::Eq, b(s.clone()), b(Expr::SeqLit(vec![])))),
                    b(s.clone()),
                    b(Expr::Tail(b(s))),
                )
            }
            3 => {
                let s = self.seq(d);
                let k = self.rng.range(0, 2);
                let len = Expr::Len(b(s.clone()));
                let n = Expr::If(
                    b(Expr::Cmp(Cmp::Le, b(Expr::Int(k)), b(len.clone()))),
                    b(Expr::Int(k)),
                    b(len),
                );
                Expr::SubSeq(b(s), b(Expr::Int(1)), b(n))
            }
            4 => {
                // SelectSeq needs a one-parameter operator; define it if there is none
                let tests: Vec<usize> = (0..self.defs.len())
                    .filter(|&i| self.defs[i].ret == Ty::Bool && self.defs[i].params.len() == 1)
                    .collect();
                let name = if tests.is_empty() {
                    let param = format!("a{}", self.defs.len() + 1);
                    let saved = std::mem::take(&mut self.bound);
                    self.bound.push((param.clone(), Ty::Int));
                    let body = self.boolean(1);
                    self.bound = saved;
                    let name = format!("D{}", self.defs.len() + 1);
                    self.defs.push(Def {
                        name: name.clone(),
                        local: self.rng.chance(1, 2),
                        params: vec![(param, Ty::Int)],
                        ret: Ty::Bool,
                        body,
                    });
                    name
                } else {
                    self.defs[*self.rng.pick(&tests)].name.clone()
                };
                Expr::SelectSeq(b(self.seq(d)), name)
            }
            5 => {
                let a = self.seq(d);
                let c = self.seq(d);
                let total = Expr::Arith(
                    Arith::Add,
                    b(Expr::Len(b(a.clone()))),
                    b(Expr::Len(b(c.clone()))),
                );
                Expr::If(
                    b(Expr::Cmp(Cmp::Le, b(total), b(Expr::Int(cap)))),
                    b(Expr::Concat(b(a.clone()), b(c))),
                    b(a),
                )
            }
            _ => Expr::If(b(self.boolean(d)), b(self.seq(d)), b(self.seq(d))),
        }
    }

    fn fun(&mut self, n: u8, depth: u32) -> Expr {
        let ty = Ty::Fun(n);
        let leaf = |g: &mut Self| match g.var(ty) {
            Some(v) => v,
            None => g.value(ty, -2, 2),
        };
        if depth == 0 || self.rng.chance(1, 4) {
            return leaf(self);
        }
        let d = depth - 1;
        match self.rng.below(3) {
            0 => {
                let k = Expr::Int(self.rng.range(1, n.into()));
                Expr::ExceptIndex(b(leaf(self)), b(k), b(self.int(d)))
            }
            1 => {
                let q = self.fresh();
                self.bound.push((q.clone(), Ty::Int));
                let body = self.int(d);
                self.bound.pop();
                Expr::FunLit(q, b(range(1, n.into())), b(body))
            }
            _ => Expr::If(b(self.boolean(d)), b(self.fun(n, d)), b(self.fun(n, d))),
        }
    }
}

fn range(lo: i64, hi: i64) -> Expr {
    Expr::Range(b(Expr::Int(lo)), b(Expr::Int(hi)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_seed_names_one_spec() {
        assert_eq!(generate(7).module(), generate(7).module());
        assert_ne!(generate(7).module(), generate(8).module());
    }

    #[test]
    fn every_expression_has_its_sites_type() {
        for seed in 0..300 {
            let spec = generate(seed);
            for k in spec.sites() {
                let env = spec.site_env(k);
                let e = spec.site(k);
                let want = match k {
                    Site::Init(v) => match &spec.vars[v].init {
                        Init::Eq(_) => Some(spec.vars[v].ty()),
                        Init::In(_) => None,
                    },
                    Site::Update(a, v) => match &spec.actions[a].updates[v] {
                        Update::Eq(_) => Some(spec.vars[v].ty()),
                        _ => None,
                    },
                    Site::Def(d) => Some(spec.defs[d].ret),
                    _ => Some(Ty::Bool),
                };
                if let Some(want) = want {
                    assert_eq!(e.ty(&env), Some(want), "seed {seed} {k:?}: {e:?}");
                }
                let names: BTreeSet<String> = env.bound.iter().map(|(n, _)| n.clone()).collect();
                assert!(
                    e.free_bound().is_subset(&names),
                    "seed {seed} {k:?} reads unbound names"
                );
            }
        }
    }

    #[test]
    fn renders_a_module_and_cfg() {
        let spec = Spec {
            vars: vec![Var {
                name: "i1".into(),
                kind: Kind::Int,
                lo: -2,
                hi: 1,
                init: Init::Eq(Expr::Int(-1)),
            }],
            defs: vec![Def {
                name: "D1".into(),
                local: true,
                params: vec![("a1".into(), Ty::Int)],
                ret: Ty::Int,
                body: Expr::Arith(Arith::Div, b(Expr::Bound("a1".into())), b(Expr::Int(-2))),
            }],
            actions: vec![Action {
                name: "A1".into(),
                param: None,
                guards: vec![],
                updates: vec![Update::Eq(Expr::Call(
                    "D1".into(),
                    vec![Expr::Var(0, false)],
                ))],
            }],
            invariants: vec![Expr::Cmp(Cmp::Ge, b(Expr::Var(0, false)), b(Expr::Int(-2)))],
            type_ok: true,
            type_slack: 0,
            bounds: true,
            constraints: vec![],
            action_constraints: vec![],
            check_deadlock: false,
        };
        assert_eq!(
            spec.module(),
            "---- MODULE Fuzz ----\n\
             EXTENDS Integers, Sequences, FiniteSets, TLC\n\
             VARIABLES i1\n\
             vars == <<i1>>\n\
             LOCAL D1(a1) == (a1 \\div (-2))\n\
             TypeOK == (i1 \\in (-2)..1)\n\
             Bounds == (i1 \\in (-2)..1)\n\
             Init == (i1 = (-1))\n\
             A1 == (i1' = D1(i1))\n\
             Next == A1\n\
             Spec == Init /\\ [][Next]_vars\n\
             Inv1 == (i1 >= (-2))\n\
             ====\n"
        );
        assert_eq!(
            spec.cfg(),
            "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT Inv1\nCONSTRAINT Bounds\nCHECK_DEADLOCK FALSE\n"
        );
    }

    #[test]
    fn children_and_children_mut_match_for_every_variant() {
        let e1 = || Expr::Int(1);
        let e2 = || Expr::Int(2);
        let e3 = || Expr::Int(3);
        let cases = vec![
            Expr::Int(0),
            Expr::Bool(true),
            Expr::Str("a"),
            Expr::Var(0, false),
            Expr::Bound("q".into()),
            Expr::Arith(Arith::Add, b(e1()), b(e2())),
            Expr::Neg(b(e1())),
            Expr::Cmp(Cmp::Eq, b(e1()), b(e2())),
            Expr::And(vec![e1(), e2()]),
            Expr::Or(vec![e1(), e2()]),
            Expr::Not(b(e1())),
            Expr::Implies(b(e1()), b(e2())),
            Expr::If(b(e1()), b(e2()), b(e3())),
            Expr::Let("q".into(), b(e1()), b(e2())),
            Expr::Quant(Quant::Forall, "q".into(), b(e1()), b(e2())),
            Expr::Choose("q".into(), b(e1()), b(e2())),
            Expr::Range(b(e1()), b(e2())),
            Expr::BoolSet,
            Expr::SetLit(vec![e1(), e2()]),
            Expr::In(b(e1()), b(e2())),
            Expr::Call("D".into(), vec![e1(), e2()]),
            Expr::Field(b(e1()), "a"),
            Expr::RecLit(vec![("a", e1()), ("b", e2())]),
            Expr::ExceptField(b(e1()), "a", b(e2())),
            Expr::ExceptIndex(b(e1()), b(e2()), b(e3())),
            Expr::Apply(b(e1()), b(e2())),
            Expr::FunLit("q".into(), b(e1()), b(e2())),
            Expr::SeqLit(vec![e1(), e2()]),
            Expr::Len(b(e1())),
            Expr::Append(b(e1()), b(e2())),
            Expr::Tail(b(e1())),
            Expr::Head(b(e1())),
            Expr::SubSeq(b(e1()), b(e2()), b(e3())),
            Expr::SelectSeq(b(e1()), "P".into()),
            Expr::Concat(b(e1()), b(e2())),
            Expr::Domain(b(e1())),
        ];
        // Exhaustive match so a new Expr variant fails to compile until added above.
        let mut seen = BTreeSet::new();
        for mut expr in cases {
            let tag = match &expr {
                Expr::Int(_) => "Int",
                Expr::Bool(_) => "Bool",
                Expr::Str(_) => "Str",
                Expr::Var(..) => "Var",
                Expr::Bound(_) => "Bound",
                Expr::Arith(..) => "Arith",
                Expr::Neg(_) => "Neg",
                Expr::Cmp(..) => "Cmp",
                Expr::And(_) => "And",
                Expr::Or(_) => "Or",
                Expr::Not(_) => "Not",
                Expr::Implies(..) => "Implies",
                Expr::If(..) => "If",
                Expr::Let(..) => "Let",
                Expr::Quant(..) => "Quant",
                Expr::Choose(..) => "Choose",
                Expr::Range(..) => "Range",
                Expr::BoolSet => "BoolSet",
                Expr::SetLit(_) => "SetLit",
                Expr::In(..) => "In",
                Expr::Call(..) => "Call",
                Expr::Field(..) => "Field",
                Expr::RecLit(_) => "RecLit",
                Expr::ExceptField(..) => "ExceptField",
                Expr::ExceptIndex(..) => "ExceptIndex",
                Expr::Apply(..) => "Apply",
                Expr::FunLit(..) => "FunLit",
                Expr::SeqLit(_) => "SeqLit",
                Expr::Len(_) => "Len",
                Expr::Append(..) => "Append",
                Expr::Tail(_) => "Tail",
                Expr::Head(_) => "Head",
                Expr::SubSeq(..) => "SubSeq",
                Expr::SelectSeq(..) => "SelectSeq",
                Expr::Concat(..) => "Concat",
                Expr::Domain(_) => "Domain",
            };
            assert!(seen.insert(tag), "duplicate variant {tag}");
            let immut: Vec<Expr> = expr.children().into_iter().cloned().collect();
            let mut_refs: Vec<Expr> = expr.children_mut().into_iter().map(|c| c.clone()).collect();
            assert_eq!(immut, mut_refs, "children mismatch on {tag}");
        }
        assert_eq!(seen.len(), 36);
    }
}
