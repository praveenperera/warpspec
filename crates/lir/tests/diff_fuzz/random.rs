//! A seeded generator of random, well-typed device functions in the subset the lowering
//! reads, every one free of what a Rust release build panics on: divisions are guarded and
//! indices reduced modulo their array's length

use std::fmt::Write as _;

use warpspec_lir::ir::Int;

use super::case::{
    Case, INTS, NARROW_INTS, Ret, boundary, max, rust_lit, rust_name, shift_amounts,
};

/// splitmix64
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed)
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }

    /// A value of `i`: an edge value, a small one, or random bits
    fn value(&mut self, i: Int) -> i128 {
        match self.below(4) {
            0 | 1 => self.pick(&boundary(i)),
            2 => i.wrap(self.below(300) as i128 - 150),
            _ => i.wrap(((u128::from(self.next()) << 64) | u128::from(self.next())) as i128),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum G {
    Int(Int),
    Bool,
    /// `[T; n]`
    Arr(Int, u64),
    /// `[[T; m]; n]`
    Grid(Int, u64, u64),
    /// `(T, U)`
    Pair(Int, Int),
}

struct Var {
    name: String,
    ty: G,
    mutable: bool,
}

/// One function under construction
struct FnGen<'r> {
    rng: &'r mut Rng,
    /// The integer types it uses
    types: Vec<Int>,
    vars: Vec<Var>,
    out: String,
    ind: usize,
    fresh: u32,
    /// Statements left to write, so a function stays small
    budget: u32,
    /// Whether a `break` or `continue` here would leave a loop of this block, not cross a
    /// labeled or value block
    in_loop: bool,
}

const MAX_DEPTH: u32 = 3;

impl FnGen<'_> {
    fn name(&mut self, p: &str) -> String {
        self.fresh += 1;
        format!("{p}{}", self.fresh)
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.ind {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn ty(&mut self) -> Int {
        let t = self.types.clone();
        self.rng.pick(&t)
    }

    fn vars_of(&self, t: G) -> Vec<usize> {
        (0..self.vars.len())
            .filter(|&i| self.vars[i].ty == t)
            .collect()
    }

    /// An unsuffixed literal that `t` holds, whose type its sibling gives
    fn bare(&mut self, t: Int) -> String {
        let v = self.rng.below(100);
        if t.signed() && self.rng.one_in(3) {
            format!("(-{v})")
        } else {
            v.to_string()
        }
    }

    fn leaf(&mut self, t: Int) -> String {
        let vs = self.vars_of(G::Int(t));
        if !vs.is_empty() && !self.rng.one_in(4) {
            let i = self.rng.pick(&vs);
            return self.vars[i].name.clone();
        }
        let v = self.rng.value(t);
        rust_lit(t, v)
    }

    /// An integer expression of type `t`
    fn int(&mut self, t: Int, d: u32) -> String {
        if d == 0 || self.rng.one_in(4) {
            return self.leaf(t);
        }
        let d = d - 1;
        let n = rust_name(t);
        match self.rng.below(17) {
            0 | 1 => {
                let op = self.rng.pick(&["+", "-", "*", "&", "|", "^"]);
                let (a, b) = match self.rng.below(4) {
                    0 => (self.int(t, d), self.bare(t)),
                    1 => (self.bare(t), self.int(t, d)),
                    _ => (self.int(t, d), self.int(t, d)),
                };
                format!("({a} {op} {b})")
            }
            2 => {
                let m = self
                    .rng
                    .pick(&["wrapping_add", "wrapping_sub", "wrapping_mul"]);
                let a = self.int(t, d);
                let b = if self.rng.one_in(3) {
                    self.bare(t)
                } else {
                    self.int(t, d)
                };
                format!("({a}).{m}({b})")
            }
            3 => {
                let op = self.rng.pick(&["<<", ">>"]);
                let a = self.int(t, d);
                let amount = if self.rng.one_in(3) {
                    // a constant in range takes C's plain shift
                    self.rng.below(t.bits() as usize).to_string()
                } else {
                    let s = self.ty();
                    self.int(s, d)
                };
                format!("({a} {op} {amount})")
            }
            4 => {
                let m = self.rng.pick(&["wrapping_shl", "wrapping_shr"]);
                let a = self.int(t, d);
                let s = self.int(Int::U32, d);
                format!("({a}).{m}({s})")
            }
            5 => {
                let a = self.int(t, d);
                match self.rng.below(3) {
                    0 => format!("(!{a})"),
                    1 if t.signed() => format!("(-{a})"),
                    _ => format!("({a}).wrapping_neg()"),
                }
            }
            6 | 7 => {
                if self.rng.one_in(4) {
                    let c = self.boolean(d);
                    format!("({c} as {n})")
                } else {
                    let u = self.ty();
                    let a = self.int(u, d);
                    format!("({a} as {n})")
                }
            }
            8 => {
                let m = self.rng.pick(&["min", "max"]);
                let (a, b) = (self.int(t, d), self.int(t, d));
                format!("({a}).{m}({b})")
            }
            9 if t.signed() => {
                let a = self.int(t, d);
                format!("({a}).abs()")
            }
            9 | 10 => {
                let m = self
                    .rng
                    .pick(&["count_ones", "leading_zeros", "trailing_zeros"]);
                let u = self.ty();
                let a = self.int(u, d);
                if t == Int::U32 {
                    format!("({a}).{m}()")
                } else {
                    format!("(({a}).{m}() as {n})")
                }
            }
            11 => {
                // a divisor that is never zero, nor -1
                let (a, b) = (self.int(t, d), self.int(t, d));
                let div = if t.signed() {
                    format!("(({b} & 127) | 1)")
                } else {
                    format!("({b} | 1)")
                };
                match self.rng.below(4) {
                    0 => format!("({a} / {div})"),
                    1 => format!("({a} % {div})"),
                    2 => format!("({a}).div_euclid({div})"),
                    _ => format!("({a}).rem_euclid({div})"),
                }
            }
            12 => {
                let c = self.boolean(d);
                let (a, b) = (self.int(t, d), self.int(t, d));
                format!("(if {c} {{ {a} }} else {{ {b} }})")
            }
            13 => {
                let arrs: Vec<usize> = (0..self.vars.len())
                    .filter(
                        |&i| matches!(self.vars[i].ty, G::Arr(e, _) | G::Grid(e, _, _) if e == t),
                    )
                    .collect();
                if arrs.is_empty() {
                    return self.leaf(t);
                }
                let i = self.rng.pick(&arrs);
                let (name, ty) = (self.vars[i].name.clone(), self.vars[i].ty);
                match ty {
                    G::Arr(_, len) => {
                        let k = self.index(len, d);
                        format!("{name}[{k}]")
                    }
                    G::Grid(_, m, len) => {
                        let (k, j) = (self.index(len, d), self.index(m, d));
                        format!("{name}[{k}][{j}]")
                    }
                    _ => unreachable!("an array"),
                }
            }
            14 => {
                let pairs: Vec<(usize, u32)> = (0..self.vars.len())
                    .flat_map(|i| match self.vars[i].ty {
                        G::Pair(a, b) => {
                            let mut v = Vec::new();
                            if a == t {
                                v.push((i, 0));
                            }
                            if b == t {
                                v.push((i, 1));
                            }
                            v
                        }
                        _ => Vec::new(),
                    })
                    .collect();
                if pairs.is_empty() {
                    return self.leaf(t);
                }
                let (i, f) = self.rng.pick(&pairs);
                format!("{}.{f}", self.vars[i].name)
            }
            15 if t == Int::U32 => {
                let k = self.int(Int::U64, d);
                format!("TABLE[({k} % 8) as usize]")
            }
            15 if t == Int::U64 => {
                let (a, b) = (self.int(t, d), self.int(t, d));
                format!("h_mix({a}, {b})")
            }
            _ => self.leaf(t),
        }
    }

    /// An index into an array of `len`
    fn index(&mut self, len: u64, d: u32) -> String {
        if self.rng.one_in(3) {
            return self.rng.below(len as usize).to_string();
        }
        let u = self.ty();
        let e = self.int(u, d);
        format!("(({e}) as usize % {len})")
    }

    fn boolean(&mut self, d: u32) -> String {
        let bs = self.vars_of(G::Bool);
        if d == 0 || self.rng.one_in(5) {
            if !bs.is_empty() && self.rng.one_in(2) {
                let i = self.rng.pick(&bs);
                return self.vars[i].name.clone();
            }
            return self.rng.pick(&["true", "false"]).into();
        }
        let d = d - 1;
        match self.rng.below(6) {
            0 | 1 => {
                let t = self.ty();
                let op = self.rng.pick(&["==", "!=", "<", "<=", ">", ">="]);
                let a = self.int(t, d);
                let b = if self.rng.one_in(3) {
                    self.bare(t)
                } else {
                    self.int(t, d)
                };
                if self.rng.one_in(2) {
                    format!("({a} {op} {b})")
                } else {
                    format!("({b} {op} {a})")
                }
            }
            2 => format!("(!{})", self.boolean(d)),
            3 => {
                let op = self.rng.pick(&["&&", "||", "&", "|", "^", "==", "<"]);
                let (a, b) = (self.boolean(d), self.boolean(d));
                format!("({a} {op} {b})")
            }
            4 => {
                let t = self.ty();
                let a = self.int(t, d);
                let lo = self.rng.below(20);
                let hi = lo + self.rng.below(30);
                if t.signed() && self.rng.one_in(2) {
                    format!("matches!({a}, {lo} | -{hi}..=-{lo} | {hi})")
                } else {
                    format!("matches!({a}, {lo} | {hi}..=99 | 2)")
                }
            }
            _ => {
                let t = self.ty();
                let (a, b, c) = (self.int(t, d), self.int(t, d), self.int(t, d));
                format!("([{a}, {b}] < [{c}, {a}])")
            }
        }
    }

    fn mutable_of(&self, pred: impl Fn(G) -> bool) -> Vec<usize> {
        (0..self.vars.len())
            .filter(|&i| self.vars[i].mutable && pred(self.vars[i].ty))
            .collect()
    }

    fn bind(&mut self, name: String, ty: G, mutable: bool) {
        self.vars.push(Var { name, ty, mutable });
    }

    /// A block of statements; its bindings go out of scope at its end
    fn block(&mut self, n: u32) {
        let mark = self.vars.len();
        self.ind += 1;
        for _ in 0..n {
            self.stmt();
        }
        self.ind -= 1;
        self.vars.truncate(mark);
    }

    /// A block holding no `break` or `continue` of an outer loop: a labeled or value block
    fn sealed_block(&mut self, n: u32) {
        let saved = self.in_loop;
        self.in_loop = false;
        self.block(n);
        self.in_loop = saved;
    }

    fn stmt(&mut self) {
        if self.budget == 0 {
            return;
        }
        self.budget -= 1;
        let d = MAX_DEPTH;
        match self.rng.below(20) {
            0..=3 => {
                let t = self.ty();
                let v = self.name("v");
                let e = self.int(t, d);
                let mutable = self.rng.one_in(2);
                let m = if mutable { "mut " } else { "" };
                if self.rng.one_in(3) {
                    // every generated expression has a type of its own
                    self.line(&format!("let {m}{v} = {e};"));
                } else {
                    self.line(&format!("let {m}{v}: {} = {e};", rust_name(t)));
                }
                self.bind(v, G::Int(t), mutable);
            }
            4 => {
                // an untyped literal, typed by its first use
                let t = self.ty();
                let (v, w) = (self.name("v"), self.name("v"));
                let lit = self.bare(t);
                let e = self.int(t, d - 1);
                self.line(&format!("let {v} = {lit};"));
                self.line(&format!("let {w}: {} = ({e} ^ {v});", rust_name(t)));
                self.bind(v, G::Int(t), false);
                self.bind(w, G::Int(t), false);
            }
            5 => {
                let v = self.name("f");
                let c = self.boolean(d);
                let mutable = self.rng.one_in(2);
                let m = if mutable { "mut " } else { "" };
                self.line(&format!("let {m}{v}: bool = {c};"));
                self.bind(v, G::Bool, mutable);
            }
            6 | 7 => {
                let ms = self.mutable_of(|t| matches!(t, G::Int(_) | G::Bool));
                if ms.is_empty() {
                    return;
                }
                let i = self.rng.pick(&ms);
                let (v, ty) = (self.vars[i].name.clone(), self.vars[i].ty);
                match ty {
                    G::Int(t) => {
                        let e = self.int(t, d);
                        let s = match self.rng.below(12) {
                            0 => format!("{v} += {e};"),
                            1 => format!("{v} -= {e};"),
                            2 => format!("{v} *= {e};"),
                            3 => format!("{v} &= {e};"),
                            4 => format!("{v} |= {e};"),
                            5 => format!("{v} ^= {e};"),
                            6 => {
                                let s = self.ty();
                                format!("{v} <<= {};", self.int(s, d - 1))
                            }
                            7 => {
                                let s = self.ty();
                                format!("{v} >>= {};", self.int(s, d - 1))
                            }
                            8 if !t.signed() => format!("{v} /= ({e} | 1);"),
                            9 if !t.signed() => format!("{v} %= ({e} | 1);"),
                            _ => format!("{v} = {e};"),
                        };
                        self.line(&s);
                    }
                    _ => {
                        let c = self.boolean(d);
                        let op = self.rng.pick(&["=", "&=", "|=", "^="]);
                        self.line(&format!("{v} {op} {c};"));
                    }
                }
            }
            8 => {
                let c = self.boolean(d);
                self.line(&format!("if {c} {{"));
                let n = 1 + self.rng.below(3) as u32;
                self.block(n);
                if self.rng.one_in(2) {
                    self.line("} else {");
                    self.block(n);
                }
                self.line("}");
            }
            9 => {
                // a bounded loop, its counter stepped before any `continue`
                let i = self.name("i");
                let k = 1 + self.rng.below(6);
                let while_ = self.rng.one_in(2);
                self.line(&format!("let mut {i}: u32 = 0;"));
                if while_ {
                    self.line(&format!("while {i} < {k} {{"));
                    self.ind += 1;
                    self.line(&format!("{i} += 1;"));
                } else {
                    self.line("loop {");
                    self.ind += 1;
                    self.line(&format!("if {i} >= {k} {{"));
                    self.line("    break;");
                    self.line("}");
                    self.line(&format!("{i} += 1;"));
                }
                self.bind(i.clone(), G::Int(Int::U32), false);
                if self.rng.one_in(3) {
                    let c = self.boolean(1);
                    let what = self.rng.pick(&["break", "continue"]);
                    self.line(&format!("if {c} {{"));
                    self.line(&format!("    {what};"));
                    self.line("}");
                }
                self.ind -= 1;
                let saved = self.in_loop;
                self.in_loop = true;
                let n = 1 + self.rng.below(3) as u32;
                self.block(n);
                self.in_loop = saved;
                self.line("}");
            }
            10 => {
                let t = self.ty();
                let v = self.name("a");
                let len = 2 + self.rng.below(4) as u64;
                let n = rust_name(t);
                let init = if self.rng.one_in(2) {
                    let e = self.int(t, d - 1);
                    format!("[{e}; {len}]")
                } else {
                    let parts: Vec<String> = (0..len).map(|_| self.int(t, d - 2)).collect();
                    format!("[{}]", parts.join(", "))
                };
                self.line(&format!("let mut {v}: [{n}; {len}] = {init};"));
                self.bind(v, G::Arr(t, len), true);
            }
            11 => {
                let t = self.ty();
                let v = self.name("g");
                let (m, len) = (2 + self.rng.below(2) as u64, 2 + self.rng.below(2) as u64);
                let e = self.int(t, d - 1);
                self.line(&format!(
                    "let mut {v}: [[{n}; {m}]; {len}] = [[{e}; {m}]; {len}];",
                    n = rust_name(t)
                ));
                self.bind(v, G::Grid(t, m, len), true);
            }
            12 => {
                let arrs = self.mutable_of(|t| matches!(t, G::Arr(..) | G::Grid(..)));
                if arrs.is_empty() {
                    return;
                }
                let i = self.rng.pick(&arrs);
                let (v, ty) = (self.vars[i].name.clone(), self.vars[i].ty);
                let (place, t) = match ty {
                    G::Arr(t, len) => (format!("{v}[{}]", self.index(len, 1)), t),
                    G::Grid(t, m, len) => (
                        format!("{v}[{}][{}]", self.index(len, 1), self.index(m, 1)),
                        t,
                    ),
                    _ => unreachable!("an array"),
                };
                let e = self.int(t, d);
                let op = self.rng.pick(&["=", "^=", "+=", "|="]);
                self.line(&format!("{place} {op} {e};"));
            }
            13 => {
                let (a, b) = (self.ty(), self.ty());
                let (x, y) = (self.int(a, d), self.int(b, d));
                if self.rng.one_in(2) {
                    let (p, q) = (self.name("v"), self.name("v"));
                    self.line(&format!("let ({p}, {q}) = ({x}, {y});"));
                    self.bind(p, G::Int(a), false);
                    self.bind(q, G::Int(b), false);
                } else {
                    let p = self.name("q");
                    let (an, bn) = (rust_name(a), rust_name(b));
                    self.line(&format!("let {p}: ({an}, {bn}) = ({x}, {y});"));
                    self.bind(p.clone(), G::Pair(a, b), false);
                    if self.rng.one_in(2) {
                        let (r, s) = (self.name("v"), self.name("v"));
                        self.line(&format!("let ({r}, {s}) = {p};"));
                        self.bind(r, G::Int(a), false);
                        self.bind(s, G::Int(b), false);
                    }
                }
            }
            14 => {
                // a labeled block whose value an early break may give
                let t = self.ty();
                let (v, l) = (self.name("v"), self.name("l"));
                self.line(&format!("let {v}: {} = '{l}: {{", rust_name(t)));
                let saved = (self.in_loop, self.vars.len());
                self.in_loop = false;
                self.ind += 1;
                let n = self.rng.below(3) as u32;
                for _ in 0..n {
                    self.stmt();
                }
                let (c, e) = (self.boolean(d - 1), self.int(t, d - 1));
                self.line(&format!("if {c} {{"));
                self.line(&format!("    break '{l} {e};"));
                self.line("}");
                if self.rng.one_in(3) {
                    let i = self.name("i");
                    let k = 1 + self.rng.below(5);
                    let (c, e) = (self.boolean(1), self.int(t, 1));
                    self.line(&format!("let mut {i}: u32 = 0;"));
                    self.line(&format!("while {i} < {k} {{"));
                    self.line(&format!("    {i} += 1;"));
                    self.line(&format!("    if {c} {{"));
                    self.line(&format!(
                        "        break '{l} {e} ^ ({i} as {});",
                        rust_name(t)
                    ));
                    self.line("    }");
                    self.line("}");
                }
                let e = self.int(t, d);
                self.line(&e);
                self.ind -= 1;
                self.vars.truncate(saved.1);
                self.in_loop = saved.0;
                self.line("};");
                self.bind(v, G::Int(t), false);
            }
            15 => {
                let t = self.ty();
                let s = self.ty();
                let v = self.name("v");
                let x = self.int(s, d - 1);
                self.line(&format!("let {v}: {} = match {x} {{", rust_name(t)));
                self.ind += 1;
                let mut cases = vec![0, 1, 2, 3, 5, 7, 100];
                if s.signed() {
                    cases.extend([-1, -2, -100]);
                }
                let k = 1 + self.rng.below(3);
                // a wildcard before the last arm leaves the arms after it unreachable
                let early = self.rng.one_in(6).then(|| self.rng.below(k));
                for j in 0..k {
                    if early == Some(j) {
                        let e = self.int(t, d - 1);
                        self.line(&format!("_ => {e},"));
                    }
                    let a = self.rng.pick(&cases);
                    let b = self.rng.pick(&cases);
                    let e = self.int(t, d - 1);
                    if a == b {
                        self.line(&format!("{a} => {e},"));
                    } else {
                        self.line(&format!("{a} | {b} => {e},"));
                    }
                }
                let e = self.int(t, d - 1);
                self.line(&format!("_ => {e},"));
                self.ind -= 1;
                self.line("};");
                self.bind(v, G::Int(t), false);
            }
            16 => {
                // an if or a block whose value is its last expression
                let t = self.ty();
                let v = self.name("v");
                let n = rust_name(t);
                if self.rng.one_in(2) {
                    let c = self.boolean(d);
                    self.line(&format!("let {v}: {n} = if {c} {{"));
                    let n = 1 + self.rng.below(2) as u32;
                    self.sealed_block(n);
                    let e = self.int(t, d);
                    self.line(&format!("    {e}"));
                    let e = self.int(t, d);
                    self.line(&format!("}} else {{ {e} }};"));
                } else {
                    self.line(&format!("let {v}: {n} = {{"));
                    let n = 1 + self.rng.below(2) as u32;
                    self.sealed_block(n);
                    let e = self.int(t, d);
                    self.line(&format!("    {e}"));
                    self.line("};");
                }
                self.bind(v, G::Int(t), false);
            }
            17 => {
                // a value passed by &mut to a helper, the argument evaluated first so no
                // borrow overlaps
                let ms = self.mutable_of(|t| t == G::Int(Int::U32) || t == G::Arr(Int::U64, 4));
                let tmp = self.name("t");
                if ms.is_empty() {
                    return;
                }
                let i = self.rng.pick(&ms);
                let (v, ty) = (self.vars[i].name.clone(), self.vars[i].ty);
                if ty == G::Int(Int::U32) {
                    let e = self.int(Int::U32, d);
                    self.line(&format!("let {tmp}: u32 = {e};"));
                    self.line(&format!("h_bump(&mut {v}, {tmp});"));
                } else {
                    let (k, e) = (self.int(Int::U64, d - 1), self.int(Int::U64, d - 1));
                    self.line(&format!("let {tmp}: (u64, u64) = ({k}, {e});"));
                    self.line(&format!("h_put(&mut {v}, {tmp}.0, {tmp}.1);"));
                }
            }
            18 => {
                // a reference into an array, written through and dropped at once
                let arrs = self.mutable_of(|t| matches!(t, G::Arr(..)));
                if arrs.is_empty() {
                    return;
                }
                let i = self.rng.pick(&arrs);
                let (v, ty) = (self.vars[i].name.clone(), self.vars[i].ty);
                let G::Arr(t, len) = ty else {
                    unreachable!("an array")
                };
                let (tmp, r) = (self.name("t"), self.name("r"));
                let e = self.int(t, d);
                let k = self.index(len, 1);
                self.line(&format!("let {tmp}: {} = {e};", rust_name(t)));
                self.line(&format!("let {r} = &mut {v}[{k}];"));
                self.line(&format!("*{r} = (*{r}).wrapping_add({tmp});"));
            }
            _ => {
                if self.in_loop && self.rng.one_in(2) {
                    let c = self.boolean(1);
                    let what = self.rng.pick(&["break", "continue"]);
                    // a counter is stepped at the top, so a continue still ends the loop
                    self.line(&format!("if {c} {{"));
                    self.line(&format!("    {what};"));
                    self.line("}");
                } else {
                    let c = self.boolean(d);
                    let (x, y) = (self.int(Int::U64, 1), self.int(Int::U64, 1));
                    let v = self.name("v");
                    self.line(&format!("let {v}: u64 = if {c} {{ {x} }} else {{ {y} }};"));
                    self.bind(v, G::Int(Int::U64), false);
                }
            }
        }
    }

    /// The function's result: every live value folded into one of `ret`
    fn fold(&mut self, ret: Ret) -> String {
        let acc_t = match ret {
            Ret::Int(i) => i,
            Ret::Bool => Int::U64,
        };
        let n = rust_name(acc_t);
        self.line(&format!("let mut acc: {n} = {};", rust_lit(acc_t, 0x5a)));
        let vars: Vec<(String, G)> = self.vars.iter().map(|v| (v.name.clone(), v.ty)).collect();
        for (v, ty) in vars {
            let parts: Vec<String> = match ty {
                G::Int(_) | G::Bool => vec![v],
                G::Arr(_, len) => vec![format!("{v}[0]"), format!("{v}[{}]", len - 1)],
                G::Grid(_, m, len) => {
                    vec![format!("{v}[0][0]"), format!("{v}[{}][{}]", len - 1, m - 1)]
                }
                G::Pair(..) => vec![format!("{v}.0"), format!("{v}.1")],
            };
            for p in parts {
                self.line(&format!("acc = acc.wrapping_mul(0x1f) ^ ({p} as {n});"));
            }
        }
        match ret {
            Ret::Int(_) => "acc".into(),
            Ret::Bool => "acc.count_ones() % 2 == 1".into(),
        }
    }
}

/// Generates `count` functions from `seed`, named `{prefix}{k}`, with `rows` argument rows
/// each
pub fn cases(seed: u64, count: usize, prefix: &str, rows: usize) -> Vec<Case> {
    let mut rng = Rng::new(seed);
    (0..count)
        .map(|k| {
            let name = format!("{prefix}{k}");
            if k.is_multiple_of(20) {
                recursive(&mut rng, &name, rows)
            } else {
                one(&mut rng, &name, rows)
            }
        })
        .collect()
}

// a bounded call cycle with a by-value copy, a boolean and a multi-register result
fn recursive(rng: &mut Rng, name: &str, rows: usize) -> Case {
    let scale = rng.next() | 1;
    let next = if rng.one_in(2) { "left" } else { "right" };
    let src = format!(
        r#"
fn {name}_step(x: u64) -> u64 {{
    x.wrapping_mul({scale}u64)
}}
fn {name}_mix(mut x: u64) -> u64 {{
    x = {name}_step(x ^ (x >> 23));
    x = {name}_step(x ^ (x >> 17));
    x = {name}_step(x ^ (x >> 11));
    x = {name}_step(x ^ (x >> 7));
    x = {name}_step(x ^ (x >> 5));
    x ^ (x >> 3)
}}
fn {name}_wide(x: u128, a: &[u64; 3], n: u32) -> u128 {{
    if n == 0 {{ return x; }}
    {name}_wide((x >> 7) ^ (a[0] as u128), a, n - 1)
}}
fn {name}_left(mut a: [u64; 3], n: u32, add: bool) -> (u64, bool) {{
    if n == 0 {{ return (a[0] ^ a[2], add); }}
    a[0] = {name}_mix(a[0]);
    let r = {name}_{next}([a[1], a[2], a[0]], n - 1, !add);
    (r.0.wrapping_add(a[0]), !r.1)
}}
fn {name}_right(a: [u64; 3], n: u32, add: bool) -> (u64, bool) {{
    {name}_left([a[2], a[0], a[1]], n, !add)
}}
fn {name}(x: u64, y: u64) -> u64 {{
    let a = [x, y, {name}_mix(x ^ y)];
    let r = {name}_right(a, (x % 4) as u32, y > x);
    let w = {name}_wide(((y as u128) << 64) | (x as u128), &a, (y % 3) as u32);
    r.0 ^ a[0] ^ (r.1 as u64) ^ w as u64 ^ (w >> 64) as u64
}}
"#
    );
    Case {
        name: name.into(),
        src,
        params: vec![Int::U64, Int::U64],
        ret: Ret::Int(Int::U64),
        rows: (0..rows)
            .map(|k| {
                vec![
                    i128::from(rng.next() & !3) + (k % 4) as i128,
                    rng.value(Int::U64),
                ]
            })
            .collect(),
    }
}

fn one(rng: &mut Rng, name: &str, nrows: usize) -> Case {
    // most functions keep to the native widths, so 128-bit arithmetic stays a minority
    let pool: &[Int] = if rng.below(5) < 3 {
        &NARROW_INTS
    } else {
        &INTS
    };
    let ntypes = 2 + rng.below(3);
    let mut types: Vec<Int> = (0..ntypes).map(|_| rng.pick(pool)).collect();
    types.push(Int::U32);
    let nparams = 1 + rng.below(3);
    let params: Vec<Int> = (0..nparams).map(|_| rng.pick(&types)).collect();
    let ret = if rng.one_in(8) {
        Ret::Bool
    } else {
        Ret::Int(rng.pick(&types))
    };
    let budget = 4 + rng.below(10) as u32;
    let mut g = FnGen {
        rng,
        types,
        vars: Vec::new(),
        out: String::new(),
        ind: 1,
        fresh: 0,
        budget,
        in_loop: false,
    };
    let names: Vec<String> = (0..params.len()).map(|j| format!("x{j}")).collect();
    for (n, p) in names.iter().zip(&params) {
        g.bind(n.clone(), G::Int(*p), false);
    }
    while g.budget > 0 {
        g.stmt();
    }
    let tail = g.fold(ret);
    let body = std::mem::take(&mut g.out);
    let sig: Vec<String> = names
        .iter()
        .zip(&params)
        .map(|(n, p)| format!("{n}: {}", rust_name(*p)))
        .collect();
    let mut src = String::new();
    writeln!(src, "fn {name}({}) -> {} {{", sig.join(", "), ret.rust()).unwrap();
    src.push_str(&body);
    writeln!(src, "    {tail}\n}}").unwrap();
    // rows: all edge values, shift amounts, then random ones
    let mut rows = Vec::new();
    for k in 0..nrows {
        let row = params
            .iter()
            .enumerate()
            .map(|(j, &p)| match k {
                0 => p.min(),
                1 => max(p),
                2 => 0,
                3 => p.wrap(-1),
                _ if k % 3 == 0 => {
                    let b = boundary(p);
                    b[(k / 3 + j) % b.len()]
                }
                _ if k % 3 == 1 => {
                    let s = shift_amounts(p);
                    s[(k + j) % s.len()]
                }
                _ => g.rng.value(p),
            })
            .collect();
        rows.push(row);
    }
    Case {
        name: name.into(),
        src,
        params,
        ret,
        rows,
    }
}
