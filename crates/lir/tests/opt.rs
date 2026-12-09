//! `warpspec_lir::opt` against the interpreter: every checked-in model (model/gen) gives the
//! same fingerprint, invariant code, successors, sink calls and panics, optimized or not, on
//! reachable states and on those states with random bits flipped; and a set of functions
//! written to hit each rewrite (a fold, a forwarded local, an identity, a constant branch,
//! dead code) gives the same results on every argument while the rewrite visibly happens

use std::collections::{HashSet, VecDeque};
use std::fmt::Write as _;
use std::path::Path;

use warpspec_lir::interp::{self, Interp, Value};
use warpspec_lir::ir::{Block, Expr, ExprKind, Int, Liveness, Module, Stmt};
use warpspec_lir::opt::{optimize, simplify};

fn root() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

fn models() -> Vec<(String, Module)> {
    let mut paths: Vec<_> = std::fs::read_dir(root().join("model/gen"))
        .expect("model/gen")
        .map(|e| e.expect("an entry").path())
        .collect();
    paths.sort();
    paths
        .iter()
        .map(|p| {
            let name = p
                .file_stem()
                .expect("a name")
                .to_string_lossy()
                .into_owned();
            let src = std::fs::read_to_string(p).expect("read the model");
            let m = warpspec_lir::lower(&src).unwrap_or_else(|b| panic!("{name}: {b}"));
            (name, m)
        })
        .collect()
}

#[derive(Debug, PartialEq, Eq)]
enum Call {
    Generated,
    Overflow,
    Emit(Value),
}

#[derive(Default)]
struct Rec(Vec<Call>);

impl interp::Sink for Rec {
    fn generated(&mut self) {
        self.0.push(Call::Generated);
    }
    fn overflow(&mut self) {
        self.0.push(Call::Overflow);
    }
    fn emit(&mut self, s: Value) {
        self.0.push(Call::Emit(s));
    }

    fn pruned(&mut self, _: u32) {
        unreachable!("a model lowered without its pruned checks reports no pruned state")
    }
}

fn state(s: &[u64]) -> Value {
    Value::Array(
        s.iter()
            .map(|&w| Value::Int(Int::U64, i128::from(w)))
            .collect(),
    )
}

/// Everything a state gives under one module: each entry point's value or error, and the
/// sink calls of `successors` in order
type Outcome = Vec<(Result<Value, interp::Error>, Vec<Call>)>;

fn outcome(it: &Interp, s: &[u64]) -> Outcome {
    ["fingerprint", "invariants_hold", "successors"]
        .iter()
        .map(|f| {
            let mut rec = Rec::default();
            let sink = (*f == "successors").then_some(&mut rec as &mut dyn interp::Sink);
            let r = it.call(f, &mut [state(s)], sink);
            (r, rec.0)
        })
        .collect()
}

/// Up to `n` states reachable from Init, then each with a pseudo-random bit flipped
fn sample(m: &Module, it: &Interp, n: usize) -> Vec<Vec<u64>> {
    let w = m.meta.words as usize;
    let mut seen = HashSet::new();
    let mut queue: VecDeque<Vec<u64>> = m.meta.init.chunks(w).map(<[u64]>::to_vec).collect();
    let mut out = Vec::new();
    while let Some(s) = queue.pop_front() {
        if out.len() >= n {
            break;
        }
        if !seen.insert(s.clone()) {
            continue;
        }
        let mut rec = Rec::default();
        if it
            .call("successors", &mut [state(&s)], Some(&mut rec))
            .is_ok()
        {
            for c in rec.0 {
                if let Call::Emit(Value::Array(ws)) = c {
                    queue.push_back(
                        ws.iter()
                            .map(|v| v.bits().expect("a word") as u64)
                            .collect(),
                    );
                }
            }
        }
        out.push(s);
    }
    let mut x = 0x2545_f491_4f6c_dd1du64;
    let flipped: Vec<Vec<u64>> = out
        .iter()
        .map(|s| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let mut t = s.clone();
            let bit = x % (64 * w as u64);
            t[(bit / 64) as usize] ^= 1 << (bit % 64);
            t
        })
        .collect();
    out.extend(flipped);
    out
}

/// Expressions and statements in a block, at every depth
fn size(b: &Block) -> usize {
    fn expr(e: &Expr) -> usize {
        1 + match &e.kind {
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => expr(x),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => expr(a) + expr(b),
            ExprKind::Select(c, a, b) => expr(c) + expr(a) + expr(b),
            ExprKind::Intrinsic(_, xs) | ExprKind::Array(xs) | ExprKind::Tuple(xs) => {
                xs.iter().map(expr).sum()
            }
            ExprKind::Block { body, .. } => size(body),
            _ => 0,
        }
    }
    b.stmts
        .iter()
        .map(|s| {
            1 + match s {
                Stmt::Let { init: e, .. } | Stmt::Expr(e) | Stmt::Assign { value: e, .. } => {
                    expr(e)
                }
                Stmt::If { cond, then, els } => {
                    expr(cond) + size(then) + els.as_ref().map_or(0, size)
                }
                Stmt::While { cond, body } => expr(cond) + size(body),
                Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => size(body),
                Stmt::Return(Some(e)) | Stmt::Exit { value: Some(e), .. } => expr(e),
                Stmt::Switch { scrutinee, arms } => {
                    expr(scrutinee) + arms.iter().map(|a| size(&a.body)).sum::<usize>()
                }
                _ => 0,
            }
        })
        .sum()
}

/// Statements in a block, at every depth but inside expression blocks
fn stmts(b: &Block) -> usize {
    b.stmts
        .iter()
        .map(|s| {
            1 + match s {
                Stmt::If { then, els, .. } => stmts(then) + els.as_ref().map_or(0, stmts),
                Stmt::While { body, .. }
                | Stmt::Loop { body }
                | Stmt::Labeled { body, .. }
                | Stmt::Block(body) => stmts(body),
                Stmt::Switch { arms, .. } => arms.iter().map(|a| stmts(&a.body)).sum::<usize>(),
                _ => 0,
            }
        })
        .sum()
}

/// The statements of every function: a masked test may take more expressions than the
/// comparison it replaces, so what simplify removes shows in the statements
fn module_stmts(m: &Module) -> usize {
    m.funcs.iter().map(|f| stmts(&f.body)).sum()
}

#[test]
fn every_model_means_the_same_optimized() {
    let (mut failed, mut states, mut shrunk, mut grew) = (Vec::new(), 0, 0, Vec::new());
    let all = models();
    assert!(all.len() >= 30, "{} models", all.len());
    for (name, m) in &all {
        let o = optimize(m);
        if module_stmts(&simplify(m)) < module_stmts(m) {
            shrunk += 1;
        } else {
            grew.push(name.clone());
        }
        let (a, b) = (
            Interp::new(m).expect("an interpreter"),
            Interp::new(&o).expect("an interpreter of the optimized module"),
        );
        for s in sample(m, &a, 150) {
            states += 1;
            let (want, got) = (outcome(&a, &s), outcome(&b, &s));
            if want != got {
                failed.push(format!("{name} {s:x?}:\n  {want:?}\n  {got:?}"));
                break;
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(states > 8000, "{states} states");
    // the generated models are full of what simplify removes
    assert_eq!(
        shrunk,
        all.len(),
        "{shrunk} of {} models shrank: {grew:?}",
        all.len()
    );
}

/// A function per rewrite, each with what it must leave and the arguments it runs on
const CASES: &str = r#"
pub const W: usize = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INIT_GENERATED: u64 = 0;
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub type State = [u64; W];
pub trait Sink {
    fn generated(&mut self);
    fn emit(&mut self, s: &State);
    fn overflow(&mut self);
}
pub fn successors<S: Sink>(s: &State, sink: &mut S) -> u32 {
    0
}
pub fn invariants_hold(s: &State) -> u32 {
    0
}
pub fn fingerprint(s: &State) -> u64 {
    s[0]
}

const K: u32 = 7;
const ON: bool = true;
const MASK: u64 = u64::MAX;

fn helper(x: u32) -> u32 {
    if x > 3 { x / (x - 4) } else { x }
}

pub fn folds(x: u32) -> u32 {
    let a = K * 3 + 1;
    let b = a;
    let c = (b << 32) | 0;
    x + c - 0
}

pub fn identities(x: u64, y: i32) -> u64 {
    let m = x & MASK;
    let n = (m ^ 0) * 1;
    let k = n >> 64;
    k / 1 + ((y as i32) as u64)
}

pub fn branches(x: u32) -> u32 {
    let mut r = x;
    if ON {
        r = r + 1;
    } else {
        r = helper(r);
    }
    while !ON {
        r = 0;
    }
    if r == 0 && ON {
        return 9;
    }
    r
}

pub fn keeps_panics(x: u32) -> u32 {
    // the division can panic, so neither the product nor the unread local may go
    let unread = 10 / x;
    let zero = (100 / x) * 0;
    let shortcut = false && helper(x) == 0;
    let called = helper(x) == 0 || ON;
    zero + (shortcut as u32) + (called as u32)
}

pub fn dead(x: u32) -> u32 {
    let unused = x * 5 + 3;
    let mut w = x;
    w = w + 1;
    let t = [x, x + 1, x + 2];
    let i = t[2];
    return i;
    w
}

// stores nothing reads, at indices that fold to literals: those out of range must still
// panic, and only the one in range may go
pub fn dead_oob(x: u64) -> u64 {
    let mut a = [0u64; 1];
    a[((x & 0) + 1) as usize] = 42;
    7
}

pub fn dead_oob_outer(x: u64) -> u64 {
    let mut g = [[0u64; 2]; 1];
    g[((x & 0) + 1) as usize][0] = 1;
    7
}

pub fn dead_oob_inner(x: u64) -> u64 {
    let mut g = [[0u64; 2]; 1];
    g[0][((x & 0) + 2) as usize] = 1;
    7
}

pub fn dead_in_bounds(x: u64) -> u64 {
    let mut g = [[0u64; 2]; 1];
    g[0][((x & 0) + 1) as usize] = x;
    7
}

// reads at a literal index out of range panic only where Rust reaches them: no guard may
// compute one early, and no truth table may fold one away
pub fn guarded_oob(x: u64) -> u64 {
    let a = [0u64; 1];
    let c = x != 0 && a[((x & 0) + 1) as usize] == 0;
    if c { 1 } else { 0 }
}

pub fn tabled_oob(x: u64) -> u64 {
    let a = [0u64; 1];
    let c = (a[((x & 0) + 1) as usize] == 0) && false;
    if c { 1 } else { 0 }
}

pub fn negations(x: i16, b: bool) -> i16 {
    let n = -(-x);
    let m = !(!x);
    let c = (b == true) != false;
    if !(!c) { n } else { m }
}
"#;

#[test]
fn each_rewrite_keeps_the_meaning() {
    let m = warpspec_lir::lower(CASES).expect("the cases lower");
    let o = simplify(&m);
    let (a, b) = (Interp::new(&m).unwrap(), Interp::new(&o).unwrap());
    let size_of = |m: &Module, f: &str| size(&m.func(f).expect("a function").body);
    let ints = |i: Int| -> Vec<i128> {
        let (lo, hi) = (i.min(), i.max().expect("a bounded type"));
        [lo, lo + 1, -2, -1, 0, 1, 2, 3, 4, 5, 255, hi - 1, hi]
            .into_iter()
            .filter(|v| i.holds(*v))
            .collect()
    };
    let cases: [(&str, Vec<Vec<Value>>); 6] = [
        (
            "folds",
            ints(Int::U32)
                .into_iter()
                .map(|v| vec![Value::int(Int::U32, v)])
                .collect(),
        ),
        (
            "identities",
            ints(Int::U64)
                .into_iter()
                .flat_map(|x| ints(Int::I32).into_iter().map(move |y| (x, y)))
                .map(|(x, y)| vec![Value::int(Int::U64, x), Value::int(Int::I32, y)])
                .collect(),
        ),
        (
            "branches",
            ints(Int::U32)
                .into_iter()
                .map(|v| vec![Value::int(Int::U32, v)])
                .collect(),
        ),
        (
            "keeps_panics",
            ints(Int::U32)
                .into_iter()
                .map(|v| vec![Value::int(Int::U32, v)])
                .collect(),
        ),
        (
            "dead",
            ints(Int::U32)
                .into_iter()
                .map(|v| vec![Value::int(Int::U32, v)])
                .collect(),
        ),
        (
            "negations",
            ints(Int::I16)
                .into_iter()
                .flat_map(|x| [false, true].map(move |b| (x, b)))
                .map(|(x, b)| vec![Value::int(Int::I16, x), Value::Bool(b)])
                .collect(),
        ),
    ];
    for (f, rows) in cases {
        for row in rows {
            let want = a.call(f, &mut row.clone(), None);
            let got = b.call(f, &mut row.clone(), None);
            assert_eq!(want, got, "{f}({row:?})");
        }
        if f != "keeps_panics" {
            assert!(
                size_of(&o, f) < size_of(&m, f),
                "{f}: {} -> {}",
                size_of(&m, f),
                size_of(&o, f)
            );
        }
    }
    // the literals fold all the way: `folds` adds x to one constant
    let body = &o.func("folds").unwrap().body;
    assert_eq!(body.stmts.len(), 1, "{body:?}");
    // a division that may panic stays, with the product over it and its unread local, while
    // the short-circuited call goes
    let kept = format!("{:?}", o.func("keeps_panics").unwrap().body);
    assert_eq!(kept.matches("Div").count(), 2, "{kept}");
    assert_eq!(kept.matches("Mul").count(), 1, "{kept}");
    assert_eq!(kept.matches("helper").count(), 1, "{kept}");
    // nothing after the return, and no unread `let` of a value that cannot panic
    let dead = &o.func("dead").unwrap().body;
    assert!(
        matches!(dead.stmts.last(), Some(Stmt::Return(_))),
        "{dead:?}"
    );
    assert!(!format!("{dead:?}").contains("Mul"), "{dead:?}");
    // `helper` itself has nothing to fold
    assert_eq!(size_of(&o, "helper"), size_of(&m, "helper"));

    // a dead store out of its array's range panics before and after, at either level
    for f in ["dead_oob", "dead_oob_outer", "dead_oob_inner"] {
        for x in [0, 4, u64::MAX] {
            let arg = || vec![Value::int(Int::U64, i128::from(x))];
            for (it, which) in [(&a, "lowered"), (&b, "simplified")] {
                let r = it.call(f, &mut arg(), None);
                assert!(
                    matches!(r, Err(interp::Error::Panic(_))),
                    "{f}({x}) {which}: {r:?}"
                );
            }
        }
        let kept = format!("{:?}", o.func(f).unwrap().body);
        assert!(kept.contains("Assign"), "{f}: {kept}");
    }
    // and one in range goes, with its array
    let gone = format!("{:?}", o.func("dead_in_bounds").unwrap().body);
    assert!(!gone.contains("Assign") && !gone.contains("Fill"), "{gone}");
    assert_eq!(
        b.call("dead_in_bounds", &mut [Value::int(Int::U64, 4)], None),
        Ok(Value::int(Int::U64, 7))
    );

    // a read out of range panics where Rust reaches it, after the truth tables too
    let tabled = optimize(&m);
    let t = Interp::new(&tabled).unwrap();
    for f in ["guarded_oob", "tabled_oob"] {
        for x in [0, 4, u64::MAX] {
            let arg = || vec![Value::int(Int::U64, i128::from(x))];
            let want = a.call(f, &mut arg(), None);
            let panics = f == "tabled_oob" || x != 0;
            assert_eq!(
                matches!(want, Err(interp::Error::Panic(_))),
                panics,
                "{f}({x}): {want:?}"
            );
            assert_eq!(t.call(f, &mut arg(), None), want, "{f}({x}) optimized");
        }
    }
}

/// Words of zeros, the atom bits a liveness atom function writes into
fn zeros(n: u64) -> Value {
    Value::Array((0..n).map(|_| Value::Int(Int::U64, 0)).collect())
}

/// Every liveness atom of a model gives the same bits and errors optimized or not: each state
/// atom on reachable states (initial or not) and each step atom on a step to each successor
/// and to it with a bit flipped, real or not, as the masked tests rewrite them most
#[test]
fn every_models_liveness_atoms_mean_the_same_optimized() {
    let (mut failed, mut steps, mut lively) = (Vec::new(), 0, 0);
    for (name, m) in &models() {
        let Liveness::Lowered(live) = &m.live else {
            continue;
        };
        lively += 1;
        let mut with = m.clone();
        with.funcs.extend(live.funcs.iter().cloned());
        with.live = Liveness::Off;
        let o = optimize(&with);
        let (a, b) = (Interp::new(&with).unwrap(), Interp::new(&o).unwrap());
        let fault = with.func("live_step_fault").is_some();
        let (sw, ew) = (live.state_words(), live.step_words());
        let run = |it: &Interp, f: &str, mut args: Vec<Value>| {
            let r = it.call(f, &mut args, None);
            (r, args.pop())
        };
        'model: for s in sample(m, &a, 120) {
            for init in [false, true] {
                let args = || vec![state(&s), Value::Bool(init), zeros(sw)];
                let (want, got) = (run(&a, "live_state", args()), run(&b, "live_state", args()));
                if want != got {
                    failed.push(format!("{name} live_state {s:x?}:\n  {want:?}\n  {got:?}"));
                    break 'model;
                }
            }
            let mut rec = Rec::default();
            let _ = a.call("successors", &mut [state(&s)], Some(&mut rec));
            let mut x = s
                .iter()
                .fold(0x9e37_79b9_7f4a_7c15u64, |h, &w| h.rotate_left(7) ^ w)
                | 1;
            let succ: Vec<Vec<u64>> = rec
                .0
                .into_iter()
                .filter_map(|c| match c {
                    Call::Emit(Value::Array(ws)) => Some(
                        ws.iter()
                            .map(|v| v.bits().expect("a word") as u64)
                            .collect(),
                    ),
                    _ => None,
                })
                .take(6)
                .collect();
            for t in succ {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                let mut flipped = t.clone();
                let bit = x % (64 * t.len() as u64);
                flipped[(bit / 64) as usize] ^= 1 << (bit % 64);
                for t in [t, flipped, s.clone()] {
                    steps += 1;
                    for real in [false, true] {
                        let args = || vec![state(&s), state(&t), Value::Bool(real), zeros(ew)];
                        let (want, got) =
                            (run(&a, "live_step", args()), run(&b, "live_step", args()));
                        if want != got {
                            failed.push(format!(
                                "{name} live_step {s:x?} -> {t:x?}:\n  {want:?}\n  {got:?}"
                            ));
                            break 'model;
                        }
                    }
                    if fault {
                        let args = || vec![state(&s), state(&t)];
                        let (want, got) = (
                            run(&a, "live_step_fault", args()),
                            run(&b, "live_step_fault", args()),
                        );
                        if want != got {
                            failed.push(format!(
                                "{name} live_step_fault {s:x?} -> {t:x?}:\n  {want:?}\n  {got:?}"
                            ));
                            break 'model;
                        }
                    }
                }
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(lively >= 20, "{lively} models with liveness atoms");
    assert!(steps > 5000, "{steps} steps");
}

/// A function per masked-test rewrite and per case it must leave alone
const MASKS: &str = r#"
pub const W: usize = 2;
pub const CHECK_DEADLOCK: bool = false;
pub const INIT_GENERATED: u64 = 0;
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub type State = [u64; W];
pub trait Sink {
    fn generated(&mut self);
    fn emit(&mut self, s: &State);
    fn overflow(&mut self);
}
pub fn successors<S: Sink>(s: &State, sink: &mut S) -> u32 {
    0
}
pub fn invariants_hold(s: &State) -> u32 {
    0
}
pub fn fingerprint(s: &State) -> u64 {
    s[0]
}

// the generated models' UNCHANGED: each field of t against the same field of s, as i64,
// joined with `&` behind a test of another kind
pub fn unchanged(s: &State, t: &State) -> bool {
    let a: u64 = (t[0] >> 4) & 7;
    let b: i64 = (a as i64) + 0;
    let c: u64 = (s[0] >> 4) & 7;
    let d: i64 = (c as i64) + 0;
    let e: bool = b == d;
    let f: u64 = (t[0] >> 61) & 7;
    let g: u64 = (s[0] >> 61) & 7;
    let h: bool = f == g;
    let i: u64 = t[1] & 255;
    let j: u64 = s[1] & 255;
    let k: bool = i == j;
    let l: u64 = (s[0] >> 7) & 1;
    let lead: bool = l < 1;
    let m: bool = lead & e;
    let n: bool = m & h;
    n & k
}

// some field changed: `!=` tests joined with `|`, one of them negated
pub fn changed(s: &State, t: &State) -> bool {
    let a: bool = ((t[0] >> 8) & 15) != ((s[0] >> 8) & 15);
    let b: bool = !(((t[0] >> 12) & 15) == ((s[0] >> 12) & 15));
    let c: bool = (t[0] & 3) != (s[0] & 3);
    (a | b) | c
}

// a field against literals: in range, out of the field's range, and through a cast to i64
// and to a wider unsigned type
pub fn literals(s: &State) -> u32 {
    let a: u64 = (s[0] >> 2) & 3;
    let b: bool = (a as i64) == 2;
    let c: bool = a == 9;
    let d: bool = ((a as u128) as i128) == 1;
    let e: bool = (s[0] >> 60) == 15;
    ((b as u32) << 3) | ((c as u32) << 2) | ((d as u32) << 1) | (e as u32)
}

// tests of one field that cannot all hold, whose `&` must stay false
pub fn clash(s: &State) -> bool {
    let a: u64 = (s[0] >> 2) & 3;
    let b: bool = a == 1;
    let c: bool = a == 2;
    let d: bool = (s[0] & 4) == 4;
    (b & c) & d
}

// overlapping masks that agree, and fields of different shapes, which do not join
pub fn overlap(s: &State, t: &State) -> bool {
    let a: bool = (s[0] & 12) == 4;
    let b: bool = ((s[0] >> 2) & 1) == 1;
    let c: bool = ((t[0] >> 1) & 3) == ((s[0] >> 2) & 3);
    (a & b) & c
}

// a word written between two tests is no word
pub fn rewritten(s: &State) -> bool {
    let mut w: u64 = s[0];
    let a: bool = ((w >> 4) & 3) == 1;
    w = s[1];
    let b: bool = ((w >> 4) & 3) == 1;
    a & b
}

// a short-circuit chain with an operand that may panic keeps its order
pub fn guarded(s: &State, t: &State) -> bool {
    let z = [0u64; 1];
    let a: bool = (t[0] & 3) == (s[0] & 3);
    let b: bool = (t[0] & 12) == (s[0] & 12);
    a && z[(s[0] & 1) as usize] == 0 && b
}

// signed words are not words
pub fn signed(x: i64, y: i64) -> bool {
    ((x >> 3) & 7) == ((y >> 3) & 7)
}
"#;

#[test]
fn masked_tests_keep_the_meaning() {
    let m = warpspec_lir::lower(MASKS).expect("the cases lower");
    let o = optimize(&m);
    let (a, b) = (Interp::new(&m).unwrap(), Interp::new(&o).unwrap());
    let text = |f: &str| format!("{:?}", o.func(f).expect("a function").body);
    // pairs of words that agree on most fields, and some on none
    let mut x = 0x2545_f491_4f6c_dd1du64;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let mut pairs = Vec::new();
    for k in 0..4000 {
        let s = [next(), next()];
        let t = match k % 4 {
            0 => s,
            1 => [s[0] ^ (1 << (next() % 64)), s[1]],
            2 => [s[0], s[1] ^ (1 << (next() % 64))],
            _ => [next(), next()],
        };
        pairs.push((s, t));
    }
    let (mut seen_true, mut seen_false) = (0, 0);
    for (s, t) in &pairs {
        for (f, args) in [
            ("unchanged", vec![state(s), state(t)]),
            ("changed", vec![state(s), state(t)]),
            ("overlap", vec![state(s), state(t)]),
            ("guarded", vec![state(s), state(t)]),
            ("literals", vec![state(s)]),
            ("clash", vec![state(s)]),
            ("rewritten", vec![state(s)]),
        ] {
            let want = a.call(f, &mut args.clone(), None);
            let got = b.call(f, &mut args.clone(), None);
            assert_eq!(want, got, "{f}({s:x?}, {t:x?})");
            match want {
                Ok(Value::Bool(true)) => seen_true += 1,
                Ok(Value::Bool(false)) => seen_false += 1,
                _ => {}
            }
        }
        for (p, q) in [(s[0] as i64, t[0] as i64), (s[0] as i64, s[0] as i64)] {
            let args = || {
                vec![
                    Value::int(Int::I64, i128::from(p)),
                    Value::int(Int::I64, i128::from(q)),
                ]
            };
            assert_eq!(
                a.call("signed", &mut args(), None),
                b.call("signed", &mut args(), None)
            );
        }
    }
    assert!(
        seen_true > 1000 && seen_false > 1000,
        "{seen_true} true, {seen_false} false"
    );

    // UNCHANGED joins into one test of each word pair, with no shift left
    let u = text("unchanged");
    assert_eq!(u.matches("Shr").count(), 1, "{u}");
    assert_eq!(u.matches("BitXor").count(), 2, "{u}");
    // the `!=` tests join through `|` and the negation into one
    let c = text("changed");
    assert_eq!(c.matches("BitXor").count(), 1, "{c}");
    assert!(!c.contains("Shr") && !c.contains("Not"), "{c}");
    // each literal test reads the word itself, but the one no field value reaches
    let l = text("literals");
    assert_eq!(l.matches("Shr").count(), 1, "{l}");
    // inconsistent tests stay apart (the third joins the first), and a written word, a signed one and a panicking
    // operand of a short-circuit chain keep their shape
    assert_eq!(text("clash").matches("Eq").count(), 2, "{}", text("clash"));
    assert_eq!(
        text("rewritten").matches("Shr").count(),
        2,
        "{}",
        text("rewritten")
    );
    assert!(text("signed").contains("Shr"), "{}", text("signed"));
    assert_eq!(
        text("guarded").matches("Eq").count(),
        3,
        "{}",
        text("guarded")
    );
}

/// `probe` with `f0` the `&` of two Booleans and each `f{i}` the `&` of `f{i-1}` with itself,
/// `fields` likewise over two tests of one word, then a third, and `kept` with a call in each
/// link, which no flatten takes: chains whose paths through their locals double at each one
fn shared_chains(depth: usize) -> String {
    let mut src = String::from(
        r#"
pub const W: usize = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INIT_GENERATED: u64 = 0;
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub type State = [u64; W];
pub trait Sink {
    fn generated(&mut self);
    fn emit(&mut self, s: &State);
    fn overflow(&mut self);
}
pub fn successors<S: Sink>(s: &State, sink: &mut S) -> u32 {
    0
}
pub fn invariants_hold(s: &State) -> u32 {
    0
}
pub fn fingerprint(s: &State) -> u64 {
    s[0]
}
fn leaf(a: bool) -> bool {
    a
}
"#,
    );
    for (name, params, first, step, last) in [
        ("probe", "a: bool, b: bool", "a & b", "", ""),
        (
            "fields",
            "s: &State",
            "(((s[0] >> 4) & 3) == 1) & (((s[0] >> 8) & 3) == 2)",
            "",
            " & (((s[0] >> 12) & 1) == 1)",
        ),
        ("kept", "a: bool, b: bool", "leaf(a) & b", " & leaf(a)", ""),
    ] {
        writeln!(
            src,
            "pub fn {name}({params}) -> bool {{\n    let f0: bool = {first};"
        )
        .unwrap();
        for x in 1..=depth {
            writeln!(src, "    let f{x}: bool = (f{} & f{}){step};", x - 1, x - 1).unwrap();
        }
        writeln!(src, "    f{depth}{last}\n}}").unwrap();
    }
    src
}

#[test]
fn shared_chains_optimize_in_linear_time() {
    let m = warpspec_lir::lower(&shared_chains(26)).expect("the chains lower");
    let started = std::time::Instant::now();
    let o = optimize(&m);
    let took = started.elapsed();
    // 2^26 paths through the locals: flattening each path took minutes and gigabytes, and a
    // chain no flatten takes repeated its refused descent on each path
    assert!(
        took < std::time::Duration::from_secs(1),
        "optimizing took {took:?}"
    );
    let (a, b) = (Interp::new(&m).unwrap(), Interp::new(&o).unwrap());
    for f in ["probe", "kept"] {
        for (x, y) in [(true, true), (true, false), (false, true), (false, false)] {
            let args = || vec![Value::Bool(x), Value::Bool(y)];
            let want = a.call(f, &mut args(), None);
            assert_eq!(want, Ok(Value::Bool(x && y)), "{f}({x}, {y})");
            assert_eq!(b.call(f, &mut args(), None), want, "{f}({x}, {y})");
        }
    }
    let mut held = 0;
    for w in 0..1u64 << 13 {
        let want = a.call("fields", &mut [state(&[w])], None);
        let holds = (w >> 4) & 3 == 1 && (w >> 8) & 3 == 2 && (w >> 12) & 1 == 1;
        assert_eq!(want, Ok(Value::Bool(holds)), "fields({w:#x})");
        assert_eq!(
            b.call("fields", &mut [state(&[w])], None),
            want,
            "fields({w:#x})"
        );
        held += usize::from(holds);
    }
    assert_eq!(held, 256);
    // the three tests of the word still join into one through the shared locals
    let f = format!("{:?}", o.func("fields").expect("fields").body);
    assert_eq!(f.matches("Shr").count(), 0, "{f}");
}
