//! `warpspec_lir::opt` against the interpreter: every checked-in model (model/gen) gives the
//! same fingerprint, invariant code, successors, sink calls and panics, optimized or not, on
//! reachable states and on those states with random bits flipped; and a set of functions
//! written to hit each rewrite (a fold, a forwarded local, an identity, a constant branch,
//! dead code) gives the same results on every argument while the rewrite visibly happens

#[path = "support/pipeline_fixtures.rs"]
pub mod fixtures;

use std::collections::{HashSet, VecDeque};
use std::path::Path;

use warpspec_lir::CheckCoverage;
use warpspec_lir::interp::{self, Interp, Value};
use warpspec_lir::ir::{Block, Expr, ExprKind, Int, Liveness, Module, Stmt};
use warpspec_lir::opt::{optimize, simplify};

fn root() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

/// The checked-in models whose names `keep` takes
fn models(keep: impl Fn(&str) -> bool) -> Vec<(String, Module)> {
    let mut paths: Vec<_> = std::fs::read_dir(root().join("model/gen"))
        .expect("model/gen")
        .map(|e| e.expect("an entry").path())
        .collect();
    paths.sort();
    paths
        .iter()
        .map(|p| p.file_stem().expect("a name").to_string_lossy())
        .filter(|name| keep(name))
        .map(|name| {
            // its trace walks too, which the backends optimize with the rest
            let m = fixtures::probe(&name).into_executable();
            (name.into_owned(), m)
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
fn optimization_preserves_the_three_initial_steps() {
    use Call::{Emit, Generated};

    let m = fixtures::probe("trace_samelevel").into_executable();
    let optimized = optimize(&m);
    let init = &m.meta.init;
    assert_eq!(init.len() as u64, m.meta.words);
    let raw = outcome(&Interp::new(&m).unwrap(), init);
    assert_eq!(raw[2].0, Ok(Value::Int(Int::U32, 3)));
    assert!(matches!(
        raw[2].1.as_slice(),
        [Generated, Emit(_), Generated, Emit(_), Generated, Emit(_)]
    ));
    assert_eq!(outcome(&Interp::new(&optimized).unwrap(), init), raw);
}

#[test]
fn every_model_means_the_same_optimized() {
    let (mut failed, mut states, mut shrunk, mut grew) = (Vec::new(), 0, 0, Vec::new());
    let all = models(|_| true);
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

#[test]
fn folding_keeps_panics_and_short_circuit_order() {
    let m = traps();
    let o = optimize(&m);
    for module in [&m, &o] {
        let it = Interp::new(module).unwrap();
        let run = |f, x| it.call(f, &mut [Value::Int(Int::U64, x)], None);
        assert_eq!(run("dead_in_bounds", 4), Ok(Value::Int(Int::U64, 7)));
        assert_eq!(run("guarded_oob", 0), Ok(Value::Int(Int::U64, 0)));
        for name in ["dead_oob", "dead_oob_inner", "guarded_oob", "tabled_oob"] {
            assert!(
                run(name, 4)
                    .unwrap_err()
                    .to_string()
                    .contains("index out of bounds")
            );
        }
    }
}
/// Words of zeros, the atom bits a liveness atom function writes into
fn zeros(n: u64) -> Value {
    Value::Array((0..n).map(|_| Value::Int(Int::U64, 0)).collect())
}

const BYZANTINE_AGREEMENT: &str = "live_aba_asyn_byz";

/// Every liveness atom of a model gives the same bits and errors optimized or not: each state
/// atom on reachable states (initial or not) and each step atom on a step to each successor
/// and to it with each bit flipped, real or not, as the masked tests rewrite them most
#[test]
fn every_models_liveness_atoms_mean_the_same_optimized() {
    let (mut failed, mut steps, mut lively) = (Vec::new(), 0, 0);
    let mut byzantine_steps = 0;
    for (name, m) in &models(|name| name.starts_with("live_")) {
        let Liveness::Lowered(live) = &m.live else {
            panic!("{name} has no liveness atoms");
        };
        let byzantine = name == BYZANTINE_AGREEMENT;
        if byzantine {
            let meta = live.meta().unwrap();
            assert_eq!(
                (meta.state_atoms, meta.step_atoms, meta.checks.len()),
                (7, 1, 3)
            );
            assert_eq!(
                meta.atom_names,
                [
                    "fairness 0 (WF): ENABLED <<A>>_v",
                    "Unforg_Ltl: state predicate 0",
                    "Unforg_Ltl: state predicate 1",
                    "Corr_Ltl: state predicate 2",
                    "Corr_Ltl: state predicate 3",
                    "Agreement_Ltl: state predicate 4",
                    "Agreement_Ltl: state predicate 5",
                    "fairness 0 (WF): <<A>>_v",
                ]
            );
        }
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
        // Check a bounded sample for the Byzantine model's large state and action space.
        // The remaining models still run the full liveness sweep.
        'model: for s in sample(m, &a, if byzantine { 1 } else { 120 }) {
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
                .take(if byzantine { 1 } else { 6 })
                .collect();
            for t in succ {
                let flips = (0..64 * t.len()).map(|bit| {
                    let mut flipped = t.clone();
                    flipped[bit / 64] ^= 1 << (bit % 64);
                    flipped
                });
                for t in [t.clone(), s.clone()]
                    .into_iter()
                    .chain(flips.take(if byzantine { 1 } else { 64 * t.len() }))
                {
                    steps += 1;
                    byzantine_steps += usize::from(byzantine);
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
    assert!(
        byzantine_steps >= 3,
        "Byzantine successor and stuttering atoms were not checked"
    );
    assert!(steps > 5000, "{steps} steps");
}

/// `probe` with `f0` the `&` of two Booleans and each `f{i}` the `&` of `f{i-1}` with itself,
/// `fields` likewise over two tests of one word, then a third, and `kept` with a call in each
/// link, which no flatten takes: chains whose paths through their locals double at each one
fn shared_chains(depth: usize) -> Module {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedArg, StagedVal as V},
        ir::{Pass, Ty},
    };
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    m.func("leaf", Ty::Bool, false, |f| {
        let x = f.param("x", Ty::Bool, Pass::Value)?;
        f.body().ret(x.get())
    })
    .unwrap();
    for name in ["probe", "kept", "fields"] {
        m.func(name, Ty::Bool, false, |f| {
            let fields = name == "fields";
            let pair = if fields {
                let s = f.param("s", Ty::Array(Box::new(Ty::Int(Int::U64)), 1), Pass::Ref)?;
                let field = |off, mask, want| {
                    s.get()
                        .index(V::u64(0))?
                        .shift_right(V::u32(off))?
                        .bit_and(V::u64(mask))?
                        .eq(V::u64(want))
                };
                (field(4, 3, 1)?, field(8, 3, 2)?, Some(field(12, 1, 1)?))
            } else {
                (
                    f.param("a", Ty::Bool, Pass::Value)?.get(),
                    f.param("b", Ty::Bool, Pass::Value)?.get(),
                    None,
                )
            };
            let (a, b, last) = pair;
            let mut block = f.body();
            let leaf = || vec![StagedArg::value(a.clone())];
            let first = if name == "kept" {
                block.call("leaf", leaf())?
            } else {
                a.clone()
            };
            let mut x = block.let_val("f0", first.bit_and(b)?)?;
            for n in 1..=depth {
                let mut v = x.get().bit_and(x.get())?;
                if name == "kept" {
                    v = v.bit_and(block.call("leaf", leaf())?)?;
                }
                x = block.let_val(&format!("f{n}"), v)?;
            }
            block.ret(if let Some(y) = last {
                x.get().bit_and(y)?
            } else {
                x.get()
            })
        })
        .unwrap();
    }
    m.finish().unwrap()
}

#[test]
fn shared_chains_optimize_in_linear_time() {
    let m = shared_chains(26);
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
    assert!(size(&o.func("fields").unwrap().body) < size(&m.func("fields").unwrap().body));
    let f = format!("{:?}", o.func("fields").expect("fields").body);
    assert_eq!(f.matches("Shr").count(), 0, "{f}");
}

/// Mask fusion must preserve overlapping fields, writes and short-circuit traps
#[test]
fn masked_tests_keep_the_meaning() {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V},
        ir::{Pass, Ty},
    };
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let u = Ty::Int(Int::U64);
    let field = |x: V, shift, mask| x.shift_right(V::u32(shift))?.bit_and(V::u64(mask));
    for name in [
        "unchanged",
        "changed",
        "clash",
        "overlap",
        "rewritten",
        "guarded",
    ] {
        m.func(name, Ty::Bool, false, |f| {
            let x = f.param("x", u.clone(), Pass::Value)?.get();
            let y = f.param("y", u.clone(), Pass::Value)?.get();
            let mut b = f.body();
            let same = |k, mask| field(x.clone(), k, mask)?.eq(field(y.clone(), k, mask)?);
            let result = match name {
                "unchanged" => same(0, 3)?.bit_and(same(8, 15)?)?.bit_and(same(61, 7)?)?,
                "changed" => same(0, 3)?
                    .logical_not()?
                    .bit_or(same(8, 15)?.logical_not()?)?,
                "clash" => field(x.clone(), 2, 3)?
                    .eq(V::u64(1))?
                    .bit_and(field(x, 2, 3)?.eq(V::u64(2))?)?,
                "overlap" => field(x.clone(), 2, 3)?
                    .eq(V::u64(1))?
                    .bit_and(field(x.clone(), 2, 1)?.eq(V::u64(1))?)?
                    .bit_and(field(y, 1, 3)?.eq(field(x, 2, 3)?)?)?,
                "rewritten" => {
                    let w = b.let_val("w", x)?;
                    let a = b.let_val("a", field(w.get(), 4, 3)?.eq(V::u64(1))?)?;
                    b.assign_local(&w, y)?;
                    a.get().bit_and(field(w.get(), 4, 3)?.eq(V::u64(1))?)?
                }
                _ => {
                    let z = b.let_val("z", V::fill(V::u64(0), 1))?;
                    same(0, 3)?
                        .and(
                            z.get()
                                .index(x.clone().bit_and(V::u64(1))?)?
                                .eq(V::u64(0))?,
                        )?
                        .and(same(2, 3)?)?
                }
            };
            b.ret(result)
        })
        .unwrap();
    }
    let raw = m.finish().unwrap();
    let optimized = optimize(&raw);
    for m in [&raw, &optimized] {
        let it = Interp::new(m).unwrap();
        for x in 0..256u64 {
            for diff in [0, 1, 4, 16, 256, 1 << 63, u64::MAX] {
                let y = x ^ diff;
                let call = |name| {
                    it.call(
                        name,
                        &mut [
                            Value::int(Int::U64, x.into()),
                            Value::int(Int::U64, y.into()),
                        ],
                        None,
                    )
                };
                for (name, expected) in [
                    ("unchanged", diff & (3 | 0xf00 | (7 << 61)) == 0),
                    ("changed", diff & 0xf03 != 0),
                    ("clash", false),
                    ("overlap", x & 12 == 4 && y & 6 == 2),
                    ("rewritten", x & 48 == 16 && y & 48 == 16),
                ] {
                    assert_eq!(call(name), Ok(Value::Bool(expected)), "{name}({x},{y})");
                }
                if diff & 3 == 0 && x & 1 == 1 {
                    assert!(matches!(call("guarded"), Err(interp::Error::Panic(_))));
                } else {
                    assert_eq!(call("guarded"), Ok(Value::Bool(diff & 15 == 0)));
                }
            }
        }
    }
}

/// Dead writes and short-circuited reads whose indices fold to constants
fn traps() -> warpspec_lir::VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V},
        ir::{Int, Pass, Ty},
    };
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let ty = Ty::Int(Int::U64);
    for name in [
        "dead_oob",
        "dead_oob_inner",
        "dead_in_bounds",
        "guarded_oob",
        "tabled_oob",
    ] {
        m.func(name, ty.clone(), false, |f| {
            let x = f.param("x", ty.clone(), Pass::Value)?.get();
            let mut b = f.body();
            let i = x
                .clone()
                .bit_and(V::u64(0))?
                .wrapping_add(V::u64(if name == "dead_oob_inner" { 2 } else { 1 }))?;
            let a = b.let_val("a", V::fill(V::u64(0), 1))?;
            match name {
                "guarded_oob" | "tabled_oob" => {
                    let read = a.get().index(i)?.eq(V::u64(0))?;
                    let cond = if name == "guarded_oob" {
                        x.ne(V::u64(0))?.and(read)?
                    } else {
                        read.and(V::bool(false))?
                    };
                    b.ret(cond.cast(Int::U64)?)
                }
                "dead_oob" => {
                    b.assign(a.place().index(i)?, V::u64(42))?;
                    b.ret(V::u64(7))
                }
                _ => {
                    let g = b.let_val("g", V::fill(V::fill(V::u64(0), 2), 1))?;
                    b.assign(g.place().index(V::u64(0))?.index(i)?, x)?;
                    b.ret(V::u64(7))
                }
            }
        })
        .unwrap();
    }
    warpspec_lir::verify(m.finish().unwrap()).unwrap()
}
