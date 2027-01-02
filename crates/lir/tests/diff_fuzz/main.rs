//! Cross-backend differential tests for warpspec-lir: every curated and randomly generated
//! device function, on every argument row, must give the same bits under rustc (release
//! semantics, the ground truth), the reference interpreter (on the module as lowered and as
//! `warpspec_lir::opt::optimize` rewrites it), and the MSL and CUDA C++ the emitter writes,
//! both built for the host with UBSan and ASan so any C++ undefined behavior fails the run.
//! MSL's 128-bit integers are its prelude's two-word structs. The checked-in models'
//! searches also run under the sanitizers in both dialects.
//!
//! The random cases come from a seeded generator: `WARPSPEC_LIR_FUZZ_SEED` picks the seed
//! (a fixed one by default) and `WARPSPEC_LIR_FUZZ_CASES` how many (a few hundred by default,
//! so a test run takes seconds; a nightly run can ask for 10,000 or more)

#![cfg(unix)]

mod backends;
mod case;
mod curated;
mod random;
mod sequencing;
mod traces;

#[path = "../support/pipeline_fixtures.rs"]
pub mod fixtures;

use std::collections::HashSet;
use std::path::{Path, PathBuf};

use warpspec_lir::CheckCoverage;
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::{Dialect, GpuModule, emit, verify_probe};

use backends::{c_family, c_head, device_source, interp, rust_emit, rustc, sanitized, scratch};
use case::Case;

const DEFAULT_SEED: u64 = 0x5eed_1a5e_d1ff_f022;
const DEFAULT_CASES: usize = 300;
/// Cases per build, so a large run compiles in parallel pieces of bounded size
const BATCH: usize = 1000;

fn env_num(name: &str) -> Option<u64> {
    let v = std::env::var(name).ok()?;
    let v = v.trim();
    let parsed = match v.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => v.parse(),
    };
    Some(parsed.unwrap_or_else(|_| panic!("{name}={v} is not a number")))
}

/// Compare each row against rustc on every backend
fn differ(cases: &[Case], tag: &str) -> Vec<String> {
    let names: HashSet<&str> = cases.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(names.len(), cases.len(), "case names repeat");
    let src = device_source(cases);
    let dir = scratch(&format!("diff-{tag}"));
    std::fs::write(dir.join("device.rs"), &src).unwrap();
    let m = verify_probe(case::module(cases)).unwrap_or_else(|e| panic!("{tag}: verify: {e}"));
    let (want, emitted_rs, cuda, msl, it) = std::thread::scope(|s| {
        let want = s.spawn(|| rustc(cases, &dir));
        let emitted_rs = s.spawn(|| rust_emit(&m, cases, &dir));
        let cuda = s.spawn(|| c_family(Dialect::Cuda, &m, cases, &dir));
        let msl = s.spawn(|| c_family(Dialect::Msl, &m, cases, &dir));
        let it = interp(&m, cases);
        let opt = interp(&warpspec_lir::opt::optimize(&m), cases);
        (
            want.join().unwrap(),
            emitted_rs.join().unwrap(),
            cuda.join().unwrap(),
            msl.join().unwrap(),
            (it, opt),
        )
    });
    let (it, opt) = it;
    let want = want.unwrap_or_else(|e| panic!("{tag}: {e}"));
    let emitted_rs = emitted_rs.unwrap_or_else(|e| panic!("{tag}: rust_emit: {e}"));
    let cuda = cuda.unwrap_or_else(|e| panic!("{tag}: CUDA: {e}"));
    let msl = msl.unwrap_or_else(|e| panic!("{tag}: MSL: {e}"));
    let mut bad = Vec::new();
    for (ci, c) in cases.iter().enumerate() {
        let mut seen = HashSet::new();
        for (k, row) in c.rows.iter().enumerate() {
            let w = want.get(&(ci, k)).cloned();
            let got = [
                ("interp", it.get(&(ci, k)).cloned()),
                ("interp of the optimized IR", opt.get(&(ci, k)).cloned()),
                ("rust_emit", emitted_rs.get(&(ci, k)).cloned()),
                ("cuda", cuda.get(&(ci, k)).cloned()),
                ("msl", msl.get(&(ci, k)).cloned()),
            ];
            for (who, g) in got {
                if g != w && seen.insert(who) {
                    let show = |v: &Option<Result<u128, String>>| match v {
                        Some(Ok(b)) => format!("{b:#x}"),
                        Some(Err(e)) => e.clone(),
                        None => "no result".into(),
                    };
                    bad.push(format!(
                        "{}: {who} gives {} where rustc gives {} for args {row:?}\n{}",
                        c.name,
                        show(&g),
                        show(&w),
                        c.src
                    ));
                }
            }
        }
    }
    if bad.is_empty() {
        let _ = std::fs::remove_dir_all(&dir);
    }
    bad
}

fn check(cases: &[Case], tag: &str) {
    let bad = differ(cases, tag);
    assert!(
        bad.is_empty(),
        "{} disagreement(s) with rustc (first 20):\n\n{}",
        bad.len(),
        bad.iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n\n")
    );
}

#[test]
fn curated_matrix_agrees_across_backends() {
    let cases = curated::all();
    assert!(cases.len() > 500, "{}", cases.len());
    check(&cases, "curated");
}

#[test]
fn random_programs_agree_across_backends() {
    let seed = env_num("WARPSPEC_LIR_FUZZ_SEED").unwrap_or(DEFAULT_SEED);
    let count = env_num("WARPSPEC_LIR_FUZZ_CASES").map_or(DEFAULT_CASES, |n| n as usize);
    let cases = random::cases(seed, count, "r", 24);
    let batches: Vec<&[Case]> = cases.chunks(BATCH).collect();
    let bad: Vec<String> = std::thread::scope(|s| {
        let hs: Vec<_> = batches
            .iter()
            .enumerate()
            .map(|(b, batch)| s.spawn(move || differ(batch, &format!("random-{seed:x}-{b}"))))
            .collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(
        bad.is_empty(),
        "seed {seed:#x}: {} disagreement(s) with rustc (first 20); rerun with WARPSPEC_LIR_FUZZ_SEED={seed:#x}\n\n{}",
        bad.len(),
        bad.iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n\n")
    );
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

use fixtures::probe as model;

/// The search's JSON line from the model's `d` code built for the host under the
/// sanitizers with tests/host/bfs.h
fn sanitized_search(name: &str, d: Dialect, dir: &Path) -> String {
    let m = model(name);
    let code = emit(&GpuModule::try_from(m.clone()).expect("a GPU module"), d).expect("emits");
    let words = m.meta.words;
    let init: Vec<String> = m.meta.init.iter().map(|w| format!("{w}ull")).collect();
    let tu = format!(
        "{head}{code}\n#define WS_NINIT {n}ull\n#define WS_INIT_GENERATED {gen}ull\nstatic const unsigned long long ws_init_words[] = {{{init}}};\n#include \"{bfs}\"\n",
        head = c_head(d, words),
        bfs = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/host/bfs.h")
            .display(),
        n = m.meta.init.len() as u64 / words,
        gen = m.meta.init_generated,
        init = init.join(", "),
    );
    let exe = format!("{name}-{d:?}").to_lowercase();
    sanitized(&tu, dir, &exe)
        .unwrap_or_else(|e| panic!("{name} {d:?}: {e}"))
        .trim()
        .to_string()
}

fn tlc_line((d, g, depth): (u64, u64, u64)) -> String {
    format!("{{\"distinct\":{d},\"generated\":{g},\"depth\":{depth},\"stop\":\"none\",\"code\":0}}")
}

#[test]
fn model_searches_are_free_of_undefined_behavior() {
    let dir = scratch("sanitized-bfs");
    let models = [
        ("ewd998big_n2", (16354, 83308, 35)),
        ("lm_c6", (724274, 2729079, 61)),
        ("kvs_small", (3409605, 56349379, 23)),
    ];
    std::thread::scope(|s| {
        let hs: Vec<_> = models
            .iter()
            .flat_map(|&(name, want)| {
                [Dialect::Msl, Dialect::Cuda].map(|d| {
                    let dir = &dir;
                    s.spawn(move || (name, d, want, sanitized_search(name, d, dir)))
                })
            })
            .collect();
        for h in hs {
            let (name, d, want, line) = h.join().unwrap();
            assert_eq!(line, tlc_line(want), "{name} {d:?}");
        }
    });
    let _ = std::fs::remove_dir_all(&dir);
}

/// A BFS over the interpreter, as tests/host/bfs.h runs one
#[derive(Default)]
struct Collect {
    out: Vec<Value>,
    generated: u64,
    overflow: bool,
}

impl Sink for Collect {
    fn generated(&mut self) {
        self.generated += 1;
    }
    fn overflow(&mut self) {
        self.overflow = true;
    }
    fn emit(&mut self, state: Value) {
        self.out.push(state);
    }

    fn pruned(&mut self, _: u32) {
        unreachable!("a model lowered without its pruned checks reports no pruned state")
    }
}

fn u64_of(v: &Value) -> u64 {
    v.bits().expect("an integer") as u64
}

#[test]
fn interpreter_searches_to_tlc_counts() {
    let m = model("ewd998big_n2");
    let it = Interp::new(&m).expect("constants evaluate");
    let w = m.meta.words as usize;
    let state = |ws: &[u64]| {
        Value::Array(
            ws.iter()
                .map(|&x| Value::Int(warpspec_lir::ir::Int::U64, i128::from(x)))
                .collect(),
        )
    };
    let mut seen = HashSet::new();
    let mut cur = Vec::new();
    for s in m.meta.init.chunks(w) {
        let s = state(s);
        let fp = u64_of(&it.call("fingerprint", &mut [s.clone()], None).unwrap());
        if seen.insert(fp) {
            assert_eq!(
                u64_of(&it.call("invariants_hold", &mut [s.clone()], None).unwrap()),
                0
            );
            cur.push(s);
        }
    }
    let (mut generated, mut depth) = (m.meta.init_generated, u64::from(!cur.is_empty()));
    while !cur.is_empty() {
        let mut next = Vec::new();
        for s in &cur {
            let mut k = Collect::default();
            it.call("successors", &mut [s.clone()], Some(&mut k))
                .unwrap();
            generated += k.generated;
            assert!(!k.overflow);
            for t in k.out {
                let fp = u64_of(&it.call("fingerprint", &mut [t.clone()], None).unwrap());
                if seen.insert(fp) {
                    assert_eq!(
                        u64_of(&it.call("invariants_hold", &mut [t.clone()], None).unwrap()),
                        0
                    );
                    next.push(t);
                }
            }
        }
        if !next.is_empty() {
            depth += 1;
        }
        cur = next;
    }
    assert_eq!((seen.len() as u64, generated, depth), (16354, 83308, 35));
}

/// The interpreter holds a module to what a C-family backend relies on
#[test]
fn interpreter_reports_panics_fuel_and_malformed_ir() {
    use warpspec_lir::{
        build::StagedVal as V,
        ir::{Int, Pass, Ty},
    };
    let mut b = case::builder(&[]);
    let i = Ty::Int(Int::I32);
    let u = Ty::Int(Int::U32);
    let wide = Ty::Int(Int::I64);
    b.func("floor", wide.clone(), false, |f| {
        let a = f.param("a", wide.clone(), Pass::Value)?;
        let d = f.param("b", wide, Pass::Value)?;
        f.body().ret(V::intrinsic(
            warpspec_lir::ir::Intrinsic::DivEuclid,
            vec![a.get(), d.get()],
        )?)
    })
    .unwrap();
    b.func("div", i.clone(), false, |f| {
        let a = f.param("a", i.clone(), Pass::Value)?;
        let d = f.param("b", i, Pass::Value)?;
        f.body().ret(a.get().div_trunc(d.get())?)
    })
    .unwrap();
    b.func("spin", u.clone(), false, |f| {
        let a = f.param("a", u.clone(), Pass::Value)?;
        let mut b = f.body();
        b.while_loop(V::bool(true), |b| {
            b.assign(a.place(), a.get().wrapping_add(V::u32(1))?)
        })?;
        b.ret(a.get())
    })
    .unwrap();
    b.func("at", u.clone(), false, |f| {
        let a = f.param("a", Ty::Int(Int::U64), Pass::Value)?;
        f.body().ret(V::fill(V::u32(0), 8).index(a.get())?)
    })
    .unwrap();
    b.func("bump2", Ty::Unit, false, |f| {
        let x = f.param("x", u, Pass::RefMut)?;
        let mut b = f.body();
        b.assign(x.place(), x.get().wrapping_add(V::u32(2))?)?;
        b.ret_unit()
    })
    .unwrap();
    let m = b.finish().unwrap();
    let it = Interp::new(&m).unwrap().with_fuel(10_000);
    let i32_ = |v: i128| Value::Int(warpspec_lir::ir::Int::I32, v);
    let i64_ = |v: i64| Value::Int(warpspec_lir::ir::Int::I64, i128::from(v));
    let overflow = it
        .call("floor", &mut [i64_(i64::MIN), i64_(-1)], None)
        .unwrap_err();
    assert!(overflow.to_string().contains("overflow"), "{overflow}");
    let e = it.call("div", &mut [i32_(1), i32_(0)], None).unwrap_err();
    assert!(e.to_string().contains("divide by zero"), "{e}");
    let e = it
        .call("div", &mut [i32_(i32::MIN.into()), i32_(-1)], None)
        .unwrap_err();
    assert!(e.to_string().contains("overflow"), "{e}");
    assert_eq!(it.call("div", &mut [i32_(-7), i32_(2)], None), Ok(i32_(-3)));
    let e = it
        .call(
            "spin",
            &mut [Value::Int(warpspec_lir::ir::Int::U32, 0)],
            None,
        )
        .unwrap_err();
    assert_eq!(e, warpspec_lir::interp::Error::OutOfFuel);
    let e = it
        .call("at", &mut [Value::Int(warpspec_lir::ir::Int::U64, 8)], None)
        .unwrap_err();
    assert!(e.to_string().contains("index out of bounds"), "{e}");
    // a &mut argument is written back
    let mut args = [Value::Int(warpspec_lir::ir::Int::U32, 40)];
    it.call("bump2", &mut args, None).unwrap();
    assert_eq!(args[0], Value::Int(warpspec_lir::ir::Int::U32, 42));

    // an exit that skips a labeled block is refused, as the C-family emitter refuses it
    let mut bad = m.clone();
    let f = bad.funcs.iter_mut().find(|f| f.name == "div").unwrap();
    f.labels = 2;
    let body = std::mem::take(&mut f.body);
    use warpspec_lir::ir::{Block, Label, Stmt};
    f.body = Block {
        stmts: vec![Stmt::Labeled {
            label: Label(0),
            body: Block {
                stmts: vec![Stmt::Labeled {
                    label: Label(1),
                    body: Block {
                        stmts: vec![Stmt::Exit {
                            label: Label(0),
                            value: None,
                        }],
                    },
                }],
            },
        }]
        .into_iter()
        .chain(body.stmts)
        .collect(),
    };
    let it = Interp::new(&bad).unwrap();
    let e = it.call("div", &mut [i32_(1), i32_(1)], None).unwrap_err();
    assert!(e.to_string().contains("innermost"), "{e}");
    let err = verify_probe(bad).unwrap_err().to_string();
    assert!(err.contains("innermost"), "{err}");
}

/// Every checked-in model's code in each dialect it lowers to compiles as host C++
#[test]
fn every_model_compiles_as_host_cpp() {
    let mut names: Vec<String> = std::fs::read_dir(root().join("model/gen"))
        .expect("model/gen")
        .filter_map(|e| Some(e.ok()?.path().file_stem()?.to_string_lossy().into_owned()))
        .collect();
    names.sort();
    let dir = scratch("models-cpp");
    let failed: Vec<String> = std::thread::scope(|s| {
        let hs: Vec<_> = names
            .iter()
            .flat_map(|name| {
                [Dialect::Msl, Dialect::Cuda].map(|d| {
                    let dir = &dir;
                    s.spawn(move || {
                        let m=model(name);
                        // MSL refuses a model that needs 128-bit integers
                        let code = emit(&GpuModule::try_from(m.clone()).ok()?, d).ok()?;
                        let key = match d {
                            Dialect::Msl => "ulong key; fingerprint(s, key)",
                            Dialect::Cuda => "ws_u64 key; fingerprint(s, key)",
                        };
                        let tu = format!(
                            "{}{code}\ntemplate <typename T> struct ws_probe_sink {{ void generated() {{}} void overflow() {{}} void emit(const T&) {{}} }};\nint main() {{ State s{{}}; ws_probe_sink<State> k; {key}; return (int)(successors(s, k) + invariants_hold(s) + key + CHECK_DEADLOCK); }}\n",
                            c_head(d, m.meta.words)
                        );
                        let src = dir.join(format!("{name}-{d:?}.cpp"));
                        std::fs::write(&src, tu).unwrap();
                        let out = std::process::Command::new(backends::cxx())
                            .args(["-std=c++17", "-fsyntax-only", "-w", "-fsigned-char"])
                            .arg(&src)
                            .output()
                            .expect("run the C++ compiler");
                        (!out.status.success()).then(|| {
                            format!("{name} {d:?}:\n{}", String::from_utf8_lossy(&out.stderr))
                        })
                    })
                })
            })
            .collect();
        hs.into_iter().filter_map(|h| h.join().unwrap()).collect()
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn interpreter_bounds_recursion_and_nested_blocks() {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedArg as A, StagedVal as V},
        interp::Error,
        ir::{Block, ExprKind, Int::U32, Pass, Stmt, Ty},
    };
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let u = Ty::Int(U32);
    m.declare_func("down", vec![(Pass::Value, u.clone())], u.clone(), false)
        .unwrap();
    m.func("down", u, false, |f| {
        let x = f.param("x", Ty::Int(U32), Pass::Value)?;
        let mut b = f.body();
        b.if_then(x.get().eq(V::u32(0))?, |b| b.ret(V::u32(7)))?;
        b.ret(b.call("down", vec![A::value(x.get().wrapping_sub(V::u32(1))?)])?)
    })
    .unwrap();
    m.declare_func(
        "sum",
        vec![(Pass::Value, Ty::Int(U32))],
        Ty::Int(U32),
        false,
    )
    .unwrap();
    m.func("sum", Ty::Int(U32), false, |f| {
        let x = f.param("x", Ty::Int(U32), Pass::Value)?;
        let mut b = f.body();
        b.if_then(x.get().eq(V::u32(0))?, |b| b.ret(V::u32(0)))?;
        let below = b.call("sum", vec![A::value(x.get().wrapping_sub(V::u32(1))?)])?;
        b.ret(V::u32(1).wrapping_add(below.wrapping_mul(V::u32(3))?)?)
    })
    .unwrap();
    let m = m.finish().unwrap();
    let run = |f: &'static str, m: &warpspec_lir::ir::Module, x: u32| {
        let it = Interp::new(m).unwrap();
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(512 << 10)
                .spawn_scoped(s, || it.call(f, &mut [Value::Int(U32, x.into())], None))
                .unwrap()
                .join()
                .unwrap()
        })
    };
    assert_eq!(run("down", &m, 1), Ok(Value::Int(U32, 7)));
    assert_eq!(run("down", &m, u32::MAX), Err(Error::OutOfFuel));
    // a call nested in an expression
    assert_eq!(run("sum", &m, 0), Ok(Value::Int(U32, 0)));
    assert_eq!(run("sum", &m, 1), Ok(Value::Int(U32, 1)));
    assert_eq!(run("sum", &m, u32::MAX), Err(Error::OutOfFuel));
    // blocks nested with no expression or call between them, and under conditions. Construct
    // and drop the deep trees on a separate stack, not on the test thread
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            for bare in [true, false] {
                for (depth, want) in [(4, Ok(Value::Int(U32, 7))), (8192, Err(Error::OutOfFuel))] {
                    let mut nested = Block::default();
                    for _ in 0..depth {
                        let stmt = match bare {
                            true => Stmt::Block(nested),
                            false => Stmt::If {
                                cond: warpspec_lir::ir::Expr {
                                    ty: Ty::Bool,
                                    kind: ExprKind::Bool(true),
                                },
                                then: nested,
                                els: None,
                            },
                        };
                        nested = Block { stmts: vec![stmt] };
                    }
                    let mut m = m.clone();
                    m.funcs[0].body.stmts.insert(0, nested.stmts.pop().unwrap());
                    assert_eq!(run("down", &m, 0), want, "{depth} blocks, bare: {bare}");
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn deep_select_chain_uses_constant_stack() {
    use warpspec_lir::ir::{
        BinOp, Block, Expr, ExprKind, Func, Int::U64, Local, Module, Param, Pass, Stmt, Ty,
    };

    let mut expr = Expr {
        ty: Ty::Int(U64),
        kind: ExprKind::Int(999),
    };
    for i in (0u64..256).rev() {
        let cond = Expr {
            ty: Ty::Bool,
            kind: ExprKind::Binary(
                BinOp::Eq,
                Box::new(Expr {
                    ty: Ty::Int(U64),
                    kind: ExprKind::Local(Local(0)),
                }),
                Box::new(Expr {
                    ty: Ty::Int(U64),
                    kind: ExprKind::Int(i as i128),
                }),
            ),
        };
        expr = Expr {
            ty: Ty::Int(U64),
            kind: ExprKind::Select(
                Box::new(cond),
                Box::new(Expr {
                    ty: Ty::Int(U64),
                    kind: ExprKind::Int(i as i128),
                }),
                Box::new(expr),
            ),
        };
    }
    let m = Module {
        consts: vec![],
        funcs: vec![Func {
            name: "pick".into(),
            params: vec![Param {
                local: Local(0),
                pass: Pass::Value,
            }],
            ret: Ty::Int(U64),
            sink: false,
            locals: vec![warpspec_lir::ir::LocalDecl {
                name: "x".into(),
                ty: Ty::Int(U64),
            }],
            labels: 0,
            body: Block {
                stmts: vec![Stmt::Return(Some(expr))],
            },
        }],
        meta: warpspec_lir::ir::Meta::empty(warpspec_lir::CheckCoverage::UNPRUNED),
        live: warpspec_lir::ir::Liveness::Off,
        pruned_trace: None,
        intern: None,
    };
    let it = Interp::new(&m).unwrap();
    let res = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(512 << 10)
            .spawn_scoped(s, || it.call("pick", &mut [Value::Int(U64, 500)], None))
            .unwrap()
            .join()
            .unwrap()
    });
    assert_eq!(res, Ok(Value::Int(U64, 999)));

    // an intermediate Select whose type disagrees with the outer and leaf types is still
    // rejected as malformed IR
    let bad_mid = Expr {
        ty: Ty::Int(U64),
        kind: ExprKind::Select(
            Box::new(Expr {
                ty: Ty::Bool,
                kind: ExprKind::Bool(false),
            }),
            Box::new(Expr {
                ty: Ty::Int(U64),
                kind: ExprKind::Int(1),
            }),
            Box::new(Expr {
                ty: Ty::Bool,
                kind: ExprKind::Select(
                    Box::new(Expr {
                        ty: Ty::Bool,
                        kind: ExprKind::Bool(true),
                    }),
                    Box::new(Expr {
                        ty: Ty::Int(U64),
                        kind: ExprKind::Int(2),
                    }),
                    Box::new(Expr {
                        ty: Ty::Int(U64),
                        kind: ExprKind::Int(3),
                    }),
                ),
            }),
        ),
    };
    let bad_m = Module {
        funcs: vec![Func {
            name: "bad".into(),
            params: vec![],
            ret: Ty::Int(U64),
            sink: false,
            locals: vec![],
            labels: 0,
            body: Block {
                stmts: vec![Stmt::Return(Some(bad_mid))],
            },
        }],
        ..m
    };
    let bad_it = Interp::new(&bad_m).unwrap();
    assert!(
        matches!(bad_it.call("bad", &mut [], None), Err(Error::Malformed(_))),
        "intermediate Select with mismatched type must fail as malformed"
    );
}

#[test]
fn interpreter_rejects_writes_through_shared_references() {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedArg as A, StagedVal as V},
        ir::{Int::U32, Pass, Ty},
    };
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    for name in ["put", "lend", "forward"] {
        m.func(name, Ty::Unit, false, |f| {
            let x = f.param("x", Ty::Int(U32), Pass::RefMut)?;
            let mut b = f.body();
            match name {
                "put" => b.assign_local(&x, V::u32(9))?,
                "lend" => {
                    let r = b.let_ref("r", x.place(), true)?;
                    b.assign_local(&r, V::u32(9))?;
                }
                _ => b.call_stmt("put", vec![A::local_ref(&x)])?,
            }
            b.ret_unit()
        })
        .unwrap();
    }
    let m = m.finish().unwrap();
    for name in ["put", "lend", "forward"] {
        let mut args = [Value::Int(U32, 5)];
        Interp::new(&m)
            .unwrap()
            .call(name, &mut args, None)
            .unwrap();
        assert_eq!(args, [Value::Int(U32, 9)]);
        let mut bad = m.clone();
        bad.funcs
            .iter_mut()
            .find(|f| f.name == name)
            .unwrap()
            .params[0]
            .pass = Pass::Ref;
        let mut args = [Value::Int(U32, 5)];
        let e = Interp::new(&bad)
            .unwrap()
            .call(name, &mut args, None)
            .unwrap_err();
        assert!(e.to_string().contains("shared reference"), "{name}: {e}");
        assert_eq!(args, [Value::Int(U32, 5)]);
    }
}
#[test]
fn shared_and_recursive_helpers_have_private_bodies() {
    use warpspec_lir::analysis::{CallMode, call_modes};

    let cases = random::cases(DEFAULT_SEED, 1, "probe", 1);
    let m = case::module(&cases);
    let modes = call_modes(&m);
    assert_eq!(modes["probe0_step"], CallMode::Inline);
    assert_eq!(modes["probe0_mix"], CallMode::Outlined);
    assert_eq!(modes["probe0_wide"], CallMode::Outlined);
    assert_eq!(modes["probe0_left"], CallMode::Outlined);
}
