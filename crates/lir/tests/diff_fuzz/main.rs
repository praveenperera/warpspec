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

use std::collections::HashSet;
use std::path::{Path, PathBuf};

use warpspec_lir::interp::{Interp, Sink, Value};
use warpspec_lir::{Dialect, emit, lower};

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

/// Which emitted dialects a batch runs on besides rustc and the interpreter
#[derive(Clone, Copy, PartialEq)]
enum Dialects {
    All,
    /// None, for operands whose order the C++ dialects leave open and refuse: rustc and the
    /// interpreter alone
    None,
}

/// Runs one batch on all five backends and gives every disagreement with rustc
fn differ(cases: &[Case], tag: &str) -> Vec<String> {
    differ_on(cases, tag, Dialects::All)
}

fn differ_on(cases: &[Case], tag: &str, dialects: Dialects) -> Vec<String> {
    let names: HashSet<&str> = cases.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(names.len(), cases.len(), "case names repeat");
    let src = device_source(cases);
    let dir = scratch(&format!("diff-{tag}"));
    std::fs::write(dir.join("device.rs"), &src).unwrap();
    let m = lower(&src).unwrap_or_else(|e| panic!("{tag}: the cases do not lower: {e}"));
    let cxx = dialects == Dialects::All;
    let (want, emitted_rs, cuda, msl, it) = std::thread::scope(|s| {
        let want = s.spawn(|| rustc(cases, &dir));
        let emitted_rs = s.spawn(|| rust_emit(&m, cases, &dir));
        let cuda = s.spawn(|| {
            cxx.then(|| c_family(Dialect::Cuda, &m, cases, &dir))
                .transpose()
        });
        let msl = s.spawn(|| {
            cxx.then(|| c_family(Dialect::Msl, &m, cases, &dir))
                .transpose()
        });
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
                (
                    "cuda",
                    match &cuda {
                        Some(cuda) => cuda.get(&(ci, k)).cloned(),
                        None => w.clone(),
                    },
                ),
                (
                    "msl",
                    match &msl {
                        Some(msl) => msl.get(&(ci, k)).cloned(),
                        None => w.clone(),
                    },
                ),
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
    check_on(cases, tag, Dialects::All);
}

fn check_on(cases: &[Case], tag: &str, dialects: Dialects) {
    let bad = differ_on(cases, tag, dialects);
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

fn model(name: &str) -> String {
    std::fs::read_to_string(root().join(format!("model/gen/{name}.rs"))).expect("read the model")
}

/// The search's JSON line from the model's `d` code built for the host under the
/// sanitizers with tests/host/bfs.h
fn sanitized_search(name: &str, d: Dialect, dir: &Path) -> String {
    let m = lower(&model(name)).expect("lowers");
    let code = emit(&m, d).expect("emits");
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
    let m = lower(&model("ewd998big_n2")).expect("lowers");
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
    let src = format!(
        "{}\nfn floor(a: i64, b: i64) -> i64 {{ a.div_euclid(b) }}\nfn div(a: i32, b: i32) -> i32 {{ a / b }}\nfn spin(a: u32) -> u32 {{ let mut x = a; loop {{ x = x.wrapping_add(1); }}; }}\nfn at(a: u64) -> u32 {{ TABLE[a as usize] }}\nfn bump2(x: &mut u32) {{ h_bump(x, 2); }}\n",
        case::PRELUDE
    );
    let m = lower(&src).expect("lowers");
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
    let err = emit(&bad, Dialect::Cuda).unwrap_err().reason;
    assert!(err.contains("innermost"), "{err}");
}

/// A case of `params` over their edge values, its body `body`, with `items` before it
fn probe(
    name: &str,
    items: &str,
    params: &[warpspec_lir::ir::Int],
    ret: case::Ret,
    body: &str,
) -> Case {
    let sig: Vec<String> = params
        .iter()
        .enumerate()
        .map(|(j, p)| format!("{}: {}", ["a", "b", "c"][j], case::rust_name(*p)))
        .collect();
    let lists: Vec<Vec<i128>> = params.iter().map(|&p| case::boundary(p)).collect();
    Case {
        name: name.into(),
        src: format!(
            "{items}\nfn {name}({}) -> {} {{\n    {body}\n}}",
            sig.join(", "),
            ret.rust()
        ),
        params: params.to_vec(),
        ret,
        rows: case::cross(&lists, 200),
    }
}

use warpspec_lir::ir::Int as I;

/// CUDA's negation of an 8- or 16-bit value was left as the promoted int, so `-(-128i8)` was
/// 128 and `a.min(-b)` did not compile
#[test]
fn regression_cuda_narrow_negation_wraps() {
    check(
        &[
            probe(
                "neg_min8",
                "",
                &[I::I8, I::I8],
                case::Ret::Int(I::I8),
                "a.min(-b)",
            ),
            probe("neg_eq16", "", &[I::I16], case::Ret::Bool, "-a == a"),
            probe(
                "neg_wide8",
                "",
                &[I::I8],
                case::Ret::Int(I::I64),
                "a.wrapping_neg() as i64",
            ),
        ],
        "reg-neg",
    );
}

/// A whole array constant (copied, compared, borrowed or passed by reference) was emitted
/// as its C array, which neither dialect converts to an array value
#[test]
fn regression_whole_array_constants() {
    let items = "const QUAD: [u64; 4] = [1, u64::MAX, 0x8000_0000_0000_0000, 7];\nconst PLANE: [[u8; 2]; 2] = [[1, 2], [254, 255]];";
    check(
        &[
            probe(
                "arr_copy",
                items,
                &[I::U64],
                case::Ret::Int(I::U64),
                "let mut q = QUAD;\n    q[(a % 4) as usize] = a;\n    let p = PLANE;\n    q[0] ^ q[3] ^ (p[1][0] as u64) ^ ((q == QUAD) as u64) << 9 ^ ((QUAD < q) as u64) << 10",
            ),
            probe(
                "arr_ref",
                "",
                &[I::U64],
                case::Ret::Int(I::U64),
                "let r = &QUAD;\n    let p = &PLANE;\n    h_sum(&QUAD) ^ h_sum(r) ^ r[(a % 4) as usize] ^ (p[(a % 2) as usize][1] as u64)",
            ),
        ],
        "reg-const-arrays",
    );
}

/// A lone unsuffixed literal under `as` takes the cast's type in Rust, so
/// `3000000000 as u64` is 3000000000; a constant took it as an i32 and wrapped it, and a
/// function refused it
#[test]
fn regression_lone_literal_casts() {
    let items = "const BIG: u64 = 3000000000 as u64;\nconst NEG64: i64 = -3000000000 as i64;\nconst PAREN: u64 = !(4000000000) as u64;\nconst SUM: u8 = (200 + 100) as u8;";
    check(
        &[probe(
            "lone_lit",
            items,
            &[I::U64],
            case::Ret::Int(I::U64),
            "let x = 3000000000 as u64;\n    let y = -(5000000000) as i64;\n    let z = (1 << 8) as u8;\n    BIG ^ (NEG64 as u64) ^ PAREN ^ (SUM as u64) ^ x ^ (y as u64) ^ (z as u64) ^ a",
        )],
        "reg-lone-lit",
    );
}

/// Rust takes the first arm that matches, C the case wherever `default` stands: a value two
/// arms name was a duplicate case C refuses, and an arm after a wildcard took its values
#[test]
fn regression_match_arms_keep_rust_order() {
    check(
        &[
            probe(
                "arm_dup",
                "",
                &[I::U8],
                case::Ret::Int(I::U32),
                "let v: u32 = match a {\n        0 | 1 => 10,\n        1 | 2 => 20,\n        2 | 0 | 3 => 30,\n        _ => 40,\n    };\n    v",
            ),
            probe(
                "arm_late",
                "",
                &[I::I16],
                case::Ret::Int(I::U32),
                "let v: u32 = match a {\n        -1 => 1,\n        _ => 2,\n        0 | -1 => 3,\n        1 => 4,\n    };\n    v",
            ),
            probe(
                "arm_tail",
                "",
                &[I::U64],
                case::Ret::Int(I::U64),
                "match a % 4 {\n        3 => 7,\n        3 | 1 => 9,\n        _ => a,\n    }",
            ),
        ],
        "reg-match",
    );
}

/// Comparisons of nested arrays and of tuples have no C-family spelling in the preludes, so
/// the emitter refuses them instead of writing C++ that does not compile; the interpreter
/// still evaluates them
#[test]
fn regression_aggregate_comparisons_refused() {
    let src = format!(
        "{}\nfn nested(a: u64) -> bool {{ let g = [[a, 1], [2, a]]; g < [[a, 2], [0, 0]] }}\n",
        case::PRELUDE
    );
    let m = lower(&src).expect("lowers");
    for d in [Dialect::Msl, Dialect::Cuda] {
        let err = emit(&m, d).unwrap_err().reason;
        assert!(err.contains("unsupported comparison"), "{d:?}: {err}");
    }
    let it = Interp::new(&m).unwrap();
    let call = |a: i128| it.call("nested", &mut [Value::Int(I::U64, a)], None);
    assert_eq!(call(5), Ok(Value::Bool(true)));
}

/// Recursion without end overflowed the thread's stack before the interpreter's fuel ran
/// out; nested calls and nested blocks now stop at a stack budget and report running out.
/// Every statement and expression checks the budget, so an unoptimized build, whose frames are several times larger on
/// macOS than on Linux, still stops before a thread of 512 KiB overflows
#[test]
fn regression_interpreter_bounds_recursion() {
    let src = format!(
        "{}\nfn rec(a: u32) -> u32 {{ if a == 0 {{ 0 }} else {{ 1 + h_mix(a as u64, (rec(a - 1) as u64).wrapping_mul(3)) as u32 }} }}\nfn down(a: u32) -> u32 {{ if a == 0 {{ 7 }} else {{ down(a - 1) }} }}\n",
        case::PRELUDE
    );
    let m = lower(&src).expect("lowers");
    let it = Interp::new(&m).unwrap();
    let call = |a: u32| it.call("rec", &mut [Value::Int(I::U32, a.into())], None);
    assert_eq!(call(0), Ok(Value::Int(I::U32, 0)));
    // a shallow recursion returns: an unoptimized build takes about 38 KiB a level of `down`
    // on Linux, and the budget keeps room for a few times that
    let down = it.call("down", &mut [Value::Int(I::U32, 1)], None);
    assert_eq!(down, Ok(Value::Int(I::U32, 7)));
    assert_eq!(call(u32::MAX), Err(warpspec_lir::interp::Error::OutOfFuel));
    // the budget leaves a thread of 512 KiB room to return
    let small = std::thread::Builder::new().stack_size(512 << 10);
    let r = std::thread::scope(|s| small.spawn_scoped(s, || call(u32::MAX)).unwrap().join());
    assert_eq!(r.unwrap(), Err(warpspec_lir::interp::Error::OutOfFuel));

    // nested blocks recurse with no expression or call between them, so each statement
    // checks the budget too: 64 levels overflowed a thread of 512 KiB
    let nest = |depth: usize| {
        let src = format!(
            "{}\nfn nest(a: bool, b: bool) -> bool {{\n{}let inner: bool = a;\n{}a & b\n}}\n",
            case::PRELUDE,
            "{\n".repeat(depth),
            "};\n".repeat(depth)
        );
        // the lowering and the module's drop recurse once a block too, so the module lives
        // and drops on a stack with room for both: dropped on the test's own thread, 8192
        // levels overflowed an unoptimized build on macOS
        let big = std::thread::Builder::new().stack_size(256 << 20);
        std::thread::scope(|s| {
            big.spawn_scoped(s, || {
                let m = lower(&src).expect("lowers");
                let it = Interp::new(&m).unwrap();
                let small = std::thread::Builder::new().stack_size(512 << 10);
                std::thread::scope(|s| {
                    small
                        .spawn_scoped(s, || {
                            it.call("nest", &mut [Value::Bool(true), Value::Bool(true)], None)
                        })
                        .unwrap()
                        .join()
                        .unwrap()
                })
            })
            .unwrap()
            .join()
            .unwrap()
        })
    };
    assert_eq!(nest(4), Ok(Value::Bool(true)));
    // an optimized build's frames are small enough to return from 64 levels, and an
    // unoptimized one's stop at the budget; either way the thread does not overflow
    let bounded = nest(64);
    assert!(
        matches!(
            bounded,
            Ok(Value::Bool(true)) | Err(warpspec_lir::interp::Error::OutOfFuel)
        ),
        "{bounded:?}"
    );
    // far past the budget in any build, so the budget, not the thread's end, stops it
    assert_eq!(nest(8192), Err(warpspec_lir::interp::Error::OutOfFuel));
}

/// A write through a shared reference changed the caller's value; Rust refuses it, so the
/// interpreter calls such IR malformed, whether it assigns, passes the place on as `&mut`, or
/// borrows it as `&mut`
#[test]
fn regression_interpreter_refuses_writes_through_shared_refs() {
    let src = format!(
        "{}\nfn bump2(x: &mut u32) {{ h_bump(x, 2); }}\nfn put(x: &mut u32) {{ *x = 7; }}\nfn lend(x: &mut u32) {{ let r = &mut *x; *r = 9; }}\nfn read(x: &u32) -> u32 {{ *x }}\n",
        case::PRELUDE
    );
    let m = lower(&src).expect("lowers");
    let u32_ = |v: i128| Value::Int(I::U32, v);
    let it = Interp::new(&m).unwrap();
    let mut args = [u32_(5)];
    assert_eq!(it.call("read", &mut args, None), Ok(u32_(5)));
    it.call("lend", &mut args, None).unwrap();
    assert_eq!(args[0], u32_(9));
    for name in ["bump2", "put", "lend"] {
        let mut bad = m.clone();
        let f = bad.funcs.iter_mut().find(|f| f.name == name).unwrap();
        f.params[0].pass = warpspec_lir::ir::Pass::Ref;
        let it = Interp::new(&bad).unwrap();
        let mut args = [u32_(5)];
        let e = it.call(name, &mut args, None).unwrap_err();
        assert!(e.to_string().contains("shared reference"), "{name}: {e}");
        assert_eq!(args[0], u32_(5), "{name}");
    }
}

/// An indexed row of an array constant was emitted as its C array, which neither dialect
/// takes where an array value is needed
#[test]
fn regression_array_constant_rows() {
    let items = "const CUBE: [[[u8; 2]; 2]; 2] = [[[1, 2], [3, 4]], [[250, 251], [254, 255]]];";
    check(
        &[probe(
            "const_rows",
            items,
            &[I::U64],
            case::Ret::Int(I::U64),
            "let row = GRID[0];\n    let mut r2 = GRID[(a % 2) as usize];\n    r2[(a % 3) as usize] = 9;\n    let plane = CUBE[(a % 2) as usize];\n    let line = CUBE[1][(a / 2 % 2) as usize];\n    let same = (r2 == GRID[1]) as u64;\n    (row[2] as u64) ^ (r2[0] as u16 as u64) << 8 ^ (plane[1][0] as u64) << 24 ^ (line[1] as u64) << 32 ^ same << 40 ^ h_sum(&[TABLE[1] as u64, 0, 0, 0])",
        )],
        "reg-const-rows",
    );
    // a row's index would be evaluated once per element, so one that calls is refused
    let src = format!(
        "{}\nfn step(i: &mut u64) -> u64 {{ *i += 1; *i }}\nfn row(a: u64) -> i16 {{ let mut i = a; let r = GRID[(step(&mut i) % 2) as usize]; r[0] }}\n",
        case::PRELUDE
    );
    let m = lower(&src).expect("lowers");
    for d in [Dialect::Msl, Dialect::Cuda] {
        let err = emit(&m, d).unwrap_err().reason;
        assert!(err.contains("array constant's row"), "{d:?}: {err}");
    }
}

/// A compound assignment read and wrote its place through two copies of the place, so an
/// index that calls ran twice, and its right operand ran after the place's read where Rust
/// runs it first; `matches!` tested a scrutinee that calls once per pattern
#[test]
fn regression_side_effects_run_once() {
    let items =
        "fn step(i: &mut u64) -> u64 {\n    *i = i.wrapping_mul(3).wrapping_add(1);\n    *i\n}";
    check(
        &[
            probe(
                "once_index",
                items,
                &[I::U64],
                case::Ret::Int(I::U64),
                "let mut q = [1u64, 2, 3, 4];\n    let mut i = a;\n    q[(step(&mut i) % 4) as usize] += 1;\n    q[(i % 4) as usize] ^= step(&mut i);\n    let mut g = [[0u64; 2]; 2];\n    g[(step(&mut i) % 2) as usize][(step(&mut i) % 2) as usize] |= 5;\n    q[0] ^ q[1] << 8 ^ q[2] << 16 ^ q[3] << 24 ^ g[0][0] << 32 ^ g[1][1] << 40 ^ i",
            ),
            probe(
                "once_rhs",
                "",
                &[I::U64],
                case::Ret::Int(I::U64),
                "let mut x = a;\n    x += step(&mut x);\n    let mut y = a as u32;\n    y <<= (step(&mut x) % 40) as u32;\n    x ^ y as u64",
            ),
            probe(
                "once_matches",
                "",
                &[I::U64],
                case::Ret::Int(I::U64),
                "let mut i = a % 8;\n    let hit = matches!(step(&mut i), 1 | 4 | 10..=13);\n    let low = matches!(step(&mut i) % 16, 0..=3);\n    (hit as u64) | (low as u64) << 1 | i << 2",
            ),
            // the right operand and earlier indices are read before an index that calls
            probe(
                "once_order",
                "",
                &[I::U64],
                case::Ret::Int(I::U64),
                "let mut q = [1u64, 2, 3, 4];\n    let mut i = a % 4;\n    q[(step(&mut i) % 4) as usize] += i;\n    let mut g = [[0u64; 4]; 4];\n    g[(i % 4) as usize][(step(&mut i) % 4) as usize] += i;\n    q[0] ^ q[1] << 8 ^ q[2] << 16 ^ q[3] << 24 ^ g[0][1] << 32 ^ g[1][0] << 40 ^ g[2][3] << 48 ^ g[3][2] << 56 ^ i",
            ),
            // a temporary takes no source name, and no two locals share a C name
            probe(
                "once_names",
                "",
                &[I::U64],
                case::Ret::Int(I::U64),
                "let ws_t = 77u64;\n    let mut i = a;\n    let mut q = [0u64; 4];\n    q[(step(&mut i) % 4) as usize] += 1;\n    let hit = matches!(step(&mut i), 4..=9);\n    let x = a;\n    let x = x ^ 1;\n    let x_1 = 5u64;\n    ws_t ^ x ^ x_1 << 8 ^ (hit as u64) << 16 ^ q[0] << 20 ^ q[1] << 24",
            ),
        ],
        "reg-once",
    );
}

/// C++ leaves open the order of a call's arguments and of most operators' operands, which
/// GCC and Clang take differently, so operands where one writes what another touches are
/// refused; Rust's order is still kept where they are independent
#[test]
fn regression_open_operand_order_refused() {
    let items = "fn bump(x: &mut u32) -> u32 {\n    *x = x.wrapping_mul(10).wrapping_add(1);\n    *x\n}\nfn pair(a: u32, b: u32) -> u32 {\n    a.wrapping_mul(10).wrapping_add(b)\n}";
    check(
        &[probe(
            "ordered",
            items,
            &[I::U32],
            case::Ret::Int(I::U32),
            "let mut x = a;\n    let mut y = a ^ 1;\n    let p = bump(&mut x);\n    let s = pair(p, bump(&mut x));\n    let t = bump(&mut x).wrapping_add(y) ^ pair(y, 3);\n    let u = bump(&mut y).max(x);\n    s ^ t ^ u",
        )],
        "reg-order",
    );
    let refused = [
        "pair(bump(&mut x), bump(&mut x))",
        "x.wrapping_add(bump(&mut x))",
        "bump(&mut x).min(x)",
        "{ let mut q = [x; 3]; q[(x % 3) as usize] = bump(&mut x); q[0] }",
        "pair(x, { x += 1; x })",
        "let r = &x; pair(*r, bump(&mut x))",
        "let r = &mut x; pair(bump(r), x)",
        "let r = &mut x; pair(*r, bump(&mut x))",
        "let mut g = [[x; 2]; 2]; g[(x % 2) as usize][(bump(&mut x) % 2) as usize] = 1; g[0][0]",
    ];
    for body in refused {
        let src = format!(
            "{}\n{items}\nfn f(a: u32) -> u32 {{ let mut x = a; {body} }}\n",
            case::PRELUDE
        );
        let m = lower(&src).unwrap_or_else(|e| panic!("{body}: {e}"));
        for d in [Dialect::Msl, Dialect::Cuda] {
            let err = emit(&m, d).unwrap_err().reason;
            assert!(err.contains("leaves open"), "{body} {d:?}: {err}");
        }
    }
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
                        let m = lower(&model(name)).ok()?;
                        // MSL refuses a model that needs 128-bit integers
                        let code = emit(&m, d).ok()?;
                        let tu = format!(
                            "{}{code}\ntemplate <typename T> struct ws_probe_sink {{ void generated() {{}} void overflow() {{}} void emit(const T&) {{}} }};\nint main() {{ State s{{}}; ws_probe_sink<State> k; return (int)(successors(s, k) + invariants_hold(s) + fingerprint(s) + CHECK_DEADLOCK); }}\n",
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

/// What the C++ dialects refuse for an operand order C++ leaves open, or for a comparison
/// their preludes cannot spell, the interpreter evaluates in Rust's order, and compares nested
/// arrays and tuples lexicographically
#[test]
fn interp_orders_and_compares_what_cxx_refuses() {
    let items = "fn bump(x: &mut u32) -> u32 {\n    *x = x.wrapping_mul(10).wrapping_add(1);\n    *x\n}\nfn pair(a: u32, b: u32) -> u32 {\n    a.wrapping_mul(10).wrapping_add(b)\n}\nfn step(i: &mut u64) -> u64 {\n    *i = i.wrapping_mul(3).wrapping_add(1);\n    *i\n}";
    let bodies = [
        "let mut x = a; pair(bump(&mut x), bump(&mut x))",
        "let mut x = a; x.wrapping_add(bump(&mut x))",
        "let mut x = a; bump(&mut x).min(x)",
        "let mut x = a; let mut q = [x; 3]; q[(x % 3) as usize] = bump(&mut x); q[0] ^ q[1] ^ q[2]",
        "let mut x = a; pair(x, { x += 1; x })",
        "let mut x = a; let r = &x; pair(*r, bump(&mut x))",
        "let mut x = a; let r = &mut x; pair(bump(r), x)",
        "let mut x = a; let r = &mut x; pair(*r, bump(&mut x))",
        "let mut x = a; let mut g = [[x; 2]; 2]; g[(x % 2) as usize][(bump(&mut x) % 2) as usize] = 1; g[0][0] ^ g[0][1] << 1 ^ g[1][0] << 2 ^ g[1][1] << 3",
        "let mut x = a; let t: (u32, u32, u32) = (bump(&mut x), x, bump(&mut x)); t.0 ^ t.1 ^ t.2 ^ x",
        "let mut x = a; let y = if x % 2 == 0 && bump(&mut x) > 5 { x } else { bump(&mut x) }; y ^ x",
        "let mut x = a; let mut n = 0u32; while bump(&mut x) % 7 != 0 { n += 1; if n > 20 { break; } if n % 3 == 0 { continue; } n += 1; } n ^ x",
        "let mut i = a as u64; let r = GRID[(step(&mut i) % 2) as usize]; r[0] as u32 ^ i as u32",
        "let g = [[a, 1], [2, a]]; (g < [[a, 2], [0, 0]]) as u32 | ((g == [[a, 1], [2, a]]) as u32) << 1 | (([g, g] >= [[[a, 1], [2, 0]], g]) as u32) << 2",
        "let t: (u32, i8) = (a, a as u8 as i8); let u: (u32, i8) = (a ^ 1, -1i8); (t < u) as u32 | ((t == t) as u32) << 1 | ((u > t) as u32) << 2 | (([t, u] < [t, t]) as u32) << 3",
    ];
    let cases: Vec<Case> = bodies
        .iter()
        .enumerate()
        .map(|(k, body)| {
            probe(
                &format!("cxx_refused{k}"),
                if k == 0 { items } else { "" },
                &[I::U32],
                case::Ret::Int(I::U32),
                body,
            )
        })
        .collect();
    check_on(&cases, "cxx-refused", Dialects::None);
}

/// Empty arrays from a constant, a literal, a fill and a function's result copy, compare and
/// nest as Rust's do
#[test]
fn empty_arrays_agree_with_rustc() {
    let items = "const NONE: [u64; 0] = [];\nfn none() -> [u64; 0] {\n    []\n}";
    let bodies = [
        "let e: [u64; 0] = []; let f = NONE; ((e == f) as u32) | ((e < f) as u32) << 1 | ((e <= none()) as u32) << 2 ^ a",
        "let g = [NONE; 3]; let h: [[u64; 0]; 3] = [none(), [], NONE]; ((g == h) as u32) | ((g > h) as u32) << 1 ^ a.wrapping_mul(3)",
        "let t: ([u64; 0], u32) = (none(), a); let u: ([u64; 0], u32) = (NONE, a ^ 1); (t < u) as u32 | ((t == t) as u32) << 1 | (t.1 << 2)",
    ];
    let cases: Vec<Case> = bodies
        .iter()
        .enumerate()
        .map(|(k, body)| {
            probe(
                &format!("empty{k}"),
                if k == 0 { items } else { "" },
                &[I::U32],
                case::Ret::Int(I::U32),
                body,
            )
        })
        .collect();
    check_on(&cases, "empty", Dialects::None);
}
