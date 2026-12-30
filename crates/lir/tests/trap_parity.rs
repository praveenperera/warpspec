//! An index out of range, a zero divisor and `MIN / -1` stop every backend where Rust panics,
//! and nowhere else: the interpreter, `rust_emit` through rustc, and CUDA C++ and MSL built for
//! the host under UBSan and ASan. `crates/cranelift/tests/trap_parity.rs` and
//! `crates/ptx/src/tests/trap_parity.rs` run the same catalog

#[cfg(unix)]
#[path = "../../cranelift/tests/support/ir.rs"]
pub mod fixtures;
#[path = "support/build_harness.rs"]
mod harness;
#[path = "support/trap_cases.rs"]
mod trap_cases;

use std::fmt::Write as _;

use trap_cases::Call;
use warpspec_lir::interp::{Error, Interp, Value};
use warpspec_lir::ir::{Int, Module};
use warpspec_lir::opt::optimize;
use warpspec_lir::{RustOptions, emit_rust_with};

fn check(what: &str, calls: &[Call], got: &[Option<u64>]) {
    assert_eq!(got.len(), calls.len(), "{what}: a result per call");
    let wrong: Vec<String> = calls
        .iter()
        .zip(got)
        .filter(|(c, got)| c.want != **got)
        .map(|(c, got)| format!("{c:?} gave {got:?}"))
        .collect();
    assert!(wrong.is_empty(), "{what}:\n{}", wrong.join("\n"));
}

/// A driver's lines, each a value or `trap`
fn parse(lines: &str) -> Vec<Option<u64>> {
    lines
        .lines()
        .map(|l| match l {
            "trap" => None,
            v => Some(v.parse().unwrap_or_else(|_| panic!("a driver line {l:?}"))),
        })
        .collect()
}

#[test]
fn the_interpreter_traps_where_rust_does() {
    let (raw, calls) = (trap_cases::module(), trap_cases::calls());
    for (what, m) in [
        ("raw", harness::probe(&raw)),
        ("optimized", harness::probe(&optimize(&raw))),
    ] {
        let it = Interp::new(&m).expect("an interpreter");
        let got: Vec<Option<u64>> = calls
            .iter()
            .map(|c| {
                let mut args = [
                    Value::int(Int::U64, c.a.into()),
                    Value::int(Int::U64, c.b.into()),
                ];
                match it.call(&c.func, &mut args, None) {
                    Ok(v) => Some(v.bits().expect("an integer") as u64),
                    Err(Error::Panic(_)) => None,
                    Err(e) => panic!("{c:?}: {e:?}"),
                }
            })
            .collect();
        check(what, &calls, &got);
    }
}

#[test]
fn emitted_rust_traps_where_rust_does() {
    let (m, calls) = (trap_cases::module(), trap_cases::calls());
    let options = RustOptions {
        crate_attrs: false,
        emit_abi_helpers: true,
        ..RustOptions::default()
    };
    let code = emit_rust_with(&harness::probe(&m), &options)
        .expect("Rust")
        .code;
    let mut src = format!(
        "#![allow(unused, unreachable_code)]\nmod m {{ {code} }}\nfn main() {{\n    std::panic::set_hook(Box::new(|_| {{}}));\n    let calls: &[(fn(u64, u64) -> u64, u64, u64)] = &[\n"
    );
    for c in &calls {
        writeln!(src, "        (m::{}, {}, {}),", c.func, c.a, c.b).unwrap();
    }
    src.push_str(
        "    ];\n    for &(f, a, b) in calls {\n        match std::panic::catch_unwind(|| f(a, b)) {\n            Ok(v) => println!(\"{v}\"),\n            Err(_) => println!(\"trap\"),\n        }\n    }\n}\n",
    );
    let dir = harness::scratch("trap-parity-rust");
    let path = dir.join("calls.rs");
    std::fs::write(&path, src).unwrap();
    let out = harness::compile_and_run_rust(&path, &dir.join("calls"));
    check("rustc", &calls, &parse(&out));
}

#[cfg(unix)]
mod cxx {
    use std::path::Path;
    use std::process::Command;

    use warpspec_lir::build::{BuildResult, ModuleBuilder, StagedLocal, StagedVal as V};
    use warpspec_lir::ir::{BinOp, Expr, ExprKind, Liveness, Pass, Stmt, Ty};
    use warpspec_lir::{Dialect, emit};

    use super::*;

    /// Builds `tu` with every undefined operation and stray access fatal, and runs it
    fn sanitized(tag: &str, tu: &str) -> String {
        let dir = harness::scratch(&format!("trap-parity-{tag}"));
        let (src, exe) = (dir.join("calls.cpp"), dir.join("calls"));
        std::fs::write(&src, tu).unwrap();
        let cxx = std::env::var("CXX").unwrap_or_else(|_| "c++".into());
        let out = Command::new(&cxx)
            .args(["-std=c++17", "-O1", "-w", "-fsigned-char"])
            .args([
                "-fsanitize=undefined,address",
                "-fno-sanitize-recover=all",
                "-o",
            ])
            .args([&exe, &src])
            .output()
            .expect("run the C++ compiler");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "{tag}: {}",
            &err[..err.len().min(4000)]
        );
        let run = Command::new(&exe)
            .env("ASAN_OPTIONS", "detect_leaks=0")
            .output()
            .expect("run the build");
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success(), "{tag}: {}: {err}", run.status);
        String::from_utf8(run.stdout).unwrap()
    }

    /// The module as NVRTC gets it, built for the host
    fn cuda(m: &Module) -> String {
        let code = emit(&harness::gpu(m), Dialect::Cuda).expect("CUDA C++");
        let prelude = Path::new(env!("CARGO_MANIFEST_DIR")).join("../cuda/cu/prelude.cuh");
        format!(
            "#include <cstdio>\n#include <csignal>\n#include <sys/wait.h>\n#include <unistd.h>\n#define WS_HOST\n#define WS_W {}\n#include \"{}\"\n{code}\n",
            m.meta.words,
            prelude.display()
        )
    }

    /// Runs `body` in a child, and prints `trap` where it traps: a sanitizer's finding exits
    /// with another code
    const TRAPS: &str = "
static void on_trap(int) { _exit(42); }
template <typename F> static void traps(F body) {
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        signal(SIGILL, on_trap);
        signal(SIGTRAP, on_trap);
        body();
        fflush(stdout);
        _exit(0);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    if (WIFEXITED(st) && WEXITSTATUS(st) == 42) {
        printf(\"trap\\n\");
    } else if (st != 0) {
        printf(\"status %d\\n\", st);
    }
}
";

    #[test]
    fn cuda_traps_where_rust_does() {
        let (raw, calls) = (trap_cases::module(), trap_cases::calls());
        for (tag, m) in [("cuda", raw.clone()), ("cuda-optimized", optimize(&raw))] {
            let mut tu = cuda(&m) + TRAPS;
            tu.push_str("struct Call { ws_u64 (*f)(ws_u64, ws_u64); ws_u64 a, b; };\nint main() {\n    static const Call calls[] = {\n");
            for c in &calls {
                writeln!(tu, "        {{m_{}, {}ull, {}ull}},", c.func, c.a, c.b).unwrap();
            }
            tu.push_str("    };\n    for (const Call& c : calls) {\n        traps([&] { printf(\"%llu\\n\", (unsigned long long)c.f(c.a, c.b)); });\n    }\n    return 0;\n}\n");
            check(tag, &calls, &parse(&sanitized(tag, &tu)));
        }
    }

    #[test]
    fn msl_sets_its_trap_flag_where_rust_panics() {
        let (raw, calls) = (trap_cases::module(), trap_cases::calls());
        for (tag, m) in [("msl", raw.clone()), ("msl-optimized", optimize(&raw))] {
            let mut tu = harness::host_source(&m, Dialect::Msl);
            tu.push_str("\nstruct Call { ulong (*f)(ulong, ulong, uint&); ulong a, b; };\nint main() {\n    static const Call calls[] = {\n");
            for c in &calls {
                writeln!(tu, "        {{m_{}, {}ul, {}ul}},", c.func, c.a, c.b).unwrap();
            }
            tu.push_str("    };\n    for (const Call& c : calls) {\n        uint ws_trap = 0u;\n        ulong v = c.f(c.a, c.b, ws_trap);\n        if (ws_trap != 0u) { printf(\"trap\\n\"); } else { printf(\"%lu\\n\", v); }\n    }\n    return 0;\n}\n");
            check(tag, &calls, &parse(&sanitized(tag, &tu)));
        }
    }
    const U32: Ty = Ty::Int(Int::U32);
    const U64: Ty = Ty::Int(Int::U64);

    fn state() -> Ty {
        Ty::Array(Box::new(U64), 1)
    }

    /// `60 / (s[0] - at)`, which traps in state `at` alone
    fn traps_at(s: &StagedLocal, at: u64) -> BuildResult<V> {
        let x = s.get().index(V::u64(0))?;
        V::u64(60).div_trunc(x.wrapping_sub(V::u64(at))?)
    }

    /// A model whose `successors` traps in state 1, `invariants_hold` in 2 and `fingerprint` in 3
    fn trapping_hooks() -> Module {
        let mut m = ModuleBuilder::new();
        m.set_init(1, vec![0], 1);
        m.add_u64_const("W", 1).unwrap();
        m.func("successors", U32, true, |f| {
            let s = f.param("s", state(), Pass::Ref)?;
            let mut b = f.body();
            b.sink_generated()?;
            b.sink_emit(V::fill(V::u64(10), 1))?;
            let next = b.let_val("next", traps_at(&s, 1)?)?;
            b.sink_generated()?;
            b.sink_emit(V::fill(next.get(), 1))?;
            b.ret(V::u32(2))
        })
        .unwrap();
        m.func("invariants_hold", U32, false, |f| {
            let s = f.param("s", state(), Pass::Ref)?;
            f.body()
                .ret(traps_at(&s, 2)?.eq(V::u64(20))?.cast(Int::U32)?)
        })
        .unwrap();
        m.func("fingerprint", U64, false, |f| {
            let s = f.param("s", state(), Pass::Ref)?;
            f.body().ret(traps_at(&s, 3)?)
        })
        .unwrap();
        m.finish().unwrap()
    }

    /// MSL has no trap, so each function a kernel calls answers a trap with a code the host
    /// refuses, and a state no trap touches gets the answer it always had
    #[test]
    fn msl_entry_points_refuse_a_state_that_traps() {
        let mut tu = harness::host_source(&trapping_hooks(), Dialect::Msl);
        tu.push_str(
            "
struct Sink {
    unsigned ovf = 0;
    void generated() {}
    void overflow() { ovf++; }
    void emit(const State& s) { printf(\"%lu,\", s[0]); }
};
int main() {
    for (ulong x = 0; x < 6; x++) {
        State s{{x}};
        Sink k;
        printf(\" \");
        uint n = successors(s, k);
        uint inv = invariants_hold(s);
        printf(\" n=%u ovf=%u inv=%u key=%lu\\n\", n, k.ovf, inv, fingerprint(s));
    }
    return 0;
}
",
        );
        let out = sanitized("msl-hooks", &tu);
        let lines: Vec<&str> = out.lines().collect();
        let refused = warpspec_abi::INV_OVERFLOW;
        let want = [
            " 10,0, n=2 ovf=0 inv=0 key=0".to_string(),
            " 10, n=1 ovf=1 inv=0 key=0".into(),
            format!(" 10,60, n=2 ovf=0 inv={refused} key=0"),
            // the key is new to the visited set, so the kernel asks `invariants_hold`
            format!(" 10,30, n=2 ovf=0 inv={refused} key="),
            " 10,20, n=2 ovf=0 inv=0 key=60".into(),
            " 10,15, n=2 ovf=0 inv=1 key=30".into(),
        ];
        assert_eq!(lines.len(), want.len(), "{out}");
        for (x, (got, want)) in lines.iter().zip(&want).enumerate() {
            if x == 3 {
                let key = got
                    .strip_prefix(want.as_str())
                    .unwrap_or_else(|| panic!("{got}"));
                assert_ne!(key.parse::<u64>().unwrap(), 0, "{got}");
            } else {
                assert_eq!(got, want);
            }
        }
    }

    /// A trace walk that traps gives the count the host refuses to lay out
    #[test]
    fn msl_trace_walks_saturate_on_a_trap() {
        let mut m = fixtures::slot();
        m.func("build", U32, false, |f| {
            let s = f.param("s", state(), Pass::Ref)?;
            let t = f.param("t", state(), Pass::RefMut)?;
            f.param("k", U32, Pass::Value)?;
            let mut b = f.body();
            b.assign(t.place(), V::fill(traps_at(&s, 1)?, 1))?;
            b.ret(V::u32(
                (1 << warpspec_abi::COUNT_SHIFT) | warpspec_abi::BUILT,
            ))
        })
        .unwrap();
        let mut tu = harness::host_source(&m.finish().unwrap(), Dialect::Msl);
        tu.push_str(
            "
struct Sink {
    ulong kept = 0;
    bool trace_kept(uint, uint, const State& t) { kept = t[0]; return false; }
    template <typename... A> bool trace_overflow(A...) { return false; }
    template <typename... A> bool trace_pruned(A...) { return false; }
};
int main() {
    for (ulong x = 0; x < 3; x++) {
        State s{{x}};
        Sink k;
        uint n = traced_successors(s, k);
        printf(\"%u %lu\\n\", n, n == 1u ? k.kept : 0ul);
    }
    return 0;
}
",
        );
        assert_eq!(sanitized("msl-trace", &tu), "1 0\n4294967295 0\n1 60\n");
    }

    /// A liveness atom that traps gives the one code the host never reads as an atom's error
    #[test]
    fn msl_liveness_atoms_report_a_trap() {
        let word = |k| Expr {
            ty: U64,
            kind: ExprKind::Int(k),
        };
        let mut m = fixtures::live_increment().into_module();
        let Liveness::Lowered(live) = &mut m.live else {
            panic!("a liveness pass");
        };
        for f in &mut live.funcs {
            let s = Expr {
                ty: state(),
                kind: ExprKind::Local(f.params[0].local),
            };
            let x = Expr {
                ty: U64,
                kind: ExprKind::Index(Box::new(s), Box::new(word(0))),
            };
            let q = ExprKind::Binary(BinOp::Div, Box::new(word(60)), Box::new(x));
            f.body
                .stmts
                .insert(0, Stmt::Expr(Expr { ty: U64, kind: q }));
        }
        let mut tu = harness::host_source(&m, Dialect::Msl);
        tu.push_str(
            "
int main() {
    for (ulong x = 0; x < 2; x++) {
        State s{{x}}, t{{x + 1}};
        array<ulong, LIVE_SW> sb{};
        array<ulong, LIVE_EW> eb{};
        uint a = live_state(s, true, sb), b = live_step(s, t, true, eb);
        printf(\"%u %u %lu\\n\", a, b, a == 0u ? eb[0] : 0ul);
    }
    return 0;
}
",
        );
        let trapped = warpspec_lir::meta::LIVE_TRAPPED;
        assert_eq!(
            sanitized("msl-live", &tu),
            format!("{trapped} {trapped} 0\n0 0 1\n")
        );
    }
}
