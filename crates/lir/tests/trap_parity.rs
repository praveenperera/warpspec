//! An index out of range, a zero divisor and `MIN / -1` stop every backend where Rust panics,
//! and nowhere else: the interpreter, `rust_emit` through rustc, and CUDA C++ and MSL, which set
//! a flag instead of stopping, built for the host under UBSan and ASan.
//! `crates/cranelift/tests/trap_parity.rs` and `crates/ptx/src/tests/trap_parity.rs` run the same
//! catalog

#[cfg(unix)]
#[path = "../../cranelift/tests/support/ir.rs"]
pub mod fixtures;
#[path = "support/build_harness.rs"]
mod harness;
#[path = "support/trap_cases.rs"]
mod trap_cases;
#[cfg(unix)]
#[path = "support/trap_order.rs"]
mod trap_order;
#[cfg(unix)]
#[path = "support/trapped_key.rs"]
mod trapped_key;

use std::fmt::Write as _;

use trap_cases::Call;
use warpspec_lir::CheckCoverage;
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

/// Operands run left to right and each check before its operation, so of two failures the
/// first stops the run, in the module as it was built and once optimized
#[test]
fn the_first_failing_operand_stops_the_interpreter() {
    let raw = trap_cases::module();
    for m in [harness::probe(&raw), harness::probe(&optimize(&raw))] {
        let it = Interp::new(&m).expect("an interpreter");
        let stop = |func: &str, a: u64, b: u64| {
            let mut args = [a, b].map(|x| Value::int(Int::U64, x.into()));
            match it.call(func, &mut args, None) {
                Err(Error::Panic(why)) => why,
                other => panic!("{func}({a}, {b}): {other:?}"),
            }
        };
        assert_eq!(stop("two_checks", 1, 0), "attempt to divide by zero");
        let past = "index out of bounds: the len is 3 but the index is 3";
        assert_eq!(stop("two_checks", 1, 3), past);
        let both = u64::MAX;
        assert_eq!(
            stop("both_checks_fail", both, 0),
            format!("index out of bounds: the len is 3 but the index is {both}")
        );
        let min = i64::MIN as u64;
        for op in ["div", "rem", "div_euclid", "rem_euclid"] {
            let f = format!("{op}_i64");
            assert_eq!(stop(&f, min, both), "attempt to divide with overflow");
            assert_eq!(stop(&f, min, 0), "attempt to divide by zero");
        }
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
    use warpspec_lir::{Dialect, emit, program_head};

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

    /// The module as its GPU compiler gets it, built for the host. Both name their words `ws_u32`
    /// and `ws_u64`
    fn source(m: &Module, d: Dialect) -> String {
        if d == Dialect::Msl {
            return harness::host_source(m, d) + "\ntypedef uint ws_u32;\ntypedef ulong ws_u64;\n";
        }
        let code = emit(&harness::gpu(m), d).expect("CUDA C++");
        let prelude = Path::new(env!("CARGO_MANIFEST_DIR")).join("../cuda/cu/prelude.cuh");
        format!(
            "#include <cstdio>\n#define WS_HOST\n{}#include \"{}\"\n{code}\n",
            program_head(m.meta.words as usize, d),
            prelude.display()
        )
    }

    const DIALECTS: [(Dialect, &str); 2] = [(Dialect::Cuda, "cuda"), (Dialect::Msl, "msl")];

    #[test]
    fn kernels_set_their_trap_flag_where_rust_panics() {
        let (raw, calls) = (trap_cases::module(), trap_cases::calls());
        for (d, name) in DIALECTS {
            for (form, m) in [("raw", raw.clone()), ("optimized", optimize(&raw))] {
                let tag = format!("{name}-{form}");
                let mut tu = source(&m, d);
                tu.push_str("\nstruct Call { ws_u64 (*f)(ws_u64, ws_u64, ws_u32&); ws_u64 a, b; };\nint main() {\n    static const Call calls[] = {\n");
                for c in &calls {
                    writeln!(tu, "        {{m_{}, {}ull, {}ull}},", c.func, c.a, c.b).unwrap();
                }
                tu.push_str("    };\n    for (const Call& c : calls) {\n        ws_u32 ws_trap = 0u;\n        unsigned long long v = c.f(c.a, c.b, ws_trap);\n        if (ws_trap != 0u) { printf(\"trap\\n\"); } else { printf(\"%llu\\n\", v); }\n    }\n    return 0;\n}\n");
                check(&tag, &calls, &parse(&sanitized(&tag, &tu)));
            }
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
        let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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

    /// A kernel has no trap to end it, so each function it calls answers a trap with a code the host
    /// refuses, and a state no trap touches gets the answer it always had
    #[test]
    fn entry_points_refuse_a_state_that_traps() {
        const MAIN: &str = "
struct Sink {
    unsigned ovf = 0;
    void generated() {}
    void overflow() { ovf++; }
    void emit(const State& s) { printf(\"%llu,\", (unsigned long long)s[0]); }
};
int main() {
    for (ws_u64 x = 0; x < 6; x++) {
        State s{{x}};
        Sink k;
        printf(\" \");
        ws_u32 n = successors(s, k);
        ws_u32 inv = invariants_hold(s);
        ws_u64 key = 0;
        bool keyed = fingerprint(s, key);
        printf(\" n=%u ovf=%u inv=%u keyed=%d key=%llu\\n\", n, k.ovf, inv, keyed, keyed ? (unsigned long long)key : 0ull);
    }
    return 0;
}
";
        let refused = warpspec_abi::INV_OVERFLOW;
        let want = [
            " 10,0, n=2 ovf=0 inv=0 keyed=1 key=0".to_string(),
            " 10, n=1 ovf=1 inv=0 keyed=1 key=0".into(),
            format!(" 10,60, n=2 ovf=0 inv={refused} keyed=1 key=0"),
            " 10,30, n=2 ovf=0 inv=0 keyed=0 key=0".into(),
            " 10,20, n=2 ovf=0 inv=0 keyed=1 key=60".into(),
            " 10,15, n=2 ovf=0 inv=1 keyed=1 key=30".into(),
        ];
        for (d, name) in DIALECTS {
            let tu = source(&trapping_hooks(), d) + MAIN;
            let out = sanitized(&format!("{name}-hooks"), &tu);
            assert_eq!(out.lines().collect::<Vec<_>>(), want, "{name}");
        }
    }

    /// Runs the kernels `included` from metal/msl or cuda/cu after `head`, one thread at a time
    fn kernels_of(
        m: &Module,
        tag: &str,
        d: Dialect,
        head: &str,
        included: &[&str],
        main: &str,
    ) -> String {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let (shim, kernels) = match d {
            Dialect::Msl => ("msl_kernels.h", "../metal/msl"),
            Dialect::Cuda => ("cuda_kernels.h", "../cuda/cu"),
        };
        let mut tu = source(m, d);
        writeln!(
            tu,
            "#include \"{}\"\n{head}",
            root.join("tests/host").join(shim).display()
        )
        .unwrap();
        for name in included {
            tu += &std::fs::read_to_string(root.join(kernels).join(name)).unwrap();
        }
        tu.push_str(main);
        sanitized(tag, &tu)
    }

    /// `kernels_of` the model whose second state has no key and whose first holds the key a
    /// stand-in for it would take
    fn trapped_key_kernels(
        tag: &str,
        d: Dialect,
        live: bool,
        head: &str,
        included: &[&str],
        main: &str,
    ) -> String {
        let colliding = format!(
            "{head}static const ws_u64 COLLIDING = {}ull;\n",
            trapped_key::COLLIDING_KEY
        );
        kernels_of(
            &trapped_key::module(live),
            tag,
            d,
            &colliding,
            included,
            main,
        )
    }

    /// The plain and ordered searches stop with the encoding error at the state without a key,
    /// never passing it as a repeat of Init's
    #[test]
    fn msl_searches_stop_at_a_state_without_a_key() {
        let out = trapped_key_kernels(
            "msl-key-bfs",
            Dialect::Msl,
            false,
            "",
            &["bfs.metal"],
            "
int main() {
    const uint k = 18u;
    std::vector<atomic_uint> table(2ul << k), stats(WS_ST_WORDS), len(1), cands(1);
    std::vector<ulong> cur{0ul}, next(4), cand(4), cand_fp(4), cand_key(4), fp(2);
    std::vector<uint> ctl(WS_CTL_WORDS), code(2);
    Args a{1ul, 4ul, k, 0u, 0u, 0u};
    ws_seed(cur.data(), next.data(), len.data(), table.data(), stats.data(), a, 0u);
    printf(\"seed err=%u added=%u held=%d\\n\", stats[WS_ST_ERR].v, stats[WS_ST_ADDED].v, ws_contains(table.data(), k, COLLIDING));
    ctl[WS_CTL_N] = 1u;
    ws_expand(cur.data(), next.data(), len.data(), table.data(), stats.data(), a, ctl.data(), 0u);
    printf(\"expand err=%u added=%u\\n\", stats[WS_ST_ERR].v, stats[WS_ST_ADDED].v);
    stats.assign(WS_ST_WORDS, atomic_uint{0u});
    SymExpandArgs sym{0ul, 1ul, 4ul, k, 0u};
    ws_expand_sym(cur.data(), cand.data(), cand_fp.data(), cand_key.data(), cands.data(), table.data(), stats.data(), sym, 0u);
    printf(\"ordered err=%u candidates=%u\\n\", stats[WS_ST_ERR].v, cands[0].v);
    std::vector<ulong> init{0ul, 1ul};
    for (uint tid = 0; tid < 2; tid++) {
        ws_init_eval(init.data(), fp.data(), code.data(), 2ul, tid);
    }
    printf(\"init codes=%u,%u\\n\", code[0], code[1]);
    return 0;
}
",
        );
        let encoding = warpspec_abi::ERR_ENCODING;
        let refused = warpspec_abi::INV_OVERFLOW;
        assert_eq!(
            out,
            format!(
                "seed err=0 added=1 held=1\nexpand err={encoding} added=1\nordered err={encoding} candidates=0\ninit codes=0,{refused}\n"
            )
        );
    }

    /// The compact search's level table, its filter and its ordered expansion all record the
    /// encoding error, and none of them keeps the state
    #[test]
    fn msl_compact_searches_stop_at_a_state_without_a_key() {
        let out = trapped_key_kernels(
            "msl-key-compact",
            Dialect::Msl,
            false,
            "",
            &["bfs.metal", "compact.metal"],
            "
int main() {
    std::vector<ulong> cur{0ul}, cand{1ul, 0ul}, miss(4), miss_fp(4), cand_fp(4), cand_key(4);
    std::vector<uint> cand_len{1u};
    std::vector<atomic_uint> miss_len(1), stats(WS_ST_WORDS), cands(1);
    CGeo g{16ul, 52u, 60u, 8u, 0u};
    std::vector<ulong> set(16 * 8);
    ws_cfilter(cand.data(), cand_len.data(), miss.data(), miss_fp.data(), miss_len.data(), set.data(), g, stats.data(), 0u);
    printf(\"filter err=%u misses=%u\\n\", stats[WS_ST_ERR].v, miss_len[0].v);
    stats.assign(WS_ST_WORDS, atomic_uint{0u});
    CSymExpandArgs a{1ul, 4ul, 0u, 0u};
    ws_cexpand_sym(cur.data(), cand.data(), cand_fp.data(), cand_key.data(), cands.data(), set.data(), g, stats.data(), a, 0u);
    printf(\"ordered err=%u candidates=%u\\n\", stats[WS_ST_ERR].v, cands[0].v);
    return 0;
}
",
        );
        let encoding = warpspec_abi::ERR_ENCODING;
        assert_eq!(
            out,
            format!("filter err={encoding} misses=0\nordered err={encoding} candidates=0\n")
        );
    }

    /// The liveness recording stops too, and a trapped initial state carries the code the host
    /// refuses
    #[test]
    fn msl_liveness_recording_stops_at_a_state_without_a_key() {
        let out = trapped_key_kernels(
            "msl-key-live",
            Dialect::Msl,
            true,
            "",
            &["bfs.metal", "live.metal"],
            "
int main() {
    const uint k = 18u;
    std::vector<atomic_uint> table(2ul << k), ctl(WS_R_WORDS);
    std::vector<uint> ids(1ul << k), src(8), dst(8), act(1), init_err(6);
    std::vector<ulong> states{0ul, 1ul, 0ul, 0ul}, sbits(4 * LIVE_SW), ebits(8 * LIVE_EW);
    RecArgs a{0u, 1u, k, 4u, 4u, 0u, 0u};
    ctl[WS_R_STATES].v = 1u;
    lv_seed(table.data(), ids.data(), states.data(), sbits.data(), src.data(), dst.data(), ebits.data(), ctl.data(), a, act.data(), init_err.data(), 0u);
    printf(\"seed err=%u\\n\", ctl[WS_R_ERR].v);
    lv_expand(table.data(), ids.data(), states.data(), sbits.data(), src.data(), dst.data(), ebits.data(), ctl.data(), a, act.data(), 0u);
    printf(\"expand err=%u states=%u edges=%u\\n\", ctl[WS_R_ERR].v, ctl[WS_R_STATES].v, ctl[WS_R_EDGES].v);
    ctl[WS_R_ERR].v = 0u;
    a.n = 2u;
    lv_seed(table.data(), ids.data(), states.data(), sbits.data(), src.data(), dst.data(), ebits.data(), ctl.data(), a, act.data(), init_err.data(), 1u);
    printf(\"init err=%u code=%u\\n\", ctl[WS_R_ERR].v, init_err[5]);
    return 0;
}
",
        );
        let encoding = warpspec_abi::ERR_ENCODING;
        let refused = warpspec_abi::INV_OVERFLOW;
        assert_eq!(
            out,
            format!(
                "seed err=0\nexpand err={encoding} states=1 edges=0\ninit err={encoding} code={refused}\n"
            )
        );
    }

    /// The counterexample kernels give the state the code the host refuses before it looks the
    /// key up
    #[test]
    fn msl_traces_mark_a_state_without_a_key() {
        let out = trapped_key_kernels(
            "msl-key-trace",
            Dialect::Msl,
            false,
            "",
            &["trace.metal"],
            "
int main() {
    std::vector<ulong> cur{0ul}, first{0ul}, words(4), fp(4), site(4), cursor(4), pit(4), init{0ul, 1ul};
    std::vector<uint> code(4), slot(4), copy(4), outcome(4), inv(4), pcode(4), pslot(4), pafter(4), eval(2);
    TrArgs a{1ul};
    ws_tr_emit(cur.data(), first.data(), words.data(), fp.data(), code.data(), slot.data(), first.data(), pcode.data(), pslot.data(), pafter.data(), pit.data(), a, 0u);
    printf(\"emit word=%lu code=%u\\n\", words[0], code[0]);
    ws_tr_ordered(cur.data(), first.data(), slot.data(), copy.data(), outcome.data(), code.data(), site.data(), cursor.data(), words.data(), fp.data(), inv.data(), a, 0u);
    printf(\"ordered kept=%d code=%u\\n\", outcome[0] == TRACED_KEPT, inv[0]);
    TrArgs both{2ul};
    for (uint tid = 0; tid < 2; tid++) {
        ws_tr_eval(init.data(), fp.data(), eval.data(), both, tid);
    }
    printf(\"eval codes=%u,%u\\n\", eval[0], eval[1]);
    return 0;
}
",
        );
        let refused = warpspec_abi::INV_OVERFLOW;
        assert_eq!(
            out,
            format!(
                "emit word=1 code={refused}\nordered kept=1 code={refused}\neval codes=0,{refused}\n"
            )
        );
    }

    /// Runs cuda/cu/bfs.cuh on the same model, with its parallel or its ordered seed
    fn cuda_key_kernels(name: &str, ordered: bool, main: &str) -> String {
        trapped_key_kernels(
            &format!("cuda-key-{name}-{ordered}"),
            Dialect::Cuda,
            false,
            &format!("#define WS_ORDERED_SEED {}\n", u32::from(ordered)),
            &["bfs.cuh"],
            main,
        )
    }

    /// CUDA's searches stop as Metal's do: the seed keeps Init's state, and the level that
    /// reaches the state without a key records the encoding error and keeps nothing
    #[test]
    fn cuda_searches_stop_at_a_state_without_a_key() {
        const MAIN: &str = "
int main() {
    const ws_u64 cap = 1024ull;
    std::vector<ws_u64> cur{0ull}, next(4), table(cap), stats(WS_ST_WORDS);
    ws_u64 len = 0;
    ws_seed(cur.data(), 1, next.data(), &len, 4, table.data(), cap, stats.data(), 0, 0);
    printf(\"seed err=%llu added=%llu held=%d\\n\", stats[WS_ST_ERR], stats[WS_ST_ADDED], table[ws_slot_of(COLLIDING, cap)] == COLLIDING);
    len = 0;
    ws_expand(cur.data(), 1, next.data(), &len, 4, table.data(), cap, stats.data(), 0, 0);
    printf(\"expand err=%llu added=%llu next=%llu\\n\", stats[WS_ST_ERR], stats[WS_ST_ADDED], len);
#if WS_ORDERED_SEED
    std::vector<ws_u64> cand(4), cand_fp(4), cand_key(4);
    ws_u64 cands = 0;
    stats.assign(WS_ST_WORDS, 0);
    ws_expand_sym(cur.data(), 0, 1, cand.data(), cand_fp.data(), cand_key.data(), &cands, 4, table.data(), cap, stats.data(), 0);
    printf(\"ordered err=%llu candidates=%llu\\n\", stats[WS_ST_ERR], cands);
#endif
    return 0;
}
";
        let encoding = warpspec_abi::ERR_ENCODING;
        let plain = format!("seed err=0 added=1 held=1\nexpand err={encoding} added=1 next=0\n");
        assert_eq!(cuda_key_kernels("bfs", false, MAIN), plain);
        assert_eq!(
            cuda_key_kernels("bfs", true, MAIN),
            format!("{plain}ordered err={encoding} candidates=0\n")
        );
    }

    /// Deadlock is the run's flag in bfs.cuh, not the model's CHECK_DEADLOCK, which is off here:
    /// the same kernel reports the state without a successor only under the flag
    #[test]
    fn cuda_reports_a_deadlock_only_under_its_runs_flag() {
        let out = cuda_key_kernels(
            "deadlock",
            false,
            "
int main() {
    const ws_u64 cap = 1024ull;
    for (ws_u64 flags : {0ull, WS_FLAG_DEADLOCK}) {
        std::vector<ws_u64> cur{1ull}, next(4), table(cap), stats(WS_ST_WORDS);
        ws_u64 len = 0;
        ws_expand(cur.data(), 1, next.data(), &len, 4, table.data(), cap, stats.data(), 0, flags);
        printf(\"err=%llu next=%llu\\n\", stats[WS_ST_ERR], len);
    }
    return 0;
}
",
        );
        let deadlock = warpspec_abi::ERR_DEADLOCK;
        assert_eq!(out, format!("err=0 next=0\nerr={deadlock} next=0\n"));
    }

    /// The compact and spilled searches' kernels record the encoding error and keep neither the
    /// state nor a key for it
    #[test]
    fn cuda_compact_searches_stop_at_a_state_without_a_key() {
        let out = cuda_key_kernels(
            "compact",
            true,
            "
int main() {
    const ws_u64 nb = 16ull, unwritten = 7ull;
    std::vector<ws_u64> cur{0ull}, bad{1ull}, next(4), set(nb * WS_CSET_WORDS), stats(WS_ST_WORDS);
    ws_u64 len = 0;
    ws_filter(bad.data(), 1, next.data(), &len, 4, set.data(), nb, stats.data());
    printf(\"filter err=%llu misses=%llu\\n\", stats[WS_ST_ERR], len);
    stats.assign(WS_ST_WORDS, 0);
    ws_vinsert(bad.data(), 1, set.data(), nb, stats.data());
    ws_u64 held = 0;
    for (ws_u64 w : set) { held |= w; }
    printf(\"insert err=%llu lost=%llu held=%d\\n\", stats[WS_ST_ERR], stats[WS_SET_LOST], held != 0);
    stats.assign(WS_ST_WORDS, 0);
    std::vector<ws_u64> cand(4), cand_fp(4), cand_key(4);
    ws_u64 cands = 0;
    ws_expand_sym(cur.data(), 0, 1, cand.data(), cand_fp.data(), cand_key.data(), &cands, 4, set.data(), nb, stats.data(), WS_FLAG_CSET);
    printf(\"ordered err=%llu candidates=%llu\\n\", stats[WS_ST_ERR], cands);
    stats.assign(WS_ST_WORDS, 0);
    ws_u64 fp = unwritten;
    ws_fingerprints(cur.data(), 1, &fp, stats.data());
    printf(\"keyed err=%llu right=%d\\n\", stats[WS_ST_ERR], fp == COLLIDING);
    fp = unwritten;
    ws_fingerprints(bad.data(), 1, &fp, stats.data());
    printf(\"unkeyed err=%llu written=%d\\n\", stats[WS_ST_ERR], fp != unwritten);
    return 0;
}
",
        );
        let encoding = warpspec_abi::ERR_ENCODING;
        assert_eq!(
            out,
            format!(
                "filter err={encoding} misses=0\ninsert err={encoding} lost=0 held=0\nordered err={encoding} candidates=0\nkeyed err=0 right=1\nunkeyed err={encoding} written=0\n"
            )
        );
    }

    /// CUDA's counterexample kernels give the state the code the host refuses
    #[test]
    fn cuda_traces_mark_a_state_without_a_key() {
        let out = cuda_key_kernels(
            "trace",
            false,
            "
int main() {
    std::vector<ws_u64> cur{0ull}, first{0ull}, words(4), fp(4), site(4), cursor(4), pit(4), init{1ull};
    std::vector<ws_u32> code(4), slot(4), copy(4), outcome(4), inv(4), pcode(4), pslot(4), pafter(4);
    ws_tr_emit(cur.data(), 1, first.data(), words.data(), fp.data(), code.data(), slot.data(), first.data(), pcode.data(), pslot.data(), pafter.data(), pit.data());
    printf(\"emit word=%llu code=%u\\n\", words[0], code[0]);
    ws_tr_ordered(cur.data(), 1, first.data(), slot.data(), copy.data(), outcome.data(), code.data(), site.data(), cursor.data(), words.data(), fp.data(), inv.data());
    printf(\"ordered kept=%d code=%u\\n\", outcome[0] == TRACED_KEPT, inv[0]);
    ws_u32 eval = 0;
    ws_tr_eval(init.data(), 1, fp.data(), &eval);
    printf(\"eval code=%u\\n\", eval);
    return 0;
}
",
        );
        let refused = warpspec_abi::INV_OVERFLOW;
        assert_eq!(
            out,
            format!(
                "emit word=1 code={refused}\nordered kept=1 code={refused}\neval code={refused}\n"
            )
        );
    }

    /// Two ends in one level, in either order: the search stops with every one's bit, never
    /// passing, and the ordered records say of each state what it came to, so the host takes the
    /// first as TLC does. A state that violates an invariant before another traps is a violation
    #[test]
    fn a_trap_hides_no_violation_and_passes_for_none() {
        use trap_order::{End, LEVELS, parent};
        const MSL: &str = "
int main() {
    const uint k = 18u;
    for (ulong parent : PARENTS) {
        std::vector<ulong> cur{parent}, next(4), first{0ul}, words(4), fp(4), site(4), cursor(4);
        std::vector<uint> ctl(WS_CTL_WORDS), code(4), slot(4), copy(4), outcome(4), inv(4);
        std::vector<atomic_uint> table(2ul << k), stats(WS_ST_WORDS), len(1);
        Args a{1ul, 4ul, k, 0u, 0u, 0u};
        ctl[WS_CTL_N] = 1u;
        ws_expand(cur.data(), next.data(), len.data(), table.data(), stats.data(), a, ctl.data(), 0u);
        TrArgs t{1ul};
        ws_tr_ordered(cur.data(), first.data(), slot.data(), copy.data(), outcome.data(), code.data(), site.data(), cursor.data(), words.data(), fp.data(), inv.data(), t, 0u);
        printf(\"%u %u %u %u\\n\", stats[WS_ST_ERR].v, stats[WS_ST_INV].v, inv[0], inv[1]);
    }
    std::vector<ulong> cur{NO_STEP}, next(4), sites(1);
    std::vector<uint> ctl(WS_CTL_WORDS), kids(1), generated(1), over(1), pruned(1);
    std::vector<atomic_uint> table(2ul << k), stats(WS_ST_WORDS), len(1);
    Args a{1ul, 4ul, k, 0u, 0u, 0u};
    ctl[WS_CTL_N] = 1u;
    ws_expand(cur.data(), next.data(), len.data(), table.data(), stats.data(), a, ctl.data(), 0u);
    TrArgs t{1ul};
    ws_tr_count(cur.data(), kids.data(), generated.data(), over.data(), sites.data(), pruned.data(), t, 0u);
    printf(\"%u %u %u\\n\", stats[WS_ST_ERR].v, len[0].v, generated[0]);
    return 0;
}
";
        const CUDA: &str = "
int main() {
    const ws_u64 cap = 1024ull;
    for (ws_u64 parent : PARENTS) {
        std::vector<ws_u64> cur{parent}, next(4), first{0ull}, words(4), fp(4), site(4), cursor(4), table(cap), stats(WS_ST_WORDS);
        std::vector<ws_u32> code(4), slot(4), copy(4), outcome(4), inv(4);
        ws_u64 len = 0;
        ws_expand(cur.data(), 1, next.data(), &len, 4, table.data(), cap, stats.data(), 0, 0);
        ws_tr_ordered(cur.data(), 1, first.data(), slot.data(), copy.data(), outcome.data(), code.data(), site.data(), cursor.data(), words.data(), fp.data(), inv.data());
        printf(\"%llu %llu %u %u\\n\", stats[WS_ST_ERR], stats[WS_ST_INV], inv[0], inv[1]);
    }
    std::vector<ws_u64> cur{NO_STEP}, next(4), sites(1), table(cap), stats(WS_ST_WORDS);
    std::vector<ws_u32> kids(1), generated(1), over(1), pruned(1);
    ws_u64 len = 0;
    ws_expand(cur.data(), 1, next.data(), &len, 4, table.data(), cap, stats.data(), 0, 0);
    ws_tr_count(cur.data(), 1, kids.data(), generated.data(), over.data(), sites.data(), pruned.data());
    printf(\"%llu %llu %u\\n\", stats[WS_ST_ERR], len, generated[0]);
    return 0;
}
";
        let parents = LEVELS.map(|p| format!("{}ull", parent(p)));
        let parents = format!(
            "static const ws_u64 NO_STEP = {}ull, PARENTS[] = {{{}}};\n",
            trap_order::NO_STEP,
            parents.join(", ")
        );
        let m = trap_order::module(parent(LEVELS[0]));
        for (d, tag, head, included, main) in [
            (
                Dialect::Msl,
                "msl-order",
                "",
                &["bfs.metal", "trace.metal"][..],
                MSL,
            ),
            (
                Dialect::Cuda,
                "cuda-order",
                "#define WS_ORDERED_SEED 0\n",
                &["bfs.cuh"],
                CUDA,
            ),
        ] {
            let out = kernels_of(&m, tag, d, &format!("{head}{parents}"), included, main);
            let (levels, step) = out.trim_end().rsplit_once('\n').expect("a last line");
            let (encoding, saturated) = (warpspec_abi::ERR_ENCODING, warpspec_abi::SATURATED);
            assert_eq!(step, format!("{encoding} 0 {saturated}"), "{tag}: no step");
            assert_eq!(levels.lines().count(), LEVELS.len(), "{tag}");
            for (line, pair) in levels.lines().zip(LEVELS) {
                let (err, code) = End::level(pair);
                let key = match code {
                    0 => 0,
                    code => warpspec_abi::kernel::INV_KEY_TOP - code,
                };
                let [a, b] = pair.map(End::code);
                let host = if a == 0 { b } else { a };
                assert_eq!(host, End::first(pair).code(), "{tag}: {pair:?}");
                assert_eq!(line, format!("{err} {key} {a} {b}"), "{tag}: {pair:?}");
            }
        }
    }

    /// A trace walk that traps gives the count the host refuses to lay out
    #[test]
    fn trace_walks_saturate_on_a_trap() {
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
        let m = m.finish().unwrap();
        const MAIN: &str = "
struct Sink {
    unsigned long long kept = 0;
    bool trace_kept(ws_u32, ws_u32, const State& t) { kept = t[0]; return false; }
    template <typename... A> bool trace_overflow(A...) { return false; }
    template <typename... A> bool trace_pruned(A...) { return false; }
};
int main() {
    for (ws_u64 x = 0; x < 3; x++) {
        State s{{x}};
        Sink k;
        ws_u32 n = traced_successors(s, k);
        printf(\"%u %llu\\n\", n, n == 1u ? k.kept : 0ull);
    }
    return 0;
}
";
        for (d, name) in DIALECTS {
            let out = sanitized(&format!("{name}-trace"), &(source(&m, d) + MAIN));
            assert_eq!(out, "1 0\n4294967295 0\n1 60\n", "{name}");
        }
    }

    /// A liveness atom that traps gives the one code the host never reads as an atom's error
    #[test]
    fn liveness_atoms_report_a_trap() {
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
        const MAIN: &str = "
int main() {
    for (ws_u64 x = 0; x < 2; x++) {
        State s{{x}}, t{{x + 1}};
        WORDS<ws_u64, LIVE_SW> sb{};
        WORDS<ws_u64, LIVE_EW> eb{};
        ws_u32 a = live_state(s, true, sb), b = live_step(s, t, true, eb);
        printf(\"%u %u %llu\\n\", a, b, a == 0u ? (unsigned long long)eb[0] : 0ull);
    }
    return 0;
}
";
        let trapped = warpspec_lir::meta::LIVE_TRAPPED;
        for (d, name) in DIALECTS {
            let words = match d {
                Dialect::Msl => "array",
                Dialect::Cuda => "ws_array",
            };
            let tu = format!("{}#define WORDS {words}\n{MAIN}", source(&m, d));
            assert_eq!(
                sanitized(&format!("{name}-live"), &tu),
                format!("{trapped} {trapped} 0\n0 0 1\n"),
                "{name}"
            );
        }
    }
}
