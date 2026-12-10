//! warpspec-lir over the checked-in models (model/gen): every one lowers to MSL and CUDA C++,
//! and on Unix the MSL of two of them, built for the host with metal/msl/prelude.metal behind
//! a small MSL shim (tests/host), searches to TLC's counts

use std::path::{Path, PathBuf};
#[cfg(unix)]
use std::process::Command;

use warpspec_lir::gpu::Kind;
use warpspec_lir::meta::Pruned;
use warpspec_lir::{Dialect, emit, lower, lower_model, lower_model_skipping_pruned_checks};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn model(name: &str) -> String {
    std::fs::read_to_string(root().join(format!("model/gen/{name}.rs"))).expect("read the model")
}

#[test]
fn every_model_lowers_to_both_dialects() {
    let mut names: Vec<String> = std::fs::read_dir(root().join("model/gen"))
        .expect("model/gen")
        .filter_map(|e| Some(e.ok()?.path().file_stem()?.to_string_lossy().into_owned()))
        .collect();
    names.sort();
    assert!(names.len() >= 30, "{names:?}");
    let mut failed = Vec::new();
    for name in &names {
        let res = lower(&model(name))
            .map_err(|b| b.to_string())
            .and_then(|m| {
                for d in [Dialect::Msl, Dialect::Cuda] {
                    let code = emit(&m, d).map_err(|b| b.to_string())?;
                    if !code.contains("fingerprint(") {
                        return Err(format!("{d:?}: no fingerprint"));
                    }
                }
                Ok(())
            });
        if let Err(e) = res {
            failed.push(format!("{name}: {e}"));
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));

    let m = lower(&model("ewd998_n3")).expect("lowers");
    assert_eq!(m.meta.words, 1);
    assert_eq!(m.meta.init.len(), 192);
    // pending and token.pos are encoded from -1, since Next steps past TypeOK's lower bounds,
    // and TLC interns "white" before "black" so color = [i |-> "white"] comes first
    assert_eq!(m.meta.init[..2], [0x20249b739c, 0x20449b739c]);
    assert_eq!(m.meta.init_generated, 192);
    assert!(!m.meta.check_deadlock);
    assert_eq!(
        m.meta.invariant_names,
        ["TerminationDetection", "Inv", "TypeOK"]
    );
    assert_eq!(
        (m.meta.inv_eval_error, m.meta.inv_overflow),
        (1 << 30, 1 << 29)
    );
}

/// The second, 128-bit-only fingerprint hash lowers with the model for the CPU backends but
/// stays out of the GPU kernels, whose tables key on the 64-bit hash alone
#[test]
fn gpu_kernels_leave_out_the_high_fingerprint_hash() {
    let m = lower(&model("ewd998_n3")).expect("lowers");
    assert!(m.func("fingerprint_hi").is_some());
    for d in [Dialect::Msl, Dialect::Cuda] {
        let code = emit(&m, d).expect("emits");
        assert!(code.contains("fingerprint("), "{d:?}: no fingerprint");
        assert!(
            !code.contains("fingerprint_hi"),
            "{d:?}: fingerprint_hi emitted"
        );
        assert!(!code.contains("fmix_hi"), "{d:?}: fmix_hi emitted");
    }
}

/// A model that checks the states a CONSTRAINT prunes, as TLC does, lowers for both GPU
/// dialects with those checks (`sink.pruned`) and the codes the host parses them with; only
/// Metal's liveness pass, which does not check them, keeps such a model off its GPU
#[test]
fn pruned_state_checks_lower_for_the_gpu() {
    // TracePruned fails Inv only on a successor the CONSTRAINT prunes, PrunedStartInv only on
    // an initial state it prunes, and MCLamportMutex's CONSTRAINT prunes states it checks
    for (name, init) in [
        ("trace_pruned", &[][..]),
        ("trace_pruned_init", &[1][..]),
        ("lm_c6", &[][..]),
    ] {
        let src = model(name);
        assert!(lower(&src).expect("lowers").meta.pruned_checks, "{name}");
        for d in [Dialect::Msl, Dialect::Cuda] {
            let low = lower_model(&src, name, d).expect(name);
            let Pruned::Checked(codes) = &low.meta.pruned else {
                panic!("{name} {d:?}: {:?}", low.meta.pruned)
            };
            assert_eq!(codes.init, init, "{name} {d:?}");
            assert_eq!((codes.property, codes.cursor_words), (1 << 28, 1));
            // the model reports its pruned successors, and the trace kernels' successors too
            assert!(low.code.contains(".pruned("), "{name} {d:?}");
            let skipped = lower_model_skipping_pruned_checks(&src, name, d).expect(name);
            assert!(!skipped.code.contains(".pruned("), "{name} {d:?}");
        }
    }
    // without a constraint nothing is pruned, and the model lowers as before
    let src = model("trace_diehard");
    assert!(!lower(&src).expect("lowers").meta.pruned_checks);
    let low = lower_model(&src, "trace_diehard", Dialect::Cuda).expect("lowers");
    assert_eq!(low.meta.pruned, Pruned::None);

    // neither GPU's liveness pass checks a pruned state, so a model with temporal PROPERTIES
    // stays off both
    let src = model("pruned_seq_prop");
    for (d, backend) in [(Dialect::Msl, "Metal"), (Dialect::Cuda, "CUDA")] {
        let b = lower_model(&src, "pruned_seq_prop", d).expect_err(backend);
        assert_eq!(b.kind, Kind::PrunedChecks);
        assert!(
            b.reason
                .contains(&format!("the {backend} liveness pass does not check them")),
            "{b}"
        );
        assert!(b.hint.contains("--skip-liveness"), "{b}");
    }
}

/// Builds the model's MSL for the host with `tests/host/bfs.h` and gives the search's JSON line
#[cfg(unix)]
fn host_search(name: &str) -> String {
    let m = lower(&model(name)).expect("lowers");
    let msl = emit(&m, Dialect::Msl).expect("emits MSL");
    let host = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/host");
    let words = m.meta.words;
    let init: Vec<String> = m.meta.init.iter().map(|w| format!("{w}ull")).collect();
    let driver = format!(
        "#define WS_NINIT {n}ull\n#define WS_INIT_GENERATED {gen}ull\n\
         static const unsigned long long ws_init_words[] = {{{init}}};\n#include \"{bfs}\"\n",
        bfs = host.join("bfs.h").display(),
        n = m.meta.init.len() as u64 / words,
        gen = m.meta.init_generated,
        init = init.join(", "),
    );
    host_run(name, words, &msl, &driver)
}

/// Builds `msl` for the host with metal/msl/prelude.metal behind the MSL shim, followed by
/// `main_src`, runs it and gives its stdout
#[cfg(unix)]
fn host_run(name: &str, words: u64, msl: &str, main_src: &str) -> String {
    let prelude: String = std::fs::read_to_string(root().join("crates/metal/msl/prelude.metal"))
        .expect("the MSL prelude")
        .lines()
        .filter(|l| !l.starts_with("#include <metal_stdlib>") && !l.starts_with("using namespace"))
        .map(|l| format!("{l}\n"))
        .collect();
    let host = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/host");
    let tu = format!(
        "#include <cstdio>\n#include \"{shim}\"\n#define WS_W {words}\n{prelude}\n{msl}\n{main_src}",
        shim = host.join("msl_shim.h").display(),
    );
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("host-msl-{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let (src, exe) = (dir.join("model.cpp"), dir.join("model"));
    std::fs::write(&src, tu).unwrap();
    let cxx = std::env::var("CXX").unwrap_or_else(|_| "c++".into());
    // MSL's char is signed, which AArch64 Linux's C++ char is not
    let out = Command::new(&cxx)
        .args(["-std=c++17", "-O1", "-w", "-fsigned-char", "-o"])
        .arg(&exe)
        .arg(&src)
        .output()
        .unwrap_or_else(|e| panic!("run {cxx} (set CXX to a C++17 compiler): {e}"));
    assert!(
        out.status.success(),
        "{name}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = Command::new(&exe).output().expect("run the host build");
    assert!(out.status.success(), "{name}: the host build failed");
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

#[cfg(unix)]
#[test]
fn msl_searches_to_tlc_counts_on_the_host() {
    for (name, want) in [
        ("ewd998big_n2", (16354, 83308, 35)),
        ("lm_c6", (724274, 2729079, 61)),
    ] {
        let line = host_search(name);
        let (d, g, depth) = want;
        assert_eq!(
            line,
            format!(
                "{{\"distinct\":{d},\"generated\":{g},\"depth\":{depth},\"stop\":\"none\",\"code\":0}}"
            ),
            "{name}"
        );
    }
}

/// Defines each probe as Rust and keeps its source, so a test compares the lowering's result
/// with rustc's
macro_rules! probes {
    ($($item:item)*) => {
        // rustc runs them only where the host build runs, on Unix
        $(#[cfg(unix)] $item)*
        const PROBES: &str = concat!($(stringify!($item), "\n"),*);
    };
}

probes! {
    const FLAG: bool = !true;
    const HALF: u64 = (u64::MAX / 2) >> 3;
    fn p_cast_untyped() -> u64 { ((1 << 8) as u8) as u64 }
    fn p_mul_u16() -> u64 { let a: u16 = 65535; let b: u16 = 65535; a.wrapping_mul(b) as u64 }
    fn p_mul_u8() -> u64 { let a: u8 = 255; let b: u8 = 255; a.wrapping_mul(b) as u64 }
    fn p_not_flag() -> u64 { FLAG as u64 }
    fn p_unsigned_const() -> u64 { HALF }
    fn p_ref_const() -> u64 { let r = &u32::MAX; *r as u64 }
    fn p_reverse_u64() -> u64 { let x: u64 = 0x0123_4567_89ab_cdef; x.reverse_bits() }
    fn p_reverse_u32() -> u64 { let x: u32 = 0x8000_0003; x.reverse_bits() as u64 }
}

const PROBE_NAMES: [&str; 8] = [
    "p_cast_untyped",
    "p_mul_u16",
    "p_mul_u8",
    "p_not_flag",
    "p_unsigned_const",
    "p_ref_const",
    "p_reverse_u64",
    "p_reverse_u32",
];

#[test]
fn constants_and_casts_keep_rust_semantics() {
    let src = format!("{}\n{PROBES}", model("ewd998_n3"));
    let m = lower(&src).expect("lowers");
    for name in PROBE_NAMES {
        assert!(m.func(name).is_some(), "{name} not lowered");
    }

    // a 128-bit constant evaluates unsigned, and a reference return has no C-family twin
    let wide = format!("{src}\nconst MASK: u128 = u128::MAX / 2;\n");
    let m = lower(&wide).expect("lowers");
    let mask = m.consts.iter().find(|c| c.name == "MASK").expect("MASK");
    assert_eq!(
        mask.value,
        warpspec_lir::ir::ConstVal::Int(i128::MAX),
        "u128::MAX / 2"
    );
    let aliasing = format!("{src}\nfn id(x: &mut u64) -> &mut u64 {{ x }}\n");
    let err = lower(&aliasing).expect_err("a reference return");
    assert_eq!(err.kind, warpspec_lir::gpu::Kind::UnsupportedConstruct);
    assert!(err.reason.contains("id: returns a reference"), "{err}");
}

#[cfg(unix)]
#[test]
fn probes_match_rustc_on_the_host() {
    let src = format!("{}\n{PROBES}", model("ewd998_n3"));
    let m = lower(&src).expect("lowers");
    let msl = emit(&m, Dialect::Msl).expect("emits MSL");
    let calls: String = PROBE_NAMES
        .iter()
        // the emitter prefixes the model's function names with m_
        .map(|n| format!("    std::printf(\"%llu\\n\", (unsigned long long)m_{n}());\n"))
        .collect();
    let main = format!("int main() {{\n{calls}    return 0;\n}}\n");
    let got = host_run("probes", m.meta.words, &msl, &main);
    let want: Vec<String> = [
        p_cast_untyped(),
        p_mul_u16(),
        p_mul_u8(),
        p_not_flag(),
        p_unsigned_const(),
        p_ref_const(),
        p_reverse_u64(),
        p_reverse_u32(),
    ]
    .iter()
    .map(u64::to_string)
    .collect();
    assert_eq!(got.lines().collect::<Vec<_>>(), want);
}

#[test]
fn msl_lowers_wide_integers_to_its_two_word_structs() {
    let src = format!(
        "{}\nfn wide(x: u64) -> u64 {{ ((x as u128) << 64 >> 64) as u64 }}\nfn swide(x: i64) -> i128 {{ (x as i128).wrapping_mul(-3) }}\n",
        model("ewd998_n3")
    );
    let m = lower(&src).expect("lowers");
    assert_eq!(m.widest_int(), 128);
    let msl = emit(&m, Dialect::Msl).expect("Metal takes 128-bit integers");
    assert!(
        msl.contains("ulong(ws_lo(((ws_u128_of(ulong(x)) << 64) >> 64)))"),
        "{msl}"
    );
    assert!(
        msl.contains(
            "ws_wmul(ws_i128_of(long(x)), ws_i128(18446744073709551613ul, 18446744073709551615ul))"
        ),
        "{msl}"
    );
    assert!(emit(&m, Dialect::Cuda).is_ok());
    assert_eq!(lower(&model("ewd998_n3")).unwrap().widest_int(), 64);
}

/// Every checked-in model reads back from the file the generator writes beside its CPU
/// lowering as the module it lowered to, its liveness atoms and tables and, lowered with the
/// checks of pruned states, their decoders included, and a file of another IR, or lowered
/// from other generated Rust, is refused
#[test]
fn every_model_round_trips_through_the_wire_format() {
    let mut names: Vec<String> = std::fs::read_dir(root().join("model/gen"))
        .expect("model/gen")
        .filter_map(|e| Some(e.ok()?.path().file_stem()?.to_string_lossy().into_owned()))
        .collect();
    names.sort();
    let (mut read, mut live, mut pruned) = (0, 0, 0);
    let mut failed = Vec::new();
    for name in &names {
        let src = model(name);
        for m in [
            lower(&src).expect("lowers"),
            warpspec_lir::rust::lower_checking_pruned(&src).expect("lowers with pruned checks"),
        ] {
            let Some(text) = warpspec_lir::wire::to_string(&m, &src) else {
                assert!(
                    matches!(m.live, warpspec_lir::ir::Liveness::Unsupported(_)),
                    "{name}: only atoms that did not lower stay off the file"
                );
                continue;
            };
            match warpspec_lir::wire::from_str(&text, &src) {
                Ok(back) if back == m => {
                    read += 1;
                    live += usize::from(matches!(m.live, warpspec_lir::ir::Liveness::Lowered(_)));
                    pruned += usize::from(matches!(m.pruned_trace, Some(Ok(_))));
                }
                Ok(_) => failed.push(format!("{name}: reads back as another module")),
                Err(e) => failed.push(format!("{name}: {e}")),
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(read >= 40, "only {read} lowerings");
    assert!(live >= 10, "only {live} lowerings with liveness atoms");
    assert!(
        pruned >= 4,
        "only {pruned} lowerings with pruned states' decoders"
    );

    let src = model("ewd998_n3");
    let text = warpspec_lir::wire::to_string(&lower(&src).unwrap(), &src).unwrap();
    let other = text.replacen(&warpspec_lir::wire::format(), "0000000000000000", 1);
    let e = warpspec_lir::wire::from_str(&other, &src).unwrap_err();
    assert!(e.contains("IR 0000000000000000"), "{e}");
    let e = warpspec_lir::wire::from_str(&text, &model("ewd998_n4")).unwrap_err();
    assert_eq!(e, "the lowered model is of other generated Rust");
}

/// The membership-guards fixture lowers cleanly to LIR, CUDA, and MSL, and the LIR
/// interpreter matches TLC: initial state `v = 0` passes `invariants_hold` (`0`), while
/// successor `v = 2` stops with `INV_EVAL_ERROR | 1` (`0x4000_0001`) because TLC sorts
/// `<<1, 2>>` ahead of `<<2, 1>>`
#[test]
fn membership_guards_lower_to_cuda_and_msl_and_interp_matches_tlc() {
    let src = std::fs::read_to_string(root().join("crates/ptx/fixtures/membership_guards.rs"))
        .expect("read membership_guards fixture");
    let m = lower(&src).expect("membership_guards lowers to LIR");
    let cuda = emit(&m, Dialect::Cuda).expect("membership_guards emits CUDA");
    let msl = emit(&m, Dialect::Msl).expect("membership_guards emits MSL");
    assert!(cuda.contains("invariants_hold"), "{cuda}");
    assert!(msl.contains("invariants_hold"), "{msl}");

    let it = warpspec_lir::interp::Interp::new(&m).expect("interpreter");
    let eval_inv = |v: u64| -> u64 {
        let mut args = [warpspec_lir::interp::Value::Array(vec![
            warpspec_lir::interp::Value::Int(warpspec_lir::ir::Int::U64, i128::from(v)),
        ])];
        it.call("invariants_hold", &mut args, None)
            .expect("invariants_hold")
            .bits()
            .expect("u32 code") as u64
    };
    assert_eq!(eval_inv(0), 0, "v = 0 passes Inv");
    assert_eq!(
        eval_inv(2),
        (1u64 << 30) | 1,
        "v = 2 raises TLC invariant evaluation error on Inv"
    );
}

/// The normalized-fn fixture lowers cleanly to LIR, CUDA, and MSL, and the LIR interpreter
/// matches TLC: `v = 0` passes `invariants_hold` (`0`), while `v = 1` stops with
/// `INV_EVAL_ERROR | 1` (`0x4000_0001`) because `F = F` normalized `F` before `F[<<1,1,2>>]`
#[test]
fn normalized_fn_lowers_to_cuda_and_msl_and_interp_matches_tlc() {
    let src = std::fs::read_to_string(root().join("crates/ptx/fixtures/normalized_fn.rs"))
        .expect("read normalized_fn fixture");
    let m = lower(&src).expect("normalized_fn lowers to LIR");
    let cuda = emit(&m, Dialect::Cuda).expect("normalized_fn emits CUDA");
    let msl = emit(&m, Dialect::Msl).expect("normalized_fn emits MSL");
    assert!(cuda.contains("invariants_hold"), "{cuda}");
    assert!(msl.contains("invariants_hold"), "{msl}");

    let it = warpspec_lir::interp::Interp::new(&m).expect("interpreter");
    let eval_inv = |v: u64| -> u64 {
        let mut args = [warpspec_lir::interp::Value::Array(vec![
            warpspec_lir::interp::Value::Int(warpspec_lir::ir::Int::U64, i128::from(v)),
        ])];
        it.call("invariants_hold", &mut args, None)
            .expect("invariants_hold")
            .bits()
            .expect("u32 code") as u64
    };
    assert_eq!(eval_inv(0), 0, "v = 0 passes Inv");
    assert_eq!(
        eval_inv(1),
        (1u64 << 30) | 1,
        "v = 1 raises TLC invariant evaluation error on Inv"
    );
}
