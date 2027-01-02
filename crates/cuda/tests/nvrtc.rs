//! NVRTC compiles the BFS program, prelude.cuh and bfs.cuh around a small model, to PTX and
//! to a CUBIN. The tests that need an installed NVRTC are ignored. Nothing here calls the CUDA
//! driver

#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};

use warpspec_cuda::compile::{CompileError, compile, options};
use warpspec_cuda::driver::Image;
use warpspec_cuda::nvrtc::{Nvrtc, NvrtcError};
use warpspec_cuda::{Model, Program, StepRule};
use warpspec_lir::Dialect;

/// Two counters that each step up to 3, the shape of the generator's CUDA output
const TOY: &str = r#"
WS_CONST bool CHECK_DEADLOCK = true;
WS_CONST ws_u32 PRUNED_PROPERTY = 0u;
WS_CONST ws_u32 PRUNED_TRUNCATED = 0u;
WS_CONST ws_u32 TRACED_KEPT = 0u;

template <typename S> WS_FN ws_u32 successors(const State& s, S& sink) {
    ws_u32 n = 0;
    for (ws_u32 i = 0; i < 2; i++) {
        sink.generated();
        if (s[i] < 3) {
            State t = s;
            t[i] = ws_wadd(t[i], (ws_u64)1);
            sink.emit(t);
            n++;
        }
    }
    return n;
}

// the ordered trace walk: each enabled build once, kept, from an empty cursor
template <typename F> WS_FN ws_u32 traced_ordered(const State& s, F& f) {
    ws_u32 n = 0;
    ws_array<ws_u64, 1> from = {};
    for (ws_u32 i = 0; i < 2; i++) {
        if (s[i] < 3) {
            State t = s;
            t[i] = ws_wadd(t[i], (ws_u64)1);
            n++;
            if (f.trace_build(i, 1u, TRACED_KEPT, 0u, 0xffffffffffffffffull, from, t)) {
                return n;
            }
        }
    }
    return n;
}

// what the trace kernels expand with: the same successors, each with the slot that built it
template <typename F> WS_FN ws_u32 traced_successors(const State& s, F& f) {
    ws_u32 n = 0;
    for (ws_u32 i = 0; i < 2; i++) {
        if (s[i] < 3) {
            State t = s;
            t[i] = ws_wadd(t[i], (ws_u64)1);
            if (f.trace_kept(i, 1u, t)) {
                return n + 1u;
            }
        }
        n++;
    }
    return n;
}

WS_FN ws_u32 invariants_hold(const State& s) { return s[0] + s[1] <= 6 ? 0u : 1u; }

WS_FN bool fingerprint(const State& s, ws_u64& key) {
    ws_u64 h = 0x9e3779b97f4a7c15ull;
    for (ws_u32 i = 0; i < WS_W; i++) {
        h = (h ^ s[i]) * 0xff51afd7ed558ccdull;
        h ^= h >> 33;
    }
    key = h == 0 ? 1 : h;
    return true;
}
"#;

const KERNELS: [&str; 12] = [
    "ws_seed",
    "ws_expand",
    "ws_step",
    "ws_rehash",
    "ws_check",
    "ws_fingerprints",
    "ws_filter",
    "ws_vinsert",
    "ws_tr_eval",
    "ws_tr_count",
    "ws_tr_emit",
    "ws_tr_ordered",
];

fn nvrtc() -> Nvrtc {
    Nvrtc::load().unwrap_or_else(|e| panic!("{e}"))
}

/// The newest real and virtual targets this NVRTC compiles for, such as `sm_120` and
/// `compute_120`, so the tests run with whichever toolkit is installed
fn targets(nvrtc: &Nvrtc) -> (String, String) {
    let archs = nvrtc.supported_archs().expect("NVRTC lists its targets");
    let cap = archs.last().expect("NVRTC supports at least one target");
    (format!("sm_{cap}"), format!("compute_{cap}"))
}

fn toy_source(ordered_seed: bool, cu: &str) -> String {
    warpspec_cuda::format_program_source(2, ordered_seed, cu)
}

fn assert_no_calls(ptx: &str) {
    let calls: Vec<&str> = ptx
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("call"))
        .collect();
    assert!(
        calls.is_empty(),
        "the PTX calls out instead of inlining: {calls:?}"
    );
}

#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
fn compiles_a_bare_kernel_to_ptx_and_cubin() {
    let nvrtc = nvrtc();
    let (real, virt) = targets(&nvrtc);
    let src = r#"extern "C" __global__ void bump(unsigned long long* p) { p[threadIdx.x] += 1; }"#;

    let virt = nvrtc.compile(src, "bump.cu", &options(&virt)).unwrap();
    assert!(virt.ptx.as_deref().unwrap().contains(".entry bump("));
    assert!(
        virt.cubin.is_none(),
        "a virtual architecture yields no CUBIN"
    );

    let real = nvrtc.compile(src, "bump.cu", &options(&real)).unwrap();
    assert!(real.cubin.as_deref().unwrap().starts_with(b"\x7fELF"));
}

#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
fn compiles_the_bfs_program_around_a_model() {
    let nvrtc = nvrtc();
    let (real, virt) = targets(&nvrtc);
    let src = toy_source(false, TOY);

    let compiled = nvrtc
        .compile(&src, "toy.cu", &options(&virt))
        .unwrap_or_else(|e| panic!("NVRTC {:?} at {}: {e}", nvrtc.version, nvrtc.path));
    let ptx = compiled.ptx.expect("a virtual architecture yields PTX");
    for k in KERNELS {
        assert!(
            ptx.contains(&format!(".entry {k}(")),
            "no kernel {k} in the PTX"
        );
    }
    assert_no_calls(&ptx);

    let compiled = nvrtc.compile(&src, "toy.cu", &options(&real)).unwrap();
    let cubin = compiled.cubin.expect("a real architecture yields a CUBIN");
    assert!(cubin.starts_with(b"\x7fELF"));
    // the driver's image check accepts what NVRTC makes, without calling the driver
    Image::cubin(&cubin).unwrap();
    for k in KERNELS {
        // the ELF's string table names each kernel
        assert!(
            cubin
                .windows(k.len() + 1)
                .any(|w| w[..k.len()] == *k.as_bytes() && w[k.len()] == 0)
        );
    }

    // With SYMMETRY enabled, NVRTC also compiles and inlines ws_expand_sym and ws_sym_commit.
    let sym_src = toy_source(true, TOY);
    let sym_ptx = nvrtc
        .compile(&sym_src, "toy_sym.cu", &options(&virt))
        .unwrap_or_else(|e| panic!("NVRTC symmetry compile failed: {e}"))
        .ptx
        .expect("PTX");
    for k in ["ws_expand_sym", "ws_sym_commit"] {
        assert!(
            sym_ptx.contains(&format!(".entry {k}(")),
            "no kernel {k} in symmetry PTX"
        );
    }
    assert_no_calls(&sym_ptx);
    let sym_cubin = nvrtc
        .compile(&sym_src, "toy_sym.cu", &options(&real))
        .unwrap()
        .cubin
        .expect("CUBIN");
    Image::cubin(&sym_cubin).unwrap();
}

/// A model with a VIEW lowers to CUDA with `meta.view` set, in the order a VIEW needs
#[test]
fn a_generated_model_with_a_view_lowers_to_cuda() {
    let src = view_source();
    assert!(
        src.contains("#define WS_ORDERED_SEED 1"),
        "VIEW model must enable WS_ORDERED_SEED"
    );
}

/// The CUDA source of a model with a VIEW, whose fingerprints the VIEW collapses
fn view_source() -> String {
    let tla = "---- MODULE CounterView ----\n\
         EXTENDS Integers\n\
         VARIABLES x, y\n\
         Init == x = 0 /\\ y \\in {0, 1}\n\
         Next == x < 2 /\\ x' = x + 1 /\\ y' = (y + 1) % 2\n\
         View == x\n\
         ====\n";
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let view_pkg = pipeline::Fixture::load("CounterView", tla, "INIT Init\nNEXT Next\nVIEW View\n")
        .unwrap()
        .compile(request, Default::default())
        .unwrap_or_else(|e| panic!("CounterView with VIEW: {e}"));
    let plain_pkg = pipeline::Fixture::load("CounterView", tla, "INIT Init\nNEXT Next\n")
        .unwrap()
        .compile(request, Default::default())
        .unwrap_or_else(|e| panic!("CounterView without VIEW: {e}"));
    let view_mod = view_pkg.lir().expect("verdict module");
    let plain_mod = plain_pkg.lir().expect("verdict module");

    // Verify VIEW actually changes fingerprinting: states differing only in y collide under VIEW
    let state_val = |words: &[u64]| {
        warpspec_lir::interp::Value::Array(
            words
                .iter()
                .map(|&w| {
                    warpspec_lir::interp::Value::Int(warpspec_lir::ir::Int::U64, i128::from(w))
                })
                .collect(),
        )
    };
    let view_interp = warpspec_lir::interp::Interp::new(view_mod.module()).unwrap();
    let plain_interp = warpspec_lir::interp::Interp::new(plain_mod.module()).unwrap();
    let w = view_mod.module().meta.words as usize;
    let inits: Vec<&[u64]> = view_mod.module().meta.init.chunks(w).collect();
    assert_eq!(inits.len(), 2, "Init produces two (x=0, y) states");
    let view_fps: Vec<_> = inits
        .iter()
        .map(|s| {
            view_interp
                .call("fingerprint", &mut [state_val(s)], None)
                .unwrap()
        })
        .collect();
    let plain_fps: Vec<_> = inits
        .iter()
        .map(|s| {
            plain_interp
                .call("fingerprint", &mut [state_val(s)], None)
                .unwrap()
        })
        .collect();
    assert_eq!(view_fps[0], view_fps[1], "VIEW collapses y");
    assert_ne!(plain_fps[0], plain_fps[1], "without VIEW y stays distinct");

    let low = warpspec_lir::lower_module(view_mod.clone(), "counter_view", Dialect::Cuda).unwrap();
    let plain_low =
        warpspec_lir::lower_module(plain_mod.clone(), "counter_view", Dialect::Cuda).unwrap();
    assert!(low.meta().view && !low.meta().view_init_error);
    assert!(!plain_low.meta().view);
    assert_ne!(
        low.code(),
        plain_low.code(),
        "VIEW reaches emitted CUDA code"
    );
    let model = Model::from_runnable(&low.into_runnable()).unwrap();
    model.source().unwrap()
}

#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
fn compiles_a_generated_model_with_a_view() {
    let src = view_source();
    let nvrtc = nvrtc();
    let (real, virt) = targets(&nvrtc);
    let ptx = nvrtc
        .compile(&src, "counter_view.cu", &options(&virt))
        .unwrap_or_else(|e| panic!("NVRTC {:?} at {}: {e}", nvrtc.version, nvrtc.path))
        .ptx
        .expect("a virtual architecture yields PTX");
    for k in KERNELS
        .iter()
        .copied()
        .chain(["ws_expand_sym", "ws_sym_commit"])
    {
        assert!(ptx.contains(&format!(".entry {k}(")), "no kernel {k}");
    }
    assert_no_calls(&ptx);
    let cubin = nvrtc
        .compile(&src, "counter_view.cu", &options(&real))
        .unwrap()
        .cubin
        .expect("a real architecture yields a CUBIN");
    Image::cubin(&cubin).unwrap();
}

#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
fn reports_the_log_when_the_model_does_not_compile() {
    let nvrtc = nvrtc();
    let (_, virt) = targets(&nvrtc);
    let broken_cu = TOY.replace("return n;", "return m;");
    match nvrtc.compile(&toy_source(false, &broken_cu), "broken.cu", &options(&virt)) {
        Err(NvrtcError::Compile { log }) => assert!(log.contains("\"m\""), "{log}"),
        Err(e) => panic!("{e}"),
        Ok(_) => panic!("a model using an undefined name compiled"),
    }
}

#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
fn compiles_a_64_bit_model_without_128_bit_integers() {
    let nvrtc = nvrtc();
    let (real, _) = targets(&nvrtc);
    // the options on Windows, where NVRTC refuses --device-int128 for want of MSVC support
    let opts: Vec<String> = options(&real)
        .into_iter()
        .filter(|o| o != "--device-int128")
        .collect();
    let compiled = nvrtc
        .compile(&toy_source(false, TOY), "toy.cu", &opts)
        .unwrap_or_else(|e| panic!("{e}"));
    let ptx = compiled.ptx.expect("PTX");
    for k in KERNELS {
        assert!(ptx.contains(&format!(".entry {k}(")), "no kernel {k}");
    }
}

/// The prelude's 128-bit bit counts and 16-bit products, which tests/prelude.rs checks on the
/// host, compile under NVRTC too
#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
#[cfg(not(windows))]
fn compiles_the_wide_and_narrow_integer_helpers() {
    let nvrtc = nvrtc();
    let (real, _) = targets(&nvrtc);
    let wide_cu = TOY.replace(
        "// what the trace kernels expand with: the same successors, each with the slot that built it
template <typename F> WS_FN ws_u32 traced_successors(const State& s, F& f) {
    ws_u32 n = 0;
    for (ws_u32 i = 0; i < 2; i++) {
        if (s[i] < 3) {
            State t = s;
            t[i] = ws_wadd(t[i], (ws_u64)1);
            if (f.trace_kept(i, 1u, t)) {
                return n + 1u;
            }
        }
        n++;
    }
    return n;
}

WS_FN ws_u32 invariants_hold(const State& s) { return s[0] + s[1] <= 6 ? 0u : 1u; }",
        "// what the trace kernels expand with: the same successors, each with the slot that built it
template <typename F> WS_FN ws_u32 traced_successors(const State& s, F& f) {
    ws_u32 n = 0;
    for (ws_u32 i = 0; i < 2; i++) {
        if (s[i] < 3) {
            State t = s;
            t[i] = ws_wadd(t[i], (ws_u64)1);
            if (f.trace_kept(i, 1u, t)) {
                return n + 1u;
            }
        }
        n++;
    }
    return n;
}

WS_FN ws_u32 invariants_hold(const State& s) {
    ws_u128 x = ((ws_u128)s[0] << 64) | s[1];
    ws_u32 bits = ws_count_ones(x) + ws_trailing_zeros(x) + ws_leading_zeros((ws_i128)x);
    ws_i16 p = ws_wmul((ws_i16)s[0], (ws_i16)s[1]);
    return bits + (ws_u32)(ws_u16)p <= 1000 ? 0u : 1u;
}",
    );
    assert!(wide_cu.contains("ws_u128 x"), "the toy's invariant moved");
    let compiled = nvrtc
        .compile(&toy_source(false, &wide_cu), "wide.cu", &options(&real))
        .unwrap_or_else(|e| panic!("{e}"));
    assert!(compiled.cubin.is_some());
}

/// A target the installed NVRTC dropped (or never had) is refused before compiling, with the
/// targets it does have
#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
fn refuses_a_target_nvrtc_does_not_support() {
    let nvrtc = nvrtc();
    let archs = nvrtc.supported_archs().expect("NVRTC lists its targets");
    let low = warpspec_lir::lower_module(warpspec_gen::fixtures::width(1), "width1", Dialect::Cuda)
        .unwrap()
        .into_runnable();
    let model = Model::from_runnable(&low).unwrap();
    match compile(&nvrtc, &model, "sm_10", None) {
        Err(e @ CompileError::UnsupportedArch { .. }) => {
            let CompileError::UnsupportedArch {
                arch, supported, ..
            } = &e
            else {
                unreachable!()
            };
            assert_eq!(arch, "sm_10");
            assert_eq!(supported, &archs);
            let msg = e.to_string();
            assert!(msg.contains("does not compile for sm_10"), "{msg}");
            assert!(
                msg.contains(&format!("sm_{}", archs.last().unwrap())),
                "{msg}"
            );
        }
        Err(e) => panic!("{e}"),
        Ok(_) => panic!("NVRTC compiled for sm_10"),
    }
}

/// Models whose CONSTRAINT prunes states TLC still checks. Where no successor can break the
/// CONSTRAINT, only Init's codes are left to check
fn pruning_models() -> Vec<(&'static str, Model)> {
    [
        ("PrunedStep", "x = 0", "x' = (x + 1) % 4", &[][..], true),
        ("PrunedInit", "x \\in 0..3", "x' = (x + 1) % 3", &[1], false),
        ("PrunedBoth", "x \\in 0..3", "x' = (x + 1) % 4", &[1], true),
    ]
    .into_iter()
    .map(|(name, init, next, init_codes, prunes_successors)| {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == {init}\nNext == {next}\nSmall == x < 3\nInv == x # 3\n===="
        );
        let fixture = pipeline::Fixture::load(
            name,
            &tla,
            "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Inv\n",
        )
        .unwrap();
        let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let package = fixture
            .compile(request, Default::default())
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        let low = warpspec_lir::lower_module(
            package.lir().expect("verdict module").clone(),
            name,
            Dialect::Cuda,
        )
        .unwrap_or_else(|b| panic!("{name}: {b}"));
        let codes = low
            .meta()
            .checks
            .pruned_codes()
            .expect("checked pruned states");
        assert_eq!(codes.init, init_codes, "{name}");
        assert_eq!(low.code().contains(".pruned("), prunes_successors, "{name}");
        (name, Model::from_runnable(&low.into_runnable()).unwrap())
    })
    .collect()
}

/// The generator lowers the checks TLC makes of the states a CONSTRAINT prunes
#[test]
fn a_model_that_checks_its_pruned_states_lowers_to_cuda() {
    assert_eq!(pruning_models().len(), 3);
}

/// A model whose CONSTRAINT prunes states TLC still checks compiles as the generator lowers
/// it: the search's sink folds `sink.pruned`, the trace kernels record the failing pruned
/// successors with their cursors, and the walks rank a pruned failure against the kept ones.
/// Where no successor can break the CONSTRAINT, only Init's codes are left to check
#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
fn compiles_a_model_that_checks_its_pruned_states() {
    let nvrtc = nvrtc();
    let (_, virt) = targets(&nvrtc);
    for (name, model) in pruning_models() {
        for program in [
            Program::Search,
            Program::Simulate(StepRule::Successor),
            Program::Simulate(StepRule::Action {
                actions: model
                    .meta()
                    .tlc_action_ids
                    .iter()
                    .max()
                    .map_or(1, |a| a + 1),
            }),
        ] {
            let compiled = nvrtc
                .compile(
                    &model.program_source(program).unwrap(),
                    "m.cu",
                    &options(&virt),
                )
                .unwrap_or_else(|e| panic!("{name} {program:?}: {e}"));
            let ptx = compiled.ptx.expect("PTX");
            let entries: &[&str] = match program {
                Program::Search => &["ws_expand", "ws_tr_count", "ws_tr_emit", "ws_tr_ordered"],
                Program::Simulate(_) => &["ws_sim_walk", "ws_sim_replay"],
            };
            for k in entries {
                assert!(ptx.contains(&format!(".entry {k}(")), "{name}: no {k}");
            }
            assert_no_calls(&ptx);
        }
    }
}
