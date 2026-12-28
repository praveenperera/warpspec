//! The checked-in model catalog exercises LIR wire round trips and GPU probes for both dialects.
//! On Unix, two MSL probes also search to TLC's counts through the host shim.

#[path = "support/pipeline_fixtures.rs"]
pub mod fixtures;

use std::path::{Path, PathBuf};
#[cfg(unix)]
use std::process::Command;

use fixtures::{gpu, gpu_module, gpu_probe, gpu_probe_module, module};
use warpspec_gen::pipeline::{DeclineReason, lower::LowerError};
use warpspec_lir::gpu::Kind;
use warpspec_lir::meta::{ChecksRefusal, Pruned};
use warpspec_lir::{Dialect, GpuModule, Purpose, Verified, emit};

/// `m` as the GPU emitters take it
fn on_gpu<P: Purpose>(m: &Verified<P>) -> Result<GpuModule<P>, String> {
    GpuModule::try_from(m.clone()).map_err(|b| b.to_string())
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn model(name: &str) -> String {
    std::fs::read_to_string(root().join(format!("model/gen/{name}.rs"))).expect("read the model")
}

#[test]
fn every_gpu_probe_lowers_to_both_dialects() {
    let mut names: Vec<String> = std::fs::read_dir(root().join("model/gen"))
        .expect("model/gen")
        .filter_map(|e| Some(e.ok()?.path().file_stem()?.to_string_lossy().into_owned()))
        .collect();
    names.sort();
    assert!(names.len() >= 30, "{names:?}");
    let mut failed = Vec::new();
    let mut declined = Vec::new();
    for name in &names {
        let probe = match gpu_probe_module(name) {
            Ok(probe) => probe,
            // a probe takes no bound from an invariant, so its layout can pass a size limit the
            // verdict keeps, whose module then lowers in its place
            Err(DeclineReason::UnsupportedFeature { .. }) => {
                declined.push(name.as_str());
                gpu_module(name)
                    .unwrap_or_else(|reason| panic!("{name}: {reason}"))
                    .into()
            }
            Err(reason) => panic!("{name}: {reason}"),
        };
        let res = on_gpu(&probe).and_then(|m| {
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
    assert_eq!(declined, ["lm_n4c3"]);

    // the verdict, whose layout takes its integer bounds from TypeOK
    let m = gpu_module("ewd998_n3").unwrap();
    assert_eq!(m.meta.words, 1);
    assert_eq!(m.meta.init.len(), 192);
    // pending and token.pos are encoded from -1, since Next steps past TypeOK's lower bounds,
    // and TLC interns "white" before "black" so color = [i |-> "white"] comes first
    assert_eq!(m.meta.init[..2], [0x222498a2880, 0x226498a2880]);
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
    let m = gpu_probe_module("ewd998_n3").unwrap();
    assert!(m.func("fingerprint_hi").is_some());
    for d in [Dialect::Msl, Dialect::Cuda] {
        let code = emit(&on_gpu(&m).unwrap(), d).expect("emits");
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
        assert!(module(name).meta.pruned_checks);
        for d in [Dialect::Msl, Dialect::Cuda] {
            let low = gpu(name, d).expect(name);
            let Pruned::Checked(codes) = &low.meta().pruned else {
                panic!("{name} {d:?}: {:?}", low.meta().pruned)
            };
            assert_eq!(codes.init, init, "{name} {d:?}");
            assert_eq!((codes.property, low.meta().cursor_words), (1 << 28, 1));
            // the model reports its pruned successors, and the trace kernels' successors too
            assert!(low.code().contains(".pruned("), "{name} {d:?}");
            let skipped = gpu_probe(name, d).unwrap();
            assert!(!skipped.code().contains(".pruned("), "{name} {d:?}");
        }
    }
    // without a constraint nothing is pruned, and the model lowers as before
    assert!(!module("trace_diehard").meta.pruned_checks);
    let low = gpu("trace_diehard", Dialect::Cuda).expect("lowers");
    assert_eq!(low.meta().pruned, Pruned::None);

    // neither GPU's liveness pass checks a pruned state, so a model with temporal PROPERTIES
    // stays off both
    for name in ["pruned_module", "pruned_seq_prop"] {
        assert!(matches!(
            gpu_module(name),
            Err(DeclineReason::DeviceLiveness(ChecksRefusal::PrunedLiveness))
        ));
        for (d, backend) in [(Dialect::Msl, "Metal"), (Dialect::Cuda, "CUDA")] {
            let b = warpspec_lir::lower_module(module(name), name, d).expect_err(backend);
            assert_eq!(b.kind, Kind::PrunedChecks);
            assert!(
                b.reason
                    .contains(&format!("the {backend} liveness pass does not check them")),
                "{b}"
            );
            assert!(b.hint.contains("--skip-liveness"), "{b}");
        }
    }
}

/// Builds the model's MSL for the host with `tests/host/bfs.h` and gives the search's JSON line
#[cfg(unix)]
fn host_search(name: &str) -> String {
    let m = gpu_probe_module(name).expect(name);
    let msl = emit(&on_gpu(&m).unwrap(), Dialect::Msl).expect("emits MSL");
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
    let (mut read, mut live, mut pruned, mut refused) = (0, 0, 0, 0);
    let mut failed = Vec::new();
    let mut probe_declines = Vec::new();
    for name in &names {
        let src = model(name);
        let probe = match fixtures::try_probe(name) {
            Ok(m) => Some(m),
            Err(LowerError::Declined(DeclineReason::UnsupportedFeature { .. })) => {
                probe_declines.push(name.as_str());
                None
            }
            Err(e) => panic!("{name}: {e}"),
        };
        for m in probe.into_iter().chain([module(name).into()]) {
            let text = warpspec_lir::wire::to_string(&m, &src).unwrap();
            // a reader takes a verdict module, so a probe that left out its pruned checks
            // never reads back
            let dropped = m.meta.pruned_checks && !m.meta.pruned_lowered;
            match warpspec_lir::wire::from_str(&text, &src) {
                Err(_) if dropped => refused += 1,
                Ok(_) if dropped => {
                    failed.push(format!("{name}: reads back without its pruned checks"))
                }
                Ok(back) if back.module() == m.module() => {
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
    // with no bound from its invariants the probe's layout passes the size limit
    assert_eq!(probe_declines, ["lm_n4c3"]);
    assert_eq!(read + refused + probe_declines.len(), names.len() * 2);
    assert!(read >= 40, "only {read} lowerings");
    assert!(refused >= 1, "no probe left out its pruned checks");
    assert!(live >= 10, "only {live} lowerings with liveness atoms");
    assert!(
        pruned >= 4,
        "only {pruned} lowerings with pruned states' decoders"
    );

    let src = model("ewd998_n3");
    let text = warpspec_lir::wire::to_string(&module("ewd998_n3"), &src).unwrap();
    let other = text.replacen(&warpspec_lir::wire::format(), "0000000000000000", 1);
    let e = warpspec_lir::wire::from_str(&other, &src).unwrap_err();
    assert!(e.contains("IR 0000000000000000"), "{e}");
    let e = warpspec_lir::wire::from_str(&text, &model("ewd998_n4")).unwrap_err();
    assert_eq!(e, "the lowered model is of other generated Rust");
}

/// A Java receiver-sensitive subset test needs TLC-compatible interpreter ordering.
#[test]
fn membership_guards_declines_gpu_and_preserves_tlc_failure() {
    let decline = gpu_module("membership_guards").expect_err("receiver-sensitive comparison");
    assert!(
        matches!(
            decline,
            DeclineReason::IdentitySensitive { ref why, .. }
                if why == "a subset test of sets whose members TLC may compare by receiver"
        ),
        "{decline:?}"
    );

    assert_inv_error_at_two(fixtures::interpreted("membership_guards"));
}

fn assert_inv_error_at_two(report: warpspec_interp::Report) {
    use warpspec_abi::check_order::{CheckMode, later_invariant_error_exit};
    use warpspec_interp::{InvariantErrorAt, Verdict};

    let Verdict::InvariantError {
        invariant,
        at: InvariantErrorAt::Successor(replay),
        ..
    } = &report.verdict
    else {
        panic!("{:?}", report.verdict);
    };
    assert_eq!(invariant, "Inv");
    assert_eq!(
        later_invariant_error_exit(CheckMode::Bfs, None, *replay),
        Some(76)
    );
    let stats = report.stats;
    assert_eq!(
        (stats.generated, stats.distinct, stats.depth, stats.queue),
        (2, 2, 2, 0)
    );
    let trace = report.trace.unwrap().json;
    let rows = trace["trace"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0]["vars"]["v"], 0);
    assert_eq!(rows[1]["vars"]["v"], 2);
}

/// Neither target can assume TLC normalized the lazy domain before the EXCEPT
#[test]
fn normalized_fn_declines_on_both_targets() {
    use warpspec_interp::{Limits, Options, Stop, check};

    assert!(matches!(
        fixtures::try_module("normalized_fn"),
        Err(LowerError::Declined(
            DeclineReason::IdentitySensitive { .. }
        ))
    ));
    assert!(matches!(
        gpu_module("normalized_fn"),
        Err(DeclineReason::IdentitySensitive { .. })
    ));

    // with one worker TLC fails Inv at v = 1 (exit 76, 2 generated, 2 distinct,
    // depth 2, v = 0 -> 1). The interpreter stops earlier at EXCEPT on M rather
    // than guess whether TLC has normalized the function before the domain miss
    let spec = root().join("crates/ptx/fixtures/NormalizedFn.tla");
    let stop = check(
        &spec,
        &spec.with_extension("cfg"),
        &Options::default(),
        Limits::default(),
    )
    .expect_err("normalization-dependent function application");
    assert_eq!(
        stop,
        Stop::Unsupported(
            "applying a function TLC may hold unbuilt at M, outside its domain, which \
             TLC answers by whether it has normalized the function"
                .into()
        )
    );
}

/// Only the fixed domain can report the invariant error through the GPU ABI
#[test]
fn varying_domain_declines_gpu_and_fixed_domain_lowers_to_both_dialects() {
    use warpspec_lir::interp::{Interp, Value};
    use warpspec_lir::ir::Int;

    let decline = gpu_module("varying_domain").expect_err("function with a varying domain");
    assert_eq!(
        decline,
        DeclineReason::UnsupportedFeature {
            why: "a GPU target: a function built a key at a time".into(),
        }
    );
    assert_inv_error_at_two(fixtures::interpreted("packed_invariant_fault"));

    let m = gpu_module("packed_invariant_fault").unwrap();
    let gpu = on_gpu(&m).unwrap();
    assert!(gpu.func("invariants_hold").is_some());
    for dialect in [Dialect::Cuda, Dialect::Msl] {
        emit(&gpu, dialect).unwrap();
    }

    assert_eq!(m.meta.init, [0]);
    assert_eq!(m.meta.invariant_names, ["Inv"]);
    let it = Interp::new(&m).unwrap();
    for (v, expected) in [(0, 0), (2, warpspec_abi::INV_EVAL_ERROR | 1)] {
        let mut args = [Value::Array(vec![Value::int(Int::U64, v)])];
        let actual = it.call("invariants_hold", &mut args, None).unwrap();
        assert_eq!(actual.bits(), Some(u128::from(expected)), "v = {v}");
    }
}
