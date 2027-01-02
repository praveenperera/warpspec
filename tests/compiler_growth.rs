//! Check compiled size before and after optimization and through each target emitter

#[path = "support/capped.rs"]
mod capped;

use std::fmt::Write;
use std::sync::Arc;
use warpspec_cranelift::ModelImage;
use warpspec_gen::pipeline::analysis::analyze;
use warpspec_gen::pipeline::core_ir::{VerifiedCore, verify_core};
use warpspec_gen::pipeline::lower::{lower, lower_raw};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::specialize::specialize;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, CompiledArtifact, EffectGrant,
};
use warpspec_interp::{
    CompilerInput, Limits, Options, RunConfig, StartupOutcome, StartupSnapshot, startup,
};
use warpspec_lir::{Dialect, GpuModule, emit, emit_rust, opt::node_counts};

const VERDICT: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));

fn frozen(body: &str, checks: &str) -> Arc<StartupSnapshot> {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Actions.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        format!("---- MODULE Actions ----\nEXTENDS Naturals, TLC, Sequences, FiniteSets\nVARIABLE x\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(&cfg, format!("INIT Init\nNEXT Next\n{checks}\n")).unwrap();
    startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected a search")
            };
            Ok(ready.snapshot().unwrap().clone())
        },
    )
    .unwrap()
}

fn core<'a, 's>(input: &'a CompilerInput<'s>) -> VerifiedCore<'a, 's> {
    let solved = analyze(input, CompileOptions::default()).unwrap();
    let layout = infer_schema(solved).unwrap();
    verify_core(specialize(layout).unwrap()).unwrap()
}

#[derive(Clone, Copy, Debug)]
enum Chain {
    Arithmetic,
    Select,
    Case,
    Membership,
    Index,
    Structural,
    Print,
    Except,
    Sequence,
    Universal,
    Nested,
    Decode,
}

fn spec(kind: Chain, n: usize) -> String {
    let mut init = "0".to_owned();
    let mut val = "x".to_owned();
    let mut guard = String::new();
    for i in 0..n {
        let j = i + 1;
        match kind {
            Chain::Nested => {
                val = format!(r"(IF (\A a \in {{0}}: \E b \in {{0}}: a = b) THEN {val} ELSE x)");
            }
            Chain::Decode => {
                init = "[a |-> <<0,1>>,b |-> {0,1}]".into();
                val = "[a |-> <<1 - x.a[1],1>>,b |-> {0,1}]".into();
                write!(guard, r"/\ x.a[1] <= {j} ").unwrap();
            }
            Chain::Arithmetic => val = format!(r"(({val} \div 2) % 3)"),
            Chain::Select => val = format!("(IF x = {j} THEN 0 ELSE {val})"),
            Chain::Case => val = format!("(CASE x = {j} -> 0 [] OTHER -> {val})"),
            Chain::Membership => val = format!(r"(IF {val} \in {{0,1}} THEN 0 ELSE 1)"),
            Chain::Index => val = format!("<<0,1>>[1 + {val}]"),
            Chain::Structural => write!(
                guard,
                r"/\ ([a |-> <<x,{j}>>,b |-> {{x}}] = [a |-> <<x + 0,{j}>>,b |-> {{0}}]) "
            )
            .unwrap(),
            Chain::Print => write!(guard, r"/\ PrintT(x = {j}) ").unwrap(),
            Chain::Except => {
                init = "<<0,1>>".into();
                val = format!("[{val} EXCEPT ![1] = 0, ![2] = 1]");
            }
            Chain::Universal => write!(guard, r"/\ (\A a \in {{0,1}}: x <= a + {j}) ").unwrap(),
            Chain::Sequence => {
                init = "<<0,1>>".into();
                val = format!("Append(Tail({val}),0)");
            }
        }
    }
    format!("Init == x = {init}\nNext == {guard}/\\ x' = {val}")
}
#[test]
fn generated_chains_stay_small_through_emission() {
    const CHILD: &str = "WARPSPEC_GROWTH_CHILD";
    if cfg!(target_os = "linux") && std::env::var_os(CHILD).is_none() {
        let thread = std::thread::current();
        let out = capped::limited(std::env::current_exe().unwrap())
            .env(CHILD, "1")
            .args(["--exact", thread.name().unwrap(), "--nocapture"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        return;
    }
    // the same stack as the compiler's worker accommodates nested syntax in debug builds
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            for kind in [
                Chain::Arithmetic,
                Chain::Select,
                Chain::Case,
                Chain::Membership,
                Chain::Index,
                Chain::Structural,
                Chain::Print,
                Chain::Except,
                Chain::Sequence,
                Chain::Universal,
                Chain::Nested,
                Chain::Decode,
            ] {
                let mut previous = None;
                for n in [4, 8, 12, 16, 20] {
                    let body = spec(kind, n);
                    let snap = if matches!(kind, Chain::Decode) {
                        frozen(
                            &format!("{body}\nI == x.a[1]=0\nKeep == x.a[1] = 0"),
                            "INVARIANT I CONSTRAINT Keep",
                        )
                    } else {
                        frozen(&body, "")
                    };
                    let input = snap.compiler_input(VERDICT).unwrap();
                    let c = core(&input);
                    let (CompiledArtifact::Verdict(raw), _) = lower_raw(&c).unwrap() else {
                        panic!()
                    };
                    let package = lower(c).unwrap();
                    let opt = package.lir().unwrap();
                    let sizes = [node_counts(&raw), node_counts(opt)];
                    for (exprs, stmts) in sizes {
                        assert!(
                            (1..=2000 + 500 * n).contains(&exprs),
                            "{kind:?} {n} {sizes:?}"
                        );
                        assert!(
                            (1..=600 + 100 * n).contains(&stmts),
                            "{kind:?} {n} {sizes:?}"
                        );
                    }
                    if let Some(last) = previous {
                        for ((e, s), (p, q)) in sizes.into_iter().zip(last) {
                            assert!(e <= p + 2000 && s <= q + 500, "{kind:?} {n} {sizes:?}");
                        }
                    }
                    previous = Some(sizes);
                    assert_eq!(raw.meta.init_generated, 1);
                    assert_eq!(opt.meta.init, raw.meta.init);
                    assert_eq!(opt.meta.runtime, matches!(kind, Chain::Print));
                    assert_eq!(opt.pruned_trace.is_some(), matches!(kind, Chain::Decode));
                    let rust = emit_rust(opt).unwrap();
                    assert!((1..=30000 + 6000 * n).contains(&rust.len()));
                    ModelImage::compile(opt, opt.meta.runtime).unwrap();
                    if !opt.meta.runtime {
                        let gpu = GpuModule::try_from(opt.clone()).unwrap();
                        for dialect in [Dialect::Msl, Dialect::Cuda] {
                            let code = emit(&gpu, dialect).unwrap();
                            assert!((1..=30000 + 6000 * n).contains(&code.len()));
                        }
                        let ptx = warpspec_ptx::emit(&gpu, warpspec_ptx::Target::new(80).unwrap())
                            .unwrap();
                        assert!((1..=160000 + 30000 * n).contains(&ptx.len()));
                    }
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn only_automatic_selection_recovers_from_expansion_limit() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("Growth.tla");
    // Build a binary call DAG whose specialization blows past the compiler's node limit while
    // staying short-circuited (`x = 1 \/ ...`) for the interpreter.
    let mut defs = String::from("F0 == x = 0\n");
    for i in 1..=19 {
        writeln!(defs, "F{i} == F{p} \\/ F{p}", p = i - 1).unwrap();
    }
    std::fs::write(
        &path,
        format!(
            "---- MODULE Growth ----\nVARIABLE x\n{defs}Init == x = 0\nNext == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (x = 1 \\/ F19) /\\ x' = 0)\n====\n"
        ),
    )
    .unwrap();
    std::fs::write(path.with_extension("cfg"), "INIT Init NEXT Next").unwrap();
    for engine in ["auto", "jit", "rustc"] {
        let out = capped::limited(env!("CARGO_BIN_EXE_warpspec"))
            .arg("check")
            .arg(&path)
            .args(["--cpu", "--threads", "1", "--cpu-backend", engine, "--json"])
            .output()
            .unwrap();
        let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        if engine == "auto" {
            assert_eq!(out.status.code(), Some(0), "{report}");
            assert_eq!(report["result"], "ok");
            assert_eq!(report["cpu_backend"], "interp");
            assert_eq!(report["stats"]["generated"], 3);
            assert_eq!(report["stats"]["distinct"], 2);
            assert_eq!(report["stats"]["depth"], 2);
        } else {
            assert_eq!(out.status.code(), Some(1), "{report}");
            assert_eq!(report["result"], "stopped");
            assert_eq!(report["error"]["reason"], "unsupported");
            for key in ["stats", "trace", "violation", "simulation", "lasso_trace"] {
                assert!(report[key].is_null(), "{report}");
            }
            assert_eq!(report["prints"], serde_json::json!([]));
        }
    }
}

#[test]
fn a_liveness_step_over_reused_definitions_grows_with_their_number() {
    let reusedstep = |depth: usize| {
        let mut body = String::from(
            "EXTENDS Naturals\nVARIABLES f, k\nInit == f = [i \\in 1..2 |-> 0] /\\ k = 1\nA0 == f[k]\n",
        );
        for i in 1..=depth {
            let p = i - 1;
            body += &format!(
                "A{i} == IF f[1] = {} THEN A{p} + A{p} ELSE A{p} + 1\n",
                i % 2
            );
        }
        body += &format!(
            "Next == \\/ k' = 1 /\\ f' = [f EXCEPT ![1] = A{depth} % 2]\n        \\/ k' = 2 /\\ f' = [f EXCEPT ![2] = A{depth} % 2]\nSpec == Init /\\ [][Next]_<<f, k>>\nStep == k' \\in 1..2 /\\ A{depth} >= 0\nProp == [][Step]_<<f, k>>\n"
        );
        body
    };
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let staged = |depth: usize| {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("Main.tla");
        let cfg_path = spec.with_extension("cfg");
        let body = reusedstep(depth);
        std::fs::write(&spec, format!("---- MODULE Main ----\n{body}====\n")).unwrap();
        std::fs::write(&cfg_path, cfg).unwrap();

        for engine in ["interp", "auto", "jit"] {
            let out = capped::limited(env!("CARGO_BIN_EXE_warpspec"))
                .arg("check")
                .arg(&spec)
                .arg(&cfg_path)
                .args([
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    engine,
                    "--no-cache",
                    "--json",
                ])
                .output()
                .unwrap();
            let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(
                out.status.code(),
                Some(0),
                "depth {depth} {engine}: {report}"
            );
            assert_eq!(report["result"], "ok", "depth {depth} {engine}: {report}");
            assert_eq!(
                report["stats"]["distinct"], 2,
                "depth {depth} {engine}: {report}"
            );
            assert_eq!(
                report["stats"]["generated"], 5,
                "depth {depth} {engine}: {report}"
            );
            assert_eq!(
                report["stats"]["depth"], 2,
                "depth {depth} {engine}: {report}"
            );
        }

        let snap = startup(
            &spec,
            &cfg_path,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("depth {depth}: expected a search")
                };
                Ok(ready.snapshot().unwrap().clone())
            },
        )
        .unwrap();
        let input = snap.compiler_input(VERDICT).unwrap();
        let package = lower(core(&input)).unwrap();
        let (exprs, stmts) = node_counts(package.lir().unwrap());
        exprs + stmts
    };
    let (small, large) = (staged(6), staged(10));
    assert!(small > 0 && large < 2 * small, "{small} -> {large}");
}
