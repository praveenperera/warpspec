//! Device admission and the C-family interface come from one verified package

#[path = "support/pipeline.rs"]
mod pipeline;

use std::collections::BTreeSet;

use pipeline::{CompileError, Fixture};
use warpspec_gen::pipeline::lower::LowerError;
use warpspec_gen::pipeline::{
    CompileRequest, CompileTarget, CompiledPackage, DeclineReason, ProbePlatform,
};
use warpspec_lir::gpu::{EntryPoint, IntegerLimit, Kind, PrunedCoverage, Reducer};
use warpspec_lir::ir::{Const, ConstVal, Int, Intern, Liveness, Ty};
use warpspec_lir::meta::{CheckCoverage, ChecksRefusal, MissingChecks};
use warpspec_lir::{Dialect, GpuModule, emit, lower_module, verify};

const GPU: CompileRequest = CompileRequest::verdict(CompileTarget::Gpu);
const SPEC: &str = r"---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Safe == x < 2
Keep == x < 2
Live == <>(x = 2)
Key == x % 2
====";
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Safe\n";

fn package(extra: &str) -> CompiledPackage {
    Fixture::load("Ring", SPEC, &format!("{CFG}{extra}"))
        .unwrap()
        .compile(GPU, Default::default())
        .unwrap()
}

#[test]
fn both_compilers_bind_the_same_search_and_trace_functions() {
    let expected = BTreeSet::from([
        EntryPoint::Successors,
        EntryPoint::Invariants,
        EntryPoint::Fingerprint,
        EntryPoint::Trace,
        EntryPoint::Ordered,
    ]);
    for (extra, reducer, pruned) in [
        ("", Reducer::State, false),
        ("VIEW Key\n", Reducer::View, false),
        ("CONSTRAINT Keep\n", Reducer::State, true),
    ] {
        let pkg = package(extra);
        let module = pkg.gpu_module().unwrap();
        for dialect in [Dialect::Msl, Dialect::Cuda] {
            let runnable = pkg.runnable_gpu(dialect).unwrap();
            assert_eq!(runnable.module(), &module);
            let cap = runnable.capabilities();
            assert_eq!(cap.entries, expected);
            assert_eq!(cap.key_bits, 64);
            assert_eq!(cap.integer_bits, module.widest_int());
            assert_eq!(cap.limit, dialect.integer_limit());
            assert_eq!(cap.reducer, reducer);
            assert_eq!(
                cap.pruned,
                if pruned {
                    PrunedCoverage::Checked
                } else {
                    PrunedCoverage::NotRequired
                }
            );
            assert_eq!(runnable.meta().checks.pruned_codes().is_some(), pruned);
            assert_eq!(runnable.code(), emit(&module, dialect).unwrap());
        }
    }
}

#[test]
fn host_effects_never_produce_a_device_verdict() {
    let printed = SPEC
        .replace("EXTENDS Naturals", "EXTENDS Naturals, TLC")
        .replace("% 3", "% 3 /\\ PrintT(x)");
    let result = Fixture::load("Ring", &printed, CFG)
        .unwrap()
        .compile(GPU, Default::default());
    let Err(CompileError::Compile(LowerError::Declined(reason))) = result else {
        panic!("expected a typed refusal");
    };
    assert!(
        matches!(reason, DeclineReason::UnsupportedEffect { .. }),
        "{reason:?}"
    );
}

/// A temporal PROPERTY reaches the device with the tableau its liveness pass checks, and one
/// over states a constraint prunes, whose steps the pass records none of, never does
#[test]
fn a_temporal_property_carries_its_liveness_pass_or_is_refused() {
    let compile = |cfg: String| {
        Fixture::load("Ring", SPEC, &cfg)
            .unwrap()
            .compile(GPU, Default::default())
    };
    let package = compile(format!("{CFG}PROPERTY Live\n")).unwrap();
    for dialect in [Dialect::Cuda, Dialect::Msl] {
        let runnable = package.runnable_gpu(dialect).unwrap();
        let live = runnable.meta().live_meta().expect("a liveness pass");
        assert!(live.checks_temporal());
        let checks: Vec<_> = live.checks.iter().map(|c| c.property.as_str()).collect();
        assert_eq!(checks, ["Live"]);
    }
    let result = compile(format!("{CFG}PROPERTY Live\nCONSTRAINT Keep\n"));
    let Err(CompileError::Compile(LowerError::Declined(reason))) = result else {
        panic!("expected a typed refusal");
    };
    assert_eq!(
        reason,
        DeclineReason::DeviceLiveness(ChecksRefusal::PrunedLiveness)
    );
}

/// A PROPERTY a finite behavior violates never reaches a device, whose pass sees only cycles,
/// and the ones only a cycle violates still do, as does any PROPERTY beside fairness
#[test]
fn a_property_a_finite_behavior_violates_is_refused_and_a_cycle_check_is_not() {
    let compile = |prop: &str, fair: &str| {
        let spec = format!(
            r"---- MODULE Count ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x{fair}
Prop == {prop}
===="
        );
        Fixture::load(
            "Count",
            &spec,
            "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap()
        .compile(GPU, Default::default())
    };
    for prop in ["~<>(x = 0)", "[](~<>(x = 1))"] {
        let Err(CompileError::Compile(LowerError::Declined(reason))) = compile(prop, "") else {
            panic!("{prop}: expected a typed refusal");
        };
        assert_eq!(
            reason,
            DeclineReason::DeviceLiveness(ChecksRefusal::SafetyTemporal),
            "{prop}"
        );
    }
    let fair = r" /\ WF_x(Next)";
    for (prop, fair) in [
        ("<>(x = 0)", ""),
        ("[]<>(x = 0)", ""),
        ("<>(x = 3)", fair),
        ("~<>(x = 0)", fair),
    ] {
        let package = compile(prop, fair).unwrap();
        for dialect in [Dialect::Cuda, Dialect::Msl] {
            let runnable = package.runnable_gpu(dialect).unwrap();
            let live = runnable.meta().live_meta().expect("a liveness pass");
            assert_eq!(live.checks.len(), 1, "{prop}{fair}");
            assert_eq!(live.fair.is_empty(), fair.is_empty(), "{prop}{fair}");
        }
    }
}

#[test]
fn no_source_or_runnable_artifact_for_an_unavailable_pass_or_an_arena() {
    let original = package("")
        .gpu_module()
        .unwrap()
        .into_verified()
        .into_module();
    let mut arena = original.clone();
    arena.intern = Some(Intern::default());
    assert_eq!(
        GpuModule::try_from(verify(arena).unwrap())
            .unwrap_err()
            .kind,
        Kind::InternedHandle
    );
    let mut live = original;
    live.live = Liveness::Unsupported("uncompiled temporal property".into());
    let live = verify(live).unwrap();
    let gpu = GpuModule::try_from(live.clone()).unwrap();
    for dialect in [Dialect::Cuda, Dialect::Msl] {
        assert_eq!(emit(&gpu, dialect).unwrap_err().kind, Kind::Liveness);
        assert_eq!(
            lower_module(live.clone(), "Ring", dialect)
                .unwrap_err()
                .kind,
            Kind::Liveness
        );
    }
}

#[test]
fn a_wide_integer_requires_a_wide_compiler_but_keeps_the_same_key() {
    let mut raw = package("")
        .gpu_module()
        .unwrap()
        .into_verified()
        .into_module();
    raw.consts.push(Const {
        name: "WIDE_VALUE".into(),
        ty: Ty::Int(Int::U128),
        value: ConstVal::Int(1 << 90),
    });
    let gpu = GpuModule::try_from(verify(raw).unwrap()).unwrap();
    for dialect in [Dialect::Cuda, Dialect::Msl] {
        let error = gpu
            .clone()
            .lower_for("Ring", dialect, IntegerLimit::Bits64)
            .unwrap_err();
        assert_eq!(
            error.kind,
            Kind::WideInteger {
                bits: 128,
                limit: 64
            }
        );
        if dialect.integer_limit() == IntegerLimit::Bits128 {
            let run = gpu
                .clone()
                .lower_for("Ring", dialect, IntegerLimit::Bits128)
                .unwrap()
                .into_runnable();
            assert_eq!(
                (run.capabilities().integer_bits, run.capabilities().key_bits),
                (128, 64)
            );
        }
    }
}

#[test]
fn a_probe_that_omits_pruned_checks_stays_a_probe() {
    let pkg = Fixture::load("Ring", SPEC, &format!("{CFG}CONSTRAINT Keep\n"))
        .unwrap()
        .compile(
            CompileRequest::probe(ProbePlatform::Gpu),
            Default::default(),
        )
        .unwrap();
    assert!(pkg.gpu_module().is_none());
    let warpspec_gen::pipeline::CompiledArtifact::Probe(module) = pkg.artifact() else {
        panic!("expected a probe")
    };
    for dialect in [Dialect::Cuda, Dialect::Msl] {
        let probe =
            warpspec_lir::lower_module_skipping_pruned_checks(module.clone(), "Ring", dialect)
                .unwrap();
        assert_eq!(
            probe.meta().checks,
            CheckCoverage::Incomplete(MissingChecks::Pruned)
        );
        assert_eq!(probe.capabilities().pruned, PrunedCoverage::Skipped);
        assert_eq!(
            pkg.runnable_gpu(dialect).unwrap_err().kind,
            Kind::UnsupportedConstruct
        );
    }
}

#[test]
fn a_pruned_helper_cannot_replace_the_required_slot() {
    let mut raw = package("CONSTRAINT Keep\n")
        .lir()
        .unwrap()
        .clone()
        .into_module();
    raw.funcs
        .iter_mut()
        .find(|f| f.name == "pruned")
        .unwrap()
        .name = "unused".into();
    assert!(matches!(
        verify(raw),
        Err(warpspec_lir::VerifyError::Malformed { .. })
    ));
}

#[test]
fn init_only_constraint_preserves_the_initial_invariant_failure() {
    let source = r"---- MODULE InitOnly ----
VARIABLE x
Init == x \in {0, 1}
Next == x' = 0
Keep == x = 0
Safe == x = 0
====";
    let pkg = Fixture::load("InitOnly", source, &format!("{CFG}CONSTRAINT Keep\n"))
        .unwrap()
        .compile(GPU, Default::default())
        .unwrap();
    for dialect in [Dialect::Cuda, Dialect::Msl] {
        let run = pkg.runnable_gpu(dialect).unwrap();
        assert_eq!(run.capabilities().pruned, PrunedCoverage::Checked);
        assert_eq!(run.meta().init_generated, 2);
        assert_eq!(run.meta().init_states(), 1);
        assert_eq!(
            run.meta().init_evidence().unwrap().pruned_stop(),
            warpspec_lir::meta::Stop::invariant(1)
        );
    }
}
