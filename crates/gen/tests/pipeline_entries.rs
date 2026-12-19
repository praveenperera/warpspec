//! Execute the same ordered checks before and after optimization and in native code

use std::sync::Arc;
use warpspec_cranelift::{CompiledModel, StateBuf, TracedModel};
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
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::Int;
use warpspec_lir::traced::{Event, TraceWalk};
const VERDICT: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));

fn frozen(body: &str, checks: &str) -> Arc<StartupSnapshot> {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Actions.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        format!("---- MODULE Actions ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{body}\n====\n"),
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

#[derive(Default)]
struct Trace(Vec<u64>);

impl Sink for Trace {
    fn generated(&mut self) {
        panic!()
    }
    fn overflow(&mut self) {
        panic!()
    }
    fn emit(&mut self, _: Value) {
        panic!()
    }
    fn pruned(&mut self, _: u32) {
        panic!()
    }
    fn trace(&mut self, event: Event<'_>) -> Result<bool, Error> {
        let Event::Kept {
            slot: 0,
            copies: 1,
            state: [x],
        } = event
        else {
            panic!("{event:?}")
        };
        self.0.push(*x);
        Ok(false)
    }
}

#[test]
fn ordered_checks_preserve_first_failure_and_indexed_faults() {
    for (checks, expected) in [
        ("A B Fault", [1, 2, 3 | warpspec_abi::INV_EVAL_ERROR]),
        ("Fault A B", [1 | warpspec_abi::INV_EVAL_ERROR, 2, 3]),
    ] {
        let snap = frozen(
            r"Init == x = 0
Next == x' = 1
A == x = 0
B == x # 1
Fault == 1 \div (1 - x) = 1",
            &format!("INVARIANTS {checks}"),
        );
        let input = snap.compiler_input(VERDICT).unwrap();
        let core = core(&input);
        let (CompiledArtifact::Verdict(raw), layout) = lower_raw(&core).unwrap() else {
            panic!()
        };
        let package = lower(core).unwrap();
        let opt = package.lir().unwrap();
        assert!(!raw.meta.optimized && opt.meta.optimized);
        assert_eq!(&layout, package.layout());
        for m in [&raw, opt] {
            assert_eq!(m.meta.init, [0]);
            assert_eq!(m.meta.init_generated, 1);
            assert_eq!(
                m.meta.invariant_names,
                checks.split_whitespace().collect::<Vec<_>>()
            );
            let it = Interp::new(m).unwrap();
            let state = |x| Value::Array(vec![Value::int(Int::U64, x)]);
            let mut trace = Trace(vec![0]);
            assert_eq!(
                it.call(TraceWalk::Full.name(), &mut [state(0)], Some(&mut trace))
                    .unwrap()
                    .bits(),
                Some(1)
            );
            assert_eq!(trace.0, [0, 1]);
            for (x, codes) in [(0, [0; 3]), (1, expected)] {
                assert_eq!(
                    it.call("invariants_hold", &mut [state(x)], None)
                        .unwrap()
                        .bits(),
                    Some(codes[0].into())
                );
                for (k, code) in (1..=3).zip(codes) {
                    assert_eq!(
                        it.call(
                            "invariant_failed",
                            &mut [state(x), Value::int(Int::U32, k)],
                            None
                        )
                        .unwrap()
                        .bits(),
                        Some(code.into())
                    );
                }
            }
        }
        let jit = CompiledModel::compile(opt).unwrap();
        let mut buf = StateBuf::new(1);
        assert_eq!(jit.successors(&[0], &mut buf), 1);
        assert_eq!(buf.generated_count() + opt.meta.init_generated, 2);
        assert_eq!(buf.states().collect::<Vec<_>>(), [&[1]]);
        let mut path = vec![0];
        TracedModel::compile(opt)
            .unwrap()
            .traced_successors(&[0], &mut |slot, s| {
                assert_eq!(slot, 0);
                path.extend_from_slice(s);
            });
        assert_eq!(path, [0, 1]);
        assert_eq!(jit.invariants_hold(&[0]), 0);
        assert_eq!(jit.invariants_hold(&[1]), expected[0]);
        for (k, code) in (1..=3).zip(expected) {
            assert_eq!(jit.invariant_failed(&[0], k), Some(0));
            assert_eq!(jit.invariant_failed(&[1], k), Some(code));
        }
    }
}
