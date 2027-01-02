//! Execute the same ordered checks before and after optimization and in native code

use std::sync::Arc;
use warpspec_cranelift::{CompiledModel, StateBuf, TracedModel};
use warpspec_gen::pipeline::core_ir::{VerifiedCore, verify_core};
use warpspec_gen::pipeline::lower::{LowerError, lower_raw};
use warpspec_gen::pipeline::passes::{analyze, lower, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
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

#[test]
fn branching_continuations_have_one_shared_limit() {
    use warpspec_gen::pipeline::{DeclineReason, compile};
    use warpspec_lir::budget::NODE_LIMIT;
    // a branch the state rules out ends where it stands, so only the paths that can all be
    // taken multiply
    for (guard, expected, bounded) in [
        (r"(x = 0 \/ x = 1)", 1, true),
        (r"(\E i \in {0,1}: x = i)", 1, true),
        (r"(TRUE \/ TRUE)", 16, false),
    ] {
        for n in [4, 20] {
            let guards = format!(r"/\ {guard} ").repeat(n);
            let snap = frozen(&format!("Init == x = 0\nNext == {guards}/\\ x' = x"), "");
            let input = snap.compiler_input(VERDICT).unwrap();
            let result = compile(&input, CompileOptions::default());
            if n == 4 || bounded {
                let package = result.unwrap();
                let m = package.lir().unwrap();
                let jit = CompiledModel::compile(m).unwrap();
                let mut buf = StateBuf::new(1);
                assert_eq!(jit.successors(&[0], &mut buf), expected);
                assert_eq!(buf.generated_count(), u64::from(expected));
            } else {
                assert!(
                    matches!(result, Err(LowerError::Declined(DeclineReason::Expansion(e))) if e.size > NODE_LIMIT.get())
                );
            }
        }
    }
}

#[test]
fn repeated_lazy_operands_are_bounded_before_lowering() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            use std::fmt::Write;
            use warpspec_gen::pipeline::{DeclineReason, compile};
            let mut body = String::from("Init == x = 0\nA0 == x\n");
            for j in 1..=20 {
                let prev = j - 1;
                writeln!(body, "A{j} == LET v == A{prev} IN IF v = 0 THEN v ELSE 0").unwrap();
            }
            // each `v` is one value however often the body reads it
            let snap = frozen(&format!("{body}Next == x' = A20"), "");
            let input = snap.compiler_input(VERDICT).unwrap();
            let package = compile(&input, CompileOptions::default()).unwrap();
            let jit = CompiledModel::compile(package.lir().unwrap()).unwrap();
            let mut buf = StateBuf::new(1);
            assert_eq!(jit.successors(&[0], &mut buf), 1);
            assert_eq!(buf.states().collect::<Vec<_>>(), [&[0]]);
            // an operand written twice is walked twice, which the shared limit ends
            let mut body = String::from("Init == x = 0\nA0 == x\n");
            for j in 1..=20 {
                let prev = j - 1;
                writeln!(body, "A{j} == (A{prev} + A{prev}) % 2").unwrap();
            }
            let snap = frozen(&format!("{body}Next == x' = A20"), "");
            let input = snap.compiler_input(VERDICT).unwrap();
            assert!(matches!(
                compile(&input, CompileOptions::default()),
                Err(LowerError::Declined(DeclineReason::Expansion(_)))
            ));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn effect_scan_bounds_unused_arguments_of_a_lazy_filter() {
    use std::fmt::Write;
    use warpspec_gen::pipeline::{DeclineReason, compile};
    let mut body = String::from("Init == x = 0\nF0(a) == {w \\in [{1} -> {}] : a}\n");
    for n in 1..=24 {
        let prev = n - 1;
        writeln!(body, "F{n}(a) == F{prev}(a = a)").unwrap();
        if n != 4 && n != 24 {
            continue;
        }
        let snap = frozen(&format!("{body}Next == /\\ F{n}(x) = {{}} /\\ x' = x"), "");
        let input = snap.compiler_input(VERDICT).unwrap();
        // over an empty lazy base the predicate is never evaluated, so the unused argument is
        // never unfolded exponentially
        let package = compile(&input, CompileOptions::default()).unwrap();
        let jit = CompiledModel::compile(package.lir().unwrap()).unwrap();
        let mut buf = StateBuf::new(1);
        assert_eq!(jit.successors(&[0], &mut buf), 1);
        assert_eq!(buf.states().collect::<Vec<_>>(), [&[0]]);
    }
    // over a non-empty lazy base a predicate with effects still declines
    let snap = frozen(
        "Init == x = 0\nNext == /\\ {w \\in [{1} -> {1}] : PrintT(1)} = {} /\\ x' = x",
        "",
    );
    let input = snap.compiler_input(VERDICT).unwrap();
    let result = compile(&input, CompileOptions::default());
    assert!(
        matches!(
            result,
            Err(LowerError::Declined(
                DeclineReason::UnsupportedEffect { .. } | DeclineReason::UnsupportedFeature { .. }
            ))
        ),
        "expected decline on effectful non-empty lazy filter, got {result:?}"
    );
}

#[test]
fn a_trap_has_a_known_place_only_where_every_trap_of_its_code_is_one_check() {
    use warpspec_abi::TrapReason;
    use warpspec_gen::pipeline::compile;
    use warpspec_lir::ir::TrapPlace;
    const WIDTH: &str = "integer exceeds the canonical width";
    let place = |next: &str, reason: TrapReason| {
        let body = format!("VARIABLE s\nInit == x = 0 /\\ s = {{1}}\nNext == {next}");
        let snap = frozen(&body, "");
        let input = snap.compiler_input(VERDICT).unwrap();
        let package = compile(&input, CompileOptions::default()).unwrap();
        let places = &package.lir().unwrap().meta.trap_places;
        let fitting: Vec<TrapPlace> = (places.iter())
            .filter(|p| p.fault().trap_reason() == Some(reason))
            .map(|p| p.place().clone())
            .collect();
        assert_eq!(fitting.len(), 1, "{next}: {places:?}");
        fitting[0].clone()
    };
    let over = |domain: &str| {
        format!(
            r"\E y \in {domain} : x' = (IF x = 1 THEN x + 2147483647 ELSE y) /\ s' = s \cup {{2}}"
        )
    };
    assert_eq!(
        place(&over("{1, 2}"), TrapReason::Capacity),
        TrapPlace::Known(WIDTH.into())
    );
    // the number of successors depends on the state, so a full batch stops a run too
    assert_eq!(
        place(&over("s"), TrapReason::Capacity),
        TrapPlace::Possible(vec![WIDTH.into()])
    );
    let several = r"x < 6 /\ x' = x + 1 /\ s' = s \cup {x} /\ (IF x < 5 THEN x < 4 \/ x ^ x = 1 ELSE \E f \in [s -> s] : f[1] = 1)";
    assert_eq!(
        place(several, TrapReason::Unsupported),
        TrapPlace::Possible(vec![
            "an exponent of values known only at run time".into(),
            "a set of functions over a set known only at run time".into(),
        ])
    );
}
