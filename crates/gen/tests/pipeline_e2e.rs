//! One small spec walked through the raw and the optimized LIR, whose ends must be TLC's

const CUT: &str = r#"---- MODULE Cut ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
P == [](x < 2)
Keep == x < 2
Step == x' < 2
Inv == x < 2
====
"#;

#[test]
fn cut_before_and_after_optimization() {
    use warpspec_gen::pipeline::{
        CompileRequest, CompileTarget, CompiledArtifact, EffectGrant,
        core_ir::verify_core,
        lower::lower_raw,
        passes::{analyze, lower, specialize},
        schema::infer_schema,
    };
    use warpspec_interp::{RunConfig, StartupOutcome, startup};
    use warpspec_lir::{
        interp::{Error, Interp, Sink, Value},
        ir::Int,
        traced::{Event, Outcome, TraceWalk},
    };

    #[derive(Default)]
    struct Edge(Option<(u64, Outcome)>);
    impl Sink for Edge {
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
            let Event::Build {
                slot: 0,
                copies: 1,
                state: [x],
                outcome,
                ..
            } = event
            else {
                panic!("{event:?}")
            };
            assert!(self.0.replace((*x, outcome)).is_none());
            Ok(false)
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Cut.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(&spec, CUT).unwrap();
    for (checks, expected) in [
        ("", (0, 4, 3, false)),
        ("PROPERTY P", (12, 3, 3, false)),
        ("CONSTRAINT Keep\nINVARIANT Inv", (12, 3, 2, true)),
        ("ACTION_CONSTRAINT Step\nINVARIANT Inv", (12, 3, 2, true)),
    ] {
        std::fs::write(&cfg, format!("INIT Init\nNEXT Next\n{checks}\n")).unwrap();
        let snapshot = startup(
            &spec,
            &cfg,
            RunConfig::recorded(Default::default(), Default::default()),
            |out| {
                let StartupOutcome::Ready(ready) = out else {
                    panic!()
                };
                Ok(ready.snapshot().unwrap().clone())
            },
        )
        .unwrap();
        let input = snapshot
            .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                EffectGrant::Denied,
            )))
            .unwrap();
        let schema = infer_schema(analyze(&input, Default::default()).unwrap()).unwrap();
        let core = verify_core(specialize(schema).unwrap()).unwrap();
        let (CompiledArtifact::Verdict(raw), _) = lower_raw(&core).unwrap() else {
            panic!()
        };
        let package = lower(core).unwrap();
        let opt = package.lir().unwrap();
        assert!(!raw.meta.optimized && opt.meta.optimized);
        for model in [&raw, opt] {
            let it = Interp::new(model).unwrap();
            let state = |x: u64| Value::Array(vec![Value::int(Int::U64, x.into())]);
            let mut path = model.meta.init.clone();
            assert_eq!(path, [0]);
            let mut generated = model.meta.init_generated;
            let mut distinct = path.len();
            let (exit, pruned) = loop {
                let mut edge = Edge::default();
                it.call(
                    TraceWalk::Ordered.name(),
                    &mut [state(*path.last().unwrap())],
                    Some(&mut edge),
                )
                .unwrap();
                let (x, outcome) = edge.0.unwrap();
                generated += 1;
                if path.contains(&x) {
                    assert_eq!(outcome, Outcome::Kept);
                    break (0, false);
                }
                path.push(x);
                assert!(path.len() <= 3);
                match outcome {
                    Outcome::Kept => {
                        distinct += 1;
                        let code = it
                            .call("invariants_hold", &mut [state(x)], None)
                            .unwrap()
                            .bits()
                            .unwrap();
                        if code != 0 {
                            assert_eq!(code, 1);
                            break (12, false);
                        }
                    }
                    Outcome::Pruned { code: 1 } => break (12, true),
                    other => panic!("{other:?}"),
                }
            };
            assert_eq!(path, [0, 1, 2]);
            assert_eq!((exit, generated, distinct, pruned), expected, "{checks}");
        }
    }
}
