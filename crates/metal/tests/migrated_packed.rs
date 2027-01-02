//! Check packed Metal searches and counterexamples against TLC
#![cfg(target_os = "macos")]

#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use pipeline::Fixture;
use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};
use warpspec_lir::admission::Admitted;
use warpspec_lir::{Dialect, lower_module};
use warpspec_metal::{
    Model, Stop,
    bfs::{self, Options},
};

const RING: &str = r#"---- MODULE Ring ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
Bounded == x < 2 /\ Next
Small == x < 2
====
"#;

fn ring(config: &str) -> (Model, warpspec_trace::Layout) {
    let cfg = format!("CONSTANT N = 3\nINIT Init\n{config}\n");
    let package = Fixture::load("Ring", RING, &cfg)
        .unwrap()
        .compile(
            CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied)),
            Default::default(),
        )
        .unwrap();
    assert_eq!(package.plan().schema.state_words, 1);
    let runnable = lower_module(package.lir().unwrap().clone(), "Ring", Dialect::Msl)
        .unwrap()
        .into_runnable();
    let model = Model::from_runnable(&runnable).unwrap();
    (model, package.layout().clone())
}

#[test]
fn packed_ring_matches_tlc() {
    for (config, generated, stop) in [
        ("NEXT Next", 4, None),
        (
            "NEXT Bounded",
            3,
            Some(Stop::new(warpspec_abi::ERR_DEADLOCK, 0)),
        ),
    ] {
        let (model, _) = ring(config);
        let out = bfs::run(Admitted::check(&model).unwrap(), &Options::fixed(18, 64))
            .expect("compile MSL and run Metal BFS");
        assert_eq!(out.stop, stop, "{config}");
        assert_eq!(
            (out.totals.gen_all, out.totals.distinct, out.totals.depth),
            (generated, 3, 3),
            "{config}"
        );
    }
}

#[test]
fn packed_invariant_trace_matches_tlc() {
    use warpspec_metal::trace::Tracer;
    use warpspec_trace::{Target, Val, reconstruct};

    let (model, layout) = ring("NEXT Next\nINVARIANT Small");
    assert_eq!(model.meta().invariant_names, ["Small"]);
    let out = bfs::run(Admitted::check(&model).unwrap(), &Options::fixed(18, 64)).unwrap();
    assert_eq!(out.stop, Some(Stop::invariant(1)));
    assert_eq!((out.totals.gen_all, out.totals.distinct), (3, 3));

    // Metal stops before advancing the frontier on a failed successor; TLC includes
    // that state in the counterexample depth
    let mut tracer = Tracer::new(Admitted::check(&model).unwrap()).unwrap();
    let path = reconstruct(&mut tracer, Target::Invariant(1), 64).unwrap();
    assert_eq!(path.states.len(), 3);
    for (state, x) in path.states.iter().zip(0..3) {
        assert_eq!(layout.decode(state), [("x", Val::Int(x))]);
    }
}
