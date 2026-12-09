//! `--simulate` on Metal: the random walks of msl/sim.metal over the generator's lowering of
//! checked-in models must walk the behaviors the CPU walks from the same seed, so their counts
//! are host/src/simulate.rs `seeded_counts_are_fixed`'s, whatever the chunk size
#![cfg(target_os = "macos")]

use std::path::Path;

use warpspec_lir::Dialect;
use warpspec_metal::Model;
use warpspec_metal::sim::{CHUNK, ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, Options, Simulator};
use warpspec_metal::trace::Tracer;
use warpspec_trace::{End, Target, label};

fn lowered(name: &str) -> Model {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../model/gen/{name}.rs"));
    let src = std::fs::read_to_string(&path).expect("read the model");
    // with the checks on the states a constraint prunes, as the CPU runner walks them
    let low = warpspec_lir::lower_model(&src, name, Dialect::Msl)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    Model {
        meta: low.meta,
        msl: low.code,
        defines: Vec::new(),
        pipeline_cache: None,
    }
}

fn opts(model: &Model, traces: u64, depth: u64, seed: u64) -> Options {
    Options {
        traces,
        depth,
        seed,
        deadlock: model.meta.check_deadlock,
        chunk: CHUNK,
        group: 256,
    }
}

#[test]
fn walks_the_cpu_s_behaviors() {
    let model = lowered("trace_diehard");
    let sim = Simulator::new(&model).expect("the simulation kernels compile");
    let o = opts(&model, 2000, 30, 7);
    let out = sim.run(&o).expect("the walks run");
    let failed = out.failed.expect("the jugs reach 4 gallons");
    assert_eq!(failed.id, 141);
    assert_eq!(failed.err, ERR_INVARIANT);
    assert_eq!(out.totals.completed, 141);
    assert_eq!(out.totals.generated + model.meta.init_generated, 25537);
    // the chunk size changes nothing, not even with the failure in a later chunk
    for chunk in [7, 64, 141, 142] {
        let again = sim.run(&Options { chunk, ..o }).expect("the walks run");
        assert_eq!(
            (again.totals, again.failed),
            (out.totals, out.failed),
            "chunk {chunk}"
        );
    }

    // the replay walks the failing behavior again, and the trace kernels name its steps
    let (states, walk) = sim
        .replay(&o, failed.id, failed.steps + 1)
        .expect("the replay runs");
    assert_eq!(
        (walk.steps, u64::from(walk.err), walk.code),
        (failed.steps, failed.err, failed.code)
    );
    assert_eq!(states.len() as u64, failed.steps + 1);
    let mut tracer = Tracer::new(&model).expect("the trace kernels compile");
    let path = warpspec_trace::label(&mut tracer, states, Target::Invariant(failed.code))
        .expect("every step is an action");
    assert_eq!(path.states.len(), 27);
    assert_eq!(path.slots.len(), 26);
}

#[test]
fn a_safe_model_walks_every_behavior() {
    let model = lowered("ewd998_n3");
    let sim = Simulator::new(&model).expect("the simulation kernels compile");
    let o = opts(&model, 500, 100, 1);
    let out = sim.run(&o).expect("the walks run");
    assert_eq!(out.failed, None);
    assert_eq!(out.totals.completed, 500);
    assert_eq!(out.totals.generated + model.meta.init_generated, 146148);
    assert_eq!((out.totals.steps, out.totals.max_depth), (23548, 100));
    let small = sim.run(&Options { chunk: 33, ..o }).expect("the walks run");
    assert_eq!(small.totals, out.totals);
}

#[test]
fn deadlocks_and_overflows_stop_the_walk() {
    let model = lowered("trace_deadlock");
    let sim = Simulator::new(&model).expect("the simulation kernels compile");
    let o = opts(&model, 50, 100, 1);
    let out = sim.run(&o).expect("the walks run");
    let failed = out.failed.expect("a deadlock");
    assert_eq!((failed.err, failed.code), (ERR_DEADLOCK, 0));
    let (states, _) = sim.replay(&o, failed.id, failed.steps + 1).unwrap();
    let mut tracer = Tracer::new(&model).unwrap();
    let path = warpspec_trace::label(&mut tracer, states, Target::Deadlock).unwrap();
    assert_eq!(path.states.len() as u64, failed.steps + 1);
    // without the deadlock check every behavior ends at the deadlocked state
    let off = sim
        .run(&Options {
            deadlock: false,
            ..o
        })
        .unwrap();
    assert_eq!((off.failed, off.totals.completed), (None, 50));

    let model = lowered("trace_overflow");
    let sim = Simulator::new(&model).unwrap();
    let o = opts(&model, 50, 100, 3);
    let out = sim.run(&o).unwrap();
    let failed = out.failed.expect("an overflow");
    assert_eq!(failed.err, ERR_ENCODING);
    // the walk ends at the state whose successor overflowed, x = 2, and Div is the action
    // that overflows there, as the CPU runner's trace names it
    let (states, _) = sim.replay(&o, failed.id, failed.steps + 1).unwrap();
    let mut tracer = Tracer::new(&model).unwrap();
    let path = warpspec_trace::label(&mut tracer, states, Target::Overflow).unwrap();
    assert_eq!(path.states.last(), Some(&vec![2]));
    assert_eq!(path.end, End::Overflow(1, Some(0)));
    // x = 0 has no successor that overflows
    assert!(label(&mut tracer, vec![vec![0]], Target::Overflow).is_err());
}

#[test]
fn init_codes_name_a_failing_initial_state() {
    let model = lowered("trace_initinv");
    let sim = Simulator::new(&model).unwrap();
    let codes = sim.init_codes().unwrap();
    assert_eq!(codes.len(), model.init_states());
    assert!(codes.iter().any(|&c| c != 0), "{codes:?}");
}

/// A buffer past Metal's limit is an `AllocError`, which the CLI routes to the CPU
#[test]
fn a_buffer_past_metal_s_limit_is_an_alloc_error() {
    let gpu = warpspec_metal::runtime::Gpu::new().expect("a Metal device");
    let e = gpu
        .buffer(gpu.max_buffer() + 1, "the walks' states")
        .err()
        .expect("past the limit");
    assert!(
        e.downcast_ref::<warpspec_metal::runtime::AllocError>()
            .is_some(),
        "{e:#}"
    );
}

/// A replay advances `SEG` steps a dispatch, so behaviors of 100 steps cross several: each
/// must end as the run walked it, and its path must be steps of Next across every boundary
#[test]
fn a_replay_spans_dispatches_as_the_run_walks() {
    let model = lowered("ewd998_n3");
    let sim = Simulator::new(&model).unwrap();
    let o = opts(&model, 500, 100, 1);
    let (mut steps, mut generated, mut max_depth) = (0, 0, 0);
    let mut deepest = None;
    for id in 0..o.traces {
        let (states, walk) = sim.replay(&o, id, o.depth).unwrap();
        assert_eq!((walk.err, walk.code), (0, 0), "behavior {id}");
        assert_eq!(states.len() as u64, walk.steps + 1, "behavior {id}");
        steps += walk.steps;
        generated += walk.generated;
        if walk.steps > max_depth {
            max_depth = walk.steps;
            deepest = Some(states);
        }
    }
    // the totals the run counts over the same behaviors
    assert_eq!((steps, max_depth), (23548, 100));
    assert_eq!(generated + model.meta.init_generated, 146148);
    let mut tracer = Tracer::new(&model).unwrap();
    // a walk that ran to its depth ends at its last state, as a deadlocked one does
    let path = warpspec_trace::label(&mut tracer, deepest.unwrap(), Target::Deadlock)
        .expect("every step is an action");
    assert_eq!(path.slots.len(), 100);
    // a shorter replay is the same walk's prefix
    let (long, _) = sim.replay(&o, 7, o.depth).unwrap();
    let (short, walk) = sim.replay(&o, 7, 40).unwrap();
    assert_eq!(walk.steps.min(40) + 1, short.len() as u64);
    assert_eq!(short[..], long[..short.len()]);
}

/// With no initial state neither the walks nor a replay start, as the kernels would read past
/// Init's buffer
#[test]
fn no_initial_state_walks_nothing() {
    let mut model = lowered("trace_diehard");
    model.meta.init.clear();
    let sim = Simulator::new(&model).unwrap();
    let o = opts(&model, 10, 5, 1);
    let Err(run) = sim.run(&o) else {
        panic!("a walk from no initial state")
    };
    let Err(replay) = sim.replay(&o, 0, 5) else {
        panic!("a replay from no initial state")
    };
    for e in [run, replay] {
        assert!(format!("{e}").contains("no initial state"), "{e:#}");
    }
}
