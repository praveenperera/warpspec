//! `--simulate` on Metal: the random walks of msl/sim.metal over the generator's lowering of
//! checked-in models must walk the behaviors the CPU walks from the same seed, so their counts
//! are those `warpspec check --simulate` gives on the CPU, whatever the chunk size
#![cfg(target_os = "macos")]

use warpspec_lir::admission::{Admitted, Refusal, Simulate};
use warpspec_metal::sim::{CHUNK, ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, Options, Simulator};
use warpspec_metal::trace::Tracer;
use warpspec_metal::{Model, StepRule};
use warpspec_trace::{End, Target, label};

#[path = "support/model.rs"]
mod model;
use model::lowered;

fn opts(model: &Model, traces: u64, depth: u64, seed: u64) -> Options {
    Options {
        first: 0,
        traces,
        depth,
        seed,
        deadlock: model.meta().check_deadlock,
        chunk: CHUNK,
    }
}

/// The rule `--simulate` steps the model by
fn by_action(model: &Model) -> StepRule {
    let actions = model.meta().tlc_action_ids.iter().max();
    StepRule::Action {
        actions: actions.map_or(1, |a| a + 1),
    }
}

#[test]
fn walks_the_cpu_s_behaviors() {
    let model = lowered("trace_diehard");
    // the lowest failing behavior and the states the CPU counts up to it
    for (rule, behavior, states) in [
        (by_action(&model), 265, 7976),
        (StepRule::Successor, 230, 6909),
    ] {
        let sim = Simulator::new(Admitted::check(&model).unwrap(), rule)
            .expect("the simulation kernels compile");
        let o = opts(&model, 2000, 30, 7);
        let out = sim.run(&o).expect("the walks run");
        let failed = out.failed.expect("the jugs reach 4 gallons");
        assert_eq!((failed.id, failed.err), (behavior, ERR_INVARIANT));
        assert_eq!(out.totals.completed, behavior);
        assert_eq!(out.totals.generated + model.meta().init_generated, states);
        // the chunk size changes nothing, not even with the failure in a later chunk
        for chunk in [7, 64, behavior, behavior + 1] {
            let again = sim.run(&Options { chunk, ..o }).expect("the walks run");
            assert_eq!(
                (again.totals, again.failed),
                (out.totals, out.failed),
                "chunk {chunk}"
            );
        }
        // the failing behavior alone, as --replay selects it
        let alone = Options {
            first: behavior,
            traces: 1,
            ..o
        };
        assert_eq!(sim.run(&alone).unwrap().failed, out.failed);

        // the replay walks the failing behavior again, and the trace kernels name its steps
        let (path, walk) = sim
            .replay(&o, failed.id, failed.steps + 1)
            .expect("the replay runs");
        assert_eq!(
            (walk.steps, u64::from(walk.err), walk.code),
            (failed.steps, failed.err, failed.code)
        );
        assert_eq!(path.len() as u64, failed.steps + 1);
        let mut tracer =
            Tracer::new(Admitted::check(&model).unwrap()).expect("the trace kernels compile");
        let path = warpspec_trace::label(&mut tracer, path, Target::Invariant(failed.code))
            .expect("every step is an action");
        assert_eq!(path.states.len() as u64, failed.steps + 2);
    }
}

#[test]
fn a_run_without_a_failure_walks_every_behavior() {
    let model = lowered("trace_diehard");
    for rule in [by_action(&model), StepRule::Successor] {
        let sim = Simulator::new(Admitted::check(&model).unwrap(), rule)
            .expect("the simulation kernels compile");
        let o = opts(&model, 200, 30, 7);
        let out = sim.run(&o).expect("the walks run");
        assert_eq!(out.failed, None);
        assert_eq!(out.totals.completed, 200);
        assert_eq!(out.totals.generated + model.meta().init_generated, 6001);
        assert_eq!((out.totals.steps, out.totals.max_depth), (6000, 30));
        let small = sim.run(&Options { chunk: 33, ..o }).expect("the walks run");
        assert_eq!(small.totals, out.totals);
    }
}

/// No behavior of EWD998 fails, and many end before the depth limit
#[test]
fn a_safe_model_walks_every_behavior() {
    let model = lowered("ewd998_n3");
    for (rule, states, steps) in [
        (by_action(&model), 12_888, 9_688),
        (StepRule::Successor, 25_945, 23_548),
    ] {
        let sim = Simulator::new(&model, rule).expect("the simulation kernels compile");
        let o = opts(&model, 500, 100, 1);
        let out = sim.run(&o).expect("the walks run");
        assert_eq!(out.failed, None);
        assert_eq!(out.totals.completed, 500);
        assert_eq!(out.totals.generated + model.meta().init_generated, states);
        assert_eq!((out.totals.steps, out.totals.max_depth), (steps, 100));
        let small = sim.run(&Options { chunk: 33, ..o }).expect("the walks run");
        assert_eq!(small.totals, out.totals);
    }
}

#[test]
fn deadlocks_and_overflows_stop_the_walk() {
    let model = lowered("trace_widedead");
    let sim = Simulator::new(Admitted::check(&model).unwrap(), by_action(&model))
        .expect("the simulation kernels compile");
    let o = opts(&model, 50, 100, 1);
    let out = sim.run(&o).expect("the walks run");
    let failed = out.failed.expect("a deadlock");
    assert_eq!((failed.err, failed.code), (ERR_DEADLOCK, 0));
    let (states, _) = sim.replay(&o, failed.id, failed.steps + 1).unwrap();
    let mut tracer = Tracer::new(Admitted::check(&model).unwrap()).unwrap();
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
    let sim = Simulator::new(Admitted::check(&model).unwrap(), by_action(&model)).unwrap();
    let o = opts(&model, 50, 100, 3);
    let out = sim.run(&o).unwrap();
    let failed = out.failed.expect("an overflow");
    assert_eq!(failed.err, ERR_ENCODING);
    // the walk ends at the state whose successor overflowed, x = 2, and Div is the action
    // that overflows there, as the CPU runner's trace names it
    let (states, _) = sim.replay(&o, failed.id, failed.steps + 1).unwrap();
    let mut tracer = Tracer::new(Admitted::check(&model).unwrap()).unwrap();
    let path = warpspec_trace::label(&mut tracer, states, Target::Overflow).unwrap();
    assert_eq!(path.states.last(), Some(&vec![2]));
    assert_eq!(path.end, End::Overflow(1, Some(0)));
    // x = 0 has no successor that overflows
    assert!(label(&mut tracer, vec![vec![0]], Target::Overflow).is_err());
}

#[test]
fn init_codes_name_a_failing_initial_state() {
    let model = lowered("trace_initinv");
    let sim = Simulator::new(Admitted::check(&model).unwrap(), by_action(&model)).unwrap();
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
    let model = lowered("trace_diehard");
    let sim = Simulator::new(Admitted::check(&model).unwrap(), by_action(&model)).unwrap();
    let o = opts(&model, 20, 100, 7);
    let out = sim.run(&o).unwrap();
    let walked = out.failed.map_or(o.traces, |f| f.id);
    assert!(walked > 0, "a behavior of 100 steps");
    let mut generated = 0;
    for id in 0..walked {
        let (states, walk) = sim.replay(&o, id, o.depth).unwrap();
        assert_eq!(
            (walk.err, walk.code, walk.steps),
            (0, 0, 100),
            "behavior {id}"
        );
        assert_eq!(states.len(), 101, "behavior {id}");
        generated += walk.generated;
    }
    let failing = match out.failed {
        Some(f) => sim.replay(&o, f.id, f.steps + 1).unwrap().1.generated,
        None => 0,
    };
    // the total the run counts over the same behaviors
    assert_eq!(generated + failing, out.totals.generated);
    let mut tracer = Tracer::new(Admitted::check(&model).unwrap()).unwrap();
    // a walk that ran to its depth ends at its last state, as a deadlocked one does
    let (long, _) = sim.replay(&o, 0, o.depth).unwrap();
    let path = warpspec_trace::label(&mut tracer, long.clone(), Target::Deadlock)
        .expect("every step is an action");
    assert_eq!(path.slots.len(), 100);
    // a shorter replay is the same walk's prefix
    let (short, walk) = sim.replay(&o, 0, 40).unwrap();
    assert_eq!(walk.steps + 1, short.len() as u64);
    assert_eq!(short[..], long[..short.len()]);
}

/// With no initial state neither the walks nor a replay start, as the kernels would read past
/// Init's buffer
#[test]
fn no_initial_state_walks_nothing() {
    let mut raw = warpspec_gen::fixtures::width(1).into_module();
    raw.meta.init.clear();
    raw.meta.init_generated = 0;
    raw.meta.init_at.clear();
    let verified = warpspec_lir::verify(raw).expect("verified");
    let runnable = warpspec_lir::lower_module(verified, "empty_init", warpspec_lir::Dialect::Msl)
        .expect("Metal lower")
        .into_runnable();
    let model = Model::from_runnable(&runnable).expect("sealed Metal model");
    assert_eq!(
        Admitted::<Simulate, _>::check(&model).unwrap_err(),
        Refusal::NoInitialState
    );
}
