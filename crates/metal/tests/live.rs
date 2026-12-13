//! The Metal liveness pass on the checked-in liveness models in model/gen, lowered by
//! `warpspec_lir::lower_module`, against the CPU pass's verdicts (host/src/liveness.rs)
#![cfg(target_os = "macos")]

use warpspec_lir::Dialect;
use warpspec_metal::bfs::{self, Options};
use warpspec_metal::live::{self, Verdict};
use warpspec_metal::{Liveness, Model};

fn lowered(name: &str) -> Model {
    let low =
        warpspec_gen::fixtures::gpu(name, Dialect::Msl).unwrap_or_else(|e| panic!("{name}: {e}"));
    assert_eq!(low.live_off, None, "{name}");
    Model {
        meta: low.meta,
        msl: low.code,
        defines: Vec::new(),
        pipeline_cache: None,
    }
}

/// The safety search, then the liveness pass sized by it
fn check(name: &str) -> live::Outcome {
    let model = lowered(name);
    assert!(
        matches!(model.meta.liveness, Some(Liveness::Lowered(_))),
        "{name}: {:?}",
        model.meta.liveness
    );
    let pre = bfs::run(&model, &Options::fixed(18, 1 << 16)).expect("the safety search");
    let opts = live::Options {
        slots_log2: pre.slots_log2,
        states: pre.totals.distinct,
        edges: pre.totals.gen_in - model.init_states() as u64,
        group: 256,
    };
    let out = live::run(&model, &opts).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    eprintln!("{name}: {:?} {:?}", out.totals, out.verdict);
    // a run that reached the checks recorded what the safety search counted
    assert_eq!(
        (out.totals.distinct, out.totals.gen_all, out.totals.depth),
        (pre.totals.distinct, pre.totals.gen_all, pre.totals.depth),
        "{name}"
    );
    out
}

/// The property a temporal verdict names, and its lasso's lengths
fn violated(out: &live::Outcome) -> (&str, u64, u64) {
    match &out.verdict {
        Verdict::Temporal {
            property, lasso, ..
        } => (property.as_str(), lasso.stem_steps(), lasso.cycle_steps()),
        v => panic!("not a liveness violation: {v:?}"),
    }
}

#[test]
fn live_models_fail_their_properties_as_on_the_cpu() {
    for (name, property) in [
        ("live_stayslow", "StaysLow"),
        ("live_loop", "BackHome"),
        ("live_anglestutter", "RepeatedAngle"),
        ("live_weak", "EventuallyHit"),
        ("live_unfair", "ReachesN"),
        ("live_eachdone", "EachDone"),
    ] {
        let out = check(name);
        let (p, _, cycle) = violated(&out);
        assert_eq!(p, property, "{name}");
        assert!(cycle >= 1, "{name}");
    }
}

/// Behaviors of an unfair counter stop anywhere and stutter forever: the only cycles are
/// stuttering steps, a cycle of one state
#[test]
fn a_stuttering_cycle_is_one_state() {
    let out = check("live_unfair");
    assert_eq!(violated(&out).2, 1);
}

/// Toggle flips x forever, disabling Hit every other step: weak fairness of Hit lets that
/// two-state cycle starve it, strong fairness does not
#[test]
fn strong_fairness_prunes_the_cycle_weak_fairness_keeps() {
    let weak = check("live_weak");
    let (property, _, cycle) = violated(&weak);
    assert_eq!((property, cycle), ("EventuallyHit", 2));
    let strong = check("live_strong");
    assert_eq!(strong.verdict, Verdict::Holds);
    assert_eq!(strong.totals.distinct, weak.totals.distinct);
}

#[test]
fn nested_range_quantifiers_stop_before_the_fault() {
    let out = check("live_range");
    assert_eq!(out.verdict, Verdict::Holds);
    assert_eq!(
        (out.totals.distinct, out.totals.gen_all, out.totals.depth),
        (2, 3, 2)
    );
}
