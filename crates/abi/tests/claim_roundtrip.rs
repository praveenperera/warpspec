//! The compiled claim boundary as used by a producer and by replay
#![cfg(feature = "wire")]

use serde_json::{Value, json};
use warpspec_abi::check_order::CheckMode::{
    self, Bfs, Conform, Continue, Dfid, Generate, Simulate,
};
use warpspec_abi::finalization::{
    Executor, SearchCounts, Stat, StopCounts, Totals, TotalsUnavailable,
};
use warpspec_abi::wire::RunnerSummary;
use warpspec_abi::wire::claim::{ClaimError, Counts, ExitClaim, Outcome};

fn exact() -> Value {
    json!({"provenance":"exact","totals":{
        "generated":9,"distinct":5,"initial":2,"diameter":3,"queue":0,"duration":1
    }})
}

fn level() -> Value {
    json!({"provenance":"level_start","progress":{
        "generated":6,"distinct":4,"initial":2,"diameter":2,"queue":2,"duration":0
    }})
}

fn unavailable() -> Value {
    json!({"provenance":"unavailable"})
}

fn occurrence() -> Value {
    json!({"slot":7,"cursor":[3,1],"copy":2})
}

fn initial() -> Value {
    json!({"ordinal":1,"state":[10,11]})
}

fn path() -> Value {
    json!({"initial":initial(),"steps":[{"occurrence":occurrence(),"state":[13,15]}]})
}

fn fault() -> Value {
    json!({"site":17,"raised":"module"})
}

fn which() -> Value {
    json!({"index":2,"name":"Safe"})
}

fn successor() -> Value {
    json!({"phase":"successor","path":path(),"successor":{"occurrence":occurrence(),"state":[17,19]},
        "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}})
}

fn next() -> Value {
    json!({"phase":"next","path":path(),"occurrence":occurrence(),"fault":fault(),"deadlock":"not_reported"})
}

fn ordered(failure: Value) -> Value {
    json!({"kind":"ordered_failure","counts":unavailable(),"failure":failure})
}

fn lasso() -> Value {
    json!({"property":{"index":1,"name":"Eventually"},"initial":0,
        "nodes":[
            {"state":[2],"tableau":0,"edge":{"kind":"real","occurrence":occurrence()}},
            {"state":[3],"tableau":1,"edge":{"kind":"stutter"}},
            {"state":[3],"tableau":2,"edge":{"kind":"real","occurrence":occurrence()}}
        ],
        "close_to":1,"acceptance":{"kind":"sets","witnesses":[2,1]}})
}

fn simulation(end: Value) -> Value {
    json!({"kind":"simulation","seed":42,"requested":5,"completed":3,"generated":14,"end":end})
}

fn continuation() -> Value {
    let mut other = path();
    other["steps"][0] = json!({"occurrence":{"slot":9,"cursor":[],"copy":0},"state":[16,18]});
    json!({"kind":"continuation","counts":exact(),"witnesses":[
        {"ordinal":3,"failure":successor()},
        {"ordinal":7,"failure":{"phase":"deadlock","path":other}}
    ]})
}

fn record(mode: CheckMode, outcome: Value) -> Value {
    json!({"version":1,"mode":mode,"outcome":outcome})
}

fn decode(mode: CheckMode, value: &Value) -> Result<ExitClaim, ClaimError> {
    ExitClaim::decode(&serde_json::to_vec(value).unwrap(), mode)
}

fn roundtrip(mode: CheckMode, outcome: Value) -> ExitClaim {
    let value = record(mode, outcome);
    let claim = decode(mode, &value).unwrap();
    assert_eq!(claim.mode(), mode);
    assert_eq!(serde_json::to_value(&claim).unwrap(), value);
    let bytes = serde_json::to_vec(&claim).unwrap();
    assert_eq!(ExitClaim::decode(&bytes, mode).unwrap(), claim);
    assert_eq!(
        ExitClaim::new(mode, claim.clone().into_outcome()).unwrap(),
        claim
    );
    claim
}

fn reject(mode: CheckMode, outcome: Value) -> ClaimError {
    let value = record(mode, outcome);
    decode(mode, &value).unwrap_err()
}

#[test]
fn exact_success_from_native_search_has_a_stable_wire_shape() {
    let totals = SearchCounts {
        generated: 9,
        distinct: 5,
        initial: 2,
        diameter: 3,
        queue: 0,
        duration: 1,
    };
    let claim = ExitClaim::new(
        Bfs,
        Outcome::Success {
            counts: Counts::Exact { totals },
        },
    )
    .unwrap();
    let bytes = serde_json::to_vec(&claim).unwrap();
    assert_eq!(
        serde_json::from_slice::<Value>(&bytes).unwrap(),
        json!({"version":1,"mode":"bfs","outcome":{"kind":"success","counts":exact()}})
    );
    assert_eq!(
        ExitClaim::decode(&bytes, Bfs).unwrap().counts(),
        StopCounts::AtStop(totals)
    );
    assert!(matches!(
        ExitClaim::decode(&bytes, Dfid),
        Err(ClaimError::WrongMode)
    ));
    roundtrip(Dfid, json!({"kind":"success","counts":exact()}));
}

#[test]
fn startup_is_settled_without_search_counts() {
    for result in [
        json!({"kind":"assumption","message":"ASSUME FALSE"}),
        json!({"kind":"spec_error","message":"Invalid action"}),
        json!({"kind":"temporal_error","property":"Live","failure":"not_boolean"}),
    ] {
        let claim = roundtrip(Bfs, json!({"kind":"settled_startup","result":result}));
        assert_eq!(claim.counts(), StopCounts::NotCounted);
    }
}

#[test]
fn provenance_survives_the_finalizer_boundary() {
    let totals = |counts| {
        let claim = roundtrip(
            Bfs,
            json!({"kind":"ordered_failure","counts":counts,"failure":successor()}),
        );
        Totals::of_stop(1.try_into().unwrap(), Executor::Worker, claim.counts())
    };
    assert_eq!(totals(exact()).stat(Stat::Generated), Ok(9));
    let partial = totals(level());
    assert_eq!(
        partial.stat(Stat::Generated),
        Err(TotalsUnavailable::LevelStart)
    );
    assert!(matches!(partial, Totals::LevelStart(c) if c.diagnostic().queue == 2));
    assert_eq!(
        totals(unavailable()).stat(Stat::Distinct),
        Err(TotalsUnavailable::NotCounted)
    );
}

#[test]
fn ordered_checks_keep_the_exact_occurrence_even_when_a_successor_was_pruned() {
    for failure in [
        json!({"phase":"init","ordinal":3,"fault":fault()}),
        json!({"phase":"initial","initial":initial(),"failure":{"check":"property","which":which(),
            "fate":"kept","predicate":{"decision":"raised","fault":fault()}}}),
        next(),
        successor(),
        json!({"phase":"deadlock","path":path()}),
        json!({"phase":"temporal_next","path":path(),"edge":{"kind":"stutter"},"atom":which(),"fault":fault()}),
    ] {
        roundtrip(Bfs, ordered(failure));
    }
    for check in ["constraint", "action_constraint"] {
        let mut failure = successor();
        failure["failure"] = json!({"check":check,"which":which(),"fault":fault()});
        roundtrip(Bfs, ordered(failure));
    }
    let mut seen = successor();
    seen["failure"]["check"] = json!("action_property");
    seen["failure"]["fate"] = json!("seen");
    roundtrip(Bfs, ordered(seen));
}

#[test]
fn lasso_distinguishes_a_real_self_loop_from_stuttering() {
    roundtrip(
        Bfs,
        json!({"kind":"lasso","counts":exact(),"lasso":lasso()}),
    );
    let mut single = lasso();
    single["nodes"] = json!([{"state":[3],"tableau":0,"edge":{"kind":"stutter"}}]);
    single["close_to"] = json!(0);
    single["acceptance"] = json!({"kind":"unconditional"});
    roundtrip(
        Bfs,
        json!({"kind":"lasso","counts":unavailable(),"lasso":single}),
    );
}

#[test]
fn walks_and_continued_witnesses_are_not_exhaustive_passes() {
    let mut completed = simulation(json!({"kind":"completed"}));
    completed["completed"] = json!(5);
    roundtrip(Generate, completed);
    roundtrip(
        Simulate,
        simulation(json!({"kind":"failure","failure":next()})),
    );
    roundtrip(
        Simulate,
        simulation(json!({"kind":"lasso","lasso":lasso()})),
    );
    roundtrip(Continue, continuation());
}

#[test]
fn checkpoint_and_stops_have_no_verdict() {
    roundtrip(
        Bfs,
        json!({"kind":"pause","dir":"checkpoints/run","sequence":4,"counts":level()}),
    );
    for reason in [
        json!({"kind":"capacity","limit":"frontier_full"}),
        json!({"kind":"encoding","site":34}),
        json!({"kind":"internal","message":"runner failed"}),
        json!({"kind":"refusal","reason":"unsupported model"}),
    ] {
        roundtrip(
            Bfs,
            json!({"kind":"stop","reason":reason,"counts":unavailable()}),
        );
    }
    roundtrip(
        Bfs,
        json!({"kind":"stop","reason":{"kind":"capacity","limit":"table_full"},"counts":level()}),
    );
}

#[test]
fn rejects_all_truncations_wrong_versions_and_conflicting_envelopes() {
    let mut value = record(Bfs, ordered(successor()));
    let bytes = serde_json::to_vec(&value).unwrap();
    for n in 0..bytes.len() {
        assert!(
            matches!(
                ExitClaim::decode(&bytes[..n], Bfs),
                Err(ClaimError::Truncated)
            ),
            "{n}"
        );
    }
    for version in [0, 2, u64::MAX] {
        value["version"] = json!(version);
        assert!(matches!(decode(Bfs,&value), Err(ClaimError::Version(v)) if v == version));
    }
    let future_schema = json!({"version":2,"future_field":{"nested":[1,2,3]}});
    assert!(matches!(
        decode(Bfs, &future_schema),
        Err(ClaimError::Version(2))
    ));
    let duplicate_future = br#"{"version":2,"version":2,"future_field":true}"#;
    assert!(matches!(
        ExitClaim::decode(duplicate_future, Bfs),
        Err(ClaimError::Malformed(_))
    ));
    value.as_object_mut().unwrap().remove("version");
    assert!(matches!(decode(Bfs, &value), Err(ClaimError::Malformed(_))));
    let duplicate = br#"{"version":1,"version":1,"mode":"bfs","outcome":{"kind":"settled_startup","result":{"kind":"assumption","message":"false"}}}"#;
    assert!(matches!(
        ExitClaim::decode(duplicate, Bfs),
        Err(ClaimError::Malformed(_))
    ));
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"success","counts":exact(),"failure":next()})
        ),
        ClaimError::Malformed(_)
    ));
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"stop","counts":unavailable(),"reason":{"kind":"refusal","reason":"no"},"verdict":"ok"})
        ),
        ClaimError::Malformed(_)
    ));
}

#[test]
fn a_versioned_stop_cannot_be_read_as_a_flat_success() {
    let mut mixed = json!({"status":"ok","init":1,"init_generated":1,"distinct":1,
        "generated_all":2,"depth":1,"seconds":0.1});
    assert_eq!(
        RunnerSummary::try_from(mixed.clone()).unwrap().exit_code(),
        0
    );
    let stop = record(
        Bfs,
        json!({"kind":"stop","counts":unavailable(),
        "reason":{"kind":"internal","message":"runner failed"}}),
    );
    mixed
        .as_object_mut()
        .unwrap()
        .extend(stop.as_object().unwrap().clone());
    assert!(matches!(decode(Bfs, &mixed), Err(ClaimError::Malformed(_))));
    assert!(RunnerSummary::try_from(mixed).is_err());
}

#[test]
fn fields_cannot_be_replaced_by_positional_arrays_or_aliases() {
    let success = json!({"kind":"success","counts":exact()});
    let mut mode_alias = record(Bfs, success.clone());
    mode_alias["mode"] = json!({"bfs":null});
    let mut counters = record(Bfs, success.clone());
    counters["outcome"]["counts"]["totals"] = json!([9, 5, 0, 3, 2, 1]);
    let mut check = record(Bfs, ordered(successor()));
    check["outcome"]["failure"]["failure"]["which"] = json!([2, "Safe"]);
    let numeric_tag = record(Bfs, json!({"kind":1,"counts":exact()}));
    let array_outcome = record(Bfs, json!(["success", exact()]));
    let mut numeric_counts = record(Bfs, success.clone());
    numeric_counts["outcome"]["counts"]["provenance"] = json!(0);
    for value in [
        json!([1, "bfs", success]),
        counters,
        check,
        mode_alias,
        numeric_tag,
        array_outcome,
        numeric_counts,
    ] {
        assert!(
            matches!(decode(Bfs, &value), Err(ClaimError::Malformed(_))),
            "{value}"
        );
    }
}

#[test]
fn mode_controls_the_exit_and_the_checks_that_run() {
    let mut init = simulation(
        json!({"kind":"failure","failure":{"phase":"initial","initial":initial(),
        "failure":{"check":"property","which":which(),"fate":"kept","predicate":{"decision":"violated"}}}}),
    );
    init["completed"] = json!(0);
    for (mode, outcome) in [
        (Bfs, continuation()),
        (Dfid, simulation(json!({"kind":"failure","failure":next()}))),
        (Simulate, json!({"kind":"success","counts":exact()})),
        (Continue, ordered(successor())),
        (
            Generate,
            json!({"kind":"pause","dir":"saved","sequence":1,"counts":level()}),
        ),
        (
            Dfid,
            json!({"kind":"lasso","counts":exact(),"lasso":lasso()}),
        ),
        (
            Continue,
            json!({"kind":"lasso","counts":exact(),"lasso":lasso()}),
        ),
        (
            Dfid,
            ordered(
                json!({"phase":"temporal_next","path":path(),"edge":{"kind":"stutter"},"atom":which(),"fault":fault()}),
            ),
        ),
        (
            Continue,
            json!({"kind":"continuation","counts":exact(),"witnesses":[
                {"ordinal":0,"failure":{"phase":"temporal_next","path":path(),"edge":{"kind":"stutter"},"atom":which(),"fault":fault()}}
            ]}),
        ),
        (
            Dfid,
            ordered(
                json!({"phase":"initial","initial":initial(),"failure":{"check":"atom","which":which(),"fault":fault()}}),
            ),
        ),
        (
            Continue,
            json!({"kind":"continuation","counts":exact(),"witnesses":[
                {"ordinal":0,"failure":{"phase":"initial","initial":initial(),"failure":{"check":"atom","which":which(),"fault":fault()}}}
            ]}),
        ),
        (Simulate, init),
        (
            Conform,
            json!({"kind":"settled_startup","result":{"kind":"assumption","message":"false"}}),
        ),
        (
            Conform,
            json!({"kind":"stop","reason":{"kind":"refusal","reason":"no"},"counts":unavailable()}),
        ),
        (Conform, json!({"kind":"success","counts":exact()})),
    ] {
        assert!(matches!(reject(mode, outcome), ClaimError::WrongMode));
    }

    // In Simulate and Generate, Constraint/ActionConstraint run after Invariant/ActionProperty,
    // so Fate::Pruned is impossible on those checks
    let mut sim_init_pruned = simulation(json!({
        "kind":"failure",
        "failure":{
            "phase":"initial",
            "initial":initial(),
            "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}
        }
    }));
    sim_init_pruned["completed"] = json!(0);
    let sim_succ_pruned = simulation(json!({"kind":"failure","failure":successor()}));
    let mut sim_action_pruned = successor();
    sim_action_pruned["failure"]["check"] = json!("action_property");
    let sim_action_pruned = simulation(json!({"kind":"failure","failure":sim_action_pruned}));
    for mode in [Simulate, Generate] {
        for outcome in [&sim_init_pruned, &sim_succ_pruned, &sim_action_pruned] {
            assert!(matches!(
                reject(mode, outcome.clone()),
                ClaimError::Evidence
            ));
        }
    }
}

#[test]
fn failure_evidence_cannot_be_omitted_or_attached_to_another_check() {
    for (mut failure, parent, key) in [
        (successor(), "", "phase"),
        (successor(), "/failure/which", "index"),
        (successor(), "/failure", "fate"),
        (successor(), "/successor", "state"),
        (successor(), "/successor/occurrence", "cursor"),
        (successor(), "/successor/occurrence", "copy"),
        (next(), "/occurrence", "slot"),
        (next(), "/fault", "site"),
        (next(), "", "deadlock"),
        (next(), "/path", "initial"),
        (next(), "/path/steps/0", "occurrence"),
    ] {
        failure
            .pointer_mut(parent)
            .unwrap()
            .as_object_mut()
            .unwrap()
            .remove(key)
            .unwrap();
        assert!(matches!(
            reject(Bfs, ordered(failure)),
            ClaimError::Malformed(_)
        ));
    }
    let mut bad = next();
    bad["phase"] = json!("deadlock");
    assert!(matches!(
        reject(Bfs, ordered(bad)),
        ClaimError::Malformed(_)
    ));
    for (mut failure, key, value) in [
        (successor(), "/failure/fate", json!("seen")),
        (successor(), "/successor/state", json!([1])),
        (next(), "/path/initial/state", json!([])),
        (next(), "/occurrence/slot", json!(warpspec_abi::NO_SLOT)),
        (next(), "/fault/site", json!(warpspec_abi::NO_SITE)),
        (next(), "/fault/raised", json!("unknown")),
    ] {
        *failure.pointer_mut(key).unwrap() = value;
        assert!(matches!(
            reject(Bfs, ordered(failure)),
            ClaimError::Evidence
        ));
    }
}

#[test]
fn native_construction_checks_counts_and_mode_before_serialization() {
    let mut totals = SearchCounts {
        generated: 0,
        distinct: 0,
        initial: 0,
        diameter: 0,
        queue: 0,
        duration: 0,
    };
    let success = |totals| Outcome::Success {
        counts: Counts::Exact { totals },
    };
    assert!(matches!(
        ExitClaim::new(Bfs, success(totals)),
        Err(ClaimError::Counts)
    ));
    totals = SearchCounts {
        generated: 1,
        distinct: 1,
        initial: 1,
        diameter: 1,
        queue: 1,
        duration: 0,
    };
    assert!(matches!(
        ExitClaim::new(Bfs, success(totals)),
        Err(ClaimError::Counts)
    ));
    totals.queue = 0;
    assert!(matches!(
        ExitClaim::new(Simulate, success(totals)),
        Err(ClaimError::WrongMode)
    ));
    assert_eq!(
        ExitClaim::new(Bfs, success(totals)).unwrap().counts(),
        StopCounts::AtStop(totals)
    );
}

#[test]
fn partial_and_unavailable_counts_never_become_exact() {
    for key in [
        "generated",
        "distinct",
        "queue",
        "initial",
        "diameter",
        "duration",
    ] {
        let mut partial = exact();
        partial["totals"]
            .as_object_mut()
            .unwrap()
            .remove(key)
            .unwrap();
        assert!(matches!(
            reject(Bfs, json!({"kind":"success","counts":partial})),
            ClaimError::Malformed(_)
        ));
    }
    let mut promoted = level();
    promoted["provenance"] = json!("exact");
    let mut hidden = unavailable();
    hidden["totals"] = exact()["totals"].clone();
    for counts in [promoted, hidden, Value::Null] {
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"ordered_failure","failure":next(),"counts":counts})
            ),
            ClaimError::Malformed(_)
        ));
    }
    let empty_init = json!({"provenance":"exact","totals":{
        "generated":0,"initial":0,"distinct":0,"diameter":1,"queue":0,"duration":0
    }});
    roundtrip(Bfs, json!({"kind":"success","counts":empty_init}));
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":empty_init,"failure":{"phase":"init","ordinal":0,"fault":fault()}}),
    );
    for counts in [
        unavailable(),
        level(),
        json!({"provenance":"exact","totals":{
            "generated":1,"initial":0,"distinct":1,"diameter":1,"queue":0,"duration":0
        }}),
        json!({"provenance":"exact","totals":{
            "generated":2,"initial":1,"distinct":0,"diameter":1,"queue":0,"duration":0
        }}),
    ] {
        assert!(matches!(
            reject(Bfs, json!({"kind":"success","counts":counts})),
            ClaimError::Counts
        ));
    }
    for bad_level in [
        json!({"provenance":"level_start","progress":{
            "generated":1,"initial":0,"distinct":1,"diameter":1,"queue":0,"duration":0
        }}),
        json!({"provenance":"level_start","progress":{
            "generated":2,"initial":1,"distinct":0,"diameter":1,"queue":0,"duration":0
        }}),
    ] {
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"stop","reason":{"kind":"capacity","limit":"table_full"},"counts":bad_level})
            ),
            ClaimError::Counts
        ));
    }
    for outcome in [
        json!({"kind":"ordered_failure","counts":empty_init,"failure":{
            "phase":"initial","initial":initial(),
            "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
        }}),
        json!({"kind":"ordered_failure","counts":empty_init,"failure":next()}),
        json!({"kind":"ordered_failure","counts":empty_init,"failure":successor()}),
        json!({"kind":"lasso","counts":empty_init,"lasso":lasso()}),
    ] {
        assert!(matches!(reject(Bfs, outcome), ClaimError::Counts));
    }
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"stop","reason":{"kind":"capacity","limit":"table_full"},"counts":exact()})
        ),
        ClaimError::Counts
    ));
}

#[test]
fn lasso_must_close_and_witness_acceptance_on_the_cycle() {
    for (key, value) in [
        ("/nodes", json!([])),
        ("/close_to", json!(3)),
        ("/acceptance/witnesses", json!([])),
        ("/acceptance/witnesses", json!([0])),
        ("/nodes/0/edge", json!({"kind":"stutter"})),
    ] {
        let mut bad = lasso();
        *bad.pointer_mut(key).unwrap() = value;
        assert!(matches!(
            reject(Bfs, json!({"kind":"lasso","lasso":bad,"counts":exact()})),
            ClaimError::Lasso
        ));
    }
    for key in ["property", "acceptance", "close_to"] {
        let mut bad = lasso();
        bad.as_object_mut().unwrap().remove(key).unwrap();
        assert!(matches!(
            reject(Bfs, json!({"kind":"lasso","lasso":bad,"counts":exact()})),
            ClaimError::Malformed(_)
        ));
    }
}

#[test]
fn rejects_incomplete_walks_empty_continuations_and_witnesses_after_a_fatal_error() {
    assert!(matches!(
        reject(Simulate, simulation(json!({"kind":"completed"}))),
        ClaimError::Simulation
    ));
    for (key, value) in [
        ("/witnesses", json!([])),
        ("/witnesses/1/ordinal", json!(3)),
        ("/witnesses/0/failure", next()),
        (
            "/witnesses/1/failure",
            json!({
                "phase":"initial",
                "initial":initial(),
                "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
            }),
        ),
    ] {
        let mut bad = continuation();
        *bad.pointer_mut(key).unwrap() = value;
        assert!(matches!(reject(Continue, bad), ClaimError::Continuation));
    }
    // A continued search whose last witness was non-fatal ran to completion: queue must be 0
    let completed_cont = json!({"kind":"continuation","counts":exact(),"witnesses":[
        {"ordinal":3,"failure":successor()}
    ]});
    roundtrip(Continue, completed_cont.clone());
    let mut queued = completed_cont.clone();
    queued["counts"]["totals"]["queue"] = json!(1);
    assert!(matches!(reject(Continue, queued), ClaimError::Counts));
    let mut partial_cont = completed_cont.clone();
    partial_cont["counts"] = level();
    assert!(matches!(reject(Continue, partial_cont), ClaimError::Counts));
    let mut uncounted_cont = completed_cont;
    uncounted_cont["counts"] = unavailable();
    assert!(matches!(
        reject(Continue, uncounted_cont),
        ClaimError::Counts
    ));
}

#[test]
fn rejects_contradictory_counts_empty_pause_wrong_deadlock_mode_and_init_order() {
    // Diameter past level 1 requires at least diameter - 1 generated successors
    let bad_diameter = json!({"provenance":"exact","totals":{
        "generated":5,"initial":5,"distinct":5,"diameter":5,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(Bfs, json!({"kind":"success","counts":bad_diameter})),
        ClaimError::Counts
    ));

    // Pause requires a non-empty frontier at the level boundary
    let empty_pause = json!({"provenance":"level_start","progress":{
        "generated":2,"initial":2,"distinct":2,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"pause","dir":"checkpoints/run","sequence":4,"counts":empty_pause})
        ),
        ClaimError::Counts
    ));

    // Initial Kept/Atom proves distinct >= 1, and initial.ordinal < totals.initial
    let zero_distinct_init = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":0,"diameter":1,"queue":0,"duration":0
    }});
    let init_at_0 = json!({"ordinal":0,"state":[10,11]});
    for failure in [
        json!({"phase":"initial","initial":init_at_0,
            "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}}),
        json!({"phase":"initial","initial":init_at_0,
            "failure":{"check":"atom","which":which(),"fault":fault()}}),
    ] {
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"ordered_failure","counts":zero_distinct_init,"failure":failure})
            ),
            ClaimError::Counts
        ));
    }
    let one_init = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":one_init,"failure":{
                "phase":"initial","initial":initial(),
                "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
            }})
        ),
        ClaimError::Counts
    ));

    // Successor proves generated > initial, and Kept proves distinct >= 2
    let no_succ = json!({"provenance":"exact","totals":{
        "generated":2,"initial":2,"distinct":2,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":no_succ,"failure":successor()})
        ),
        ClaimError::Counts
    ));
    let one_distinct_succ = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":one_distinct_succ,"failure":{
                "phase":"successor","path":{"initial":init_at_0,"steps":[]},
                "successor":{"occurrence":occurrence(),"state":[17,19]},
                "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
            }})
        ),
        ClaimError::Counts
    ));

    // Post-error deadlock reporting applies only to Bfs and Continue
    let mut reported_next = next();
    reported_next["deadlock"] = json!("reported");
    for mode in [Dfid, Simulate, Generate] {
        let outcome = if mode == Dfid {
            ordered(reported_next.clone())
        } else {
            simulation(json!({"kind":"failure","failure":reported_next}))
        };
        assert!(matches!(reject(mode, outcome), ClaimError::WrongMode));
    }

    // Truncated future-version envelope reports Truncated, not Malformed
    assert!(matches!(
        ExitClaim::decode(br#"{"version":2,"future":[1,2"#, Bfs),
        Err(ClaimError::Truncated)
    ));

    // Continuation init witnesses must have non-decreasing Initial ordinals and Init > last Initial
    let init_at = |ord: u64| {
        json!({
            "phase":"initial",
            "initial":{"ordinal":ord,"state":[10,11]},
            "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
        })
    };
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":unavailable(),"witnesses":[
                {"ordinal":1,"failure":init_at(5)},
                {"ordinal":2,"failure":init_at(2)}
            ]})
        ),
        ClaimError::Continuation
    ));
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":unavailable(),"witnesses":[
                {"ordinal":1,"failure":init_at(5)},
                {"ordinal":2,"failure":{"phase":"init","ordinal":5,"fault":fault()}}
            ]})
        ),
        ClaimError::Continuation
    ));
}

#[test]
fn rejects_out_of_range_ordinals_step_overflows_init_expansions_and_simulation_underbounds() {
    let init_at_0 = json!({"ordinal":0,"state":[10,11]});
    let init_at_2 = json!({"ordinal":2,"state":[10,11]});

    // Out-of-range path.initial.ordinal and lasso.initial rejected under Exact and LevelStart
    let two_init_exact = json!({"provenance":"exact","totals":{
        "generated":5,"initial":2,"distinct":4,"diameter":3,"queue":0,"duration":0
    }});
    let two_init_level = json!({"provenance":"level_start","progress":{
        "generated":5,"initial":2,"distinct":4,"diameter":3,"queue":1,"duration":0
    }});
    let bad_path = json!({"initial":init_at_2,"steps":[]});
    for counts in [&two_init_exact, &two_init_level] {
        for failure in [
            json!({"phase":"next","path":bad_path,"occurrence":occurrence(),"fault":fault(),"deadlock":"not_reported"}),
            json!({"phase":"deadlock","path":bad_path}),
            json!({"phase":"successor","path":bad_path,"successor":{"occurrence":occurrence(),"state":[17,19]},
                "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}}),
        ] {
            assert!(matches!(
                reject(
                    Bfs,
                    json!({"kind":"ordered_failure","counts":counts,"failure":failure})
                ),
                ClaimError::Counts
            ));
        }
        let mut bad_lasso = lasso();
        bad_lasso["initial"] = json!(2);
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"lasso","counts":counts,"lasso":bad_lasso})
            ),
            ClaimError::Counts
        ));
    }

    // Init and search-ending Initial reject post-init generated states or diameter > 1
    let expanded = json!({"provenance":"exact","totals":{
        "generated":5,"initial":2,"distinct":4,"diameter":2,"queue":0,"duration":0
    }});
    let expanded_level = json!({"provenance":"level_start","progress":{
        "generated":5,"initial":2,"distinct":4,"diameter":2,"queue":1,"duration":0
    }});
    for counts in [&expanded, &expanded_level] {
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"ordered_failure","counts":counts,"failure":{"phase":"init","ordinal":0,"fault":fault()}})
            ),
            ClaimError::Counts
        ));
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"ordered_failure","counts":counts,"failure":{
                    "phase":"initial","initial":init_at_0,
                    "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
                }})
            ),
            ClaimError::Counts
        ));
    }
    // Fatal Initial tail in Continuation rejects post-init expansion, while non-fatal Initial allows it
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":expanded,"witnesses":[
                {"ordinal":0,"failure":{"phase":"initial","initial":init_at_0,
                    "failure":{"check":"view","fault":fault()}}}
            ]})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":expanded,"witnesses":[
            {"ordinal":0,"failure":{"phase":"initial","initial":init_at_0,
                "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}}}
        ]}),
    );

    // path.steps.len() bounded by generated - initial; Kept Successor requires diameter >= 2
    let two_step_path = json!({"initial":init_at_0,"steps":[
        {"occurrence":occurrence(),"state":[13,15]},
        {"occurrence":occurrence(),"state":[14,16]}
    ]});
    let one_succ_exact = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":2,"diameter":2,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":one_succ_exact,"failure":{
                "phase":"deadlock","path":two_step_path
            }})
        ),
        ClaimError::Counts
    ));
    let two_succ_exact = json!({"provenance":"exact","totals":{
        "generated":3,"initial":1,"distinct":3,"diameter":3,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":two_succ_exact,"failure":{
                "phase":"successor","path":two_step_path,
                "successor":{"occurrence":occurrence(),"state":[17,19]},
                "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}
            }})
        ),
        ClaimError::Counts
    ));
    let kept_diam_one = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":2,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":kept_diam_one,"failure":{
                "phase":"successor","path":{"initial":init_at_0,"steps":[]},
                "successor":{"occurrence":occurrence(),"state":[17,19]},
                "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
            }})
        ),
        ClaimError::Counts
    ));

    // Lasso with a real edge under Exact requires generated > initial
    let no_succ_exact = json!({"provenance":"exact","totals":{
        "generated":2,"initial":2,"distinct":2,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"lasso","counts":no_succ_exact,"lasso":lasso()})
        ),
        ClaimError::Counts
    ));

    // Simulation generated count must cover initial ordinal, path steps, successor, and real lasso edges
    for (completed, generated, end) in [
        (
            0,
            1,
            json!({"kind":"failure","failure":{"phase":"initial","initial":initial(),
                "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}}}),
        ),
        (
            1,
            2,
            json!({"kind":"failure","failure":{"phase":"deadlock","path":path()}}),
        ),
        (
            1,
            3,
            json!({"kind":"failure","failure":{"phase":"successor","path":path(),
                "successor":{"occurrence":occurrence(),"state":[17,19]},
                "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}}}),
        ),
        (1, 1, json!({"kind":"lasso","lasso":lasso()})),
    ] {
        assert!(matches!(
            reject(
                Simulate,
                json!({"kind":"simulation","seed":42,"requested":5,"completed":completed,"generated":generated,"end":end})
            ),
            ClaimError::Simulation
        ));
    }

    // Continuation rejects contradictory consecutive Initial witnesses on the same ordinal
    let init_inv = |state: [u64; 2], fate: &str, idx: u32| {
        json!({
            "phase":"initial",
            "initial":{"ordinal":0,"state":state},
            "failure":{"check":"invariant","which":{"index":idx,"name":"Safe"},"fate":fate,"predicate":{"decision":"violated"}}
        })
    };
    for second in [
        init_inv([99, 99], "kept", 3),
        init_inv([10, 11], "pruned", 3),
        init_inv([10, 11], "kept", 2),
    ] {
        assert!(matches!(
            reject(
                Continue,
                json!({"kind":"continuation","counts":unavailable(),"witnesses":[
                    {"ordinal":0,"failure":init_inv([10, 11], "kept", 2)},
                    {"ordinal":1,"failure":second}
                ]})
            ),
            ClaimError::Continuation
        ));
    }
    // Same initial ordinal with equal state, equal fate, and strictly increasing invariant index succeeds
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":exact(),"witnesses":[
            {"ordinal":0,"failure":init_inv([10, 11], "kept", 1)},
            {"ordinal":1,"failure":init_inv([10, 11], "kept", 2)}
        ]}),
    );
}

#[test]
fn enforces_step_order_path_depth_init_batch_mode_precedence_and_string_enum_labels() {
    let init_at_0 = json!({"ordinal":0,"state":[10,11]});
    let init_inv = |idx: u32, decision: Value| {
        json!({
            "phase":"initial",
            "initial":init_at_0,
            "failure":{"check":"invariant","which":{"index":idx,"name":"Safe"},"fate":"kept","predicate":decision}
        })
    };

    // Continuation rejects earlier InitStep checks (Constraint, View) on the same initial ordinal
    for backward in [
        json!({"phase":"initial","initial":init_at_0,
            "failure":{"check":"constraint","which":which(),"fault":fault()}}),
        json!({"phase":"initial","initial":init_at_0,
            "failure":{"check":"view","fault":fault()}}),
    ] {
        assert!(matches!(
            reject(
                Continue,
                json!({"kind":"continuation","counts":unavailable(),"witnesses":[
                    {"ordinal":0,"failure":init_inv(1, json!({"decision":"violated"}))},
                    {"ordinal":1,"failure":backward}
                ]})
            ),
            ClaimError::Continuation
        ));
    }
    // Forward InitStep (Invariant -> Property) and Invariant(1) -> Invariant(2, Raised) succeed
    let one_init_queued = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":1,"diameter":1,"queue":1,"duration":0
    }});
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":one_init_queued,"witnesses":[
            {"ordinal":0,"failure":init_inv(1, json!({"decision":"violated"}))},
            {"ordinal":1,"failure":{"phase":"initial","initial":init_at_0,
                "failure":{"check":"property","which":which(),"fate":"kept","predicate":{"decision":"violated"}}}}
        ]}),
    );
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":one_init_queued,"witnesses":[
            {"ordinal":0,"failure":init_inv(1, json!({"decision":"violated"}))},
            {"ordinal":1,"failure":init_inv(2, json!({"decision":"raised","fault":fault()}))}
        ]}),
    );

    // Multi-step Path requires distinct >= steps + 1 and diameter >= steps + 1,
    // and Exact Kept Successor requires distinct >= steps + 2 and diameter >= steps + 2
    let three_step_path = json!({"initial":init_at_0,"steps":[
        {"occurrence":occurrence(),"state":[11,12]},
        {"occurrence":occurrence(),"state":[13,14]},
        {"occurrence":occurrence(),"state":[15,16]}
    ]});
    let shallow_exact = json!({"provenance":"exact","totals":{
        "generated":10,"initial":1,"distinct":3,"diameter":3,"queue":0,"duration":0
    }});
    let shallow_level = json!({"provenance":"level_start","progress":{
        "generated":10,"initial":1,"distinct":3,"diameter":3,"queue":1,"duration":0
    }});
    for counts in [&shallow_exact, &shallow_level] {
        for failure in [
            json!({"phase":"deadlock","path":three_step_path}),
            json!({"phase":"next","path":three_step_path,"occurrence":occurrence(),"fault":fault(),"deadlock":"not_reported"}),
            json!({"phase":"successor","path":three_step_path,
                "successor":{"occurrence":occurrence(),"state":[17,18]},
                "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}}),
        ] {
            assert!(matches!(
                reject(
                    Bfs,
                    json!({"kind":"ordered_failure","counts":counts,"failure":failure})
                ),
                ClaimError::Counts
            ));
        }
    }
    let four_deep = json!({"provenance":"exact","totals":{
        "generated":10,"initial":1,"distinct":4,"diameter":4,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":four_deep,"failure":{
                "phase":"successor","path":three_step_path,
                "successor":{"occurrence":occurrence(),"state":[17,18]},
                "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
            }})
        ),
        ClaimError::Counts
    ));

    // LevelStart on Initial enforces proves_seen (distinct >= 1 for Kept / Atom)
    let zero_distinct_level = json!({"provenance":"level_start","progress":{
        "generated":1,"initial":1,"distinct":0,"diameter":1,"queue":0,"duration":0
    }});
    for failure in [
        init_inv(0, json!({"decision":"violated"})),
        json!({"phase":"initial","initial":init_at_0,
            "failure":{"check":"atom","which":which(),"fault":fault()}}),
    ] {
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"ordered_failure","counts":zero_distinct_level,"failure":failure})
            ),
            ClaimError::Counts
        ));
    }

    // OrderedFailure::Init enforces InitBatch (Whole => initial == 0; Streamed => initial == ordinal)
    // and Bfs/Continue require queue == distinct before doInit finishes
    let five_init_dfid = json!({"provenance":"exact","totals":{
        "generated":5,"initial":5,"distinct":3,"diameter":1,"queue":0,"duration":0
    }});
    let five_init_bfs = json!({"provenance":"exact","totals":{
        "generated":5,"initial":5,"distinct":3,"diameter":1,"queue":3,"duration":0
    }});
    let zero_init = json!({"provenance":"exact","totals":{
        "generated":0,"initial":0,"distinct":0,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Dfid,
            json!({"kind":"ordered_failure","counts":five_init_dfid,
                "failure":{"phase":"init","ordinal":5,"fault":fault()}})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Dfid,
        json!({"kind":"ordered_failure","counts":zero_init,
            "failure":{"phase":"init","ordinal":5,"fault":fault()}}),
    );
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":zero_init,
                "failure":{"phase":"init","ordinal":5,"fault":fault()}})
        ),
        ClaimError::Counts
    ));
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":five_init_bfs,
                "failure":{"phase":"init","ordinal":0,"fault":fault()}})
        ),
        ClaimError::Counts
    ));
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":five_init_dfid,
                "failure":{"phase":"init","ordinal":5,"fault":fault()}})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":five_init_bfs,
            "failure":{"phase":"init","ordinal":5,"fault":fault()}}),
    );
    // Init eval error rejects ordinal + 1; InitIncomplete requires ordinal + 1 under Streamed
    let incomplete_init_bfs = json!({"provenance":"exact","totals":{
        "generated":6,"initial":6,"distinct":5,"diameter":1,"queue":5,"duration":0
    }});
    let incomplete_init_dfid = json!({"provenance":"exact","totals":{
        "generated":6,"initial":6,"distinct":5,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":incomplete_init_bfs,
                "failure":{"phase":"init","ordinal":5,"fault":fault()}})
        ),
        ClaimError::Counts
    ));
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":incomplete_init_dfid,
                "failure":{"phase":"init_incomplete","ordinal":5}})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":incomplete_init_bfs,
            "failure":{"phase":"init_incomplete","ordinal":5}}),
    );
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":five_init_bfs,
                "failure":{"phase":"init_incomplete","ordinal":5}})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Dfid,
        json!({"kind":"ordered_failure","counts":incomplete_init_dfid,
            "failure":{"phase":"init_incomplete","ordinal":5}}),
    );
    assert!(matches!(
        reject(
            Dfid,
            json!({"kind":"ordered_failure","counts":zero_init,
                "failure":{"phase":"init_incomplete","ordinal":5}})
        ),
        ClaimError::Counts
    ));

    // distinct > initial requires diameter >= 2
    let extra_distinct_diam_one = json!({"provenance":"exact","totals":{
        "generated":3,"initial":1,"distinct":2,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"success","counts":extra_distinct_diam_one})
        ),
        ClaimError::Counts
    ));

    // decode reports WrongMode before validating the foreign mode's outcome
    let bad_sim = record(
        Simulate,
        json!({"kind":"simulation","seed":1,"requested":5,"completed":99,"generated":0,"end":{"kind":"completed"}}),
    );
    assert!(matches!(decode(Bfs, &bad_sim), Err(ClaimError::WrongMode)));

    // Simulation Stop rejects LevelStart counts
    for mode in [Simulate, Generate] {
        assert!(matches!(
            reject(
                mode,
                json!({"kind":"stop","reason":{"kind":"refusal","reason":"unsupported"},"counts":level()})
            ),
            ClaimError::Counts
        ));
    }

    // Nested enum fields reject numeric discriminants
    for outcome in [
        json!({"kind":"settled_startup","result":{"kind":"temporal_error","property":"Live","failure":0}}),
        json!({"kind":"stop","reason":{"kind":"capacity","limit":0},"counts":unavailable()}),
        ordered(json!({"phase":"init","ordinal":0,"fault":{"site":17,"raised":0}})),
    ] {
        assert!(
            matches!(reject(Bfs, outcome), ClaimError::Malformed(_)),
            "expected numeric enum discriminant to fail deserialization"
        );
    }
}

#[test]
fn unassigned_variables_composed_faults_and_site_less_encoding_roundtrip() {
    let init_at_0 = json!({"ordinal":0,"state":[10,11]});
    let step0_path = json!({"initial":init_at_0,"steps":[]});
    let succ_unassigned = json!({
        "phase":"successor_unassigned",
        "path":step0_path,
        "occurrence":occurrence()
    });
    let two_gen = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    let one_gen = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":two_gen,"failure":succ_unassigned}),
    );
    roundtrip(
        Dfid,
        json!({"kind":"ordered_failure","counts":two_gen,"failure":succ_unassigned}),
    );
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":one_gen,"failure":succ_unassigned})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Simulate,
        json!({"kind":"simulation","seed":1,"requested":5,"completed":0,"generated":1,
            "end":{"kind":"failure","failure":succ_unassigned}}),
    );
    assert!(matches!(
        reject(
            Simulate,
            json!({"kind":"simulation","seed":1,"requested":5,"completed":0,"generated":0,
                "end":{"kind":"failure","failure":succ_unassigned}})
        ),
        ClaimError::Simulation
    ));
    roundtrip(
        Simulate,
        json!({"kind":"simulation","seed":1,"requested":5,"completed":0,"generated":1,
            "end":{"kind":"failure","failure":{"phase":"init_incomplete","ordinal":0}}}),
    );
    assert!(matches!(
        reject(
            Simulate,
            json!({"kind":"simulation","seed":1,"requested":5,"completed":1,"generated":1,
                "end":{"kind":"failure","failure":{"phase":"init_incomplete","ordinal":0}}})
        ),
        ClaimError::Simulation
    ));

    // COMPOSED_SITE is valid on Fault with a known RaisedKind; NO_SITE is valid on Stop::Encoding
    let composed_next = json!({
        "phase":"next","path":step0_path,"occurrence":occurrence(),
        "fault":{"site":warpspec_abi::COMPOSED_SITE,"raised":"module"},
        "deadlock":"not_reported"
    });
    roundtrip(Bfs, ordered(composed_next));
    let composed_unknown = json!({
        "phase":"next","path":step0_path,"occurrence":occurrence(),
        "fault":{"site":warpspec_abi::COMPOSED_SITE,"raised":"unknown"},
        "deadlock":"not_reported"
    });
    assert!(matches!(
        reject(Bfs, ordered(composed_unknown)),
        ClaimError::Evidence
    ));
    roundtrip(
        Bfs,
        json!({"kind":"stop","reason":{"kind":"encoding","site":warpspec_abi::NO_SITE},"counts":unavailable()}),
    );
    for bad_encoding_site in [
        warpspec_abi::COMPOSED_SITE,
        warpspec_abi::INCOMPLETE_SITE,
        warpspec_abi::GENERATED_SITE,
    ] {
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"stop","reason":{"kind":"encoding","site":bad_encoding_site},"counts":unavailable()})
            ),
            ClaimError::Evidence
        ));
    }
}

#[test]
fn continuation_enforces_post_init_successor_and_deadlock_consistency() {
    let p = path();
    let occ = occurrence();
    let other_occ = json!({"slot":8,"cursor":[],"copy":0});
    let succ_inv = |index: u32, fate: &str, state: Value| {
        json!({
            "phase":"successor","path":p,
            "successor":{"occurrence":occ,"state":state},
            "failure":{"check":"invariant","which":{"index":index,"name":"Inv"},"fate":fate,
                "predicate":{"decision":"violated"}}
        })
    };
    let succ_act = |index: u32, fate: &str, state: Value, decision: Value| {
        json!({
            "phase":"successor","path":p,
            "successor":{"occurrence":occ,"state":state},
            "failure":{"check":"action_property","which":{"index":index,"name":"Act"},"fate":fate,
                "predicate":decision}
        })
    };

    // Valid: Invariant followed by ActionProperty on the same (path, occurrence) with matching state and fate
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":exact(),"witnesses":[
            {"ordinal":0,"failure":succ_inv(0, "kept", json!([17,19]))},
            {"ordinal":1,"failure":succ_act(0, "kept", json!([17,19]), json!({"decision":"violated"}))}
        ]}),
    );
    // Valid: Successor followed by Next(not_reported) on a different occurrence of the same path
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":exact(),"witnesses":[
            {"ordinal":0,"failure":succ_inv(0, "kept", json!([17,19]))},
            {"ordinal":1,"failure":{"phase":"next","path":p,"occurrence":other_occ,"fault":fault(),"deadlock":"not_reported"}}
        ]}),
    );

    // Rejected: duplicate Invariant, duplicate ActionProperty, backward SuccStep, mismatched state/fate,
    // same-occurrence SuccessorUnassigned/Next, and same-path Deadlock or Next(reported)
    for (first, second) in [
        (
            succ_inv(0, "kept", json!([17, 19])),
            succ_inv(1, "kept", json!([17, 19])),
        ),
        (
            succ_act(0, "kept", json!([17, 19]), json!({"decision": "violated"})),
            succ_act(1, "kept", json!([17, 19]), json!({"decision": "violated"})),
        ),
        (
            succ_act(0, "kept", json!([17, 19]), json!({"decision": "violated"})),
            succ_inv(0, "kept", json!([17, 19])),
        ),
        (
            succ_inv(0, "kept", json!([17, 19])),
            json!({"phase":"successor","path":p,"successor":{"occurrence":occ,"state":[17,19]},
                "failure":{"check":"view","fault":fault()}}),
        ),
        (
            succ_inv(0, "kept", json!([17, 19])),
            succ_act(0, "kept", json!([21, 22]), json!({"decision": "violated"})),
        ),
        (
            succ_inv(0, "kept", json!([17, 19])),
            succ_act(
                0,
                "pruned",
                json!([17, 19]),
                json!({"decision": "violated"}),
            ),
        ),
        (
            succ_inv(0, "kept", json!([17, 19])),
            json!({"phase":"successor_unassigned","path":p,"occurrence":occ}),
        ),
        (
            succ_inv(0, "kept", json!([17, 19])),
            json!({"phase":"next","path":p,"occurrence":occ,"fault":fault(),"deadlock":"not_reported"}),
        ),
        (
            succ_inv(0, "kept", json!([17, 19])),
            json!({"phase":"deadlock","path":p}),
        ),
        (
            succ_inv(0, "kept", json!([17, 19])),
            json!({"phase":"next","path":p,"occurrence":other_occ,"fault":fault(),"deadlock":"reported"}),
        ),
    ] {
        assert!(
            matches!(
                reject(
                    Continue,
                    json!({"kind":"continuation","counts":exact(),"witnesses":[
                        {"ordinal":0,"failure":first},
                        {"ordinal":1,"failure":second}
                    ]})
                ),
                ClaimError::Continuation
            ),
            "expected post-init continuation contradiction to be rejected"
        );
    }

    // InitIncomplete in Continuation must advance ordinal past prior Initial witnesses
    let init_at_0 = json!({"ordinal":0,"state":[10,11]});
    let init_inv = json!({"phase":"initial","initial":init_at_0,
        "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}});
    let two_init = json!({"provenance":"exact","totals":{
        "generated":2,"initial":2,"distinct":1,"diameter":1,"queue":1,"duration":0
    }});
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":two_init,"witnesses":[
            {"ordinal":0,"failure":init_inv},
            {"ordinal":1,"failure":{"phase":"init_incomplete","ordinal":1}}
        ]}),
    );
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":two_init,"witnesses":[
                {"ordinal":0,"failure":init_inv},
                {"ordinal":1,"failure":{"phase":"init_incomplete","ordinal":0}}
            ]})
        ),
        ClaimError::Continuation
    ));
}

#[test]
fn exact_counts_and_simulation_wrong_mode_enforce_tight_bounds() {
    let init_at_0 = json!({"ordinal":0,"state":[10,11]});
    let step0_path = json!({"initial":init_at_0,"steps":[]});

    // TemporalNext with Edge::Real requires generated - initial > steps
    let one_state = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    let two_gen = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    let real_temporal = json!({"phase":"temporal_next","path":step0_path,
        "edge":{"kind":"real","occurrence":occurrence()},"atom":which(),"fault":fault()});
    let stutter_temporal = json!({"phase":"temporal_next","path":step0_path,
        "edge":{"kind":"stutter"},"atom":which(),"fault":fault()});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":one_state,"failure":real_temporal})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":two_gen,"failure":real_temporal}),
    );
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":one_state,"failure":stutter_temporal}),
    );

    // Post-init Exact queue cannot include the dequeued path states (distinct - (steps + 1))
    let queued_sole = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":1,"diameter":1,"queue":1,"duration":0
    }});
    for failure in [
        json!({"phase":"deadlock","path":step0_path}),
        json!({"phase":"next","path":step0_path,"occurrence":occurrence(),"fault":fault(),"deadlock":"not_reported"}),
        json!({"phase":"successor_unassigned","path":step0_path,"occurrence":occurrence()}),
        real_temporal.clone(),
        json!({"phase":"successor","path":step0_path,"successor":{"occurrence":occurrence(),"state":[12,13]},
            "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}}),
    ] {
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"ordered_failure","counts":queued_sole,"failure":failure})
            ),
            ClaimError::Counts
        ));
    }

    // Dfid rejects any non-zero BFS queue
    let dfid_queued = json!({"provenance":"exact","totals":{
        "generated":5,"initial":2,"distinct":3,"diameter":2,"queue":1,"duration":0
    }});
    assert!(matches!(
        reject(
            Dfid,
            json!({"kind":"ordered_failure","counts":dfid_queued,"failure":{"phase":"deadlock","path":step0_path}})
        ),
        ClaimError::Counts
    ));

    // Search-ending Initial under Exact:
    // - Streamed non-raising Violated stops immediately: initial == ordinal + 1, queue == distinct,
    //   and distinct <= ordinal (pruned) or ordinal + 1 (kept)
    // - Dfid (Whole) computes Init whole first with no Pass 2: initial >= ordinal + 1, queue == 0,
    //   and distinct <= ordinal (uninserted) or ordinal + 1 (inserted)
    // - Streamed raising Initial checks (including InitialCheck::Atom) trigger TLC Pass 2,
    //   which keeps Pass 1's FPSet and can enumerate and enqueue later initial states up to initial
    let one_init_zero_distinct = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":0,"diameter":1,"queue":0,"duration":0
    }});
    let one_init_one_distinct_queued = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":1,"diameter":1,"queue":1,"duration":0
    }});
    let one_init_one_distinct_empty_q = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    let five_init_one_distinct_queued = json!({"provenance":"exact","totals":{
        "generated":5,"initial":5,"distinct":1,"diameter":1,"queue":1,"duration":0
    }});
    let five_init_zero_distinct = json!({"provenance":"exact","totals":{
        "generated":5,"initial":5,"distinct":0,"diameter":1,"queue":0,"duration":0
    }});
    let five_init_one_distinct_dfid = json!({"provenance":"exact","totals":{
        "generated":5,"initial":5,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    let five_init_two_distinct_dfid = json!({"provenance":"exact","totals":{
        "generated":5,"initial":5,"distinct":2,"diameter":1,"queue":0,"duration":0
    }});
    let init_pruned_violated = json!({
        "phase":"initial","initial":init_at_0,
        "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}
    });
    let init_kept_violated = json!({
        "phase":"initial","initial":init_at_0,
        "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
    });
    let init_prop_violated = json!({
        "phase":"initial","initial":init_at_0,
        "failure":{"check":"property","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
    });
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":one_init_zero_distinct,"failure":init_pruned_violated}),
    );
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":one_init_one_distinct_queued,"failure":init_kept_violated}),
    );
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":one_init_one_distinct_queued,"failure":init_prop_violated}),
    );
    // Streamed non-raising Violated rejects initial > ordinal + 1, distinct > ordinal when pruned,
    // and queue != distinct
    for (counts, failure) in [
        (&one_init_one_distinct_queued, &init_pruned_violated),
        (&five_init_zero_distinct, &init_pruned_violated),
        (&five_init_one_distinct_queued, &init_kept_violated),
        (&five_init_one_distinct_queued, &init_prop_violated),
        (&one_init_one_distinct_empty_q, &init_kept_violated),
    ] {
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"ordered_failure","counts":counts,"failure":failure})
            ),
            ClaimError::Counts
        ));
    }
    // Dfid (Whole, no Pass 2) allows initial > ordinal + 1 with queue == 0, bounding distinct by
    // ordinal (uninserted) or ordinal + 1 (kept)
    for uninserted in [
        json!({"phase":"initial","initial":init_at_0,"failure":{"check":"view","fault":fault()}}),
        json!({"phase":"initial","initial":init_at_0,"failure":{"check":"constraint","which":which(),"fault":fault()}}),
        init_pruned_violated.clone(),
    ] {
        assert!(matches!(
            reject(
                Dfid,
                json!({"kind":"ordered_failure","counts":five_init_one_distinct_dfid,"failure":uninserted})
            ),
            ClaimError::Counts
        ));
        roundtrip(
            Dfid,
            json!({"kind":"ordered_failure","counts":five_init_zero_distinct,"failure":uninserted}),
        );
    }
    assert!(matches!(
        reject(
            Dfid,
            json!({"kind":"ordered_failure","counts":five_init_two_distinct_dfid,"failure":init_kept_violated})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Dfid,
        json!({"kind":"ordered_failure","counts":five_init_one_distinct_dfid,"failure":init_kept_violated}),
    );
    // InitialCheck::Atom in Bfs triggers TLC Pass 2 over Init, keeping Pass 1's FPSet and
    // enumerating/enqueueing remaining initial states (e.g. 3/3/3/3/1 on ordinal 0)
    let init_atom = json!({
        "phase":"initial","initial":init_at_0,
        "failure":{"check":"atom","which":which(),"fault":fault()}
    });
    let pass2_atom_counts = json!({"provenance":"exact","totals":{
        "generated":3,"initial":3,"distinct":3,"diameter":1,"queue":3,"duration":0
    }});
    let pass2_atom_empty_q = json!({"provenance":"exact","totals":{
        "generated":3,"initial":3,"distinct":3,"diameter":1,"queue":0,"duration":0
    }});
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":pass2_atom_counts,"failure":init_atom}),
    );
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":pass2_atom_empty_q,"failure":init_atom})
        ),
        ClaimError::Counts
    ));

    // Simulation reports WrongMode before Simulation count errors
    for illegal_failure in [
        real_temporal,
        json!({"phase":"initial","initial":init_at_0,"failure":{"check":"atom","which":which(),"fault":fault()}}),
        json!({"phase":"initial","initial":init_at_0,"failure":{"check":"property","which":which(),"fate":"kept","predicate":{"decision":"violated"}}}),
        json!({"phase":"successor","path":step0_path,"successor":{"occurrence":occurrence(),"state":[12,13]},
            "failure":{"check":"view","fault":fault()}}),
        json!({"phase":"next","path":step0_path,"occurrence":occurrence(),"fault":fault(),"deadlock":"reported"}),
    ] {
        assert!(matches!(
            reject(
                Simulate,
                json!({"kind":"simulation","seed":1,"requested":5,"completed":4,"generated":0,
                    "end":{"kind":"failure","failure":illegal_failure}})
            ),
            ClaimError::WrongMode
        ));
    }
}

#[test]
fn fault_enforces_phase_compatible_sites_and_rejects_encoding_sentinels() {
    let init_at_0 = json!({"ordinal":0,"state":[10,11]});
    let step0_path = json!({"initial":init_at_0,"steps":[]});
    let init_failure = |f: Value| json!({"phase":"init","ordinal":0,"fault":f});
    let initial_failure = |f: Value| {
        json!({
            "phase":"initial","initial":init_at_0,
            "failure":{"check":"constraint","which":which(),"fault":f}
        })
    };
    let next_failure = |f: Value| {
        json!({
            "phase":"next","path":step0_path,"occurrence":occurrence(),
            "fault":f,"deadlock":"not_reported"
        })
    };
    let succ_state_failure = |f: Value| {
        json!({
            "phase":"successor","path":step0_path,
            "successor":{"occurrence":occurrence(),"state":[12,13]},
            "failure":{"check":"constraint","which":which(),"fault":f}
        })
    };
    let succ_action_failure = |f: Value| {
        json!({
            "phase":"successor","path":step0_path,
            "successor":{"occurrence":occurrence(),"state":[12,13]},
            "failure":{"check":"action_constraint","which":which(),"fault":f}
        })
    };
    let temporal_failure = |f: Value| {
        json!({
            "phase":"temporal_next","path":step0_path,
            "edge":{"kind":"stutter"},"atom":which(),"fault":f
        })
    };

    // EvalError (0) and 1-based table sites are valid on every evaluation phase
    for universal_site in [0u64, 1] {
        let f = json!({"site":universal_site,"raised":"module"});
        for failure in [
            init_failure(f.clone()),
            initial_failure(f.clone()),
            next_failure(f.clone()),
            succ_state_failure(f.clone()),
            succ_action_failure(f.clone()),
            temporal_failure(f),
        ] {
            roundtrip(Bfs, ordered(failure));
        }
        assert!(matches!(
            reject(
                Bfs,
                ordered(init_failure(
                    json!({"site":universal_site,"raised":"unknown"})
                ))
            ),
            ClaimError::Evidence
        ));
    }

    // GENERATED_SITE is valid only on post-generation successor checks, never on Init, Initial,
    // pre-successor Next, or TemporalNext
    let gen_fault = json!({"site":warpspec_abi::GENERATED_SITE,"raised":"module"});
    roundtrip(Bfs, ordered(succ_state_failure(gen_fault.clone())));
    roundtrip(Bfs, ordered(succ_action_failure(gen_fault.clone())));
    for bad_phase in [
        init_failure(gen_fault.clone()),
        initial_failure(gen_fault.clone()),
        next_failure(gen_fault.clone()),
        temporal_failure(gen_fault),
    ] {
        assert!(matches!(
            reject(Bfs, ordered(bad_phase)),
            ClaimError::Evidence
        ));
    }

    // COMPOSED_SITE is valid on action-level phases (Next, ActionConstraint, ActionProperty,
    // TemporalNext), never on state-only phases (Init, Initial, successor Constraint/View/Invariant)
    let composed_fault = json!({"site":warpspec_abi::COMPOSED_SITE,"raised":"module"});
    roundtrip(Bfs, ordered(next_failure(composed_fault.clone())));
    roundtrip(Bfs, ordered(succ_action_failure(composed_fault.clone())));
    roundtrip(Bfs, ordered(temporal_failure(composed_fault.clone())));
    for bad_phase in [
        init_failure(composed_fault.clone()),
        initial_failure(composed_fault.clone()),
        succ_state_failure(composed_fault),
    ] {
        assert!(matches!(
            reject(Bfs, ordered(bad_phase)),
            ClaimError::Evidence
        ));
    }

    for invalid_fault_site in [
        warpspec_abi::INCOMPLETE_SITE,
        warpspec_abi::FORK_SITE,
        warpspec_abi::TRUNCATED_SITE,
        warpspec_abi::NO_SITE,
    ] {
        assert!(matches!(
            reject(
                Bfs,
                ordered(init_failure(
                    json!({"site":invalid_fault_site,"raised":"module"})
                ))
            ),
            ClaimError::Evidence
        ));
    }
}

#[test]
fn level_start_initial_and_queue_bounds_and_prefix_deadlock_contradictions() {
    let init_at_0 = json!({"ordinal":0,"state":[10,11]});
    let init_at_2 = json!({"ordinal":2,"state":[10,11]});
    let kept_init = |init: Value| {
        json!({
            "phase":"initial","initial":init,
            "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
        })
    };

    // LevelStart on Initial admits pre-Init 0/0/0/0/1 and batch-Init N > ordinal + 1
    let pre_init_level = json!({"provenance":"level_start","progress":{
        "generated":0,"initial":0,"distinct":0,"diameter":1,"queue":0,"duration":0
    }});
    let batch_init_level = json!({"provenance":"level_start","progress":{
        "generated":5,"initial":5,"distinct":5,"diameter":1,"queue":5,"duration":0
    }});
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":pre_init_level,"failure":kept_init(init_at_0.clone())}),
    );
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":batch_init_level,"failure":kept_init(init_at_0.clone())}),
    );
    roundtrip(
        Dfid,
        json!({"kind":"ordered_failure","counts":pre_init_level,"failure":kept_init(init_at_0.clone())}),
    );

    // LevelStart on Initial rejects ordinal >= initial in a recorded batch, zero distinct when
    // kept in a recorded batch, and post-init generated > initial on search-ending Initial
    let small_batch = json!({"provenance":"level_start","progress":{
        "generated":1,"initial":1,"distinct":1,"diameter":1,"queue":1,"duration":0
    }});
    let empty_distinct_batch = json!({"provenance":"level_start","progress":{
        "generated":5,"initial":5,"distinct":0,"diameter":1,"queue":0,"duration":0
    }});
    let post_init_level = json!({"provenance":"level_start","progress":{
        "generated":6,"initial":5,"distinct":5,"diameter":2,"queue":1,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":small_batch,"failure":kept_init(init_at_2)})
        ),
        ClaimError::Counts
    ));
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":empty_distinct_batch,"failure":kept_init(init_at_0.clone())})
        ),
        ClaimError::Counts
    ));
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":post_init_level,"failure":kept_init(init_at_0.clone())})
        ),
        ClaimError::Counts
    ));

    // Continuation rejects Deadlock or Next(reported) on a proper prefix of a reached path
    let prefix_path = json!({"initial":initial(),"steps":[]});
    let other_occ = json!({"slot":9,"cursor":[],"copy":0});
    for tail_failure in [
        json!({"phase":"deadlock","path":prefix_path}),
        json!({"phase":"next","path":prefix_path,"occurrence":other_occ,"fault":fault(),"deadlock":"reported"}),
    ] {
        assert!(matches!(
            reject(
                Continue,
                json!({"kind":"continuation","counts":exact(),"witnesses":[
                    {"ordinal":0,"failure":successor()},
                    {"ordinal":1,"failure":tail_failure}
                ]})
            ),
            ClaimError::Continuation
        ));
    }

    // LevelStart on post-init failures requires 1 <= queue <= distinct - steps in Bfs/Continue
    let zero_queue_level = json!({"provenance":"level_start","progress":{
        "generated":6,"initial":2,"distinct":4,"diameter":2,"queue":0,"duration":0
    }});
    let overfull_queue_level = json!({"provenance":"level_start","progress":{
        "generated":6,"initial":2,"distinct":4,"diameter":2,"queue":4,"duration":0
    }});
    let valid_post_level = json!({"provenance":"level_start","progress":{
        "generated":6,"initial":2,"distinct":4,"diameter":2,"queue":3,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":zero_queue_level,"failure":{"phase":"deadlock","path":path()}})
        ),
        ClaimError::Counts
    ));
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":overfull_queue_level,"failure":{"phase":"deadlock","path":path()}})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":valid_post_level,"failure":{"phase":"deadlock","path":path()}}),
    );
    // Dfid still requires queue == 0 under LevelStart
    roundtrip(
        Dfid,
        json!({"kind":"ordered_failure","counts":zero_queue_level,"failure":{"phase":"deadlock","path":path()}}),
    );

    // Search-ending Kept Successor under Exact cannot include the un-enqueued failing state in queue
    let step0_path = json!({"initial":init_at_0,"steps":[]});
    let kept_succ = json!({
        "phase":"successor","path":step0_path,
        "successor":{"occurrence":occurrence(),"state":[12,13]},
        "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
    });
    let queued_failing_succ = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":2,"diameter":2,"queue":1,"duration":0
    }});
    let unqueued_failing_succ = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":2,"diameter":2,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":queued_failing_succ,"failure":kept_succ})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Bfs,
        json!({"kind":"ordered_failure","counts":unqueued_failing_succ,"failure":kept_succ}),
    );

    // LevelStart on search-ending Initial in Bfs rejects queue != distinct
    let unqueued_batch_level = json!({"provenance":"level_start","progress":{
        "generated":5,"initial":5,"distinct":5,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Bfs,
            json!({"kind":"ordered_failure","counts":unqueued_batch_level,"failure":kept_init(init_at_0.clone())})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Dfid,
        json!({"kind":"ordered_failure","counts":unqueued_batch_level,"failure":kept_init(init_at_0.clone())}),
    );
}

#[test]
fn continuation_tracks_initial_identity_pruned_paths_and_simulation_init_zero_generated() {
    let init0_a = json!({"ordinal":0,"state":[10,11]});
    let init0_b = json!({"ordinal":0,"state":[99,99]});
    let step_a = json!({"occurrence":occurrence(),"state":[13,15]});
    let step_b = json!({"occurrence":{"slot":8,"cursor":[],"copy":0},"state":[17,19]});

    // Expanding a pruned initial state is rejected
    let pruned_init = json!({
        "phase":"initial","initial":init0_a,
        "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}
    });
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":exact(),"witnesses":[
                {"ordinal":0,"failure":pruned_init},
                {"ordinal":1,"failure":{"phase":"deadlock","path":{"initial":init0_a,"steps":[]}}}
            ]})
        ),
        ClaimError::Continuation
    ));

    // Expanding a pruned successor (as path or as a proper prefix) is rejected
    let pruned_succ = json!({
        "phase":"successor",
        "path":{"initial":init0_a,"steps":[]},
        "successor":step_a,
        "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}
    });
    for later_path in [
        json!({"initial":init0_a,"steps":[step_a]}),
        json!({"initial":init0_a,"steps":[step_a, step_b]}),
    ] {
        assert!(matches!(
            reject(
                Continue,
                json!({"kind":"continuation","counts":exact(),"witnesses":[
                    {"ordinal":0,"failure":pruned_succ},
                    {"ordinal":1,"failure":{"phase":"deadlock","path":later_path}}
                ]})
            ),
            ClaimError::Continuation
        ));
    }

    // ActionProperty on the same pruned (path, successor) is still allowed
    let pruned_succ_act = json!({
        "phase":"successor",
        "path":{"initial":init0_a,"steps":[]},
        "successor":step_a,
        "failure":{"check":"action_property","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}
    });
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":exact(),"witnesses":[
            {"ordinal":0,"failure":pruned_succ},
            {"ordinal":1,"failure":pruned_succ_act}
        ]}),
    );

    // Conflicting initial.state for the same ordinal cannot bypass deadlock or cross-phase identity
    let succ_from_0a = json!({
        "phase":"successor",
        "path":{"initial":init0_a,"steps":[]},
        "successor":step_a,
        "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
    });
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":exact(),"witnesses":[
                {"ordinal":0,"failure":succ_from_0a},
                {"ordinal":1,"failure":{"phase":"deadlock","path":{"initial":init0_b,"steps":[]}}}
            ]})
        ),
        ClaimError::Continuation
    ));
    let kept_init_0a = json!({
        "phase":"initial","initial":init0_a,
        "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}
    });
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":exact(),"witnesses":[
                {"ordinal":0,"failure":kept_init_0a},
                {"ordinal":1,"failure":{"phase":"deadlock","path":{"initial":init0_b,"steps":[]}}}
            ]})
        ),
        ClaimError::Continuation
    ));

    // Pruned sole initial state in completed Continuation cannot claim distinct == initial
    let one_init_one_distinct = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    let one_init_zero_distinct = json!({"provenance":"exact","totals":{
        "generated":1,"initial":1,"distinct":0,"diameter":1,"queue":0,"duration":0
    }});
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":one_init_one_distinct,"witnesses":[
                {"ordinal":0,"failure":pruned_init}
            ]})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":one_init_zero_distinct,"witnesses":[
            {"ordinal":0,"failure":pruned_init}
        ]}),
    );

    // Simulation with OrderedFailure::Init requires generated == 0 (InitBatch::Whole)
    let sim_init_failure =
        json!({"kind":"failure","failure":{"phase":"init","ordinal":0,"fault":fault()}});
    roundtrip(
        Simulate,
        json!({"kind":"simulation","seed":1,"requested":5,"completed":0,"generated":0,"end":sim_init_failure}),
    );
    assert!(matches!(
        reject(
            Simulate,
            json!({"kind":"simulation","seed":1,"requested":5,"completed":0,"generated":7,"end":sim_init_failure})
        ),
        ClaimError::Simulation
    ));
}

#[test]
fn enforces_sim_unassigned_seen_expansion_uninserted_counts_and_transition_identity() {
    let init0 = json!({"ordinal":0,"state":[0]});
    let occ0 = json!({"slot":0,"cursor":[],"copy":0});
    let occ1 = json!({"slot":1,"cursor":[],"copy":0});
    let step_a = json!({"occurrence":occ0,"state":[1]});
    let step_a_conflict = json!({"occurrence":occ0,"state":[99]});
    let step_b = json!({"occurrence":occ1,"state":[2]});

    // Simulation checks allAssigned() before incrementing numOfGenStates:
    // ordinal=0, steps=0 -> generated=1; ordinal=0, steps=1 -> generated=2
    let sim_unassigned_d1 = json!({"kind":"failure","failure":{
        "phase":"successor_unassigned",
        "path":{"initial":init0,"steps":[]},
        "occurrence":occ0
    }});
    roundtrip(
        Simulate,
        json!({"kind":"simulation","seed":1,"requested":1,"completed":0,"generated":1,"end":sim_unassigned_d1}),
    );
    assert!(matches!(
        reject(
            Simulate,
            json!({"kind":"simulation","seed":1,"requested":1,"completed":0,"generated":0,"end":sim_unassigned_d1})
        ),
        ClaimError::Simulation
    ));
    let sim_unassigned_d2 = json!({"kind":"failure","failure":{
        "phase":"successor_unassigned",
        "path":{"initial":init0,"steps":[step_a]},
        "occurrence":occ0
    }});
    roundtrip(
        Simulate,
        json!({"kind":"simulation","seed":1,"requested":1,"completed":0,"generated":2,"end":sim_unassigned_d2}),
    );
    assert!(matches!(
        reject(
            Simulate,
            json!({"kind":"simulation","seed":1,"requested":1,"completed":0,"generated":1,"end":sim_unassigned_d2})
        ),
        ClaimError::Simulation
    ));

    // Exact BFS/Continue rejects distinct == generated on SuccessorUnassigned and non-Kept Successor
    let two_of_two = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":2,"diameter":2,"queue":0,"duration":0
    }});
    let one_of_two = json!({"provenance":"exact","totals":{
        "generated":2,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    for failure in [
        json!({"phase":"successor_unassigned","path":{"initial":init0,"steps":[]},"occurrence":occ0}),
        json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
            "failure":{"check":"constraint","which":which(),"fault":fault()}}),
        json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
            "failure":{"check":"action_constraint","which":which(),"fault":fault()}}),
        json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
            "failure":{"check":"view","fault":fault()}}),
        json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
            "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}}),
        json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
            "failure":{"check":"action_property","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}}),
        json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
            "failure":{"check":"action_property","which":which(),"fate":"seen","predicate":{"decision":"violated"}}}),
    ] {
        assert!(matches!(
            reject(
                Bfs,
                json!({"kind":"ordered_failure","counts":two_of_two,"failure":failure})
            ),
            ClaimError::Counts
        ));
        roundtrip(
            Bfs,
            json!({"kind":"ordered_failure","counts":one_of_two,"failure":failure}),
        );
    }

    // Continuation subtracts distinct uninserted successors without double-counting two checks
    // on the same pruned successor
    let pruned_inv_a = json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
        "failure":{"check":"invariant","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}});
    let pruned_act_a = json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
        "failure":{"check":"action_property","which":which(),"fate":"pruned","predicate":{"decision":"violated"}}});
    let seen_act_b = json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_b,
        "failure":{"check":"action_property","which":which(),"fate":"seen","predicate":{"decision":"violated"}}});
    let two_of_three = json!({"provenance":"exact","totals":{
        "generated":3,"initial":1,"distinct":2,"diameter":2,"queue":0,"duration":0
    }});
    let one_of_three = json!({"provenance":"exact","totals":{
        "generated":3,"initial":1,"distinct":1,"diameter":1,"queue":0,"duration":0
    }});
    // Same pruned successor checked twice = 1 uninserted successor -> 2 distinct of 3 generated ok
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":two_of_three,"witnesses":[
            {"ordinal":0,"failure":pruned_inv_a},
            {"ordinal":1,"failure":pruned_act_a}
        ]}),
    );
    // Two distinct uninserted successors (occ0 pruned, occ1 seen) -> 2 distinct of 3 generated rejected
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":two_of_three,"witnesses":[
                {"ordinal":0,"failure":pruned_inv_a},
                {"ordinal":1,"failure":seen_act_b}
            ]})
        ),
        ClaimError::Counts
    ));
    roundtrip(
        Continue,
        json!({"kind":"continuation","counts":one_of_three,"witnesses":[
            {"ordinal":0,"failure":pruned_inv_a},
            {"ordinal":1,"failure":seen_act_b}
        ]}),
    );

    // Expanding a Fate::Seen successor path is rejected in either witness order
    let seen_act_a = json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
        "failure":{"check":"action_property","which":which(),"fate":"seen","predicate":{"decision":"violated"}}});
    let deadlock_after_a = json!({"phase":"deadlock","path":{"initial":init0,"steps":[step_a]}});
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":unavailable(),"witnesses":[
                {"ordinal":0,"failure":seen_act_a},
                {"ordinal":1,"failure":deadlock_after_a}
            ]})
        ),
        ClaimError::Continuation
    ));
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":unavailable(),"witnesses":[
                {"ordinal":0,"failure":deadlock_after_a},
                {"ordinal":1,"failure":seen_act_a}
            ]})
        ),
        ClaimError::Continuation
    ));

    // (prefix, occurrence) -> state is unified across path.steps, Successor, Next, and SuccessorUnassigned
    let kept_inv_a = json!({"phase":"successor","path":{"initial":init0,"steps":[]},"successor":step_a,
        "failure":{"check":"invariant","which":which(),"fate":"kept","predicate":{"decision":"violated"}}});
    let deadlock_after_conflict =
        json!({"phase":"deadlock","path":{"initial":init0,"steps":[step_a_conflict]}});
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":unavailable(),"witnesses":[
                {"ordinal":0,"failure":kept_inv_a},
                {"ordinal":1,"failure":deadlock_after_conflict}
            ]})
        ),
        ClaimError::Continuation
    ));
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":unavailable(),"witnesses":[
                {"ordinal":0,"failure":deadlock_after_a},
                {"ordinal":1,"failure":{"phase":"next","path":{"initial":init0,"steps":[]},
                    "occurrence":occ0,"fault":fault(),"deadlock":"not_reported"}}
            ]})
        ),
        ClaimError::Continuation
    ));
    assert!(matches!(
        reject(
            Continue,
            json!({"kind":"continuation","counts":unavailable(),"witnesses":[
                {"ordinal":0,"failure":deadlock_after_a},
                {"ordinal":1,"failure":{"phase":"successor_unassigned","path":{"initial":init0,"steps":[]},
                    "occurrence":occ0}}
            ]})
        ),
        ClaimError::Continuation
    ));
}
