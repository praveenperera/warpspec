//! Searches shared among workers end as one worker's do, with TLC's verdict, counts and
//! counterexample (TLC's output, tla2tools.jar)

use warpspec_abi::wire::claim::Dispatch;
use warpspec_interp::{Limits, Options, Report, Verdict, check};

/// `Toil`, which holds everywhere and filters `2^load` sets by `var` for each parent, so that no
/// worker finishes a level before another wakes
fn toil(load: u32, var: &str) -> String {
    format!(r"Toil == Cardinality({{S \in SUBSET (1..{load}) : Cardinality(S) + {var} >= 0}}) > 0")
}

fn search(name: &str, body: &str, cfg: &str, workers: u32) -> Report {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_parallel_{name}_{workers}_{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a spec directory");
    let (spec, config) = (
        dir.join(format!("{name}.tla")),
        dir.join(format!("{name}.cfg")),
    );
    std::fs::write(&spec, format!("---- MODULE {name} ----\n{body}\n====\n")).expect("a spec");
    std::fs::write(&config, cfg).expect("a cfg");
    let options = Options {
        workers,
        no_deadlock: true,
        ..Options::default()
    };
    let report = check(&spec, &config, &options, Limits::default());
    std::fs::remove_dir_all(&dir).expect("remove the spec directory");
    report.unwrap_or_else(|stop| panic!("{name} on {workers}: {stop:?}"))
}

/// Generated, distinct and depth, as TLC's closing totals give them
fn counts(r: &Report) -> (u64, u64, u64) {
    (r.stats.generated, r.stats.distinct, r.stats.depth)
}

/// A function over `Int` cannot cross threads, which must not keep a search that never reads
/// it on one worker
#[test]
fn a_definition_the_search_never_reads_leaves_it_to_every_worker() {
    let spec = |wide: u32, inv: &str| {
        format!(
            r"EXTENDS Integers, FiniteSets
VARIABLES a, b
{toil}
Unread == [n \in Int |-> n + 1]
Init == a \in 0..{last} /\ b = 0
Next == Toil /\ b < 3 /\ b' = b + 1 /\ a' = (a + 1) % {wide}
Inv == {inv}",
            last = wide - 1,
            toil = toil(7, "a")
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for workers in [1, 4] {
        let holds = search("Unread", &spec(4000, r"a \in 0..3999"), cfg, workers);
        assert_eq!(holds.verdict, Verdict::Passed, "{workers}");
        assert_eq!(counts(&holds), (16_000, 16_000, 4), "{workers}");
        assert_eq!(
            matches!(holds.stats.dispatch, Some(Dispatch::Parallel { .. })),
            workers > 1,
            "{:?}",
            holds.stats.dispatch
        );

        let fails = search("UnreadFails", &spec(40, r"a # 37 \/ b # 3"), cfg, workers);
        assert_eq!(
            fails.verdict,
            Verdict::Violated {
                invariant: "Inv".into()
            },
            "{workers}"
        );
        assert_eq!(counts(&fails), (155, 155, 4), "{workers}");
        let trace = fails.trace.expect("a trace").json;
        let vars: Vec<_> = (trace["trace"].as_array().expect("states").iter())
            .map(|state| state["vars"].clone())
            .collect();
        let expected: Vec<_> = (0..4)
            .map(|b| serde_json::json!({"a": 34 + b, "b": b}))
            .collect();
        assert_eq!(vars, expected, "{workers}");
    }
}

/// Under SYMMETRY the temporal properties are checked over every state, 256 of them here,
/// while the counts stay those of the 35 orbits
#[test]
fn workers_check_temporal_properties_over_every_state_of_an_orbit() {
    let spec = |reached: u32| {
        format!(
            r"EXTENDS Integers, TLC
CONSTANT P
VARIABLE f
Sym == Permutations(P)
Init == f = [p \in P |-> 0]
Next == \E p \in P : f[p] < 3 /\ f' = [f EXCEPT ![p] = @ + 1]
Spec == Init /\ [][Next]_f /\ WF_f(Next)
Reaches == <>(\E p \in P : f[p] = {reached})"
        )
    };
    let cfg = "CONSTANT P = {p1, p2, p3, p4}\nSYMMETRY Sym\nSPECIFICATION Spec\nPROPERTY Reaches\n";
    let mut lassos = Vec::new();
    for workers in [1, 4] {
        let holds = search("OrbitHolds", &spec(3), cfg, workers);
        assert_eq!(holds.verdict, Verdict::Passed, "{workers}");
        assert_eq!(counts(&holds), (106, 35, 13), "{workers}");

        let fails = search("OrbitFails", &spec(4), cfg, workers);
        assert_eq!(counts(&fails), (106, 35, 13), "{workers}");
        let Verdict::LivenessViolated { properties, lasso } = fails.verdict else {
            panic!("{workers}: {:?}", fails.verdict);
        };
        assert_eq!(properties, "Reaches");
        assert_eq!((lasso.stem, lasso.cycle), (12, 1), "{workers}");
        assert_eq!(
            lasso.json["cycle"][0]["vars"]["f"],
            serde_json::json!({"p1": 3, "p2": 3, "p3": 3, "p4": 3}),
            "{workers}"
        );
        lassos.push(lasso.json);
    }
    assert_eq!(lassos[0], lassos[1]);
}

/// The invariant is costly and reads only `x`, so most states repeat a value it held for
#[test]
fn an_invariant_known_to_hold_for_a_value_still_fails_on_the_next() {
    let spec = r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 40 /\ x' = x + 1 /\ y' = y
        \/ y < 39 /\ y' = y + 1 /\ x' = x
Small == \A S \in SUBSET (0..7) : 7 \in S => x < 40";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Small\n";
    for workers in [1, 4] {
        let r = search("Costly", spec, cfg, workers);
        assert_eq!(
            r.verdict,
            Verdict::Violated {
                invariant: "Small".into()
            },
            "{workers}"
        );
        assert_eq!(counts(&r), (1562, 821, 41), "{workers}");
        let trace = r.trace.expect("a trace").json;
        let states = trace["trace"].as_array().expect("states");
        assert_eq!(states.len(), 41);
        assert_eq!(states[40]["vars"], serde_json::json!({"x": 40, "y": 0}));
    }
}

/// A hundred counters to 30 under one temporal property
fn counters(property: &str) -> String {
    format!(
        r"EXTENDS Integers, FiniteSets
VARIABLES x, y
{toil}
Init == x = 0 /\ y \in 0..99
Next == Toil /\ x < 30 /\ x' = x + 1 /\ y' = y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Inv == LET g == [i \in Nat |-> i + x + 50] IN g[2] = x + 52
Late == {property}",
        toil = toil(8, "x")
    )
}

/// Workers take over the values a property's scope captured, and a closure captured there
/// leaves the whole search to one thread. Each worker's temporal atoms make closures of their
/// own on every state
#[test]
fn what_a_temporal_scope_captured_decides_who_searches_and_not_the_answer() {
    let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Late\n";
    let value = |last: u32| {
        format!(r"[](\A n \in {{3}} : <>(LET f == [i \in Nat |-> i + n] IN f[x] = {last}))")
    };
    let closure =
        |last: u32| format!(r"[](\A f \in {{[i \in Nat |-> i + 3]}} : <>(f[x] = {last}))");
    let mut lassos = Vec::new();
    for (name, late, crosses) in [
        ("Value", &value as &dyn Fn(u32) -> String, true),
        ("Closure", &closure, false),
    ] {
        for workers in [1, 4] {
            let holds = search(name, &counters(&late(33)), cfg, workers);
            assert_eq!(holds.verdict, Verdict::Passed, "{name} on {workers}");
            assert_eq!(counts(&holds), (3100, 3100, 31), "{name} on {workers}");
            assert_eq!(
                matches!(holds.stats.dispatch, Some(Dispatch::Parallel { .. })),
                crosses && workers > 1,
                "{name} on {workers}: {:?}",
                holds.stats.dispatch
            );

            let fails = search(name, &counters(&late(34)), cfg, workers);
            assert_eq!(counts(&fails), (3100, 3100, 31), "{name} on {workers}");
            let Verdict::LivenessViolated { properties, lasso } = fails.verdict else {
                panic!("{name} on {workers}: {:?}", fails.verdict);
            };
            assert_eq!(properties, "Late");
            assert_eq!((lasso.stem, lasso.cycle), (30, 1), "{name} on {workers}");
            lassos.push(lasso.json);
        }
    }
    assert!(lassos.iter().all(|lasso| *lasso == lassos[0]));
}
