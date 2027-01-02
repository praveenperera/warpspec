//! The interpreter shares the search of a model with temporal properties among its workers, and
//! gives on four of them the report it gives on one: TLC's verdict, counts and depth, and the
//! same counterexample

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use serde_json::{Value, json};
use tempfile::TempDir;

use harness::{counts, json, run};

/// Four climbers, each of whom reaches the top alone, in levels wide enough for the workers to
/// share. `held` changes back and forth, so steps meet states of several parents. `Toil` holds
/// everywhere and filters `2^Load` sets for each parent, so that no worker finishes a level
/// before the others wake
const CLIMB: &str = r#"---- MODULE Climb ----
EXTENDS Integers, FiniteSets, Sequences, TLC
CONSTANTS Climbers, Top, Load, a, b, c, d
VARIABLES at, held, kit
vars == <<at, held, kit>>
Init == at = [k \in Climbers |-> 0] /\ held = {} /\ kit = {}
Toil == Cardinality({S \in SUBSET (1..Load) : Cardinality(S) + at[a] >= 0}) > 0
Climb(k) == /\ at[k] < Top
            /\ at' = [at EXCEPT ![k] = @ + 1]
            /\ held' = IF k \in held THEN held \ {k} ELSE held \cup {k}
            /\ UNCHANGED kit
Rest == (\A k \in Climbers : at[k] = Top) /\ UNCHANGED vars
Next == Toil /\ ((\E k \in Climbers : Climb(k)) \/ Rest)
Fair == \A k \in Climbers : WF_vars(Climb(k))
Spec == Init /\ [][Next]_vars /\ Fair

PackInit == at = [k \in Climbers |-> 0] /\ held = {} /\ kit = SUBSET {1, 2}
PackSpec == PackInit /\ [][Next]_vars /\ Fair
CountNext == Next /\ TLCSet(1, 1)
CountSpec == Init /\ [][CountNext]_vars /\ Fair
Slip == at[a] = 3 /\ at[b] = 3 /\ Assert(FALSE, "slipped") /\ UNCHANGED vars
SlipSpec == Init /\ [][Next \/ Slip]_vars /\ Fair

Free == Climbers \ held
Arrive == <>(\A k \in Climbers : at[k] = Top)
LetGo == \A k \in Climbers : [](k \in held => <>(k \in Free))
AllHeld == <>(held = Climbers)
Lasting == [](held = Climbers => [](Cardinality(held) > 1))
NoPass == [][~(at[a] = 2 /\ at'[a] = 3 /\ at[b] = 3)]_vars
Faulty == []<>(IF at[a] = 3 /\ at[b] = 3 THEN Head(<<>>) = 1 ELSE at[a] = Top)
Gap == ~(at[a] = 3 /\ at[b] = 1 /\ Cardinality(held) = 3)
AtView == at
====
"#;

/// A `Load` for a search of the whole graph, with many levels to share
const WHOLE_LOAD: u32 = 10;

/// A `Load` for a search that fails after the first level or two worth sharing
const SHORT_LOAD: u32 = 12;

/// TLC's counts for the whole graph of `Climb`
const WHOLE: (u64, u64, u64) = (625, 2002, 17);

/// A serial order of issued operations, as in Lamport's `InnerSerial`: each step evaluates
/// `Total`, a filter over the powerset of a product of the union `Ids`, many times on one state
const ORDERS: &str = r#"---- MODULE Orders ----
EXTENDS Integers
CONSTANTS Procs, Most
VARIABLES issued, order
vars == <<issued, order>>
Ids == UNION {{<<p, n>> : n \in 1..issued[p]} : p \in Procs}
Total == {R \in SUBSET (Ids \X Ids) :
            /\ \A i, j \in Ids : i = j \/ <<i, j>> \in R \/ <<j, i>> \in R
            /\ \A i, j, k \in Ids : <<i, j>> \in R /\ <<j, k>> \in R => <<i, k>> \in R
            /\ \A i \in Ids : <<i, i>> \notin R}
Serial == \E R \in Total :
            /\ order \subseteq R
            /\ \A i, j \in Ids : i[1] = j[1] /\ i[2] < j[2] => <<i, j>> \in R
Reorder == /\ order' \in SUBSET (Ids' \X Ids')
           /\ order \subseteq order'
           /\ Serial'
Issue(p) == issued' = [issued EXCEPT ![p] = @ + 1] /\ Reorder
Settle == UNCHANGED issued /\ Reorder
Init == issued = [p \in Procs |-> 0] /\ order = {}
Next == (\E p \in Procs : Issue(p)) \/ Settle
Spec == Init /\ [][Next]_vars /\ WF_vars(Settle)
Few == \A p, r \in Procs : p # r => issued[p] + issued[r] <= Most
Typed == Serial /\ \A pair \in order : pair[1] \in Ids /\ pair[2] \in Ids
Grows == [][order \subseteq order']_vars
Ordered == []<>(order \in Total)
====
"#;

/// Whether four workers may share a check's search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Search {
    Shared,
    /// The coordinator expands every state, as one evaluation may depend on another
    Alone,
}

struct Case {
    dir: TempDir,
    module: &'static str,
}

impl Case {
    fn new(module: &'static str, text: &str) -> Self {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let path = dir.path().join(format!("{module}.tla"));
        std::fs::write(path, text).expect("write the spec");
        Self { dir, module }
    }

    fn climb() -> Self {
        Self::new("Climb", CLIMB)
    }

    fn check(&self, cfg: &str, workers: u64) -> (Option<i32>, Value) {
        fn arg(path: &Path) -> &str {
            path.to_str().expect("a UTF-8 path")
        }
        let path = |ext: &str| self.dir.path().join(format!("{}.{ext}", self.module));
        std::fs::write(path("cfg"), cfg).expect("write the configuration");
        let out = run(&[
            "check",
            arg(&path("tla")),
            arg(&path("cfg")),
            "--cpu-backend",
            "interp",
            "--threads",
            &workers.to_string(),
            "--no-cache",
            "--json",
        ]);
        (out.status.code(), json(&out))
    }

    /// The report of `cfg` on four workers, which is the one worker's too and exits with `code`
    fn agrees(&self, cfg: &str, code: i32, search: Search) -> Value {
        let (one_code, one) = self.check(cfg, 1);
        let (four_code, four) = self.check(cfg, 4);
        assert_eq!(
            (one_code, four_code),
            (Some(code), Some(code)),
            "{cfg}: {four}"
        );
        for field in [
            "result",
            "exit_code",
            "violation",
            "trace",
            "lasso_trace",
            "error",
            "prints",
        ] {
            assert_eq!(four[field], one[field], "{cfg}: {field}");
        }
        assert_eq!(workers(&one), Some((1, 0)), "{cfg}");
        let (ran, batches) = workers(&four).expect("a check that searched");
        match search {
            Search::Shared => assert!(ran == 4 && batches > 0, "{cfg}: {ran} ran {batches}"),
            Search::Alone => assert_eq!((ran, batches), (1, 0), "{cfg}"),
        }
        assert_eq!(counts(&four), counts(&one), "{cfg}");
        four
    }
}

/// How many workers ran and the batches they shared, where the report gives an answer
fn workers(v: &Value) -> Option<(u64, u64)> {
    Some((v["workers_ran"].as_u64()?, v["parallel_batches"].as_u64()?))
}

fn climb(load: u32, cfg: &str) -> String {
    format!(
        "CONSTANTS a = a b = b c = c d = d Climbers = {{a, b, c, d}} Top = 4 Load = {load}\n\
         SPECIFICATION {cfg}\n"
    )
}

#[test]
fn workers_share_a_search_with_temporal_properties() {
    let v = Case::climb().agrees(
        &climb(WHOLE_LOAD, "Spec\nPROPERTIES Arrive LetGo"),
        0,
        Search::Shared,
    );
    assert_eq!(v["result"], "ok");
    assert_eq!(counts(&v), WHOLE);
}

#[test]
fn workers_report_the_lasso_one_worker_reports() {
    for property in ["AllHeld", "Lasting"] {
        let v = Case::climb().agrees(
            &climb(
                WHOLE_LOAD,
                &format!("Spec\nPROPERTY Arrive\nPROPERTY {property}"),
            ),
            13,
            Search::Shared,
        );
        assert_eq!(counts(&v), WHOLE, "{property}");
        assert_eq!(
            v["violation"],
            json!({
                "kind": "temporal",
                "property": property,
                "lasso": {"stem": 16, "cycle": 1},
            })
        );
        let end = &v["lasso_trace"]["cycle"][0]["vars"];
        assert_eq!(end["at"], json!({"a": 4, "b": 4, "c": 4, "d": 4}), "{end}");
    }
}

/// A failure stops the search with the counts TLC has by then, after the liveness steps of the
/// parents before it and none after
#[test]
fn workers_stop_a_temporal_check_at_the_first_failure() {
    let model = Case::climb();
    let v = model.agrees(
        &climb(SHORT_LOAD, "Spec\nPROPERTY LetGo\nINVARIANT Gap"),
        12,
        Search::Shared,
    );
    assert_eq!(v["violation"], json!({"property": "Gap"}));
    assert_eq!(counts(&v), (75, 147, 6));
    assert_eq!(v["trace"].as_array().unwrap().len(), 6);

    let v = model.agrees(
        &climb(SHORT_LOAD, "Spec\nPROPERTY Arrive\nPROPERTY NoPass"),
        13,
        Search::Shared,
    );
    assert_eq!(
        v["violation"],
        json!({"kind": "action", "property": "NoPass"})
    );
    assert_eq!(counts(&v), (138, 311, 7));
    assert_eq!(v["trace"].as_array().unwrap().len(), 7);

    let v = model.agrees(
        &climb(SHORT_LOAD, "SlipSpec\nPROPERTY Arrive"),
        14,
        Search::Shared,
    );
    assert_eq!(v["error"]["kind"], "assert");
    assert_eq!(counts(&v), (203, 495, 8));
    assert_eq!(v["trace"].as_array().unwrap().len(), 7);
}

/// TLC evaluates `Faulty` in the liveness step of a state in the middle of the search and gives
/// no counts
#[test]
fn a_temporal_predicate_fails_alike_on_any_workers() {
    let model = Case::climb();
    let cfg = climb(SHORT_LOAD, "Spec\nPROPERTY Arrive\nPROPERTY Faulty");
    let reports = [1, 4].map(|workers| {
        let (code, v) = model.check(&cfg, workers);
        assert_eq!(code, Some(255), "{v}");
        assert_eq!(v["error"]["kind"], "temporal_evaluation", "{v}");
        assert_eq!(v["error"]["property"], "Faulty", "{v}");
        assert_eq!(
            v["error"]["message"],
            "Attempted to apply Head to the empty sequence."
        );
        assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
        v["error"].clone()
    });
    assert_eq!(reports[0], reports[1]);
}

/// Where a step's evaluation can depend on an earlier one, through a register, a set the state
/// holds unlisted or the state a view keeps, one worker expands every state
#[test]
fn a_search_whose_steps_affect_each_other_stays_on_one_worker() {
    let model = Case::climb();
    for cfg in [
        "CountSpec\nPROPERTIES Arrive LetGo",
        "PackSpec\nPROPERTIES Arrive LetGo",
        "Spec\nPROPERTY Arrive\nVIEW AtView",
    ] {
        let v = model.agrees(&climb(0, cfg), 0, Search::Alone);
        assert_eq!(v["result"], "ok", "{cfg}");
        assert_eq!(counts(&v), WHOLE, "{cfg}");
    }
}

#[test]
fn a_union_kept_for_a_state_answers_as_tlc_does() {
    let v = Case::new("Orders", ORDERS).agrees(
        "CONSTANTS Procs = {p, q} Most = 2\nSPECIFICATION Spec\nCONSTRAINT Few\n\
         INVARIANT Typed\nPROPERTIES Grows Ordered\n",
        0,
        Search::Alone,
    );
    assert_eq!(v["result"], "ok");
    assert_eq!(counts(&v), (10, 151, 3));
}
