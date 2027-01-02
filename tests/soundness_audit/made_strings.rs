//! The first branch interns a1. The violating branch visits z1 first.

use crate::harness::{AUTO_COLD, counts, json, warpspec};
use crate::support::{arg, write_spec};
use serde_json::{Value, json};

const WALK: &[&str] = &[
    "--simulate",
    "--num-traces",
    "10",
    "--depth",
    "5",
    "--seed",
    "1",
];

#[derive(Clone, Copy, PartialEq)]
enum Search {
    Compiles,
    NeedsOrder,
    Possible,
}

fn check(
    body: &str,
    extra: &str,
    search: Search,
    expected: (u64, u64, u64),
    witness: Option<Value>,
) {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        &format!("---- MODULE M ----\n{body}\n====\n"),
        &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{extra}\n"),
    );
    let spill = dir.path().join("spill");
    for cpu in crate::harness::active_backends(&["auto", AUTO_COLD, "jit", "rustc"]) {
        let automatic = matches!(cpu, "auto" | AUTO_COLD);
        for flags in [
            &[][..],
            WALK,
            &["--compact", "4096"],
            &["--spill", arg(&spill)],
        ] {
            let walk = flags == WALK;
            let fixed = !walk && !flags.is_empty();
            if fixed && cpu == AUTO_COLD {
                continue;
            }
            let output = warpspec(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                cpu,
                "--json",
            ])
            .env("WARPSPEC_NO_GPU", "1")
            .args(flags)
            .output()
            .unwrap();
            let v = json(&output);
            let at = || format!("{body}\n{cpu} {flags:?}: {v}");
            let stop = match search {
                Search::NeedsOrder => !automatic || fixed,
                Search::Possible => !automatic || fixed || walk,
                Search::Compiles => false,
            };
            if stop {
                assert_eq!(output.status.code(), Some(1), "{}", at());
                assert_eq!(v["result"], "stopped", "{}", at());
                assert_eq!(v["error"]["reason"], "unsupported", "{}", at());
                assert_ne!(v["cpu_backend"], "interp", "{}", at());
                for field in ["violation", "stats", "trace", "simulation", "postcondition"] {
                    assert!(v[field].is_null(), "{}", at());
                }
                continue;
            }
            if !automatic {
                assert_eq!(v["cpu_backend"], cpu, "{}", at());
            } else if search != Search::Compiles {
                assert_eq!(v["cpu_backend"], "interp", "{}", at());
            }
            if walk {
                assert_eq!(v["simulation"]["traces"], 10, "{}", at());
            } else {
                assert_eq!(counts(&v), expected, "{}", at());
            }
            if let Some(last) = &witness {
                assert_eq!(output.status.code(), Some(12), "{}", at());
                assert_eq!(v["violation"]["property"], "Inv", "{}", at());
                let trace = v["trace"].as_array().unwrap();
                assert_eq!(trace.len() as u64, expected.2, "{}", at());
                let state = trace.last().unwrap();
                assert_eq!(&state["vars"], last, "{}", at());
                if last["s"].is_object() {
                    let fields = if walk {
                        "[z1 |-> 1, a1 |-> 2]"
                    } else {
                        "[a1 |-> 2, z1 |-> 1]"
                    };
                    assert_eq!(state["tla"]["s"], fields);
                }
            } else {
                assert_eq!(output.status.code(), Some(0), "{}", at());
                assert_eq!(v["result"], "ok", "{}", at());
                if search == Search::Possible {
                    assert_eq!(
                        v["postcondition"]["checked"][0]["outcome"],
                        "true",
                        "{}",
                        at()
                    );
                }
            }
        }
    }
}

const BRANCHES: &str = r#"EXTENDS Naturals, Sequences, SequencesExt, TLC
VARIABLES n, x, s
Init == n \in {1, 2} /\ x = "q" /\ s = {}
Off == n = 1 /\ n' = 3 /\ x' = "a" \o "1" /\ s' = {}
On == n = 2 /\ n' = 4 /\ x' = "z" \o "1" /\ s' = {"z" \o "1", "a" \o "1"}"#;

#[test]
fn choose_preserves_the_verdict_and_count() {
    let pick = format!(
        r#"{BRANCHES}
Take == n = 4 /\ n' = 5 /\ x' = (CHOOSE e \in s : TRUE) /\ UNCHANGED s
Next == Off \/ On \/ Take
Inv == n # 5 \/ x = "a" \o "1""#
    );
    let count = pick.replace(
        "n' = 5",
        r#"(CHOOSE e \in s : TRUE) = "a" \o "1" /\ n' = 5"#,
    );
    let dynamic = pick
        .replace(r#"x = "q""#, r#"x = "1""#)
        .replacen(r#"\o "1""#, r"\o x", 4);
    for (body, cfg) in [
        (pick, "INVARIANT Inv"),
        (count, ""),
        (dynamic, "INVARIANT Inv"),
    ] {
        check(&body, cfg, Search::NeedsOrder, (5, 5, 3), None);
    }
}

#[test]
fn enumeration_selects_the_first_witness_in_search_order() {
    let body = format!(
        r"{BRANCHES}
Take == n = 4 /\ n' = 5 /\ x' \in s /\ UNCHANGED s
Next == Off \/ On \/ Take
Inv == n # 5"
    );
    check(
        &body,
        "INVARIANT Inv",
        Search::NeedsOrder,
        (5, 5, 3),
        Some(json!({"n":5,"s":["a1","z1"],"x":"a1"})),
    );
}

#[test]
fn traces_preserve_order_for_members_and_field_names() {
    let body = format!(
        r"{BRANCHES}
Next == Off \/ On
Inv == n # 4"
    );
    check(
        &body,
        "INVARIANT Inv",
        Search::NeedsOrder,
        (4, 4, 2),
        Some(json!({"n":4,"s":["a1","z1"],"x":"z1"})),
    );
    let fields = body.replace("= {}", "= <<>>").replace(
        r#"{"z" \o "1", "a" \o "1"}"#,
        r#"(("z" \o "1") :> 1) @@ (("a" \o "1") :> 2)"#,
    );
    check(
        &fields,
        "INVARIANT Inv",
        Search::NeedsOrder,
        (4, 4, 2),
        Some(json!({"n":4,"s":{"a1":2,"z1":1},"x":"z1"})),
    );
}

const ONE: &str = r#"EXTENDS Naturals, Sequences, SequencesExt
VARIABLES n, x
Init == n \in {1, 2} /\ x = "q"
Off == n = 1 /\ n' = 3 /\ x' = "a" \o "1"
On == n = 2 /\ n' = 4 /\ x' = "q"
Next == Off \/ On
Inv == n # 4"#;

#[test]
fn an_alias_can_compare_a_search_name_with_a_new_name() {
    let alias = format!(
        r#"{ONE}
Row == [n |-> n, order |-> SetToSeq({{"z" \o "1", "a" \o "1"}})]"#
    );
    let both = alias.replace(r#"n' = 4 /\ x' = "q""#, r#"n' = 4 /\ x' = "z" \o "1""#);
    for body in [alias, both] {
        check(
            &body,
            "INVARIANT Inv\nALIAS Row",
            Search::NeedsOrder,
            (4, 4, 2),
            Some(json!({"n":4,"order":["a1","z1"]})),
        );
    }
}

#[test]
fn a_warm_model_keeps_its_search_name_evidence() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, _) = write_spec(
        dir.path(),
        "M",
        &format!("---- MODULE M ----\n{ONE}\nRow == [n |-> n]\n====\n"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Row\nCHECK_DEADLOCK FALSE\n",
    );
    for (cpu, hit) in [("jit", Some(false)), ("jit", Some(true)), ("auto", None)] {
        let out = warpspec(&[
            "check",
            arg(&spec),
            "--cpu",
            "--cpu-backend",
            cpu,
            "--json",
            "--threads",
            "1",
        ])
        .env("WARPSPEC_CACHE_DIR", dir.path().join("cache"))
        .output()
        .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(counts(&v), (4, 4, 2));
        assert_eq!(v["trace"][1]["vars"], json!({"n":4}));
        if let Some(hit) = hit {
            assert_eq!(v["cache"]["hit"], hit, "{v}");
        }
        assert_eq!(
            v["cpu_backend"],
            if cpu == "auto" { "interp" } else { "jit" },
            "{v}"
        );
    }
}

#[test]
fn startup_names_and_record_queues_stay_compilable() {
    check(
        r#"EXTENDS Sequences
VARIABLE x
ZZ == "z" \o "z"
AA == "a" \o "a"
Init == x = {}
Next == x' = {ZZ, AA}
Inv == x = {}"#,
        "INVARIANT Inv",
        Search::Compiles,
        (2, 2, 2),
        Some(json!({"x":["zz","aa"]})),
    );
    check(
        r"EXTENDS Naturals, Sequences
VARIABLE q
Init == q = [p \in 1..2 |-> <<>>]
Send(p, i) == Len(q[p]) < 2 /\ q' = [q EXCEPT ![p] = Append(@, [id |-> i])]
Recv(p) == q[p] # <<>> /\ q' = [q EXCEPT ![p] = Tail(@)]
Next == \E p \in 1..2 : (\E i \in 1..6 : Send(p, i)) \/ Recv(p)
Row == [q |-> q]",
        "ALIAS Row",
        Search::Compiles,
        (1849, 7225, 5),
        None,
    );
}

#[test]
fn possible_checks_keep_the_search_witness() {
    check(
        r#"EXTENDS Naturals, Sequences
VARIABLE x
Init == x = "q"
Next == x' = "a" \o "1"
Witness == x # "q""#,
        "_POSSIBLE Witness",
        Search::Possible,
        (2, 3, 2),
        None,
    );
}
