//! Receiver demand, state admission and witness recovery, checked against TLC faafd17.
use crate::harness::{AUTO_COLD, counts, refusal_kind};
use crate::support::{check, write_spec};
use serde_json::{Value, json};
use std::path::Path;

const ZERO: &str = "({} :> 0 @@ {1} :> 0)";
const ONE: &str = "({} :> 1 @@ {1} :> 1)";
const TWO: &str = "({} :> 2 @@ {1} :> 2)";
const UPDATED: &str = "({} :> 1 @@ {1} :> 0)";

enum Answer {
    Search(i32, (u64, u64, u64), Vec<Value>),
    WalkError,
}

enum Coverage {
    All(Answer),
    Interpreted(Answer),
    Refuse,
}

use Answer::{Search, WalkError};
use Coverage::{All, Interpreted, Refuse};

fn holds(distinct: u64, generated: u64, depth: u64) -> Answer {
    Search(0, (distinct, generated, depth), vec![])
}

fn path(values: &[&str]) -> Vec<Value> {
    values
        .iter()
        .enumerate()
        .map(|(i, x)| json!({"x": x, "y": i.to_string()}))
        .collect()
}

fn exercise(body: &str, config: &str, flags: &[&str], want: Coverage) {
    let dir = tempfile::tempdir().unwrap();
    let tla = format!(
        "---- MODULE Stored ----\nEXTENDS Integers, TLC, Sequences, FiniteSets\nCONSTANT m\n{body}\n====\n"
    );
    let cfg = format!("INIT Init\nNEXT Next\nCONSTANT m = m\nCHECK_DEADLOCK FALSE\n{config}\n");
    let (spec, config) = write_spec(dir.path(), "Stored", &tla, &cfg);
    let extra: Vec<_> = ["--threads", "1"]
        .into_iter()
        .chain(flags.iter().copied())
        .map(String::from)
        .collect();
    for backend in crate::harness::active_backends(&[AUTO_COLD, "auto", "interp", "jit", "rustc"]) {
        let (code, v) = check(&spec, &config, backend, &extra);
        let at = format!("{backend} {flags:?}: {body}\n{cfg}");
        assert_eq!(code.map(i64::from), v["exit_code"].as_i64(), "{at}: {v}");
        assert_eq!(v["prints"], json!([]), "{at}: {v}");
        let answer = match &want {
            All(a) => Some(a),
            Interpreted(a) if !super::forces_compiled(backend) => Some(a),
            Interpreted(_) | Refuse => None,
        };
        let Some(answer) = answer else {
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["kind"], refusal_kind(&v), "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            for field in ["stats", "violation", "violations", "trace", "simulation"] {
                assert!(v[field].is_null(), "{at}: {v}");
            }
            continue;
        };
        let walk;
        let (exit, expected) = match answer {
            Search(exit, totals, trace) => {
                assert_eq!(counts(&v), *totals, "{at}: {v}");
                (*exit, trace)
            }
            WalkError => {
                assert_eq!(v["simulation"]["states_generated"], 1, "{at}: {v}");
                assert_eq!(v["simulation"]["failing_trace"], 0, "{at}: {v}");
                walk = path(&[ZERO]);
                (255, &walk)
            }
        };
        assert_eq!(code, Some(exit), "{at}: {v}");
        let result = match exit {
            0 => "ok",
            12 => {
                assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                if flags.contains(&"--continue") {
                    let violations = v["violations"].as_array().unwrap();
                    assert_eq!(violations.len(), 1, "{at}: {v}");
                    assert_eq!(violations[0]["trace"], v["trace"], "{at}: {v}");
                }
                "violation"
            }
            _ => "error",
        };
        assert_eq!(v["result"], result, "{at}: {v}");
        let actual: Vec<_> = v["trace"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|s| s["tla"].clone())
            .collect();
        assert_eq!(&actual, expected, "{at}: {v}");
    }
}

#[test]
fn compiled_map_and_sequence_updates_complete_the_search() {
    for (name, totals) in [
        ("MapBagArith", (36, 85, 9)),
        ("MapBagUnrelated", (36, 85, 9)),
        ("MapEmptyBag", (16, 41, 7)),
        ("SymMapBag", (9, 38, 6)),
        ("WideSeq", (29524, 263873, 19)),
    ] {
        let spec = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("specs/regress")
            .join(name);
        let (code, v) = check(
            &spec.with_extension("tla"),
            &spec.with_extension("cfg"),
            "jit",
            &[],
        );
        assert_eq!(code, Some(0), "{name}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{name}: {v}");
        assert_eq!(counts(&v), totals, "{name}: {v}");
    }
}

#[test]
fn receiver_demand_follows_arguments_and_definitions() {
    exercise(
        r#"VARIABLE x
P == {1,2}
C == [i \in P |-> i]
Init == x = [i \in P |-> 0]
Next == \E p \in P : x' = [x EXCEPT ![p] = C[p]]"#,
        "",
        &[],
        All(holds(4, 9, 3)),
    );
    exercise(
        r#"VARIABLE x
Set(f,p,v) == [f EXCEPT ![p] = v]
Init == x = [i \in 1..2 |-> 0]
Next == \E p \in 1..2 : x' = Set(x, p, x[3-p]+1) /\ x[p] < 3"#,
        "",
        &[],
        All(holds(9, 13, 5)),
    );
    exercise(
        r#"VARIABLE x
Init == x = [i \in SUBSET {1} |-> 0]
Next == x' = [x EXCEPT ![m] = 5]"#,
        "",
        &[],
        All(holds(1, 2, 1)),
    );
    exercise(
        r#"VARIABLE x
g == <<[i \in 1..2 |-> 0]>>[1]
Init == x = <<[i \in 1..2 |-> 0]>>[1]
Next == x' = [x EXCEPT ![m] = 5]"#,
        "",
        &[],
        Interpreted(Search(75, (1, 1, 1), vec![json!({"x": "<<0, 0>>"})])),
    );
    exercise(
        r#"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = [[i \in 1..2 |-> [j \in 1..2 |-> 0]] EXCEPT ![1][m] = 5]"#,
        "",
        &[],
        All(Search(75, (1, 1, 1), path(&["0"]))),
    );
    exercise(
        r#"VARIABLES x, y
F(f) == IF f[1] = 0 THEN [f EXCEPT ![m] = 1] ELSE f
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = F([i \in {1,2} |-> 0])"#,
        "",
        &[],
        All(holds(2, 2, 2)),
    );
    exercise(
        r#"VARIABLES x, y
F(f) == IF f[1] = 0 THEN [f EXCEPT ![m] = 1] ELSE f
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = F([i \in 1..2 |-> 0])"#,
        "",
        &[],
        Interpreted(holds(2, 2, 2)),
    );
    exercise(
        r#"VARIABLES x, y
F(f) == [f EXCEPT ![m] = 1]
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = F([i \in 1..2 |-> 0])"#,
        "",
        &[],
        All(Search(75, (1, 1, 1), path(&["0"]))),
    );
    exercise(
        r#"VARIABLES x, y
h[n \in 0..2] == IF n = 0 THEN 0 ELSE n + h[n-1]
Init == x = [i \in 0..2 |-> 0] /\ y = 0
Next == \E i \in 0..2: y' = 1 /\ x' = [x EXCEPT ![i] = h[i]]"#,
        "",
        &[],
        All(holds(5, 16, 3)),
    );
    exercise(
        r#"VARIABLES x, y
h[n \in 0..2] == IF n = 0 THEN [k \in 1..2 |-> 0] ELSE h[n-1]
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = [h[1] EXCEPT ![m] = 3]"#,
        "",
        &[],
        Interpreted(Search(75, (1, 1, 1), path(&["0"]))),
    );
    exercise(
        r#"VARIABLES x, y
h[n \in 0..2] == IF n = 0 THEN [k \in 1..2 |-> 0] ELSE h[n-1]
Init == x = 0 /\ y = 0
Next == \/ y = 0 /\ y' = 1 /\ x' = h[1]
        \/ y = 1 /\ y' = 2 /\ x' = [x EXCEPT ![m] = 3]"#,
        "",
        &[],
        Interpreted(Search(75, (2, 2, 2), path(&["0", "<<0, 0>>"]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == LET f == [i \in 1..2 |-> [j \in 1..2 |-> 0]] IN y = 0 /\ y' = 1 /\ f[1][1] = 0 /\ x' = [f EXCEPT ![1][m] = 3]"#,
        "",
        &[],
        All(Search(75, (1, 1, 1), path(&["0"]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = LET f == [i \in 1..2 |-> [j \in 1..2 |-> 0]] IN IF f[1][1] = 0 THEN [f EXCEPT ![1][m] = 3] ELSE f"#,
        "",
        &[],
        Interpreted(holds(2, 2, 2)),
    );
    exercise(
        r#"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = LET f == [i \in 1..2 |-> 0] IN <<IF f[1] = 0 THEN f ELSE f, [f EXCEPT ![m] = 1]>>"#,
        "",
        &[],
        Interpreted(holds(2, 2, 2)),
    );
    exercise(
        r#"VARIABLES x, y
RECURSIVE R(_)
R(n) == IF n = 0 THEN [k \in 1..2 |-> 0] ELSE R(n-1)
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = [R(1) EXCEPT ![m] = 3]"#,
        "",
        &[],
        Interpreted(Search(75, (1, 1, 1), path(&["0"]))),
    );
    exercise(
        r#"VARIABLES x, y
RECURSIVE R(_)
R(n) == IF n = 0 THEN <<[k \in 1..2 |-> 0]>>[1] ELSE R(n-1)
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = [R(1) EXCEPT ![m] = 3]"#,
        "",
        &[],
        Interpreted(holds(2, 2, 2)),
    );
    exercise(
        r#"VARIABLES x, y
Init == x = <<>> /\ y = 0
Next == \/ y = 0 /\ y' = 1 /\ x' = <<[i \in 1..2 |-> 0]>>[1]
        \/ y = 1 /\ y' = 2 /\ x' = [x EXCEPT ![m] = 3]"#,
        "",
        &[],
        Interpreted(Search(75, (2, 2, 2), path(&["<<>>", "<<0, 0>>"]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == x = <<>> /\ y = 0
Next == \/ y = 0 /\ y' = 1 /\ x' = <<[i \in 1..2 |-> 0]>>[1]
        \/ y = 1 /\ y' = 2 /\ x' = [x EXCEPT ![m] = 3]"#,
        "VIEW W",
        &[],
        Interpreted(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == x = [i \in 1..2 |-> 0] /\ y = 0
Next == y < 2 /\ y' = y+1 /\ x' = [x EXCEPT ![m] = 3]"#,
        "VIEW W",
        &[],
        Interpreted(Search(75, (1, 1, 1), path(&["<<0, 0>>"]))),
    );
    exercise(
        r#"VARIABLES x, y
Id(v) == v
Init == x = 0 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = [Id([i \in {[a \in {1} |-> 0]} |-> i])[[a \in {1} |-> 0]] EXCEPT ![m] = 1]"#,
        "",
        &[],
        Interpreted(holds(2, 2, 2)),
    );
}

#[test]
fn hidden_graphs_are_copied_for_counterexamples() {
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(12, (3, 3, 3), path(&[ZERO, ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(12, (3, 3, 3), path(&[ZERO, ZERO, ONE]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [x EXCEPT ![{}] = y]
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(12, (3, 3, 3), path(&[ZERO, ZERO, UPDATED]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> IF s = {} THEN Assert(FALSE, "boom") ELSE 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        Refuse,
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = IF y = 2 THEN x[7] ELSE x
Inv == TRUE"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(75, (3, 3, 3), path(&[ZERO, ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "INVARIANT Inv",
        &[],
        All(Search(12, (3, 3, 3), path(&[ZERO, ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = <<[s \in SUBSET {1} |-> 0], [a |-> [s \in SUBSET {2} |-> 1]]>>
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(
            12,
            (3, 3, 3),
            path(&[
                "<<({} :> 0 @@ {1} :> 0), [a |-> ({} :> 1 @@ {2} :> 1)]>>",
                "<<({} :> 0 @@ {1} :> 0), [a |-> ({} :> 1 @@ {2} :> 1)]>>",
                "<<({} :> 0 @@ {1} :> 0), [a |-> ({} :> 1 @@ {2} :> 1)]>>",
            ]),
        )),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x \in {[s \in SUBSET {1} |-> i] : i \in 1..2}
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(12, (3, 4, 3), path(&[ONE, ONE, ONE]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ \E i \in 1..2 : x = [s \in SUBSET {1} |-> i]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(12, (3, 4, 3), path(&[ONE, ONE, ONE]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [n \in Nat |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        Refuse,
    );
    exercise(
        r#"VARIABLES x, y
W == y
f[n \in 0..2] == IF n = 0 THEN 0 ELSE f[n-1]
Init == y = 0 /\ x = f
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(
            12,
            (3, 3, 3),
            path(&[
                "(0 :> 0 @@ 1 :> 0 @@ 2 :> 0)",
                "(0 :> 0 @@ 1 :> 0 @@ 2 :> 0)",
                "(0 :> 0 @@ 1 :> 0 @@ 2 :> 0)",
            ]),
        )),
    );
    exercise(
        r#"VARIABLES x, y
CONSTANT a
Sym == Permutations({m, a})
W == y
Init == y = 0 /\ x = [s \in SUBSET {m, a} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nSYMMETRY Sym\nCONSTANTS a = a\nINVARIANT Inv",
        &[],
        All(Search(
            12,
            (3, 3, 3),
            path(&[
                "({} :> 0 @@ {m} :> 0 @@ {a} :> 0 @@ {m, a} :> 0)",
                "({} :> 0 @@ {m} :> 0 @@ {a} :> 0 @@ {m, a} :> 0)",
                "({} :> 0 @@ {m} :> 0 @@ {a} :> 0 @@ {m, a} :> 0)",
            ]),
        )),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [x EXCEPT ![m] = 1]
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        Interpreted(Search(255, (2, 1, 1), path(&[ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = IF y = 1 /\ x = x THEN [x EXCEPT ![m] = 1] ELSE x
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        Interpreted(Search(12, (3, 3, 3), path(&[ZERO, ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Al == [q |-> x, r |-> y]
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nALIAS Al\nINVARIANT Inv",
        &[],
        All(Search(
            12,
            (3, 3, 3),
            (0..3)
                .map(|r| json!({"q":ZERO,"r":r.to_string()}))
                .collect(),
        )),
    );
}

#[test]
fn reading_a_domain_does_not_force_a_lambda() {
    exercise(
        r#"VARIABLE x
f[i \in BOOLEAN] == IF i THEN Assert(FALSE, "boom") ELSE f[~i]
Init == x = 0
Next == x = 0 /\ x' = 1 /\ DOMAIN f = BOOLEAN /\ DOMAIN (IF x = 0 THEN f ELSE <<>>) = BOOLEAN
Inv == TRUE"#,
        "INVARIANT Inv",
        &[],
        All(holds(2, 2, 2)),
    );
    exercise(
        r#"VARIABLE x
f[i \in 1..2] == IF i = 1 THEN Assert(FALSE, "boom") ELSE 0
Init == x = 0
Next == x = 0 /\ x' = Cardinality(DOMAIN f)
Inv == x \in {0,2}"#,
        "INVARIANT Inv",
        &[],
        All(Search(75, (1, 1, 1), vec![json!({"x": "0"})])),
    );
    exercise(
        r#"VARIABLE x
f[i \in 1..2] == IF i = 1 THEN Assert(FALSE, "boom") ELSE 0
Init == x = 0
Next == x = 0 /\ x' = Cardinality(DOMAIN [f EXCEPT ![2] = 5])
Inv == x \in {0,2}"#,
        "INVARIANT Inv",
        &[],
        All(Search(75, (1, 1, 1), vec![json!({"x": "0"})])),
    );
    exercise(
        r#"VARIABLE x
f == [i \in 1..2 |-> IF i = 1 THEN Assert(FALSE, "boom") ELSE 0]
Init == x = 0
Next == x = 0 /\ x' = Cardinality(DOMAIN f)"#,
        "",
        &[],
        All(Search(75, (1, 1, 1), vec![json!({"x": "0"})])),
    );
    exercise(
        r#"VARIABLE x
Init == x = 0
Next == LET f == [i \in 1..2 |-> IF i = 1 THEN Assert(FALSE, "boom") ELSE 0] IN x = 0 /\ x' = Cardinality(DOMAIN f)"#,
        "",
        &[],
        All(Search(75, (1, 1, 1), vec![json!({"x": "0"})])),
    );
    exercise(
        r#"VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = (LET f == [i \in 1..2 |-> IF i = 1 THEN Assert(FALSE, "boom") ELSE 7] IN f[2] + Cardinality(DOMAIN f))"#,
        "",
        &[],
        Interpreted(holds(2, 2, 2)),
    );
    exercise(
        r#"VARIABLE x
Init == x = [s \in SUBSET {1} |-> IF s = {} THEN 0 ELSE 1]
Next == x' = x /\ DOMAIN x = SUBSET {1}"#,
        "",
        &[],
        All(holds(1, 2, 1)),
    );
    exercise(
        r#"VARIABLE x
f[i \in 0..2] == IF i = 0 THEN 0 ELSE i + f[i-1]
Init == x = 0
Next == x = 0 /\ f = f /\ x' = Cardinality(DOMAIN f)
Inv == x \in {0,3}"#,
        "INVARIANT Inv",
        &[],
        All(holds(2, 2, 2)),
    );
    exercise(
        r#"VARIABLE x
f[i \in SUBSET {1}] == IF i = {} THEN Assert(FALSE, "boom") ELSE 0
Init == x = 0
Next == x = 0 /\ x' = Cardinality(DOMAIN f)
Inv == x \in {0,2}"#,
        "INVARIANT Inv",
        &[],
        All(holds(2, 2, 2)),
    );
    exercise(
        r#"VARIABLE x
f[i \in 1..2, j \in 1..2] == IF i = 1 THEN Assert(FALSE, "boom") ELSE 0
Init == x = 0
Next == x = 0 /\ x' = Cardinality(DOMAIN f)
Inv == x \in {0,4}"#,
        "INVARIANT Inv",
        &[],
        All(Search(75, (1, 1, 1), vec![json!({"x": "0"})])),
    );
    exercise(
        r#"VARIABLE x
f[i \in 0..2] == IF i = 0 THEN 0 ELSE i + f[i-1]
Init == x = f
Next == x' = [x EXCEPT ![1] = 5] /\ DOMAIN x = 0..2"#,
        "",
        &[],
        All(holds(2, 3, 2)),
    );
    exercise(
        r#"VARIABLE x
f[i \in {2,1,2}] == IF i = 1 THEN 0 ELSE f[1]
Init == x = 0
Next == x = 0 /\ (DOMAIN f = {1,2}) /\ x' = 1 /\ m \notin DOMAIN f"#,
        "",
        &[],
        Interpreted(holds(2, 2, 2)),
    );
}

#[test]
fn only_admitted_states_have_built_graphs() {
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Con == [x EXCEPT ![m] = 5] = x \/ TRUE"#,
        "CONSTRAINT Con",
        &[],
        Interpreted(Search(75, (0, 1, 1), path(&[ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Con == [x EXCEPT ![{}] = 5][{}] = 5"#,
        "CONSTRAINT Con",
        &[],
        All(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Inv == [x EXCEPT ![m] = 5] = x"#,
        "INVARIANT Inv",
        &[],
        All(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Con == [x EXCEPT ![m] = 5] = x"#,
        "ACTION_CONSTRAINT Con",
        &[],
        All(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Con == [x' EXCEPT ![m] = 5] = x'"#,
        "ACTION_CONSTRAINT Con",
        &[],
        Interpreted(Search(75, (1, 2, 1), path(&[ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0] /\ [x EXCEPT ![m] = 5] = x
Next == y < 2 /\ y' = y + 1 /\ x' = x"#,
        "",
        &[],
        Interpreted(Search(75, (0, 0, 0), vec![])),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y] /\ [x' EXCEPT ![m] = 5] = x'"#,
        "",
        &[],
        Interpreted(Search(75, (1, 1, 1), path(&[ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y] /\ [x EXCEPT ![m] = 5] = x"#,
        "",
        &[],
        All(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y] /\ [x EXCEPT ![m] = 5] = x"#,
        "VIEW W",
        &[],
        Interpreted(Search(255, (2, 1, 1), path(&[ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = <<[s \in SUBSET {1} |-> 0]>>
Next == y < 2 /\ y' = y + 1 /\ x' = [x EXCEPT ![1][m] = 5]"#,
        "",
        &[],
        All(holds(3, 3, 3)),
    );
    exercise(
        r#"CONSTANT a
VARIABLES x, y
Sym == Permutations({m, a})
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [x EXCEPT ![m] = 5]"#,
        "SYMMETRY Sym\nCONSTANTS a = a",
        &[],
        All(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Inv == ENABLED (x' = [x EXCEPT ![m] = 5] /\ y' = y)"#,
        "INVARIANT Inv",
        &[],
        All(holds(3, 3, 3)),
    );
}

#[test]
fn empty_and_multi_argument_graphs_keep_their_key_checks() {
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x \in {<<>>, [s \in {{1}} |-> 0]}
Next == y < 2 /\ y' = y + 1 /\ x' = [x EXCEPT ![{1}] = 5]"#,
        "",
        &[],
        Interpreted(Search(75, (2, 2, 1), path(&["<<>>"]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x \in {[s \in {t \in SUBSET {1} : FALSE} |-> 0], [s \in {{1}} |-> 0]}
Next == y < 2 /\ y' = y + 1 /\ x' = [x EXCEPT ![m] = 5]"#,
        "",
        &[],
        Interpreted(holds(6, 6, 3)),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1}, t \in {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [x EXCEPT ![<<{}, 1, 2>>] = 5]"#,
        "VIEW W",
        &[],
        Interpreted(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [x EXCEPT ![{7}] = 5, ![{1}] = 1 \div 0]"#,
        "VIEW W",
        &[],
        All(Search(255, (1, 1, 1), path(&[ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [x EXCEPT ![{"a"}] = 5]"#,
        "VIEW W",
        &[],
        Interpreted(Search(75, (1, 1, 1), path(&[ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x \in {<<>>, [s \in {{1}} |-> 0]}
Next == y < 2 /\ y' = y + 1 /\ x' = IF DOMAIN x = {} THEN x ELSE [x EXCEPT ![m] = 5]"#,
        "",
        &[],
        All(holds(6, 6, 3)),
    );
}

/// The VIEW leaves `x` out, so TLC never builds the function and tests the key against each part of
/// its domain. A part without a member shows no key and still tests one
#[test]
fn an_update_of_a_stored_function_tests_every_part_of_its_domain() {
    let body = |domain: &str, key: &str| {
        format!(
            r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in {domain} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = IF y = 0 THEN [s \in {domain} |-> y] ELSE [x EXCEPT ![{key}] = y]"#
        )
    };
    for (domain, key) in [
        ("SUBSET {1}", "{2}"),
        (r"(SUBSET {1}) \cup (SUBSET {2})", "{3}"),
        (r"{{1}} \cup (SUBSET {2})", "{2}"),
        (r"{s \in SUBSET {1, 2} : s # {}}", "{}"),
        (r"(SUBSET {1, 2}) \ (SUBSET {1})", "{2}"),
        (r"(SUBSET {1, 2}) \cap (SUBSET {1})", "{1}"),
    ] {
        exercise(&body(domain, key), "VIEW W", &[], All(holds(3, 3, 3)));
    }
    for (domain, key) in [
        ("SUBSET {1}", "m"),
        (r"(SUBSET {1}) \cup ([{1} -> {0}] \ [{1} -> {0}])", "{2}"),
        (r"(SUBSET {1}) \cup [{1} -> {}]", "{2}"),
        (r"(SUBSET {1}) \cup (SUBSET ({1} \X {}))", "{2}"),
    ] {
        let want = Search(75, (2, 2, 2), path(&[ZERO, ZERO]));
        exercise(&body(domain, key), "VIEW W", &[], Interpreted(want));
    }
}

#[test]
fn initial_action_arguments_do_not_reuse_partial_bindings() {
    exercise(
        r#"VARIABLE x
Apply(f) == f[{}] /\ f[{}]
Init == Apply([i \in SUBSET {1} |-> x = 0 \/ x = 1])
Next == UNCHANGED x"#,
        "",
        &[],
        Interpreted(Search(75, (0, 0, 0), vec![])),
    );
    exercise(
        r#"VARIABLE x
Apply(f) == f[{}]
Init == Apply([i \in SUBSET {1} |-> x = 0 \/ x = 1])
Next == UNCHANGED x"#,
        "",
        &[],
        Interpreted(holds(2, 4, 1)),
    );
    exercise(
        r#"VARIABLE x
f[i \in SUBSET {1}] == x = 0 \/ x = 1
Init == f[{}] /\ f[{}]
Next == UNCHANGED x"#,
        "",
        &[],
        Interpreted(holds(2, 4, 1)),
    );
    exercise(
        r#"VARIABLE x
Init == LET f == [i \in SUBSET {1} |-> x = 0 \/ x = 1] IN f[{}] /\ f[{}]
Next == UNCHANGED x"#,
        "",
        &[],
        Interpreted(holds(2, 4, 1)),
    );
    exercise(
        r#"VARIABLE x
Apply(f) == f /\ f
Init == Apply(x = 0 \/ x = 1)
Next == UNCHANGED x"#,
        "",
        &[],
        All(holds(2, 4, 1)),
    );
    exercise(
        r#"VARIABLE x
Apply(f) == f[1] /\ f[1]
Init == Apply([i \in {1} |-> x = 0 \/ x = 1])
Next == UNCHANGED x"#,
        "",
        &[],
        Interpreted(Search(75, (0, 0, 0), vec![])),
    );
}

#[test]
fn successor_action_arguments_do_not_reuse_partial_bindings() {
    for (defs, expected) in [
        (
            r"A(f) == LET g == f IN g[{}] /\ f[{}]",
            Interpreted(Search(75, (1, 1, 1), vec![json!({"x": "0"})])),
        ),
        (
            "B(g) == g[{}]\nA(f) == B(f) /\\ B(f)",
            Interpreted(Search(75, (1, 1, 1), vec![json!({"x": "0"})])),
        ),
        (
            r"A(f) == (IF TRUE THEN f ELSE f)[{}] /\ f[{}]",
            Interpreted(Search(75, (1, 1, 1), vec![json!({"x": "0"})])),
        ),
        (
            r"A(f) == (IF TRUE THEN f ELSE f)[{}]",
            Interpreted(holds(2, 3, 2)),
        ),
        (r"A(f) == f[{}] /\ x' = 1", Interpreted(holds(2, 3, 2))),
    ] {
        let body = format!(
            r"VARIABLE x
{defs}
Init == x = 0
Next == A([i \in SUBSET {{1}} |-> x' = 1])"
        );
        exercise(&body, "", &[], expected);
    }
    exercise(
        r#"VARIABLE x
A(f) == f[{}] /\ f[{}]
Init == x = 0
Next == A([i \in SUBSET {1} |-> x' = 1])"#,
        "",
        &[],
        Interpreted(Search(75, (1, 1, 1), vec![json!({"x": "0"})])),
    );
    exercise(
        r#"VARIABLE x
A(f) == f[{}] /\ x = 0
Init == A([i \in SUBSET {1} |-> x = 0])
Next == UNCHANGED x"#,
        "",
        &[],
        Interpreted(holds(1, 2, 1)),
    );
    exercise(
        r#"VARIABLE x
A(f, g) == f[{}] /\ g[{}]
Init == A([i \in SUBSET {1} |-> x = 0], [i \in SUBSET {1} |-> x = 0])
Next == UNCHANGED x"#,
        "",
        &[],
        Interpreted(holds(1, 2, 1)),
    );
    exercise(
        r#"VARIABLES x, y
A(f) == f[{}] /\ f[{}] /\ y = 0
Init == A([i \in SUBSET {1} |-> x = 0])
Next == UNCHANGED <<x, y>>"#,
        "",
        &[],
        Interpreted(holds(1, 2, 1)),
    );
    exercise(
        r#"VARIABLE x
A(f) == f[{}] /\ f[{1}]
Init == A([i \in SUBSET {1} |-> x = 0])
Next == UNCHANGED x"#,
        "",
        &[],
        Interpreted(Search(75, (0, 0, 0), vec![])),
    );
    exercise(
        r#"VARIABLE x
A(f) == x = 0 /\ f[{}] /\ f[{}]
Init == A([i \in SUBSET {1} |-> x = 0])
Next == UNCHANGED x"#,
        "",
        &[],
        All(holds(1, 2, 1)),
    );
}

#[test]
fn continued_search_keeps_its_first_witness() {
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 4 /\ y' = y + 1 /\ x' = IF y = 2 THEN [x EXCEPT ![m] = 1] ELSE x
Inv == y # 2"#,
        "VIEW W\nINVARIANT Inv",
        &["--continue", "--skip-liveness"],
        Interpreted(Search(12, (5, 5, 5), path(&[ZERO, ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 4 /\ y' = y + 1 /\ x' = IF y = 2 THEN [x EXCEPT ![m] = 1] ELSE [s \in SUBSET {1} |-> y]
Inv == y # 2"#,
        "VIEW W\nINVARIANT Inv",
        &["--continue", "--skip-liveness"],
        Interpreted(Search(12, (5, 5, 5), path(&[ZERO, ZERO, ONE]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 4 /\ y' = y + 1 /\ x' = IF y = 1 THEN [x EXCEPT ![m] = 1] ELSE [s \in SUBSET {1} |-> y]
Inv == y # 1"#,
        "VIEW W\nINVARIANT Inv",
        &["--continue", "--skip-liveness"],
        Interpreted(Search(12, (5, 5, 5), path(&[ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 4 /\ y' = y + 1 /\ x' = IF y = 3 THEN [x EXCEPT ![m] = 1] ELSE x
Inv == y # 1"#,
        "VIEW W\nINVARIANT Inv",
        &["--continue", "--skip-liveness"],
        Interpreted(Search(12, (5, 5, 5), path(&[ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 4 /\ y' = y + 1 /\ x' = IF y = 2 THEN [x EXCEPT ![m] = 1] ELSE x
Inv == y # 3"#,
        "VIEW W\nINVARIANT Inv",
        &["--continue", "--skip-liveness"],
        Interpreted(Search(75, (3, 3, 3), path(&[ZERO, ZERO, ZERO]))),
    );
}

#[test]
fn printing_the_initial_state_precedes_error_replay() {
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [x EXCEPT ![m] = 1]"#,
        "VIEW W",
        &[],
        Interpreted(Search(255, (2, 1, 1), path(&[ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = IF y = 1 THEN [x EXCEPT ![m] = 1] ELSE x"#,
        "VIEW W",
        &[],
        Interpreted(Search(75, (2, 2, 2), path(&[ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = IF y = 2 THEN x[7] ELSE x"#,
        "VIEW W",
        &[],
        All(Search(75, (3, 3, 3), path(&[ZERO, ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x[7]"#,
        "VIEW W",
        &[],
        All(Search(75, (1, 1, 1), path(&[ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == [x EXCEPT ![m] = 1] = x"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        Interpreted(Search(75, (1, 1, 1), path(&[ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Inv == y < 2 \/ [x EXCEPT ![m] = 1] = x"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        Interpreted(Search(76, (3, 3, 3), path(&[ZERO, ZERO, ONE]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> IF s = {} THEN 1 ELSE Assert(FALSE, "no")]
Next == y < 3 /\ y' = y + 1 /\ x' = [x EXCEPT ![m] = 1]"#,
        "VIEW W",
        &[],
        Interpreted(Search(
            75,
            (1, 1, 1),
            path(&[
                "[s \\in {{}, {1}} |-> <expression line 6, col 44 to line 6, col 84 of module Stored>]",
            ]),
        )),
    );
}

#[test]
fn invariants_on_pruned_states_still_see_lambdas() {
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Con == y < 1
Inv == [x EXCEPT ![m] = 5] = x"#,
        "CONSTRAINT Con\nINVARIANT Inv",
        &[],
        Interpreted(Search(75, (1, 2, 1), path(&[ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Con == y' < 1
Inv == [x EXCEPT ![m] = 5] = x"#,
        "ACTION_CONSTRAINT Con\nINVARIANT Inv",
        &[],
        Interpreted(Search(75, (1, 2, 1), path(&[ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1}, t \in {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1}, t \in {1} |-> y]
Con == y < 1
Inv == y = 0 \/ x[<<{}, 1, 2>>] = 0"#,
        "CONSTRAINT Con\nINVARIANT Inv",
        &[],
        Interpreted(holds(1, 2, 1)),
    );
    exercise(
        r#"VARIABLES x, y
Init == y = 0 /\ x = <<>>
Next == y < 2 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Con == y < 1
Inv == y = 0 \/ [x EXCEPT ![m] = 5] = x"#,
        "CONSTRAINT Con\nINVARIANT Inv",
        &[],
        Interpreted(Search(75, (1, 2, 1), path(&["<<>>", ZERO]))),
    );
}

#[test]
fn random_walks_and_depth_first_search_observe_different_domains() {
    let body = r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y] /\ [x EXCEPT ![m] = 5] = x"#;
    exercise(
        body,
        "",
        &[
            "--simulate",
            "--num-traces",
            "1",
            "--depth",
            "5",
            "--seed",
            "42",
        ],
        Interpreted(WalkError),
    );
    exercise(
        body,
        "",
        &["--dfid", "5", "--skip-liveness"],
        All(holds(4, 10, 4)),
    );
    let body = r#"VARIABLES x, y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> y]
Inv == [x EXCEPT ![m] = 5] = x"#;
    exercise(
        body,
        "INVARIANT Inv",
        &[
            "--simulate",
            "--num-traces",
            "1",
            "--depth",
            "5",
            "--seed",
            "42",
        ],
        Interpreted(WalkError),
    );
    exercise(
        body,
        "INVARIANT Inv",
        &["--dfid", "5", "--skip-liveness"],
        All(holds(4, 10, 4)),
    );
}

#[test]
fn symmetry_and_views_preserve_witness_values() {
    exercise(
        r#"VARIABLES x, y
CONSTANT a
Sym == Permutations({m, a})
W == y
Init == y = 0 /\ x = [s \in Nat |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nSYMMETRY Sym\nCONSTANTS a = a\nINVARIANT Inv",
        &[],
        Interpreted(Search(
            75,
            (0, 1, 1),
            path(&[r"[s \in Nat |-> <expression 0>]"]),
        )),
    );
    exercise(
        r#"VARIABLES x, y
CONSTANT a
Sym == Permutations({m, a})
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = x
Inv == y < 2"#,
        "VIEW W\nSYMMETRY Sym\nCONSTANTS a = a\nINVARIANT Inv",
        &[],
        All(Search(12, (3, 3, 3), path(&[ZERO, ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
CONSTANT a
Sym == Permutations({m, a})
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = IF y = 1 THEN [x EXCEPT ![m] = 1] ELSE x
Inv == y < 9"#,
        "VIEW W\nSYMMETRY Sym\nCONSTANTS a = a\nINVARIANT Inv",
        &[],
        Interpreted(holds(4, 4, 4)),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Con == y < 5
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> x[s] + 1]
Inv == x[{}] < 2"#,
        "VIEW W\nCONSTRAINT Con\nINVARIANT Inv",
        &[],
        All(Search(12, (3, 3, 3), path(&[ZERO, ONE, TWO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> x[s] + 1]
Inv == x[{}] < 2 \/ Assert(FALSE, "bad")"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(76, (3, 3, 3), path(&[ZERO, ONE, TWO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [s \in SUBSET {1} |-> x[s] + 1]
Inv == ENABLED (x' = [x EXCEPT ![{}] = 1] /\ y' = y) /\ y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(12, (3, 3, 3), path(&[ZERO, ONE, TWO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == <<y, x[{1}]>>
Init == y = 0 /\ x = [s \in SUBSET {1} |-> IF s = {} THEN 1 ELSE 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [x EXCEPT ![{1}] = @ + 1]
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(
            12,
            (3, 3, 3),
            path(&[UPDATED, ONE, "({} :> 1 @@ {1} :> 2)"]),
        )),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = [x EXCEPT ![CHOOSE d \in DOMAIN x : d = {}] = y]
Inv == y < 2"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(12, (3, 3, 3), path(&[ZERO, ZERO, UPDATED]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 3 /\ y' = y + 1 /\ x' = IF y = 1 THEN CHOOSE z \in {} : TRUE ELSE x
Inv == TRUE"#,
        "VIEW W\nINVARIANT Inv",
        &[],
        All(Search(75, (2, 2, 2), path(&[ZERO, ZERO]))),
    );
    exercise(
        r#"VARIABLES x, y
W == y
Init == y = 0 /\ x = [s \in SUBSET {1} |-> 0]
Next == y < 2 /\ y' = y + 1 /\ x' = x"#,
        "VIEW W",
        &[],
        All(holds(3, 3, 3)),
    );
}

#[test]
fn recursive_updates_retain_built_results() {
    exercise(
        r#"VARIABLES wmem, q
vmem == LET f[i \in 0 .. Len(q)] == IF i=0 THEN wmem ELSE IF q[i][2] = "Rd" THEN f[i-1] ELSE [f[i-1] EXCEPT ![q[i][1]] = 7] IN f[Len(q)]
Init == wmem \in [{1,2} -> {0}] /\ q = <<>>
Next == \/ Len(q) < 2 /\ \E a \in {1,2}, o \in {"Rd","Wr"} : q' = Append(q, <<a,o>>) /\ wmem' = wmem
        \/ Len(q) > 0 /\ q' = <<>> /\ wmem' = vmem"#,
        "",
        &[],
        All(holds(84, 161, 6)),
    );
    exercise(
        r#"VARIABLES wmem, q
vmem == LET f[i \in 0 .. Len(q)] == IF i=0 THEN wmem ELSE [f[i-1] EXCEPT ![q[i][1]] = 7] IN f[Len(q)]
Init == wmem \in [{1,2} -> {0}] /\ q = <<>>
Next == \/ Len(q) < 2 /\ \E a \in {1,2} : q' = Append(q, <<a>>) /\ wmem' = wmem
        \/ Len(q) > 0 /\ q' = <<>> /\ wmem' = [wmem EXCEPT ![1] = vmem[1]]"#,
        "",
        &[],
        All(holds(14, 25, 5)),
    );
    exercise(
        r#"VARIABLES cache, ctl
Init == cache = [p \in {1,2} |-> [a \in {1,2} |-> 0]] /\ ctl = 0
Next == ctl < 2 /\ ctl' = ctl + 1 /\ \E p, a \in {1,2} : cache' = [q \in {1,2} |-> IF p=q \/ cache[q][a] # 0 THEN [cache[q] EXCEPT ![a] = ctl] ELSE cache[q]]"#,
        "",
        &[],
        All(holds(6, 9, 3)),
    );
    exercise(
        r#"VARIABLES cache, ctl
vm == LET f[i \in 0 .. ctl] == IF i=0 THEN cache[1] ELSE [f[i-1] EXCEPT ![1] = i] IN f[ctl]
Init == cache = [p \in {1,2} |-> [a \in {1,2} |-> 0]] /\ ctl = 0
Next == ctl < 2 /\ ctl' = ctl + 1 /\ cache' = [cache EXCEPT ![1][2] = vm[1]]"#,
        "",
        &[],
        All(holds(3, 3, 3)),
    );
}

#[test]
fn applications_distinguish_graphs_from_their_entries() {
    exercise(
        r#"VARIABLES cache, ctl
vm == LET f[i \in 0 .. ctl] == IF i=0 THEN cache[1] ELSE [f[i-1] EXCEPT ![1] = i] IN f[ctl]
Init == cache = [p \in {1,2} |-> [a \in {1,2} |-> 0]] /\ ctl = 0
Next == ctl < 2 /\ ctl' = ctl + 1 /\ cache' = cache /\ vm[1] < 9"#,
        "",
        &[],
        All(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES cache, ctl
vm == LET f[i \in 0 .. ctl] == IF i=0 THEN cache ELSE [f[i-1] EXCEPT ![1] = i] IN f[ctl]
Init == cache = [a \in {1,2} |-> 0] /\ ctl = 0
Next == ctl < 2 /\ ctl' = ctl + 1 /\ cache' = [cache EXCEPT ![2] = vm[1]]"#,
        "",
        &[],
        All(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES cache, ctl
Init == cache = [p \in {1,2} |-> [a \in {1,2} |-> 0]] /\ ctl = 0
Next == ctl < 2 /\ ctl' = ctl + 1 /\ cache' = [cache EXCEPT ![1][2] = ctl]"#,
        "",
        &[],
        All(holds(3, 3, 3)),
    );
    exercise(
        r#"VARIABLES cache, ctl, w
vm == LET f[i \in 0 .. ctl] == IF i=0 THEN w ELSE [f[i-1] EXCEPT ![1] = i] IN f[ctl]
Init == cache = [p \in {1,2} |-> [a \in {1,2} |-> 0]] /\ ctl = 0 /\ w = [a \in {1,2} |-> 0]
Next == ctl < 2 /\ ctl' = ctl + 1 /\ cache' = [cache EXCEPT ![1][2] = vm[1]] /\ w' = w"#,
        "",
        &[],
        All(holds(3, 3, 3)),
    );
}

/// TLC evaluates the entries of an unbuilt function under the control that made it. One made to
/// be applied leaves a function inside it unbuilt too, and so does a recursive one. An update
/// at a key of another kind is then dropped, where a built function refuses it
#[test]
fn a_function_inside_one_made_for_an_application_stays_unbuilt() {
    let dropped = || Interpreted(holds(2, 2, 2));
    let refused = || Interpreted(Search(75, (1, 1, 1), path(&["0"])));
    let nested = r"[i \in 1..2 |-> [j \in 1..2 |-> 0]]";
    let in_let = |body: &str| format!("LET f == {nested} IN {body}");
    for (definitions, next, want) in [
        ("", in_let("<<f[1][1], [f EXCEPT ![1][m] = 3]>>"), dropped()),
        ("", in_let("<<[f EXCEPT ![1][m] = 3], f[1][1]>>"), refused()),
        (
            "",
            in_let("<<f[1][1], [f EXCEPT ![1] = [@ EXCEPT ![m] = 3]]>>"),
            dropped(),
        ),
        (
            "F(f) == <<f[1][1], [f EXCEPT ![1][m] = 3]>>",
            format!("F({nested})"),
            dropped(),
        ),
        (
            r"h[n \in 0..1] == IF n = 0 THEN [j \in 1..2 |-> 0] ELSE h[0]",
            "[h EXCEPT ![1][m] = 3]".into(),
            dropped(),
        ),
        (
            r"h[n \in 0..1] == [j \in 1..2 |-> 0]",
            "<<h[1][1], [h EXCEPT ![0][m] = 3]>>".into(),
            All(Search(75, (1, 1, 1), path(&["0"]))),
        ),
    ] {
        let body = format!(
            "VARIABLES x, y\n{definitions}\nInit == x = 0 /\\ y = 0\n\
             Next == y = 0 /\\ y' = 1 /\\ x' = {next}"
        );
        exercise(&body, "", &[], want);
    }
}
