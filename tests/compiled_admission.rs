//! Specs the compiled backends answer without the interpreter, each against TLC's counts and
//! output: an interval TLC holds unlisted, a record updated at a field chosen at run time, a
//! record set tested against records on several field sets, an interval whose ends a state
//! decides, a guarded counter of more values than the analysis lists and an invariant after
//! one that always fails

#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, run};
use serde_json::Value;

/// Runs `module` on every CPU engine, each of which must answer itself, and gives each report
fn reports(name: &str, body: &str, cfg: &str, extra: &[&str]) -> Vec<(&'static str, Value)> {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join(format!("{name}.tla"));
    let text = format!("---- MODULE {name} ----\n{body}\n====\n");
    std::fs::write(&spec, text).unwrap();
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    ["jit", "rustc", "interp"]
        .map(|backend| {
            let mut args = vec!["check", spec.to_str().unwrap(), "--cpu", "--json"];
            args.extend(["--cpu-backend", backend]);
            args.extend(extra);
            let v = json(&run(&args));
            assert_eq!(v["cpu_backend"], backend, "{name}: {v}");
            (backend, v)
        })
        .to_vec()
}

fn holds(name: &str, body: &str, cfg: &str, expected: (u64, u64, u64)) {
    for (backend, v) in reports(name, body, cfg, &[]) {
        assert_eq!(v["result"], "ok", "{name} {backend}: {v}");
        assert_eq!(v["exit_code"], 0, "{name} {backend}");
        assert_eq!(counts(&v), expected, "{name} {backend}");
        assert!(v["trace"].is_null() && v["error"].is_null());
    }
}

/// An interval equals, orders and hashes as the enumeration of its members, whether a
/// definition or the configuration names it, and an empty one equals the empty set
#[test]
fn an_interval_startup_keeps_compares_as_its_members() {
    holds(
        "Intervals",
        r"EXTENDS Integers, Sequences, FiniteSets
CONSTANTS S, E, m
VARIABLE x
D == 1..3
Init == x = 0
Next == x < 6 /\ x' = x + 1
Equal == D = {1,2,3} /\ {3,1,2} = D /\ S = 1..2 /\ E = 5..4 /\ E = {}
Nested == {D, {1,2}} = {{1,2,3}, 1..2} /\ UNION {D, {4}} = 1..4
Updated == LET F == [i \in D |-> i + x] IN
           [F EXCEPT ![2] = 9] = <<1 + x, 9, 3 + x>> /\ DOMAIN F = D /\ [i \in E |-> i] = <<>>
Ordered == Cardinality(D \cup {x}) \in 3..4 /\ (CHOOSE y \in {D, 2..3} : TRUE) = 2..3
Member == /\ m \notin D /\ <<>> \in [E -> {1}] /\ x \in 0..6
          /\ [i \in D |-> i + x] \in [D -> 0..x + 3]",
        "CONSTANTS S = {1,2} E = {} m = m\nINIT Init\nNEXT Next\n\
         INVARIANTS Equal Nested Updated Ordered Member\nCHECK_DEADLOCK FALSE\n",
        (7, 7, 7),
    );
}

/// `[r EXCEPT ![k] = v]` replaces the field `k` names at run time and leaves a record with no
/// such field as it is
#[test]
fn a_record_is_updated_at_a_field_chosen_at_run_time() {
    holds(
        "FieldKey",
        r#"EXTENDS Naturals
VARIABLES o, i
K == <<"a", "b", "c">>
Init == o = [k \in {"a", "b"} |-> 0] /\ i = 1
Next == i <= 3 /\ i' = i + 1 /\ o' = [o EXCEPT ![K[i]] = i]
Kept == i = 4 => o = [a |-> 1, b |-> 2]"#,
        "INIT Init\nNEXT Next\nINVARIANT Kept\nCHECK_DEADLOCK FALSE\n",
        (4, 4, 4),
    );
}

/// A record set answers false for a record on other fields, whichever fields a member of the
/// state's set has
#[test]
fn a_record_set_tests_records_on_several_field_sets() {
    holds(
        "FieldSets",
        r"EXTENDS Naturals
VARIABLE ps
Init == ps = {[id |-> 0], [id |-> 1, ack |-> TRUE], [id |-> 2, z |-> 1]}
Next == \E p \in ps : ps' = ps \ {p}
Typed == \A p \in ps :
           p \in ([id : 0..5] \cup [id : 0..5, ack : BOOLEAN] \cup [id : 2..2, z : {1}])
Bare == \A p \in ps : (p \in [id : 0..5]) = (p.id = 0)",
        "INIT Init\nNEXT Next\nINVARIANTS Typed Bare\nCHECK_DEADLOCK FALSE\n",
        (8, 13, 4),
    );
}

/// Under `--continue` an invariant every state breaks does not hide the ones after it from
/// the compiler, which still compiles them, and TLC names only the first a state breaks
#[test]
fn an_invariant_after_one_that_always_fails_is_compiled() {
    let body = r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Never == x < 0
Later == x # 2";
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS Never Later\nCHECK_DEADLOCK FALSE\n";
    for (backend, v) in reports("Later", body, cfg, &["--continue"]) {
        assert_eq!(v["result"], "violation", "{backend}: {v}");
        assert_eq!(counts(&v), (4, 4, 4), "{backend}");
        let broken = v["violations"].as_array().expect("violations");
        assert!(!broken.is_empty(), "{backend}: {v}");
        for violation in broken {
            assert_eq!(violation["name"], "Never", "{backend}: {v}");
        }
    }
}

/// A counter that wraps at its guard's limit needs no more room than that limit, however many
/// values it takes
#[test]
fn a_guarded_counter_past_the_exact_limit_is_answered() {
    holds(
        "Wrap",
        r"EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES x, y
Init == x = a /\ y = 0
Next == \/ y < 600 /\ y' = y + 1 /\ x' = x
        \/ y = 600 /\ y' = 0 /\ x' = b
Inv == ~(x = b /\ y = 0)
Perms == Permutations({a, b})",
        "CONSTANTS a = a b = b\nSYMMETRY Perms\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        (601, 602, 601),
    );
}

/// An interval whose ends a state decides gives a successor for each member, and is empty
/// where the ends cross
#[test]
fn an_interval_a_state_bounds_gives_each_member() {
    holds(
        "Ends",
        r"EXTENDS Integers
VARIABLES x, y
Init == x = 2 /\ y = 0
Next == x < 6 /\ x' = x + 2 /\ \E i \in x - 3 .. 4 : y' = i
Held == y \in -1..4 /\ (x .. 3 = {}) = (x > 3)",
        "INIT Init\nNEXT Next\nINVARIANT Held\nCHECK_DEADLOCK FALSE\n",
        (11, 31, 3),
    );
}
