//! An entry of `[t \in T |-> e]` that raises, where `T` is a parameter, a LET definition or a
//! bound name, on the interpreter, a cold default check and both forced CPU compilers. TLC
//! builds the entries of a function on a listed domain as it evaluates the constructor, and
//! none on a domain it holds unlisted, such as a `SUBSET`. Every exit and count is that of TLC
//! 2026.12.27.024851 (rev `faafd17`) with `-workers 1`

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};

/// The engines that start without compiling a runner. `rustc` takes one model of each outcome
const ENGINES: [&str; 3] = ["interp", AUTO_COLD, "jit"];

/// The engines that evaluate every domain here. The forced compilers refuse some of them
const INTERPRETED: [&str; 2] = ["interp", AUTO_COLD];

#[derive(Clone, Copy, Debug)]
enum Want {
    /// Exit 75 computing the first successor, from the one initial state
    DivisionByZero,
    /// Both states found, with no error
    Passed,
    /// Passed by the interpreter and the default check, which falls back to it. The forced
    /// compilers build every entry where the whole function is asked for, so they refuse one TLC
    /// holds unbuilt
    PassedUnbuilt,
}

fn check(name: &str, definitions: &str, guard: &str, want: Want) {
    check_on(&ENGINES, name, definitions, guard, want);
}

/// Checks on `engines` a counter whose one step is guarded by `guard`, beside `definitions`
fn check_on(engines: &[&str], name: &str, definitions: &str, guard: &str, want: Want) {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let spec = dir.path().join(format!("{name}.tla"));
    std::fs::write(
        &spec,
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nn == 0\n{definitions}\nInit == x = 0\nNext == x < 1 /\\ ({guard}) /\\ x' = x + 1\n====\n"
        ),
    )
    .expect("write the spec");
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    let spec = spec.to_str().expect("a utf-8 path");

    for &engine in engines {
        let out = run(&["check", spec, "--cpu", "--cpu-backend", engine, "--json"]);
        let v = json(&out);
        let at = format!("{name} on {engine}: {v}");
        let (exit, result, totals) = match (want, engine) {
            (Want::DivisionByZero, _) => (75, "error", Some((1, 1, 1))),
            (Want::PassedUnbuilt, "jit" | "rustc") => (1, "stopped", None),
            (Want::Passed | Want::PassedUnbuilt, _) => (0, "ok", Some((2, 2, 2))),
        };
        assert_eq!(out.status.code(), Some(exit), "{at}");
        assert_eq!(v["exit_code"], exit, "{at}");
        assert_eq!(v["result"], result, "{at}");
        let Some(totals) = totals else {
            assert_eq!(v["error"]["reason"], "unsupported", "{at}");
            for part in ["stats", "stopped_bfs", "compiled_bfs", "trace"] {
                assert!(v[part].is_null(), "{part}: {at}");
            }
            continue;
        };
        assert_eq!(counts(&v), totals, "{at}");
        if exit == 0 {
            assert!(v["error"].is_null(), "{at}");
            continue;
        }
        assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
        assert_eq!(
            v["error"]["message"], r"The second argument of \div is 0.",
            "{at}"
        );
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 1, "{at}");
        assert_eq!(trace[0]["vars"]["x"], 0, "{at}");
    }
}

#[test]
fn an_entry_over_a_parameter_raises() {
    check(
        "FirstParameter",
        r"A(T) == [t \in T |-> t \div n]",
        "A({1, 2}) # <<>>",
        Want::DivisionByZero,
    );
    check(
        "SecondParameter",
        r"H(p, T) == [t \in T |-> t \div n]",
        "H(7, {1, 2}) # <<>>",
        Want::DivisionByZero,
    );
}

#[test]
fn an_entry_over_a_let_definition_raises() {
    check(
        "LetDefinition",
        "",
        r"LET S == {1, 2} IN [t \in S |-> t \div n] # <<>>",
        Want::DivisionByZero,
    );
}

#[test]
fn an_entry_over_a_bound_name_raises() {
    check(
        "BoundName",
        "",
        r"\E S \in {{1, 2}} : [t \in S |-> t \div n] # <<>>",
        Want::DivisionByZero,
    );
    check(
        "BoundTuple",
        "",
        r"\E <<z, S>> \in {<<7, {1, 2}>>} : [t \in S |-> t \div n] # <<>>",
        Want::DivisionByZero,
    );
}

#[test]
fn an_entry_over_several_bounds_raises() {
    check(
        "SecondBound",
        r"A(T) == [a \in {1}, t \in T |-> t \div n]",
        "A({1, 2}) # <<>>",
        Want::DivisionByZero,
    );
    check(
        "NestedConstructor",
        r"H(p, T) == [t \in T |-> [u \in T |-> u \div n]]",
        "H(7, {1, 2}) # <<>>",
        Want::DivisionByZero,
    );
}

#[test]
fn an_unlisted_domain_builds_no_entry() {
    check(
        "UnlistedParameter",
        r"H(p, T) == [t \in T |-> 1 \div n]",
        "DOMAIN H(7, SUBSET {1}) # {}",
        Want::PassedUnbuilt,
    );
    check(
        "UnlistedApplied",
        r"H(p, T) == [t \in T |-> IF t = {} THEN 5 ELSE 1 \div n]",
        "H(7, SUBSET {1})[{}] = 5",
        Want::Passed,
    );
    check(
        "UnlistedBoundName",
        "",
        r"\E S \in {SUBSET {1}} : DOMAIN [t \in S |-> 1 \div n] # {}",
        Want::PassedUnbuilt,
    );
}

/// The listed twins of the guards above: reading the domain alone still builds every entry
#[test]
fn a_listed_domain_builds_every_entry() {
    check(
        "ListedParameter",
        r"H(p, T) == [t \in T |-> t \div n]",
        "DOMAIN H(7, {1, 2}) # {}",
        Want::DivisionByZero,
    );
    check(
        "ListedValid",
        r"H(p, T) == [t \in T |-> t \div 1]",
        "H(7, {1, 2}) = <<1, 2>>",
        Want::Passed,
    );
}

#[test]
fn raises_and_refuses_as_the_jit_does_on_rustc() {
    for backend in crate::harness::active_backends(&["rustc"]) {
        check_on(
            &[backend],
            "RustcParameter",
            r"H(p, T) == [t \in T |-> t \div n]",
            "H(7, {1, 2}) # <<>>",
            Want::DivisionByZero,
        );
        check_on(
            &[backend],
            "RustcUnlisted",
            r"H(p, T) == [t \in T |-> 1 \div n]",
            "DOMAIN H(7, SUBSET {1}) # {}",
            Want::PassedUnbuilt,
        );
    }
}

/// A domain written as something other than the set it comes to is listed where its value is
#[test]
fn an_entry_over_a_domain_known_only_by_its_value_raises() {
    for (name, domain) in [
        ("FilteredBoundName", r"{y \in S : TRUE}"),
        ("UnionOfListed", "UNION {S, {3}}"),
        ("FunctionResult", "[a |-> S].a"),
    ] {
        check(
            name,
            "",
            &format!(r"\E S \in {{{{1, 2}}}} : [t \in ({domain}) |-> t \div n] # <<>>"),
            Want::DivisionByZero,
        );
    }
    check_on(
        &INTERPRETED,
        "Conditional",
        "",
        r"[t \in (IF x = 0 THEN {1, 2} ELSE {}) |-> t \div n] # <<>>",
        Want::DivisionByZero,
    );
    check(
        "UnlistedConditional",
        "",
        r"DOMAIN [t \in (IF x = 0 THEN SUBSET {1} ELSE {}) |-> 1 \div n] # {}",
        Want::PassedUnbuilt,
    );
}

#[test]
fn an_entry_over_a_state_variable_raises_outside_the_function_it_applies() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let spec = dir.path().join("StateDomain.tla");
    std::fs::write(
        &spec,
        r"---- MODULE StateDomain ----
EXTENDS Naturals
VARIABLES acked, log
Init == acked = {} /\ log = [m \in {1} |-> 10]
Next == /\ [m \in acked |-> log[m]] \in [acked -> {10}]
        /\ \E m \in {1, 2} \ acked : acked' = acked \cup {m}
        /\ UNCHANGED log
====
",
    )
    .expect("write the spec");
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    let spec = spec.to_str().expect("a utf-8 path");

    for engine in INTERPRETED {
        let out = run(&["check", spec, "--cpu", "--cpu-backend", engine, "--json"]);
        let v = json(&out);
        let at = format!("{engine}: {v}");
        assert_eq!(out.status.code(), Some(75), "{at}");
        assert_eq!(counts(&v), (4, 4, 3), "{at}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
        let message = v["error"]["message"].as_str().expect("an error message");
        assert!(
            message.contains("to argument 2, which is not in the domain of the function"),
            "{at}"
        );
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 2, "{at}");
        assert_eq!(trace[1]["vars"]["acked"], serde_json::json!([2]), "{at}");
    }
}
