//! Specs the compiled backends answer without the interpreter, each against TLC's counts and
//! output: an interval TLC holds unlisted, a record updated at a field chosen at run time, a
//! record set tested against records on several field sets, an interval whose ends a state
//! decides, a guarded counter of more values than the analysis lists, an invariant after one
//! that always fails and an action that applies a built function

#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, run};
use serde_json::Value;

const COMPILED: &[&str] = &["jit", "rustc"];
const ENGINES: &[&str] = &["jit", "rustc", "interp"];

/// Runs `module` on each of `engines`, each of which must answer itself, and gives each report
fn reports<'a>(
    engines: &[&'a str],
    name: &str,
    body: &str,
    cfg: &str,
    extra: &[&str],
) -> Vec<(&'a str, Value)> {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join(format!("{name}.tla"));
    let text = format!("---- MODULE {name} ----\n{body}\n====\n");
    std::fs::write(&spec, text).unwrap();
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    engines
        .iter()
        .map(|&backend| {
            let mut args = vec!["check", spec.to_str().unwrap(), "--cpu", "--json"];
            args.extend(["--cpu-backend", backend]);
            args.extend(extra);
            let v = json(&run(&args));
            assert_eq!(v["cpu_backend"], backend, "{name}: {v}");
            (backend, v)
        })
        .collect()
}

fn holds(name: &str, body: &str, cfg: &str, expected: (u64, u64, u64)) {
    holds_on(ENGINES, name, body, cfg, expected);
}

fn holds_on(engines: &[&str], name: &str, body: &str, cfg: &str, expected: (u64, u64, u64)) {
    for (backend, v) in reports(engines, name, body, cfg, &[]) {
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
    for (backend, v) in reports(ENGINES, "Later", body, cfg, &["--continue"]) {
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

const QUIET: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// A function over a powerset, which TLC keeps unbuilt until it fingerprints a state holding
/// it, of a body that holds in two ways
const UNBUILT: &str = r"[S \in SUBSET {1} |-> TRUE \/ TRUE]";

/// An action that applies a function TLC has built takes its one value, however many ways the
/// body holds
#[test]
fn an_action_takes_one_step_through_a_built_function() {
    let body = r"EXTENDS Naturals
VARIABLE x
F == [a \in 1..2, b \in 1..2 |-> TRUE \/ TRUE]
G == [a \in {i + 1 : i \in 1..2} |-> [b \in 1..2 |-> TRUE \/ TRUE]]
Init == x = 0
Next == F[1, 2] /\ G[2][1] /\ UNCHANGED x";
    holds("Built", body, QUIET, (1, 2, 1));
}

/// A record, tuple or function TLC built gives its one value whatever unbuilt functions it
/// holds beside it, also under a VIEW, which leaves them unbuilt
#[test]
fn an_action_takes_one_step_past_an_unused_unbuilt_function() {
    let body = format!(
        r#"VARIABLE x
Init == x = [yes |-> TRUE, unused |-> {UNBUILT}]
Next == x["yes"] /\ UNCHANGED x
V == 1"#
    );
    let view = format!("{QUIET}VIEW V\n");
    // the interpreter refuses every function of a state it cannot prove built
    holds_on(COMPILED, "Unused", &body, &view, (1, 2, 1));
    let body = format!(
        r#"EXTENDS Naturals
VARIABLE x
G == [c \in {{"a"}} |-> [f |-> [i \in 1..2 |-> TRUE], g |-> {UNBUILT}]]
Init == x = [f |-> [i \in 1..2 |-> TRUE], g |-> {UNBUILT}]
Next == x.f[1] /\ G["a"]["f"][2] /\ UNCHANGED x
V == 1"#
    );
    holds_on(COMPILED, "Beside", &body, &view, (1, 2, 1));
}

/// Under a SYMMETRY alone TLC fingerprints the state or permutes all of it, either of which
/// builds the functions it holds
#[test]
fn an_action_takes_one_step_through_a_function_a_symmetric_state_holds() {
    let body = format!(
        r"EXTENDS TLC, Naturals
CONSTANTS A, B
VARIABLES a, x
Sym == Permutations({{A, B}})
Init == a \in {{A, B}} /\ x = {UNBUILT}
Next == x[{{}}] /\ UNCHANGED <<a, x>>"
    );
    let cfg = format!("{QUIET}CONSTANTS A = A B = B\nSYMMETRY Sym\n");
    holds_on(COMPILED, "Symmetric", &body, &cfg, (1, 3, 1));
}

/// A function chosen from a set a constant holds is built, and one read for its value steps
/// once either way
#[test]
fn an_action_takes_one_step_through_a_chosen_built_function() {
    let body = r"EXTENDS Naturals
VARIABLE x
S == {[b \in 1..2 |-> TRUE \/ TRUE]}
Init == x = 0
Next == /\ (CHOOSE f \in S : TRUE)[1]
        /\ (CHOOSE f \in {[b \in 1..2 |-> TRUE \/ TRUE]} : TRUE)[1] = TRUE
        /\ UNCHANGED x";
    holds_on(COMPILED, "Chosen", body, QUIET, (1, 2, 1));
}

/// Fingerprinting a state builds the functions it holds, at any depth
#[test]
fn an_action_takes_one_step_through_a_function_a_state_holds() {
    let body = format!(
        r"EXTENDS Naturals
VARIABLE x
Init == x = [q \in 1..2 |-> {UNBUILT}]
Next == x[1][{{}}] /\ UNCHANGED x"
    );
    // the interpreter refuses every function of a state it cannot prove built
    holds_on(COMPILED, "Held", &body, QUIET, (1, 2, 1));
}

/// A constructor an action applies there steps once for each way its body holds
#[test]
fn an_action_walks_the_body_of_a_constructor_it_applies() {
    let body = format!(
        r"VARIABLE x
Init == x = 0
Next == LET F == {UNBUILT} IN F[{{}}] /\ UNCHANGED x"
    );
    holds("Walked", &body, QUIET, (1, 3, 1));
}

/// Applying an unbuilt function for its value takes one step
#[test]
fn an_unbuilt_function_read_for_its_value_steps_once() {
    let body = format!(
        r"EXTENDS Naturals
VARIABLE x
F == {UNBUILT}
Init == x = 0
Next == x < 2 /\ F[{{}}] = TRUE /\ x' = IF F[{{1}}] THEN x + 1 ELSE x"
    );
    holds("Read", &body, QUIET, (3, 3, 3));
}

/// `getInitStatesAppl` evaluates the function an initial predicate applies with `KeepLazy`
/// clear, so TLC builds one constructed anywhere in it and takes its one value
#[test]
fn an_initial_predicate_applies_a_function_tlc_builds_in_place() {
    let body = r"EXTENDS Naturals
VARIABLE x
Init == (CHOOSE f \in {[b \in 1..2 |-> TRUE \/ TRUE]} : TRUE)[1] /\ x = 0
Next == UNCHANGED x";
    holds_on(COMPILED, "InitChosen", body, QUIET, (1, 2, 1));
    let body = format!(
        r"EXTENDS Naturals
VARIABLE x
F == TRUE \/ TRUE
Id(f) == f
Init == /\ (CHOOSE r \in [a : {{[b \in 1..2 |-> F]}}, unused : {{{UNBUILT}}}] : TRUE).a[1]
        /\ (CHOOSE f \in UNION {{{{[b \in 1..2 |-> F]}}}} : TRUE)[1]
        /\ (CHOOSE f \in {{g \in {{[b \in 1..2 |-> F]}} : g[2]}} : TRUE)[1]
        /\ (CHOOSE f \in {{[b \in 1..2 |-> F] : i \in {{1}}}} : TRUE)[1]
        /\ (CHOOSE f \in ({{[b \in 1..2 |-> F]}} \cup {{}}) \ {{}} : TRUE)[1]
        /\ (CHOOSE r \in {{[a |-> [b \in 1..2 |-> F]]}} : TRUE).a[1]
        /\ [[a |-> 0] EXCEPT !.a = [b \in 1..2 |-> F]].a[1]
        /\ (IF F THEN [b \in 1..2 |-> F] ELSE <<TRUE>>)[1]
        /\ (LET f == [b \in 1..2 |-> F] IN f)[1]
        /\ Id([b \in 1..2 |-> F])[1]
        /\ x = 0
Next == UNCHANGED x"
    );
    holds_on(COMPILED, "InitForms", &body, QUIET, (1, 2, 1));
}

/// A function read for its value steps once however TLC holds it, and an unbuilt one never
/// evaluates an entry no use asks for. Outside a target a function is built where it is made
#[test]
fn a_function_a_target_constructs_reads_as_its_value() {
    let body = format!(
        r"EXTENDS Naturals, FiniteSets
VARIABLE x
F == TRUE \/ TRUE
Fails == [n \in 1..2 |-> IF n = 1 THEN CHOOSE z \in {{}} : TRUE ELSE 5]
Only(f) == \E g \in {{f}} : g[1]
Init == x = 0
Next == /\ x = 0
        /\ \E r \in [a : {{[b \in 1..2 |-> F]}}, unused : {{{UNBUILT}}}] : r.a[1]
        /\ \E g \in {{LET f == [b \in 1..2 |-> F] IN f}} : g[1]
        /\ Only([b \in 1..2 |-> F])
        /\ (CHOOSE r \in [a : {{[b \in 1..2 |-> F]}}, c : {{0}}] : TRUE).a[1] = TRUE
        /\ (CHOOSE t \in {{[b \in 1..2 |-> F]}} \X {{0}} : TRUE)[1][1] = TRUE
        /\ (IF x = 0 THEN [b \in 1..2 |-> F] ELSE <<TRUE>>)[1] = TRUE
        /\ <<\A e \in {{1}} : Cardinality(DOMAIN Fails) = 2>>[1] = TRUE
        /\ x' = <<Cardinality(DOMAIN Fails)>>[1]"
    );
    holds_on(COMPILED, "ValueForms", &body, QUIET, (2, 2, 2));
}

/// TLC evaluates an argument when an operator first reads it. An initial predicate that
/// applies it leaves `KeepLazy` clear, so TLC builds the function, and a constant is built at
/// startup whatever reads it
#[test]
fn an_initial_predicate_applies_an_argument_tlc_builds() {
    let body = r"EXTENDS Naturals
VARIABLE x
Op(f) == f[1] /\ x = 0
Init == Op([b \in {1, 2} |-> TRUE \/ TRUE])
Next == UNCHANGED x";
    holds_on(COMPILED, "InitOpArgSet", body, QUIET, (1, 2, 1));
    let body = r"EXTENDS Naturals
VARIABLE x
F == TRUE \/ TRUE
K == [b \in {1, 2} |-> F]
Apply(g) == g[1]
Same(g) == g = g
Nested(f) == Same(f) /\ Apply(f)
Arms(f) == IF F THEN (CASE F -> f[1] [] OTHER -> f[2]) ELSE f[2]
Bound(f) == (\E i \in {1} : f[i]) /\ (\A i \in 1..2 : f[i]) /\ (F => f[1])
Named(f) == LET g == f IN g[1]
Held(f) == \E g \in {f} : g[1]
Constant(f) == (f[1] = TRUE) /\ <<DOMAIN f>>[1] = {1, 2} /\ f[1]
Init == /\ Nested([b \in {1, 2} |-> F])
        /\ Arms([b \in {1, 2} |-> F])
        /\ Bound([b \in {1, 2} |-> F])
        /\ Named([b \in {1, 2} |-> F])
        /\ Held([b \in {1, 2} |-> F])
        /\ Constant(K)
        /\ x = 0
Next == Constant(K) = TRUE /\ (\E g \in {K} : g[1]) /\ UNCHANGED x";
    holds_on(COMPILED, "InitArguments", body, QUIET, (1, 2, 1));
}
