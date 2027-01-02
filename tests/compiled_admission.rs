//! Specs the compiled backends answer without the interpreter, each against TLC's counts and
//! output: an interval TLC holds unlisted, a record updated at a field chosen at run time, a
//! record set tested against records on several field sets, an interval whose ends a state
//! decides, a guarded counter of more values than the analysis lists, an invariant after one
//! that always fails, an action that applies a built function and functions, records and
//! sequences of more values than the analysis lists, known key by key, an error in an entry of a
//! function TLC builds, an operand that is no integer, and a large product with an empty factor

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};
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
    crate::harness::active_backends(engines)
        .into_iter()
        .map(|backend| {
            let mut args = vec!["check", spec.to_str().unwrap(), "--cpu", "--json"];
            args.extend(["--cpu-backend", backend]);
            args.extend(extra);
            let v = json(&run(&args));
            let answered = if backend == AUTO_COLD {
                "interp"
            } else {
                backend
            };
            assert_eq!(v["cpu_backend"], answered, "{name}: {v}");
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

/// The interpreter answers `module` and each compiled backend declines it as `unsupported`
fn interpreted(name: &str, body: &str, cfg: &str, expected: (u64, u64, u64)) {
    holds_on(&["interp", AUTO_COLD], name, body, cfg, expected);
    declined(name, body, cfg, "unsupported");
}

/// Each compiled backend stops on `module` for `reason` before it gives any part of an answer
fn declined(name: &str, body: &str, cfg: &str, reason: &str) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join(format!("{name}.tla"));
    std::fs::write(&spec, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    let spec = spec.to_str().unwrap();
    for backend in crate::harness::active_backends(COMPILED) {
        let args = ["check", spec, "--cpu", "--json", "--cpu-backend", backend];
        let v = json(&run(&args));
        assert_eq!(v["result"], "stopped", "{name} {backend}: {v}");
        assert_eq!(v["error"]["reason"], reason, "{name} {backend}: {v}");
        for answer in ["stats", "stopped_bfs", "compiled_bfs", "violation", "trace"] {
            assert!(v[answer].is_null(), "{name} {backend}: {v}");
        }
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
    interpreted("Built", body, QUIET, (1, 2, 1));
}

/// TLC computes a constant definition at startup, which builds the functions its entries hold,
/// so an action steps once through one, whatever entry it reads and inside a record too. A
/// definition that reads the state, or one entry of which fails, it leaves uncomputed: it walks
/// the function it reads from that one as an action, once for each way its body holds
#[test]
fn an_action_walks_an_entry_only_where_startup_did_not_compute_its_definition() {
    let body = |def: &str, step: &str| {
        format!(
            "EXTENDS Naturals\nVARIABLE x\nF(b) == [i \\in 1..2 |-> b \\/ b]\n\
             G == [a \\in {{0, 2}} |-> {def}]\nInit == x = 1\nNext == {step} /\\ UNCHANGED x"
        )
    };
    let computed = [
        ("F(TRUE)", "G[2][1]"),
        ("F(TRUE)", "G[x + 1][1]"),
        ("[f |-> F(TRUE)]", "G[2].f[1]"),
    ];
    for (def, step) in computed {
        interpreted("Computed", &body(def, step), QUIET, (1, 2, 1));
    }
    let left = ["IF a = 0 THEN F(1 \\div a = 1) ELSE F(TRUE)", "F(x = 1)"];
    for def in left {
        interpreted("Left", &body(def, "G[2][1]"), QUIET, (1, 3, 1));
    }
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
    interpreted("Unused", &body, &view, (1, 2, 1));
    let body = format!(
        r#"EXTENDS Naturals
VARIABLE x
G == [c \in {{"a"}} |-> [f |-> [i \in 1..2 |-> TRUE], g |-> {UNBUILT}]]
Init == x = [f |-> [i \in 1..2 |-> TRUE], g |-> {UNBUILT}]
Next == x.f[1] /\ G["a"]["f"][2] /\ UNCHANGED x
V == 1"#
    );
    interpreted("Beside", &body, &view, (1, 2, 1));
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
    holds("Symmetric", &body, &cfg, (1, 3, 1));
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
    interpreted("Chosen", body, QUIET, (1, 2, 1));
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
    holds("Held", &body, QUIET, (1, 2, 1));
}

/// A constructor an action applies there steps once for each way its body holds. TLC constructs
/// a `LET` function again at each use, so no other use in the action builds the one it applies
#[test]
fn an_action_walks_the_body_of_a_constructor_it_applies() {
    for (name, guard, expected) in [
        ("Walked", "F[{}]", (1, 3, 1)),
        ("Compared", r"F = F /\ F[{}]", (1, 3, 1)),
        ("ReadFirst", r"F[{}] = TRUE /\ F[{}]", (1, 3, 1)),
        ("WalkedTwice", r"F[{}] /\ F[{1}]", (1, 5, 1)),
    ] {
        let body = format!(
            r"VARIABLE x
Init == x = 0
Next == LET F == {UNBUILT} IN {guard} /\ UNCHANGED x"
        );
        holds(name, &body, QUIET, expected);
    }
}

/// An operator that receives a constructor may apply one TLC has built, so only the interpreter
/// follows its steps
#[test]
fn only_the_interpreter_walks_a_constructor_an_operator_receives() {
    let body = format!(
        r"VARIABLE x
Op(g) == g[{{}}]
Init == x = 0
Next == LET F == {UNBUILT} IN Op(F) /\ UNCHANGED x"
    );
    interpreted("Passed", &body, QUIET, (1, 3, 1));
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
    interpreted("InitChosen", body, QUIET, (1, 2, 1));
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
    interpreted("InitForms", &body, QUIET, (1, 2, 1));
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
    holds_on(
        &["interp", AUTO_COLD],
        "ValueForms",
        &body,
        QUIET,
        (2, 2, 2),
    );
    // choosing from the set of functions turns on the order TLC enumerates it in
    declined("ValueForms", &body, QUIET, "unsettled");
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
    interpreted("InitOpArgSet", body, QUIET, (1, 2, 1));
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
    holds("InitArguments", body, QUIET, (1, 2, 1));
}

/// Every function from four keys to `0..5`, more of them than the analysis lists
const GRID: &str = r"EXTENDS Integers, Sequences, FiniteSets
VARIABLE f
Init == f \in [1..4 -> 0..5]
";

/// A set of more functions than the analysis lists starts a state from each and tests a
/// function key by key. An update keeps the keys the function has, so one at an absent key
/// changes nothing
#[test]
fn a_function_set_too_large_to_list_is_searched_key_by_key() {
    let cfg = format!("{QUIET}INVARIANT Inv\n");
    let stepped = format!(
        r"{GRID}Next == \E i \in 1..4 : f[i] < 5 /\ f' = [f EXCEPT ![i] = @ + 1]
Inv == f \in [1..4 -> 0..5]"
    );
    holds("Stepped", &stepped, &cfg, (1296, 5616, 1));
    let absent = format!(
        r"{GRID}Next == \E i \in 3..6 : f[1] < 5 /\ f' = [f EXCEPT ![i] = 0]
Inv == DOMAIN f = 1..4"
    );
    holds("Absent", &absent, &cfg, (1296, 5616, 1));
    let swapped = format!(
        r"{GRID}Next == \E i, j \in 1..4 : i < j /\ f' = [f EXCEPT ![i] = f[j], ![j] = f[i]]
Inv == f[1] + f[2] + f[3] + f[4] <= 20"
    );
    holds("Swapped", &swapped, &cfg, (1296, 9072, 1));
}

/// A value past the range a key was given breaks a membership test of the whole function, and
/// a read at a key it lacks fails as it does in TLC
#[test]
fn a_function_known_key_by_key_still_fails_where_tlc_does() {
    let past = format!(
        r"{GRID}Next == \E i \in 1..4 : f[i] < 6 /\ f' = [f EXCEPT ![i] = @ + 1]
Inv == f \in [1..4 -> 0..5]"
    );
    let cfg = format!("{QUIET}INVARIANT Inv\n");
    for (backend, v) in reports(ENGINES, "Past", &past, &cfg, &[]) {
        assert_eq!(v["result"], "violation", "{backend}: {v}");
        assert_eq!(v["exit_code"], 12, "{backend}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(2), "{backend}");
    }
    let lacks = format!(r"{GRID}Next == \E i \in 1..5 : f[i] < 5 /\ f' = [f EXCEPT ![1] = 0]");
    for (backend, v) in reports(ENGINES, "Lacks", &lacks, QUIET, &[]) {
        assert_eq!(v["result"], "error", "{backend}: {v}");
        assert_eq!(v["exit_code"], 75, "{backend}");
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(message.contains("to argument 5"), "{backend}: {message}");
    }
}

/// TLC wraps an error raised in an entry of a function it builds in one of its evaluator's own,
/// so a standard module's error or a failed `Assert` there exits as that one does, while a
/// function applied where it is made evaluates one entry and keeps the error's class
#[test]
fn an_error_in_a_function_tlc_builds_is_reported_as_its_evaluators() {
    let cases = [
        (ENGINES, r"1 \div (x - x)", 255),
        (&["jit", "interp"], r#"Assert(FALSE, "boom")"#, 14),
        (&["jit", "interp"], "Head(SubSeq(<<x>>, 2, 1))", 255),
    ];
    for (engines, error, own) in cases {
        let f = format!(r"[i \in {{1, 2}} |-> IF i = 2 THEN {error} ELSE 0]");
        let steps = [
            ("Compared", format!("{f} = <<0, 0>>"), 75),
            ("Updated", format!("[{f} EXCEPT ![1] = 5] = <<0, 0>>"), 75),
            (
                "Inner",
                format!(r"[j \in {{1, 2}} |-> {f}[j]] = <<0, 0>>"),
                75,
            ),
            ("Applied", format!("{f}[2] = 0"), own),
        ];
        for (name, test, exit) in steps {
            let body = format!(
                r"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (x = 1 => {test})"
            );
            for (backend, v) in reports(engines, name, &body, QUIET, &[]) {
                assert_eq!(v["result"], "error", "{name} {error} {backend}: {v}");
                assert_eq!(v["exit_code"], exit, "{name} {error} {backend}");
                assert_eq!(counts(&v), (2, 2, 2), "{name} {error} {backend}");
                assert_eq!(v["trace"].as_array().map(Vec::len), Some(2), "{backend}");
            }
        }
    }
}

/// `SubSeq` tests that its second and third arguments are integers, in that order and before it
/// returns the empty sequence, and a comparison tests its operands: each raises its module's
/// error, at the first state and before a successor is generated
#[test]
fn an_operand_that_is_no_integer_is_its_modules_error() {
    let body = |test: &str| {
        format!(
            r"EXTENDS Integers, Sequences
VARIABLE x
Init == x \in 0..300
Next == x' = x /\ {test}"
        )
    };
    let second = "The second argument of SubSeq should be a";
    let third = "The third argument of SubSeq should be a";
    // one case of each kind builds a rustc runner, since both engines run the same program
    let cases = [
        (ENGINES, "SubSeq(<<x>>, TRUE, 1) = <<x>>", second),
        (ENGINES, "SubSeq(<<x>>, 1, TRUE) = <<x>>", third),
        (&["jit"], r#"SubSeq(<<x>>, "a", TRUE) = <<x>>"#, second),
        (&["jit"], "SubSeq(<<x>>, 5, x = 0) = <<>>", third),
        (ENGINES, "x < (x = 0)", "as an integer"),
        (&["jit"], "(x = 0) >= x", "as an integer"),
    ];
    for (engines, test, message) in cases {
        for (backend, v) in reports(engines, "Operand", &body(test), QUIET, &[]) {
            assert_eq!(v["result"], "error", "{test} {backend}: {v}");
            assert_eq!(v["exit_code"], 255, "{test} {backend}");
            assert_eq!(counts(&v), (301, 301, 1), "{test} {backend}");
            let text = v["error"]["message"].as_str().unwrap_or_default();
            assert!(text.contains(message), "{test} {backend}: {text}");
            let trace = v["trace"].as_array().map(Vec::as_slice);
            let [state] = trace.unwrap_or_default() else {
                panic!("{test} {backend}: one state: {v}");
            };
            assert_eq!(state["vars"]["x"], 0, "{test} {backend}: {state}");
        }
    }
    let cut = body("SubSeq(<<x>>, 1, 1) = <<x>>");
    holds("Whole", &cut, QUIET, (301, 602, 1));
    // reversed bounds too far apart to subtract give the empty sequence
    let reversed = body("SubSeq(<<x>>, 2147483000 + x, -2147483000 - x) = <<>>");
    holds("Reversed", &reversed, QUIET, (301, 602, 1));
}

/// A product with an empty factor is empty wherever that factor stands, and is found so
/// without a row of the factors before it, which here would be 2^36 of them
#[test]
fn a_large_product_with_an_empty_factor_is_empty() {
    let r = "(0..4095)";
    let cases = [
        (
            ENGINES,
            format!(r"<<x, x, x, x>> \notin ({r} \X {r} \X {r} \X {{}})"),
        ),
        (
            ENGINES,
            "Cardinality([a : x..4095, b : 0..4095, c : 0..4095, d : {}]) = 0".into(),
        ),
        (
            &["jit"],
            format!(r"<<x, x, x, x>> \notin ({{}} \X {r} \X {r} \X {r})"),
        ),
        (
            &["jit"],
            "Cardinality([a : {}, b : x..4095, c : 0..4095, d : 0..4095]) = 0".into(),
        ),
    ];
    let cfg = format!("{QUIET}INVARIANT Inv\n");
    for (engines, inv) in cases {
        let body = format!(
            r"EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x
Inv == {inv}"
        );
        holds_on(engines, "Late", &body, &cfg, (1, 2, 1));
    }
    // TLC still tests the members before the empty factor, and fails on one of another kind
    let unlike = format!(
        r"EXTENDS Integers
VARIABLE x
Init == x \in 0..300
Next == x' = x /\ <<x = 0, x, x, x>> \notin ({r} \X {r} \X {r} \X {{}})"
    );
    for (backend, v) in reports(&["jit", "interp"], "Unlike", &unlike, QUIET, &[]) {
        assert_eq!(v["exit_code"], 75, "{backend}: {v}");
        assert_eq!(counts(&v), (301, 301, 1), "{backend}");
    }
}

/// Records of more values than the analysis lists are known field by field, nested ones too
#[test]
fn records_past_the_exact_limit_are_known_field_by_field() {
    let cfg = format!("{QUIET}INVARIANT Inv\n");
    let swapped = r#"EXTENDS Integers
VARIABLE r
Init == r \in [a : 0..20, b : 0..20, t : {"x", "y"}]
Next == r.a < r.b /\ r' = [r EXCEPT !.a = r.b, !.b = r.a, !.t = "x"]
Inv == r \in [a : 0..20, b : 0..20, t : {"x", "y"}]"#;
    holds("Fields", swapped, &cfg, (882, 1302, 1));
    let nested = r"EXTENDS Integers
VARIABLE t
Init == t = [k |-> <<0, [f |-> 0]>>]
Next == t.k[2].f < 20 /\ \/ t' = [t EXCEPT !.k[2].f = @ + 1]
                         \/ t.k[1] < 20 /\ t' = [t EXCEPT !.k[1] = @ + 1]
Inv == t.k[1] + t.k[2].f <= 40";
    holds("Nested", nested, &cfg, (441, 821, 41));
}

/// A sequence of values the analysis covers by a range is cut and filtered at run time
#[test]
fn a_sequence_past_the_exact_limit_is_cut_and_filtered() {
    let body = |step: &str| {
        format!(
            r"EXTENDS Integers, Sequences
VARIABLES q, n
Big(e) == e > n % 3
Init == q = <<>> /\ n = 0
Next == n < 300 /\ n' = n + 1 /\ q' = IF Len(q) < 4 THEN Append(q, n % 5) ELSE {step}"
        )
    };
    let cut = body("SubSeq(q, (n % 3) + 1, 4)");
    holds("Cut", &cut, QUIET, (301, 301, 301));
    // TLC returns the empty sequence before it subtracts bounds too far apart to subtract
    let empty = body("SubSeq(q, 2147483647 - (n % 3), (n % 3) - 2147483647)");
    holds("Emptied", &empty, QUIET, (301, 301, 301));
    let filtered = body("SelectSeq(q, Big)");
    holds("Selected", &filtered, QUIET, (301, 301, 301));
}

/// A permutation renames the keys of a function as well as its values, so an orbit counts
/// once whichever key moved, also under a VIEW and for steps that favor one key
#[test]
fn a_symmetry_permutes_the_keys_of_a_function_known_key_by_key() {
    let body = |init: &str, next: &str| {
        format!(
            r"EXTENDS Integers, TLC
CONSTANTS A, B, D
Sym == Permutations({{A, B, D}})
VARIABLES f, h
Init == h = 0 /\ f = [x \in {{A, B, D}} |-> {init}]
Next == {next}
V == f"
        )
    };
    let cfg = format!("{QUIET}CONSTANTS A = A B = B D = D\nSYMMETRY Sym\n");
    let counted = body(
        "0",
        r"h' = h /\ \E x \in {A, B, D} : f[x] < 9 /\ f' = [f EXCEPT ![x] = @ + 1]",
    );
    holds("Counted", &counted, &cfg, (220, 595, 28));
    let pointed = body(
        "[n |-> 0, to |-> x]",
        r"h' = h /\ \E x, y \in {A, B, D} :
             f[x].n < 4 /\ f' = [f EXCEPT ![x] = [n |-> @.n + 1, to |-> y]]",
    );
    holds("Pointed", &pointed, &cfg, (403, 2794, 13));
    let favored = body(
        "0",
        r"h' = h /\ ((f[A] < 9 /\ f' = [f EXCEPT ![A] = @ + 1])
             \/ (f[B] < 3 /\ f' = [f EXCEPT ![B] = @ + 1]))",
    );
    holds("Favored", &favored, &cfg, (34, 58, 13));
    let viewed = body(
        "0",
        r"h' = (h + 1) % 2 /\ \E x \in {A, B, D} : f[x] < 7 /\ f' = [f EXCEPT ![x] = @ + 1]",
    );
    holds("Viewed", &viewed, &format!("{cfg}VIEW V\n"), (120, 316, 22));
}

/// An unbuilt function beside values known key by key is built once TLC fingerprints the
/// state that holds it, so an action through it steps once
#[test]
fn a_function_inside_a_value_known_key_by_key_is_built_with_its_state() {
    let field = format!(
        r"EXTENDS Integers
VARIABLE x
Init == x = [n |-> 0, f |-> {UNBUILT}]
Next == x.n < 300 /\ x.f[{{}}] /\ x' = [x EXCEPT !.n = @ + 1]"
    );
    holds("BuiltField", &field, QUIET, (301, 301, 301));
    let nested = format!(
        r"EXTENDS Integers
VARIABLE x
Init == x = [i \in 1..3 |-> [n |-> 0, g |-> {UNBUILT}]]
Next == \E i \in 1..3 : x[i].n < 9 /\ x[i].g[{{}}] /\ x' = [x EXCEPT ![i].n = @ + 1]"
    );
    holds("BuiltNested", &nested, QUIET, (1000, 2701, 28));
}

/// Under a VIEW no fingerprint builds the function a state holds, so TLC steps once for each
/// way its body holds until something builds it: 601 states generated for the record, where a
/// function that looked built would give 301
#[test]
fn only_the_interpreter_walks_a_function_a_view_leaves_unbuilt_inside_a_value() {
    let cfg = format!("{QUIET}VIEW V\n");
    let init = format!(r"x = [n |-> 0, f |-> {UNBUILT}]");
    let grown = r"x' = [x EXCEPT !.n = @ + 1]";
    let renewed = format!(r"x' = [x EXCEPT !.n = @ + 1, !.f = {UNBUILT}]");
    let either = format!(r"x' = [n |-> x.n + 1, f |-> IF x.n % 2 = 0 THEN x.f ELSE {UNBUILT}]");
    let copied = r"x' = [n |-> x.n + 1, f |-> x.f]";
    for (name, step) in [
        ("Grown", grown),
        ("Renewed", &renewed),
        ("Either", &either),
        ("Copied", copied),
    ] {
        let body = format!(
            r"EXTENDS Integers
VARIABLE x
Init == {init}
Next == x.n < 300 /\ x.f[{{}}] /\ {step}
V == x.n"
        );
        interpreted(name, &body, &cfg, (301, 601, 301));
        // a read for its value steps once whether or not TLC has built the function
        let read = body.replace("x.f[{}] /", "x.f[{}] = TRUE /");
        holds(name, &read, &cfg, (301, 301, 301));
    }
}
