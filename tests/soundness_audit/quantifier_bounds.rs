//! A quantifier's domains past an empty one: TLC computes every bound's domain and asks each
//! for its members before it binds any name, so `\A i \in {}, j \in Nat : TRUE` stops with
//! "TLC encountered the non-enumerable quantifier bound" (exit 75, TLC 2026.11.28), and so does
//! a product with `Nat` in it. The compiled checks stopped asking once a domain was empty and
//! passed the invariant. The interpreter reports both errors. The compiled
//! checks refuse a product built at run time with `Nat` in it

use serde_json::Value;

use crate::evaluation_order::leaves_initial_open;
use crate::harness::AUTO_COLD;
use crate::support::{Ends, Tlc, assert_report, check, every_run_ends, write_spec};

/// Checks `Inv == inv` on a two-state spec on the interpreter and every CPU backend, wanting
/// `tier0` from the interpreter and `compiled` from the rest. Where the compiler declines, the
/// interpreter finds an error `tier0` holds in the initial state
fn assert_bound(name: &str, inv: &str, tier0: &Tlc, compiled: &Tlc) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES x\nInit == x = 0\n\
         Next == x' = 1 - x\nInv == {inv}\n====\n"
    );
    let (spec, cfg) = write_spec(
        dir.path(),
        name,
        &tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, v): (Option<i32>, Value) = check(&spec, &cfg, backend, &[]);
        let want = match (backend, compiled) {
            ("interp", _) | (AUTO_COLD, Tlc::Unsupported) => tier0,
            (_, Tlc::Unsupported) if leaves_initial_open(&v) => tier0,
            _ => compiled,
        };
        assert_report(&format!("{name} on {backend}"), code, v, want);
    }
}

#[test]
fn a_domain_past_an_empty_one_is_still_enumerated() {
    let dir = tempfile::tempdir().unwrap();
    for (name, element, want) in [
        ("BindTuple", "<<1,2>>", Tlc::Passed((3, 4, 3))),
        (
            "BindConstantFunction",
            r"[i \in 1..2 |-> i]",
            Tlc::Successor(75, "next_evaluation", &[serde_json::json!({"x":0})]),
        ),
        (
            "BindFunction",
            r"[i \in 1..2 |-> (x % 2) + i]",
            Tlc::Successor(75, "next_evaluation", &[serde_json::json!({"x":0})]),
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == (\\E <<a,b>> \\in {{{element}}} : TRUE) /\\ x' = (x+1)%3\n====\n"
        );
        let (spec, cfg) = write_spec(dir.path(), name, &tla, "INIT Init\nNEXT Next\n");
        for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            if backend != "interp" && code == Some(1) {
                assert_report(name, code, v, &Tlc::Refused);
            } else {
                if code == Some(75) {
                    let totals = if v["stopped_bfs"].is_null() {
                        &v["compiled_bfs"]
                    } else {
                        &v["stopped_bfs"]
                    };
                    assert_eq!(totals["generated"], 1, "{v}");
                    assert_eq!(totals["distinct"], 1, "{v}");
                }
                assert_report(name, code, v, &want);
            }
        }
    }
    // a compiled backend holds neither an infinite set nor one TLC cannot sort
    let stop = Tlc::Unsupported;
    assert_bound(
        "PastEmptyNat",
        "\\A i \\in {}, j \\in Nat : TRUE",
        &Tlc::Evaluation,
        &stop,
    );
    assert_bound(
        "PastEmptyProduct",
        "\\A i \\in {}, j \\in {1} \\X Nat : TRUE",
        &Tlc::Evaluation,
        &stop,
    );
    // TLC sorts the members of a domain past the empty one too, and cannot compare 1 with "a"
    assert_bound(
        "PastEmptyMixed",
        "\\A i \\in {}, j \\in {1, \"a\"} : TRUE",
        &Tlc::Evaluation,
        &Tlc::Evaluation,
    );
    // a product built at run time fails TLC's enumeration or not by its parts in order,
    // which the compiled checks do not settle, so they refuse it while tier 0 (and
    // AUTO_COLD falling back to tier 0) matches TLC's exit 75
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = "---- MODULE PastEmptyRuntimeProduct ----\nEXTENDS Naturals\nVARIABLES x\n\
               Init == x = 0\nNext == x' = 1 - x\n\
               Inv == \\A i \\in {}, j \\in ({x} \\X Nat) : TRUE\n====\n";
    let (spec, cfg) = write_spec(
        dir.path(),
        "PastEmptyRuntimeProduct",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for (backend, want) in crate::harness::active_rows(
        [
            ("interp", &Tlc::Evaluation),
            ("jit", &Tlc::Refused),
            ("rustc", &Tlc::Refused),
            (AUTO_COLD, &Tlc::Evaluation),
        ],
        |row| row.0,
    ) {
        let (code, v): (Option<i32>, Value) = check(&spec, &cfg, backend, &[]);
        let want = match leaves_initial_open(&v) {
            true => &Tlc::Evaluation,
            false => want,
        };
        assert_report(
            &format!("PastEmptyRuntimeProduct on {backend}"),
            code,
            v,
            want,
        );
    }
    // a finite domain past the empty one binds nothing, and TLC passes
    let passed = Tlc::Passed((2, 3, 2));
    assert_bound(
        "PastEmptyFinite",
        "\\A i \\in {}, j \\in 1..3 : TRUE",
        &passed,
        &passed,
    );
    assert_bound(
        "PastEmptyRuntimeFinite",
        "\\A i \\in {}, j \\in ({x} \\X {1, 2}) : TRUE",
        &passed,
        &passed,
    );
}

#[test]
fn dead_case_arm_in_recursive_function_does_not_recurse() {
    let dir = tempfile::tempdir().expect("tempdir");

    // Recursive function lowered to `CASE $arg \in from..to -> ...` called with dynamic `from`
    // and constant `to`: when `i` steps below `from`'s lower bound, the CASE has no arm that
    // can hold and must return eval_error instead of staging its dead arm recursively.
    let (spec, cfg) = write_spec(
        dir.path(),
        "ReduceDynamicFrom",
        "---- MODULE ReduceDynamicFrom ----\n\
         EXTENDS Integers\n\
         VARIABLES x, c\n\
         Reduce(op(_,_), fun, from, to, base) ==\n\
           LET reduced[i \\in from..to] ==\n\
                   IF i = from THEN op(base, fun[i])\n\
                   ELSE op(reduced[i - 1], fun[i])\n\
           IN reduced[to]\n\
         sum(a, b) == a + b\n\
         Init == x \\in 0..2 /\\ c = [i \\in 0..2 |-> i]\n\
         Next == x' = (x + 1) % 3 /\\ c' = c\n\
         Inv == IF x = 2 THEN TRUE ELSE Reduce(sum, c, x + 1, 2, 0) = IF x = 0 THEN 3 ELSE 2\n\
         ====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        assert_report(
            &format!("ReduceDynamicFrom on {backend}"),
            code,
            v,
            &Tlc::Passed((3, 6, 1)),
        );
    }

    // When the out-of-domain CASE is actually reached in an invariant, TLC exits 75.
    let (spec, cfg) = write_spec(
        dir.path(),
        "CaseNoArmReached",
        "---- MODULE CaseNoArmReached ----\n\
         EXTENDS Integers\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = x\n\
         Inv == (CASE x = 1 -> 1) = 1\n\
         ====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        assert_eq!(code, Some(75), "CaseNoArmReached on {backend}: {v}");
        assert_eq!(v["exit_code"], 75, "CaseNoArmReached on {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "evaluation",
            "CaseNoArmReached on {backend}: {v}"
        );
        assert_eq!(
            v["error"]["invariant"], "Inv",
            "CaseNoArmReached on {backend}: {v}"
        );
        assert_eq!(
            v["trace"].as_array().map(Vec::len),
            Some(1),
            "CaseNoArmReached on {backend}: {v}"
        );
    }
}

#[test]
fn unchanged_vars_keep_exact_init_bounds_while_primed_vars_widen() {
    let dir = tempfile::tempdir().expect("tempdir");

    // u_ini and v_ini are never primed in Next (only UNCHANGED), so under --tlc-ints they
    // keep their exact 1..8 Init range rather than widening to 0..255.
    let (spec, cfg) = write_spec(
        dir.path(),
        "UnchangedInitRange",
        "---- MODULE UnchangedInitRange ----\n\
         EXTENDS Naturals\n\
         VARIABLES u_ini, v_ini, u, v\n\
         GCD(x, y) == CHOOSE i \\in (1..x) \\cap (1..y) :\n\
                        /\\ x % i = 0 /\\ y % i = 0\n\
                        /\\ \\A j \\in (1..x) \\cap (1..y) : (x % j = 0 /\\ y % j = 0) => i >= j\n\
         Init == u_ini \\in 1..8 /\\ v_ini \\in 1..8 /\\ u = u_ini /\\ v = v_ini\n\
         Next == (IF u # 0 THEN IF u < v THEN u' = v /\\ v' = u ELSE u' = u - v /\\ v' = v ELSE u' = u /\\ v' = v) /\\ UNCHANGED << u_ini, v_ini >>\n\
         Inv == (u = 0) => (v = GCD(u_ini, v_ini))\n\
         ====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, v) = check(&spec, &cfg, backend, &["--tlc-ints".to_string()]);
        assert_eq!(code, Some(0), "UnchangedInitRange on {backend}: {v}");
        assert_eq!(crate::harness::counts(&v), (396, 460, 11), "{backend}: {v}");
    }

    // Fourteen variables of three bits fit in two words beside u and v; of eight bits or more
    // they do not
    let copies: Vec<String> = (1..=14).map(|i| format!("w{i}")).collect();
    let vars = copies.join(", ");
    let init: String = copies.iter().map(|w| format!(" /\\ {w} = u")).collect();
    let primed: Vec<String> = copies.iter().map(|w| format!("{w}' = u")).collect();
    for (name, step, words, want) in [
        (
            "UnchangedPacked",
            format!("UNCHANGED <<{vars}>>"),
            2,
            (183, 247, 8),
        ),
        ("PrimedPacked", primed.join(" /\\ "), 8, (136, 200, 3)),
    ] {
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\n\
                 EXTENDS Naturals\n\
                 VARIABLES u, v, {vars}\n\
                 Init == u \\in 1..8 /\\ v \\in 1..8{init}\n\
                 Next == (IF u # 0 THEN IF u < v THEN u' = v /\\ v' = u ELSE u' = u - v /\\ v' = v ELSE u' = u /\\ v' = v) /\\ {step}\n\
                 ====\n"
            ),
            "INIT Init\nNEXT Next\n",
        );
        let (code, v) = check(&spec, &cfg, "jit", &["--tlc-ints".to_string()]);
        let v = assert_report(name, code, v, &Tlc::Passed(want));
        let model = v["model"].as_str().expect("a model summary");
        assert!(model.starts_with(&format!("{words} words, ")), "{model}");
    }

    // Soundness guard: a variable primed indirectly through an operator parameter MUST NOT
    // be treated as unchanged and must widen past its Init range.
    let (spec, cfg) = write_spec(
        dir.path(),
        "IndirectPrimeWidens",
        "---- MODULE IndirectPrimeWidens ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Step(a) == a' = IF a < 5 THEN a + 1 ELSE a\n\
         Init == x = 1\n\
         Next == Step(x)\n\
         ====\n",
        "INIT Init\nNEXT Next\n",
    );
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, v) = check(&spec, &cfg, backend, &["--tlc-ints".to_string()]);
        assert_report(
            &format!("IndirectPrimeWidens on {backend}"),
            code,
            v,
            &Tlc::Passed((5, 6, 5)),
        );
    }
}

/// TLC advances x before y, including when the two names share a domain
#[test]
fn runtime_set_order_and_short_circuit() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n";
    let trace = [serde_json::json!({"s": [1,65,99]})];
    for (width, init, inv, want) in [
        (
            200,
            "{1,65,99}",
            r"\A x, y \in s : IF x = 65 THEN FALSE ELSE 1 \div (65 - y) = 0",
            Tlc::Violated("Inv", &trace),
        ),
        (
            200,
            "{1,65,99}",
            r"\A x, y \in s : IF y = 65 THEN FALSE ELSE 1 \div (65 - x) = 0",
            Tlc::Evaluation,
        ),
        (10000, "{1,65,99}", r"\A x \in s : x", Tlc::Evaluation),
        (
            10000,
            "{1,65,99}",
            r"\E x, y \in s : IF x = 65 THEN TRUE ELSE 1 \div (65 - y) = 1",
            Tlc::Passed((1, 2, 1)),
        ),
        (
            10000,
            "{1,65,99}",
            r"\E x, y \in s : IF y = 65 THEN TRUE ELSE 1 \div (65 - x) = 1",
            Tlc::Evaluation,
        ),
        (200, "{}", r"\A x \in s : 1", Tlc::Passed((1, 2, 1))),
        (
            100,
            "{1,65,99}",
            r#"\A x \in s : IF x = 65 THEN Assert(FALSE,"stop") ELSE x < 65"#,
            Tlc::Evaluation,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE s\nInit == s = {init}\nNext == UNCHANGED s\nTypeOK == s \\subseteq 1..{width}\nInv == {inv}\n====\n"
        );
        assert_set_search(&tla, cfg, &want);
    }
}

fn assert_set_search(tla: &str, cfg: &str, want: &Tlc) {
    let dir = tempfile::tempdir().unwrap();
    let (spec, config) = write_spec(dir.path(), "M", tla, cfg);
    let interp = check(&spec, &config, "interp", &[]);
    let compiled = crate::support::BACKENDS
        .into_iter()
        .flat_map(|backend| crate::support::check_modes(tla, cfg, &[], backend));
    for (at, (code, v)) in std::iter::once(("interp".to_string(), interp)).chain(compiled) {
        assert_report(&format!("{at} {tla}"), code, v, want);
    }
}

#[test]
fn next_stops_on_an_invalid_application_before_a_witness() {
    assert_set_search(
        r"---- MODULE M ----
EXTENDS Integers
VARIABLE s
Init == s = {1,65,129}
Next == /\ UNCHANGED s
        /\ (\E x, y \in s : IF y = 65 THEN TRUE ELSE <<1>>[x] = 0) = TRUE
TypeOK == s \subseteq 1..200
====
",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        &Tlc::Successor(
            75,
            "next_evaluation",
            &[serde_json::json!({"s":[1,65,129]})],
        ),
    );
}

/// The action counts all 64 sparse witnesses before assignment, including duplicate successors
#[test]
fn large_set_searches_match_tlc() {
    for (name, tla, cfg, counts) in [
        (
            "QuantPacked",
            include_str!("../specs/QuantPacked.tla"),
            include_str!("../specs/QuantPacked.cfg"),
            (2, 3, 2),
        ),
        (
            "QuantMaps",
            include_str!("../specs/QuantMaps.tla"),
            include_str!("../specs/QuantMaps.cfg"),
            (1, 2, 1),
        ),
        (
            "QuantShapes",
            include_str!("../specs/QuantShapes.tla"),
            include_str!("../specs/QuantShapes.cfg"),
            (1, 2, 1),
        ),
        (
            "QuantSparse",
            include_str!("../specs/QuantSparse.tla"),
            include_str!("../specs/QuantSparse.cfg"),
            (1, 65, 1),
        ),
    ] {
        assert_set_search(&tla.replacen(name, "M", 1), cfg, &Tlc::Passed(counts));
    }
}

/// TLC applies F lazily on the first step and rejects the same key after fingerprinting
/// the successor (exit 75). A compiled loop must preserve the generator's refusal
#[test]
fn a_quantifier_cannot_hide_a_lazy_use_before_a_store() {
    assert_set_search(
        r"---- MODULE M ----
EXTENDS Integers
VARIABLES s, f
F == [i \in SUBSET {1}, j \in {1} |-> 0]
Init == s = {1, 2} /\ f = <<>>
Next == /\ (\A x \in s : F[<<{}, 1, x>>] = 0) = TRUE
        /\ f' = <<F>> /\ UNCHANGED s
TypeOK == s \subseteq 1..10
====
",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        &Tlc::Refused,
    );
}

#[test]
fn a_function_added_to_a_packed_set_breaks_the_invariant() {
    assert_set_search(
        r"---- MODULE M ----
EXTENDS Naturals
VARIABLE s
Init == s = {[x \in 0..1 |-> x]}
Next == s' = s \cup {[x \in 0..1 |-> 3-x]}
TypeOK == s \subseteq [0..1 -> 0..3]
Inv == \A f \in s : f[0] < f[1]
====
",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n",
        &Tlc::Violated(
            "Inv",
            &[
                serde_json::json!({"s":[{"0":0,"1":1}]}),
                serde_json::json!({"s":[{"0":0,"1":1},{"0":3,"1":2}]}),
            ],
        ),
    );
}

/// A tuple pattern asks each member for a tuple, and TLC refuses a function equal to one (exit
/// 76, TLC 2026.11.28). A compiled search that read the components of such a member passed
#[test]
fn a_tuple_pattern_never_binds_a_function() {
    for (name, test) in [
        ("Lone", r"\E <<a, b>> \in {F} : a = 1"),
        ("Beside", r"\A <<a, b>> \in {F, <<3, 4>>} : a # 7"),
        ("United", r"\E <<a, b>> \in {F} \cup {<<1, 3>>} : a = 1"),
        ("Nested", r"\E <<a, b>> \in UNION {{F}} : a = 1"),
        ("Updated", r"\E <<a, b>> \in {[F EXCEPT ![1] = 1]} : a = 1"),
        ("Merged", r"\E <<a, b>> \in {1 :> 1 @@ 2 :> 2} : a = 1"),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             F == [i \\in 1..2 |-> i]\nInit == x = 0\nNext == x = 0 /\\ x' = 1\n\
             Inv == x = 0 \\/ ({test})\n====\n"
        );
        every_run_ends(
            name,
            (&tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", &[]),
            Ends::Fails {
                code: 76,
                kind: "evaluation",
                counts: (2, 2, 2),
            },
            Some("runner"),
        );
    }
}
