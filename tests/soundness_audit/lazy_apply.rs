//! A function constructor applied at one key: TLC evaluates its body at that key alone, also
//! where an IF or CASE arm chooses the constructor or it has several bounds, so an error at
//! a key it never reaches (here a division by zero at `i = 1`) is no error. The generator
//! once built the whole function in those two forms and stopped (exit 75) where TLC passes

#[path = "lazy_apply/built.rs"]
mod built;
#[path = "lazy_apply/mixed.rs"]
mod mixed;
#[path = "lazy_apply/order.rs"]
mod order;
#[path = "lazy_apply/stored.rs"]
mod stored;

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{
    Answer, Decline, Refusals, assert_answer, assert_declined, assert_declined_after,
    check_all_modes_declined, forces_compiled,
};
use crate::harness::{counts, json, run};
use crate::support::{
    BACKENDS, Ends, Step, StepTlc as Tlc, arg, check_all_modes, every_run_ends, steps_follow_tlc,
    write_spec,
};

const WIDTH: &str = "applying a function of 2 bounds at a tuple of length 3, which TLC answers";
/// A recursive function startup keeps for every use, one of which may build it
const KEPT_WIDTH: Refusals = Refusals {
    interp: Decline::Runner(WIDTH),
    cold: Decline::Generation(WIDTH),
    compiled: Decline::Generation(
        "a key longer than the bounds of a function that another operation may have built",
    ),
};
/// A definition startup keeps whose value is no function, or one an infinite domain keeps unlisted
const OPAQUE: Decline =
    Decline::Generation("a lazy function or filter lives in one machine, and TLC holds it unbuilt");
/// TLC tests the key against the domain of an unbuilt function and looks it up in a built one
const DIFFERS: Decline =
    Decline::Generation("a test of a key that fails only where TLC has not built the function");

/// Check the exact interpreter answer even when a forced search cannot use the same keys
fn check_conversion(dir: &Path, name: &str, tla: &str, cfg: &str, why: Decline, want: Answer) {
    crate::gen_error_class::check_every_mode(dir, name, tla, cfg, |at, code, v| {
        if crate::gen_error_class::forced_run(at) {
            assert_declined(at, code, v, why);
        } else {
            assert_answer(at, code, v, &want);
        }
    });
}

/// Checks the interpreter and the default engine give `want`, and hands each run of a compiled
/// search to `compiled`
fn check_compiled_to(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    want: &Answer,
    compiled: impl Fn(&str, Option<i32>, &Value),
) {
    crate::gen_error_class::check_every_mode(dir, name, tla, cfg, |at, code, v| {
        if crate::gen_error_class::forced_run(at) {
            compiled(at, code, v);
        } else {
            assert_answer(at, code, v, want);
        }
    });
}

/// Checks every engine gives `want`, the compiled searches unless they stop for `why`
fn check_compiled(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    why: Option<Decline>,
    want: Answer,
) {
    match why {
        Some(why) => check_conversion(dir, name, tla, cfg, why, want),
        None => check_kept_function(dir, name, tla, cfg, want),
    }
}

const UNBUILT: Decline = Decline::Runner("unsupported construct in compiled model");
const UNPLANNED: Decline = Decline::Runner("unsupported builtin in compiled model");

const FAILING_ENTRY: Decline = Decline::Generation(
    r"unsupported feature: a function entry that fails, which TLC may never build: The second argument of \div is 0.",
);

fn check_steps<'a>(dir: &Path, cases: impl IntoIterator<Item = Step<'a>>) {
    for case in cases {
        let reason = match case.name {
            "ApplyExceptOnSet"
            | "ApplyExceptOnInterval"
            | "ApplyNestedReturned"
            | "FailedNestedExcept"
            | "ApplyLazyRecordFcnKey"
            | "NestedExceptDiscarded"
            | "NestedExceptAtOneKey" => UNBUILT,
            "ApplyLazyMultiComparability" => Decline::RuntimeSort,
            _ => {
                steps_follow_tlc(dir, &[case]);
                continue;
            }
        };
        crate::membership::declined_step(dir, case, reason, &[json!({"v":"0"}), json!({"v":"1"})]);
    }
}

fn check_kept_function(dir: &Path, name: &str, tla: &str, cfg: &str, want: Answer) {
    crate::gen_error_class::check_every_mode(dir, name, tla, cfg, |at, code, v| {
        assert_answer(at, code, v, &want);
    });
    // also require the right answer when automatic selection starts without tier zero
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let (code, v) = crate::support::check(&spec, &conf, "auto", &[]);
    assert_answer(name, code, &v, &want);
}

const SHARED_CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT m = m\nCHECK_DEADLOCK FALSE\n";
const POWER: &str = r"F == [s \in SUBSET {1} |-> 0]";
const MULTI: &str = r"a \in SUBSET {1}, b \in {}";
const DIFF: &str = r"(SUBSET {1}) \ (SUBSET {1})";
const EMPTY_ARITY: Decline =
    Decline::Generation("a possibly empty multi-bound lazy function loses its arity");

#[test]
fn a_product_requests_the_graph_only_after_tuple_conversion_fails() {
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"x":"0"})];
    let pass = Answer::passed((2, 3, 2));
    let miss = r"F \notin ({1} \X {2}) /\ m \notin DOMAIN F";
    let singleton = format!(r"s \in {{2}} \cup ({DIFF})");
    for (name, binds, inv, want) in [
        ("ProductMultiBind", MULTI, miss, pass),
        ("ProductInt2", &singleton, miss, pass),
        ("ForceInt2", &singleton, r"F = F /\ m \notin DOMAIN F", pass),
        (
            "ProductOne",
            &format!(r"s \in {{1}} \cup ({DIFF})"),
            r"F \notin ({1} \X {2})",
            pass,
        ),
        (
            "ProductNonInt",
            r"s \in SUBSET {1}",
            r"F \notin ({1} \X {2})",
            Answer::invariant_error(75, "Inv", (1, 1, 1), &trace),
        ),
    ] {
        let defs = format!("F == [{binds} |-> 0]");
        let tla = shared_model(name, &defs, "x = 0", "x' = 1", inv);
        check_kept_function(dir.path(), name, &tla, SHARED_CFG, want);
    }

    // The body raises before the product can reject a non-integer key.
    // Unlike a bad key, a module error in an initial check prints no state.
    let failing = "a function entry that fails, which TLC may never build: boom";
    for (suffix, body, why) in [
        ("Div", r"1 \div 0", FAILING_ENTRY),
        (
            "Assert",
            r#"Assert(FALSE, "boom")"#,
            Decline::Generation(failing),
        ),
    ] {
        let defs = format!(r"F == [s \in SUBSET {{1}} |-> {body}]");
        let name = format!("ProductBody{suffix}");
        let tla = shared_model(&name, &defs, "x = 0", "x' = 1", r"F \in ({1} \X {2})");
        check_conversion(
            dir.path(),
            &name,
            &tla,
            SHARED_CFG,
            why,
            Answer::invariant_error(75, "Inv", (1, 1, 1), &[]),
        );
        let next = format!("{name}Next");
        let tla = shared_model(
            &next,
            &defs,
            "x = 0",
            r"F \in ({1} \X {2}) /\ x' = 1",
            "x <= 1",
        );
        check_conversion(
            dir.path(),
            &next,
            &tla,
            SHARED_CFG,
            why,
            Answer::error(75, "next_evaluation", (1, 1, 1), &trace),
        );
    }
}

#[test]
fn an_empty_graph_does_not_change_the_number_of_arguments() {
    let dir = tempfile::tempdir().unwrap();
    let error = Answer::invariant_error(75, "Inv", (1, 1, 1), &[]);
    let pass = Answer::passed((2, 3, 2));
    let arity = Some(EMPTY_ARITY);
    for (suffix, expr, why, want) in [
        ("Len", "Len(F) = 0", arity, error),
        ("Seq", r"F \in Seq({0})", arity, error),
        ("Head", "Head(F) = 0", arity, error),
        ("Tail", "Tail(F) = <<>>", arity, error),
        ("SubSeq", "SubSeq(F, 1, 0) = <<>>", arity, error),
        ("Append", "Append(F, 1) = <<1>>", arity, error),
        ("Concat", r"(F \o <<1>>) = <<1>>", arity, error),
        ("ConcatRight", r"(<<1>> \o F) = <<1>>", arity, error),
        ("Tuple", "<<>> = F", None, pass),
        ("Product", r"F \notin ({1} \X {2})", None, pass),
    ] {
        let name = format!("MultiBindConverted{suffix}");
        let defs = format!("F == [{MULTI} |-> 0]");
        let inv = format!(r"F = F /\ {expr}");
        let tla = shared_model(&name, &defs, "x = 0", "x' = 1", &inv);
        check_compiled(dir.path(), &name, &tla, SHARED_CFG, why, want);
    }
    for (name, expr, want) in [
        ("LocalLen", "Len(f) = 0", error),
        ("LocalSeq", r"f \in Seq({0})", error),
        ("LocalAppend", "Append(f, 1) = <<1>>", error),
        ("LocalTuple", "<<>> = f", pass),
    ] {
        let inv = format!(r"LET f == [{MULTI} |-> x] IN f = f /\ {expr}");
        let tla = shared_model(name, "", "x = 0", "x' = 1", &inv);
        check_conversion(dir.path(), name, &tla, SHARED_CFG, EMPTY_ARITY, want);
    }
}

#[test]
fn an_empty_lazy_domain_still_tests_the_except_key() {
    let dir = tempfile::tempdir().unwrap();
    let trace: Vec<_> = (0..=3000).map(|x| json!({"x":x.to_string()})).collect();
    let error = Answer::error(75, "next_evaluation", (1, 1, 1), &trace[..1]);

    let pass = Answer::passed((2, 3, 2));
    let diff = format!(r"s \in {DIFF}");
    let union = format!(r"s \in ({DIFF}) \cup ({DIFF})");
    for (name, binds, key, want, decline) in [
        (
            "EmptyFilter",
            r"s \in {y \in SUBSET {1} : FALSE}",
            "1",
            error,
            None,
        ),
        (
            "EmptyFilterX",
            r"s \in {y \in SUBSET {1} : x > 2}",
            "1",
            error,
            None,
        ),
        ("EmptyDiff", diff.as_str(), "1", error, None),
        (
            "EmptyDynamic",
            r"s \in (SUBSET {x}) \ (SUBSET {x})",
            "1",
            error,
            None,
        ),
        ("EmptyDiffValid", &diff, "{}", pass, None),
        ("EmptyUnion", &union, "1", error, None),
        (
            "EmptyInter",
            r"s \in (SUBSET {1}) \cap [{1} -> {}]",
            "1",
            error,
            None,
        ),
        ("EmptyMulti", MULTI, "1", error, Some(EMPTY_ARITY)),
        (
            "EmptyMultiTuple",
            MULTI,
            "<<1,2>>",
            error,
            Some(EMPTY_ARITY),
        ),
        (
            "EmptyMultiValid",
            MULTI,
            "<<{},2>>",
            pass,
            Some(EMPTY_ARITY),
        ),
        ("EmptyMultiListed", r"a \in {1}, b \in {}", "1", pass, None),
    ] {
        let next = format!(r"LET f == [{binds} |-> x] IN [f EXCEPT ![{key}] = 5] = f /\ x' = 1");
        let tla = shared_model(name, "S == {}", "x = 0", &next, "x <= 1");
        if let Some(why) = decline {
            check_conversion(dir.path(), name, &tla, SHARED_CFG, why, want);
        } else {
            crate::gen_error_class::check_every_mode(
                dir.path(),
                name,
                &tla,
                SHARED_CFG,
                |at, code, v| assert_answer(at, code, v, &want),
            );
        }
    }

    let nested =
        format!(r"LET f == [{diff} |-> x] IN [<<f>> EXCEPT ![1][1] = 5] = <<f>> /\ x' = 1");
    let tla = shared_model("EmptyNested", "S == {}", "x = 0", &nested, "x <= 1");
    check_conversion(
        dir.path(),
        "EmptyNested",
        &tla,
        SHARED_CFG,
        Decline::Generation("EXCEPT on a possibly unconverted lazy function"),
        error,
    );

    let next = format!(
        r"x < 3001 /\ LET f == [{diff} |-> x] IN (IF x < 3000 THEN TRUE ELSE [f EXCEPT ![1] = 5] = f) /\ x' = x + 1"
    );
    let tla = shared_model("EmptyDiffBig", "", "x = 0", &next, "x >= 0");
    let delayed = Answer::error(75, "next_evaluation", (3001, 3001, 3001), &trace);
    check_long_run(dir.path(), "EmptyDiffBig", &tla, SHARED_CFG, delayed);
}

/// Checks every engine gives `want`, with room for its states under `--compact`
fn check_long_run(dir: &Path, name: &str, tla: &str, cfg: &str, want: Answer) {
    let (spec, cfg) = write_spec(dir, name, tla, cfg);
    for backend in BACKENDS.into_iter().chain(["auto", "interp"]) {
        let (code, v) = crate::support::check(&spec, &cfg, backend, &[]);
        assert_answer(backend, code, &v, &want);
    }
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let spill = dir.join(backend);
        for flags in [
            vec!["--compact", "8192"],
            vec![
                "--compact",
                "32",
                "--spill",
                arg(&spill),
                "--spill-ram",
                "0",
            ],
        ] {
            let extra = flags.into_iter().map(String::from).collect::<Vec<_>>();
            let (code, v) = crate::support::check(&spec, &cfg, backend, &extra);
            assert_answer(&format!("{backend} {extra:?}"), code, &v, &want);
        }
    }
}

fn shared_model(name: &str, defs: &str, init: &str, next: &str, inv: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC, FiniteSets\n\
         CONSTANT m\nVARIABLE x\n{defs}\nInit == {init}\nNext == {next}\nInv == {inv}\n====\n"
    )
}

fn check_function(dir: &Path, name: &str, tla: &str, want: Answer) {
    crate::gen_error_class::check_every_mode(dir, name, tla, SHARED_CFG, |at, code, v| {
        assert_answer(at, code, v, &want);
    });
}

#[test]
fn function_domains_survive_the_switch_to_compiled_search() {
    let dir = tempfile::tempdir().unwrap();
    let trace: Vec<_> = (0..=5000).map(|x| json!({"x":x.to_string()})).collect();
    let error = Answer::invariant_error(76, "Inv", (5001, 5001, 5001), &trace);
    let empty = r"({1} \X {2}) \ ({1} \X {2})";
    let union = format!(r"{{1}} \cup ({empty})");
    for (name, test, decline) in [
        (
            "AutoNonEmptyUnion5k",
            format!(r"[[s \in {union} |-> 0] EXCEPT ![2] = 5][1] = 0"),
            None,
        ),
        (
            "ExceptSubsetUnion5k",
            format!(r"[[s \in SUBSET ({union}) |-> 0] EXCEPT ![{{2}}] = 5][{{}}] = 0"),
            None,
        ),
        (
            "AutoMultiBoundShort5k",
            format!(r"[[a \in {{1}}, b \in {union} |-> x] EXCEPT ![<<1>>] = 99][<<1,1>>] = x"),
            Some(UNBUILT),
        ),
        (
            "AutoMultiBoundUnion5k",
            format!(r"[[a \in {{1}}, b \in {union} |-> x] EXCEPT ![<<1,2>>] = 99][<<1,1>>] = x"),
            None,
        ),
        (
            "AutoDynEmpty5k",
            format!(
                r"[IF x = 5000 THEN [s \in {empty} |-> 0] ELSE [s \in {{1}} |-> 0] EXCEPT ![1] = 5] # <<99>>"
            ),
            Some(UNBUILT),
        ),
        (
            "StaticNestedNonEmptyLazy5k",
            format!(r"[[k \in {{1}} |-> [s \in {union} |-> 0]] EXCEPT ![1][2] = 5][1][1] = 0"),
            Some(UNBUILT),
        ),
        (
            "DynNestedEmpty5k",
            format!(
                r"LET outer == [k \in {{1,2}} |-> IF k = 2 THEN [s \in {empty} |-> 0] ELSE [s \in {{1}} |-> 0]] IN [outer EXCEPT ![IF x = 5000 THEN 2 ELSE 1][1] = 5] # <<99>>"
            ),
            Some(Decline::Generation(
                "a value conversion that needs the runner's arena",
            )),
        ),
        (
            "AutoDomainMultiBound5k",
            format!(r"<<1,2>> \notin DOMAIN [a \in {{1}}, b \in {union} |-> x]"),
            None,
        ),
    ] {
        let inv = format!(r"x < 5000 \/ ({test})");
        let tla = shared_model(name, "", "x = 0", r"x < 5000 /\ x' = x + 1", &inv);
        let (spec, cfg) = write_spec(dir.path(), name, &tla, SHARED_CFG);
        for backend in crate::harness::active_backends(&[
            crate::harness::AUTO_COLD,
            "auto",
            "interp",
            "jit",
            "rustc",
        ]) {
            let spill = dir.path().join(format!("{name}-{backend}"));
            let mut modes = vec![vec![]];
            if forces_compiled(backend) {
                modes.push(vec!["--compact", "8192"]);
                modes.push(vec![
                    "--compact",
                    "32",
                    "--spill",
                    arg(&spill),
                    "--spill-ram",
                    "0",
                ]);
            }
            for flags in modes {
                let at = format!("{name} {backend} {flags:?}");
                let extra = flags.into_iter().map(String::from).collect::<Vec<_>>();
                let (code, v) = crate::support::check(&spec, &cfg, backend, &extra);
                if let Some(reason) = decline.filter(|_| forces_compiled(backend)) {
                    assert_declined(&at, code, &v, reason);
                } else {
                    assert_answer(&at, code, &v, &error);
                }
            }
        }
    }
}

#[test]
fn only_a_built_function_can_use_its_graph_for_selection() {
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"x":"0"})];
    let error = Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
    let pass = Answer::passed((2, 3, 2));
    let union = r"{1} \cup (({1} \X {2}) \ ({1} \X {2}))";
    for (name, defs, test, want) in [
        (
            "NonEmptyLazyUnionProd",
            "",
            &format!(r"x = 1 \/ [[s \in {union} |-> 0] EXCEPT ![2] = 5][1] = 0")[..],
            error,
        ),
        (
            "TupleDomain",
            "",
            r"x = 1 \/ 1 \notin DOMAIN [<<i,j>> \in {1} \X {2} |-> x]",
            error,
        ),
        (
            "IntervalLazy",
            "",
            r"[[i \in 1..2 |-> x] EXCEPT ![m] = 0][1] = x",
            pass,
        ),
        (
            "IntervalRec",
            r"F[i \in 1..2] == IF i = 1 THEN x ELSE F[1]",
            r"[F EXCEPT ![m] = 0][1] = x",
            pass,
        ),
        (
            "EmptyRecordLiteral",
            "",
            r"x = 1 \/ [a |-> 1] # [i \in 2..1 |-> 0]",
            error,
        ),
        (
            "TooShort",
            "",
            r"[a \in {1}, b \in {2} |-> x][<<1>>] = x",
            error,
        ),
        ("EmptyLen", "", r"Len([a \in {}, b \in {} |-> x]) = 0", pass),
        (
            "BuiltCase",
            "",
            r"[CASE x = 0 -> <<x>> [] OTHER -> [i \in {1} |-> x] EXCEPT ![1] = 5] = <<5>>",
            pass,
        ),
        (
            "BuiltMulti",
            "",
            r"DOMAIN [[a \in {1}, b \in {2} |-> x] EXCEPT ![<<1,2>>] = 5] = {<<1,2>>}",
            pass,
        ),
        (
            "BuiltControl",
            "",
            r"[<<x>> EXCEPT ![1] = 1] = <<1>> /\ [[a |-> x] EXCEPT !.a = 1] = [a |-> 1] /\ DOMAIN [[i \in {1} |-> x] EXCEPT ![1] = 1] = {1} /\ DOMAIN [[i \in 1..2 |-> x] EXCEPT ![1] = 1] = 1..2",
            pass,
        ),
    ] {
        let tla = shared_model(name, defs, "x = 0", "x' = 1", test);
        check_function(dir.path(), name, &tla, want);
    }
    let after = format!(
        r"x = 1 \/ <<1,2>> \notin DOMAIN [[a \in {{1}}, b \in {union} |-> x] EXCEPT ![<<1,1>>] = 0]"
    );
    for (name, test, why, want) in [
        (
            "DomainAfterExcept",
            after.as_str(),
            Decline::Runner("comparison of mixed value kinds"),
            error,
        ),
        (
            "MixedTuple",
            r"[IF x = 0 THEN <<0>> ELSE [i \in {1} |-> 0] EXCEPT ![m] = 0] = <<0>>",
            Decline::Identity("an EXCEPT whose key's kind depends on the function's form"),
            error,
        ),
        (
            "KeepLen",
            r"<<Len([a \in {}, b \in {} |-> x])>>[1] = 0",
            EMPTY_ARITY,
            Answer::invariant_error(75, "Inv", (1, 1, 1), &[]),
        ),
        (
            "SharedDomainValue",
            r"LET f == [i \in 1..2 |-> 1 \div (2-i)] IN f[1] = 1 /\ DOMAIN f = 1..2 /\ x <= 1",
            FAILING_ENTRY,
            pass,
        ),
    ] {
        let tla = shared_model(name, "", "x = 0", "x' = 1", test);
        check_conversion(dir.path(), name, &tla, SHARED_CFG, why, want);
    }
    let name = "RepeatedDomain";
    let tla = shared_model(
        name,
        "",
        "x = <<0,{}>>",
        r"x' \in DOMAIN [a \in {1}, b \in {{1}} \cup SUBSET {1} |-> 0]",
        "x[1] <= 1",
    );
    check_conversion(
        dir.path(),
        name,
        &tla,
        SHARED_CFG,
        Decline::Identity(
            "an assignment from a set TLC may hold unbuilt, which it enumerates with repeats",
        ),
        Answer::passed((3, 10, 2)),
    );
}

#[test]
fn applying_a_function_first_can_leave_it_unbuilt() {
    let dir = tempfile::tempdir().unwrap();
    let name = "SharedMulti";
    let inv = r"LET f == [i \in {1}, j \in {2} |-> x] IN f[1,2] = x /\ [f EXCEPT ![m] = 0] = f";
    let tla = shared_model(name, "", "x = 0", "x' = 1", inv);
    let trace = [json!({"x":"0"})];
    let error = Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
    check_conversion(dir.path(), name, &tla, SHARED_CFG, UNBUILT, error);

    let name = "TooLong";
    let pass = Answer::passed((2, 3, 2));
    let inv = r"[a \in {1}, b \in {2} |-> x][1,2,3] = x";
    let tla = shared_model(name, "", "x = 0", "x' = 1", inv);
    check_kept_function(dir.path(), name, &tla, SHARED_CFG, pass);

    let name = "HiddenLong";
    let inv = r"x = 0 \/ (IF x = 1 THEN [a \in {1}, b \in {2} |-> x] ELSE [a \in {1}, b \in {3} |-> x])[1,2,3] = x";
    let tla = shared_model(name, "", "x = 0", "x' = 1", inv);
    check_conversion(dir.path(), name, &tla, SHARED_CFG, UNBUILT, pass);
}

#[test]
fn a_walked_let_rebuilds_functions_but_a_value_binding_shares_them() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let trace = [json!({"x":"0"})];
    let next_error = Answer::error(75, "next_evaluation", (1, 1, 1), &trace);
    let init_error = Answer::error(75, "init_evaluation", (0, 0, 0), &[]);
    let pass = Answer::passed((2, 3, 2));
    let shared = Decline::Generation("membership in the domain of a shared lazy function");
    for (suffix, alias, compare) in [
        ("Bare", "", "f = f"),
        ("Tuple", "", "<<f>> = <<f>>"),
        ("Set", "", r"f \in {f}"),
        ("Alias", " g == f", "g = g"),
    ] {
        let test = format!(
            r"LET f == [s \in SUBSET {{1}} |-> 0]{alias} IN {compare} /\ m \notin DOMAIN f"
        );
        let action = format!(r"{test} /\ x' = 1");
        let initial = format!(r"{test} /\ x = 0");
        for (scope, init, next, inv, want) in [
            ("Init", initial.as_str(), "x' = x", "TRUE", init_error),
            ("Next", "x = 0", action.as_str(), "TRUE", next_error),
            ("Expr", "x = 0", "x' = 1", test.as_str(), pass),
        ] {
            let name = format!("{scope}{suffix}");
            let tla = shared_model(&name, "", init, next, inv);
            check_function(dir, &name, &tla, want);
        }
        let name = format!("Enabled{suffix}");
        let tla = shared_model(&name, "", "x = 0", "x' = 1", &format!("ENABLED ({action})"));
        check_conversion(dir, &name, &tla, SHARED_CFG, shared, pass);
    }
    for (name, defs, next, inv, why, want) in [
        (
            "Argument",
            r"Test(u) == u = u /\ m \notin DOMAIN u",
            r"Test([s \in SUBSET {1} |-> 0]) /\ x' = 1",
            "TRUE",
            shared,
            pass,
        ),
        (
            "EnabledCaller",
            r"Make(i) == [s \in SUBSET {i} |-> i]",
            "x' = 1",
            r"ENABLED (LET f == Make(x) IN f = f /\ m \notin DOMAIN f /\ x' = 1)",
            Decline::Runner("comparison of mixed value kinds"),
            pass,
        ),
        (
            "NextRecord",
            "",
            r"LET r == [k |-> [s \in SUBSET {1} |-> 0]] IN r = r /\ m \notin DOMAIN r.k /\ x' = 1",
            "TRUE",
            Decline::Generation("a shared record selected with a lazy function target"),
            next_error,
        ),
    ] {
        let tla = shared_model(name, defs, "x = 0", next, inv);
        check_conversion(dir, name, &tla, SHARED_CFG, why, want);
    }
    let next = r"LET f == [s \in SUBSET {1} |-> 0] IN f = f /\ x' = [f EXCEPT ![m] = 1]";
    let tla = shared_model("LetPower", "", "x = 0", next, "TRUE");
    check_function(dir, "LetPower", &tla, next_error);
    let next = r"LET f == [p \in (1..2) \X {} |-> x] IN f = f /\ [f EXCEPT ![1] = 5] = f /\ x' = 1";
    let tla = shared_model("LetProduct", "", "x = 0", next, "x <= 1");
    check_function(dir, "LetProduct", &tla, next_error);
}

#[test]
fn an_action_comparison_cannot_hide_a_successor() {
    let dir = tempfile::tempdir().unwrap();
    let next = r#"LET f == [s \in [{1} -> {0}] |-> ToString(DOMAIN s)] IN x = 0 /\ f = f /\ f[<<0>>] = "1..1" /\ x' = 1"#;
    let tla = shared_model("LetHidden", "", "x = 0", next, "x = 0");
    let trace = [json!({"x":"0"}), json!({"x":"1"})];
    let want = Answer::violated("Inv", (2, 2, 2), &trace);
    check_conversion(dir.path(), "LetHidden", &tla, SHARED_CFG, UNPLANNED, want);
    let (spec, cfg) = write_spec(dir.path(), "LetHidden", &tla, SHARED_CFG);
    for flags in [["--threads", "4"], ["--dfid", "5"]] {
        let (code, v) = crate::support::check(&spec, &cfg, "interp", &flags.map(String::from));
        assert_answer(&format!("{flags:?}"), code, &v, &want);
    }
}

const EMPTY_FUNCTION: &str = r"F == [a \in SUBSET {1}, b \in {} |-> b]";

#[test]
fn a_failed_selection_must_not_succeed_by_printing_the_shared_function() {
    let dir = tempfile::tempdir().unwrap();
    const CHANGE: &str = "formatting a shared function changes its EXCEPT selection during replay";
    let search = Refusals {
        interp: Decline::Runner(CHANGE),
        cold: Decline::Runner(CHANGE),
        compiled: EMPTY_ARITY,
    };
    for (name, init, next, inv, why) in [
        (
            "SharedSelectInit",
            "x = [F EXCEPT ![{1}] = 1]",
            "x' = x",
            "TRUE",
            search,
        ),
        (
            "SharedSelectNext",
            "x = 0",
            r"x = 0 /\ x' = [F EXCEPT ![{1}] = 1]",
            "TRUE",
            Refusals {
                compiled: UNBUILT,
                ..search
            },
        ),
        (
            "SharedSelectInv",
            "x = 0",
            "x' = 1",
            "[F EXCEPT ![{1}] = 1] = F",
            Refusals::same(Decline::Generation(CHANGE)),
        ),
        (
            "SharedStateSelect",
            "x = 0",
            "x' = 1",
            "x = 0 => [F EXCEPT ![{1}] = 1] = F",
            Refusals {
                compiled: UNBUILT,
                ..search
            },
        ),
    ] {
        let tla = shared_model(name, EMPTY_FUNCTION, init, next, inv);
        why.check(dir.path(), name, &tla, SHARED_CFG);
    }
    let defs = format!("G == [s \\in SUBSET {{1}} |-> 0]\n{EMPTY_FUNCTION}");
    let tla = shared_model(
        "SharedNestedInv",
        &defs,
        "x = 0",
        "x' = 1",
        "[F EXCEPT ![{G}] = 1] = F",
    );
    Refusals::same(Decline::Generation(CHANGE)).check(
        dir.path(),
        "SharedNestedInv",
        &tla,
        SHARED_CFG,
    );

    let tla = shared_model(
        "SharedForcedSelect",
        r"F == [s \in SUBSET {1}, t \in {} |-> 0]",
        "x = 0",
        r"F = F /\ x' = [F EXCEPT ![m] = 1]",
        "TRUE",
    );
    check_conversion(
        dir.path(),
        "SharedForcedSelect",
        &tla,
        SHARED_CFG,
        EMPTY_ARITY,
        Answer::passed((2, 3, 2)),
    );
}

#[test]
fn printing_the_arguments_preserves_function_errors() {
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"x":"0"})];
    let next_error = Answer::error(75, "next_evaluation", (1, 1, 1), &trace);
    for (op, value, invariant) in [
        ("Apply", "F[{1}]", "F[{1}] = 1"),
        ("Member", r"(m \in F)", r"m \in F"),
        ("Finite", "IsFiniteSet(F)", "IsFiniteSet(F)"),
    ] {
        let name = format!("Shared{op}Inv");
        let applied = op == "Apply";
        let tla = shared_model(&name, EMPTY_FUNCTION, "x = 0", "x' = 1", invariant);
        check_compiled(
            dir.path(),
            &name,
            &tla,
            SHARED_CFG,
            (!applied).then_some(EMPTY_ARITY),
            Answer::invariant_error(75, "Inv", (1, 1, 1), &trace),
        );
        let name = format!("Shared{op}Init");
        let tla = shared_model(
            &name,
            EMPTY_FUNCTION,
            &format!("x = {value}"),
            "x' = x",
            "TRUE",
        );
        let want = Answer::error(75, "init_evaluation", (0, 0, 0), &[]);
        // applying the function fails Init on every backend before any compilation
        let why = (!applied).then_some(EMPTY_ARITY);
        check_compiled(dir.path(), &name, &tla, SHARED_CFG, why, want);
        let name = format!("Shared{op}Next");
        let next = format!(r"x = 0 /\ x' = {value}");
        let tla = shared_model(&name, EMPTY_FUNCTION, "x = 0", &next, "TRUE");
        let why = (!applied).then_some(UNBUILT);
        check_compiled(dir.path(), &name, &tla, SHARED_CFG, why, next_error);
    }
    let next = format!(r"LET {EMPTY_FUNCTION} IN x = 0 /\ x' = [F EXCEPT ![{{1}}] = 1]");
    let tla = shared_model("LocalSelectNext", "", "x = 0", &next, "TRUE");
    check_conversion(
        dir.path(),
        "LocalSelectNext",
        &tla,
        SHARED_CFG,
        UNBUILT,
        next_error,
    );
    let tla = shared_model("PowerApply", POWER, "x = 0", "x' = F[m]", "TRUE");
    check_function(dir.path(), "PowerApply", &tla, next_error);
}

#[test]
fn a_wrong_width_tuple_must_first_be_a_member() {
    let dir = tempfile::tempdir().unwrap();
    let defs = r"F == [<<a,b>> \in (SUBSET {1}) \X {1} \X {1} |-> 0]";
    const NULL: &str = "a tuple member of the wrong width makes a lazy function return Java null";
    let why = Refusals {
        interp: Decline::Runner(NULL),
        cold: Decline::Runner(NULL),
        compiled: Decline::Generation(NULL),
    };
    let next = "x' = F[<<{},1,1>>]";
    for (name, definitions, action) in [
        ("SharedTupleWidth", defs, next.to_owned()),
        ("LocalTupleWidth", "", format!("LET {defs} IN {next}")),
    ] {
        let tla = shared_model(name, definitions, "x = 0", &action, "TRUE");
        why.check(dir.path(), name, &tla, SHARED_CFG);
    }
    let trace = [json!({"x":"0"})];
    let tla = shared_model("WidthOutside", defs, "x = 0", "x' = F[<<{},1,2>>]", "TRUE");
    check_function(
        dir.path(),
        "WidthOutside",
        &tla,
        Answer::error(75, "next_evaluation", (1, 1, 1), &trace),
    );
    let defs = r"F == [<<a,b>> \in (SUBSET {1}) \X {1} |-> 0]";
    let tla = shared_model("WidthHit", defs, "x = 0", "x' = F[<<{},1>>]", "TRUE");
    check_function(dir.path(), "WidthHit", &tla, Answer::passed((1, 2, 1)));
}

#[test]
fn direct_key_uses_need_no_shared_function_graph() {
    let dir = tempfile::tempdir().unwrap();
    let want = Answer::passed((2, 3, 2));
    for (name, defs, next) in [
        (
            "LookupRecursive",
            r"F[n \in SUBSET {1,2}] == IF n = {} THEN 0 ELSE 1 + F[n \ {CHOOSE a \in n : TRUE}]",
            "x' = F[{1,2}]",
        ),
        (
            "LookupPower",
            r"F == [n \in SUBSET {1,2} |-> Cardinality(n)]",
            "x' = F[{1,2}]",
        ),
        (
            "LookupFunction",
            r"F == [n \in [{1} -> {1,2}] |-> n[1]]",
            "x' = F[<<2>>]",
        ),
        (
            "LookupTwo",
            r"F == [n \in SUBSET {1,2}, i \in {1,2} |-> i]",
            "x' = F[{1,2}, 2]",
        ),
    ] {
        let tla = shared_model(name, defs, "x = 0", next, r"x \in 0..2");
        check_function(dir.path(), name, &tla, want);
        let (spec, cfg) = write_spec(dir.path(), name, &tla, SHARED_CFG);
        let (code, v) = crate::support::check(&spec, &cfg, "auto", &[]);
        assert_answer(name, code, &v, &want);
        assert_eq!(v["cpu_backend"], "jit", "{name}: {v}");
    }
}

/// Only the first parent on the second level converts the function. Subsequent
/// parents must use the same graph, including across worker windows
#[test]
fn conversion_belongs_to_the_run_not_the_worker() {
    let dir = tempfile::tempdir().unwrap();
    for (name, defs, function, init, next, first, totals, why) in [
        (
            "Small",
            POWER,
            "F",
            "x = 0",
            r"x < 5 /\ x' = x + 1",
            1,
            (6, 6, 6),
            Some(UNBUILT),
        ),
        (
            "Parallel",
            POWER,
            "F",
            r"x \in 1..100",
            r"x < 400 /\ x' = x + 100",
            101,
            (499, 499, 5),
            Some(UNBUILT),
        ),
        (
            "Long",
            POWER,
            "F",
            r"x \in 1..5000",
            r"x < 20000 /\ x' = x + 5000",
            5001,
            (24999, 24999, 5),
            None,
        ),
        (
            "Boxed",
            "Wrap(S) == <<[s \\in SUBSET S |-> 0]>>\nB == Wrap({1})",
            "B[1]",
            r"x \in 1..100",
            r"x < 400 /\ x' = x + 100",
            101,
            (499, 499, 5),
            Some(OPAQUE),
        ),
    ] {
        let inv = format!(
            r"IF x = {first} THEN {function} = {function} ELSE x < {first} \/ m \notin DOMAIN {function}"
        );
        let tla = shared_model(name, defs, init, next, &inv);
        let want = Answer::passed(totals);
        check_compiled_to(
            dir.path(),
            name,
            &tla,
            SHARED_CFG,
            &want,
            |at, code, v| match why {
                Some(why) => assert_declined(at, code, v, why),
                // the compiled search stops at the initial states before it meets the function
                None => {
                    let message = "an interval of 5000 is too large";
                    let limit = json!({"kind": "capacity", "message": message, "hint": null});
                    assert_eq!((code, &v["error"]), (Some(1), &limit), "{at}: {v}");
                    assert!(v["stats"].is_null(), "{at}: {v}");
                }
            },
        );
        let (spec, cfg) = write_spec(dir.path(), name, &tla, SHARED_CFG);
        for workers in ["1", "2", "4"] {
            let flags = ["--threads".into(), workers.into()];
            let (code, v) = crate::support::check(&spec, &cfg, "interp", &flags);
            assert_answer(&format!("{name} {workers} workers"), code, &v, &want);
        }
    }
}

#[test]
fn named_and_parameter_domains_use_the_actual_set() {
    let dir = tempfile::tempdir().unwrap();
    let make = r"Make(S) == [i \in S |-> 0]";
    let pass = Answer::passed((1, 2, 1));
    for (name, defs, inv) in [
        ("Named", "S == {1}\nF == [i \\in S |-> 2]", "F[x] = 2"),
        (
            "ListedActual",
            &format!("{make}\nF == Make({{1}})"),
            "F[x] = 0",
        ),
    ] {
        let tla = shared_model(name, defs, "x = 1", "x' = x", inv);
        crate::gen_error_class::check_every_mode(
            dir.path(),
            name,
            &tla,
            SHARED_CFG,
            |at, code, v| assert_answer(at, code, v, &pass),
        );
    }
    let lazy = shared_model(
        "LazyActual",
        &format!("{make}\nF == Make(SUBSET {{1}})"),
        "x = 1",
        "x' = x",
        r"F = F /\ m \notin DOMAIN F",
    );
    check_kept_function(dir.path(), "LazyActual", &lazy, SHARED_CFG, pass);
}

#[test]
fn a_tuple_receiver_does_not_request_the_function_graph() {
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"x":"0"})];
    let error = Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
    let differs = Some(DIFFERS);
    for (name, inv, why, want) in [
        ("TupleEq", r"<<>> = F /\ 1 \notin DOMAIN F", differs, error),
        (
            "TupleSet",
            r"F \in {<<>>} /\ 1 \notin DOMAIN F",
            differs,
            error,
        ),
        (
            "TupleSeq",
            r"F \in Seq({1}) /\ 1 \notin DOMAIN F",
            differs,
            error,
        ),
        (
            "TupleProduct",
            r"F \notin ({1} \X {2}) /\ 1 \notin DOMAIN F",
            differs,
            error,
        ),
        (
            "TupleExcept",
            r"<<>> = F /\ [F EXCEPT ![1] = 2] = <<>>",
            differs,
            error,
        ),
        (
            "TupleCompare",
            r"Cardinality({F, <<>>}) = 1 /\ 1 \notin DOMAIN F",
            differs,
            error,
        ),
        (
            "TupleReverse",
            r"F = <<>> /\ 1 \notin DOMAIN F",
            None,
            Answer::passed((2, 3, 2)),
        ),
    ] {
        let tla = shared_model(
            name,
            r"F == [s \in [{1} -> {}] |-> 0]",
            "x = 0",
            "x' = 1",
            inv,
        );
        check_compiled(dir.path(), name, &tla, SHARED_CFG, why, want);
    }
}

#[test]
fn startup_keeps_the_recursive_function_and_the_domain_read_before_conversion() {
    let dir = tempfile::tempdir().unwrap();
    let rec = r"F[s \in SUBSET {1}] == IF s = {} THEN 0 ELSE F[s \ {1}] + 1";
    let pass = Answer::passed((2, 3, 2));
    let trace = [json!({"x":"0"})];
    for (name, defs, inv, why, want) in [
        (
            "RecDomain",
            rec,
            r"F = F /\ m \notin DOMAIN F /\ F[{1}] = 1",
            None,
            pass,
        ),
        (
            "RecExcept",
            rec,
            r"F = F /\ [F EXCEPT ![m] = 1] = F",
            None,
            pass,
        ),
        (
            "Domain",
            &format!("{POWER}\nDD == DOMAIN F"),
            r"F = F /\ m \notin DD",
            Some(Decline::Generation(
                "TLC keeps this Subset unlisted or unbuilt",
            )),
            Answer::invariant_error(75, "Inv", (1, 1, 1), &trace),
        ),
    ] {
        let tla = shared_model(name, defs, "x = 0", "x' = 1", inv);
        check_compiled(dir.path(), name, &tla, SHARED_CFG, why, want);
    }
}

#[test]
fn except_checks_the_key_even_when_a_lazy_product_is_empty() {
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"x":"0"})];
    let error = Answer::error(75, "next_evaluation", (1, 1, 1), &trace);
    for (name, domain, comparison, key, want) in [
        ("EmptyExcept", r"(1..2) \X S", "<<1>> # f", "1", error),
        ("EmptyForced", r"(1..2) \X S", "f = f", "1", error),
        ("EmptyFuncSet", "[{1} -> S]", "<<1>> # f", "1", error),
        (
            "EmptyValid",
            r"(1..2) \X S",
            "<<1>> # f",
            "<<1, 2>>",
            Answer::passed((2, 3, 2)),
        ),
    ] {
        let next = format!(
            r"LET f == [p \in {domain} |-> x] IN {comparison} /\ [f EXCEPT ![{key}] = 5] = f /\ x' = 1"
        );
        let tla = shared_model(name, "S == {}", "x = 0", &next, "x <= 1");
        crate::gen_error_class::check_every_mode(
            dir.path(),
            name,
            &tla,
            SHARED_CFG,
            |at, code, v| {
                assert_answer(at, code, v, &want);
            },
        );
        let (spec, cfg) = write_spec(dir.path(), name, &tla, SHARED_CFG);
        let (code, v) = crate::support::check(&spec, &cfg, "auto", &[]);
        assert_answer(name, code, &v, &want);
    }

    // before assignment the walk enters an action LET directly. After assignment
    // the same LET is a value, and the comparison can change the EXCEPT check
    let body = r"LET f == [p \in (1..2) \X S |-> x] IN f = f /\ [f EXCEPT ![1] = 5] = f";
    let inner = shared_model(
        "InnerAction",
        "S == {}",
        "x = 0",
        &format!(r"x = 0 /\ {body} /\ x' = 1"),
        "x <= 1",
    );
    crate::gen_error_class::check_every_mode(
        dir.path(),
        "InnerAction",
        &inner,
        SHARED_CFG,
        |at, code, v| assert_answer(at, code, v, &error),
    );
    let bound = shared_model(
        "BoundNext",
        "S == {}",
        "x = 0",
        &format!(r"x' = 1 /\ {body}"),
        "x <= 1",
    );
    check_conversion(
        dir.path(),
        "BoundNext",
        &bound,
        SHARED_CFG,
        DIFFERS,
        Answer::passed((2, 3, 2)),
    );

    for (name, comparison, want) in [
        ("SharedEq", "f = f", Answer::passed((2, 3, 2))),
        (
            "SharedTuple",
            "<<1>> # f",
            Answer::invariant_error(75, "Inv", (1, 1, 1), &trace),
        ),
    ] {
        let inv = format!(
            r"LET f == [p \in (1..2) \X S |-> x] IN {comparison} /\ [f EXCEPT ![1] = 5] = f"
        );
        let tla = shared_model(name, "S == {}", "x = 0", "x' = 1", &inv);
        check_conversion(dir.path(), name, &tla, SHARED_CFG, DIFFERS, want);
    }
}

#[test]
fn print_copies_functions_in_tuples_and_records_but_shares_set_members() {
    let dir = tempfile::tempdir().unwrap();
    let tuple = "<<({} :> 0 @@ {1} :> 0)>>";
    let record = "[a |-> ({} :> 0 @@ {1} :> 0)]";
    let set = "{({} :> 0 @@ {1} :> 0)}";
    let pass = Answer::passed((2, 3, 2));
    let trace = [json!({"x":"0"})];
    let error = Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
    let observe = r"x <= 1 /\ m \notin DOMAIN F";
    for (name, assume, inv, text, why, want) in [
        ("TuplePrint", "", "PrintT(<<F>>)", tuple, None, pass),
        (
            "ForcedPrint",
            "",
            r"F = F /\ PrintT(<<F>>)",
            tuple,
            None,
            pass,
        ),
        ("SetPrint", "", "PrintT({F})", set, None, pass),
        ("RecordPrint", "", "PrintT([a |-> F])", record, None, pass),
        ("CopySet", "ASSUME PrintT({F})", observe, set, None, pass),
        (
            "CopyTuple",
            "ASSUME PrintT(<<F>>)",
            observe,
            tuple,
            Some(DIFFERS),
            error,
        ),
        (
            "CopyRecord",
            "ASSUME PrintT([a |-> F])",
            observe,
            record,
            Some(DIFFERS),
            error,
        ),
    ] {
        let tla = shared_model(name, &format!("{POWER}\n{assume}"), "x = 0", "x' = 1", inv);
        let prints = [text];
        let want = want.printing(&prints);
        check_compiled_to(
            dir.path(),
            name,
            &tla,
            SHARED_CFG,
            &want,
            |at, code, v| match why {
                Some(why) => assert_declined_after(at, code, v, why, &prints),
                None => assert_answer(at, code, v, &want),
            },
        );
    }
}

/// A state-level FALSE fails on the initial state. Only the constant form fails at startup
#[test]
fn conversion_changes_the_domain_test_and_lookup_key() {
    let dir = tempfile::tempdir().unwrap();
    let state = [json!({"x":"0"})];
    let pass = Answer::passed((1, 2, 1));
    enum Startup<'a> {
        Opaque(Answer<'a>),
        False,
    }
    use Startup::{False, Opaque};

    let subset = "CONSTANT m\nF == [s \\in SUBSET {1} |-> 0]";
    let functions = r"F == [s \in [{1} -> {0}] |-> ToString(DOMAIN s)]";
    let model = "CONSTANT m = m";
    for (name, def, cfg, inv, startup) in [
        (
            "Power",
            subset,
            model,
            r"m \notin DOMAIN F",
            Opaque(Answer::invariant_error(75, "Inv", (1, 1, 1), &state)),
        ),
        (
            "PowerForced",
            subset,
            model,
            r"F = F /\ m \notin DOMAIN F",
            Opaque(pass),
        ),
        (
            "Funcs",
            functions,
            "",
            r#"x = 0 /\ F[<<0>>] = "1..1""#,
            Opaque(pass),
        ),
        (
            "FuncsForced",
            functions,
            "",
            r#"x = 0 /\ F = F /\ F[<<0>>] = "1..1""#,
            Opaque(Answer::violated_initially("Inv", &state)),
        ),
        (
            "FuncsForcedConst",
            functions,
            "",
            r#"F = F /\ F[<<0>>] = "1..1""#,
            False,
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\n{def}\nInit == x = 0\nNext == x' = x\nInv == {inv}\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT Next\n{cfg}\nINVARIANT Inv\n");
        match startup {
            Opaque(want) => {
                let why = def
                    .contains("ToString")
                    .then_some(Decline::Generation("the operator ToString"));
                check_compiled(dir.path(), name, &tla, &cfg, why, want);
            }
            False => {
                crate::gen_error_class::check_every_mode(
                    dir.path(),
                    name,
                    &tla,
                    &cfg,
                    |at, code, v| {
                        assert_eq!(code, Some(151), "{at}: {v}");
                        assert_eq!(v["error"]["kind"], "config");
                        assert!(v["stats"].is_null() && v["trace"].is_null());
                    },
                );
            }
        }
    }
}

/// Filtering the converted domain tests the second key even though the first one matches.
/// Unfolding F back to its constructor would skip the division by zero
#[test]
fn startup_conversion_survives_automatic_backend_selection() {
    let dir = tempfile::tempdir().unwrap();
    let filter = r"{} \in {s \in DOMAIN F : IF s = {} THEN TRUE ELSE 1 \div 0 = 0}";
    let initial = format!(r"x = 0 /\ ({filter})");
    let action = format!(r"x' = x /\ ({filter})");
    let delayed = format!(r"x < 29999 \/ ({filter})");
    let trace: Vec<_> = (0..30_000).map(|x| json!({"x": x.to_string()})).collect();
    let stutter = "x' = x";
    let pass = Answer::passed((1, 2, 1));
    for (name, next, inv, view, want) in [
        (
            "FilterOverConvertedDomShort",
            stutter,
            initial.as_str(),
            None,
            Answer::invariant_error(75, "Inv", (1, 1, 1), &[]),
        ),
        (
            "FilterOverConvertedDomNext",
            action.as_str(),
            "x = 0",
            None,
            Answer::error(255, "next_evaluation", (1, 1, 1), &trace[..1]),
        ),
        (
            "AutoConvertedDomBug",
            r"x < 30000 /\ x' = x + 1",
            delayed.as_str(),
            None,
            Answer::invariant_error(76, "Inv", (30_000, 30_000, 30_000), &trace),
        ),
        (
            "AssumeConvDomModel",
            stutter,
            r"x = 0 /\ m \notin DOMAIN F",
            None,
            pass,
        ),
        ("CompareConverted", stutter, r"x = 0 /\ F = F", None, pass),
        (
            "AssumeConvDomView",
            "x' = 1",
            "x <= 1",
            Some(r"V == <<x, m \in DOMAIN F>>"),
            Answer::passed((2, 3, 2)),
        ),
    ] {
        let (definition, option) = view.map_or(("", ""), |v| (v, "VIEW V"));
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nCONSTANT m\nVARIABLE x\n\
             F == [s \\in SUBSET {{1}} |-> 0]\nASSUME F = F\nInit == x = 0\n\
             Next == {next}\nInv == {inv}\n{definition}\n====\n"
        );
        let cfg = format!(
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT m = m\nCHECK_DEADLOCK FALSE\n{option}\n"
        );
        if view.is_none() {
            check_long_run(dir.path(), name, &tla, &cfg, want);
            continue;
        }
        // the cfg's VIEW allows no `--compact`
        let (spec, conf) = write_spec(dir.path(), name, &tla, &cfg);
        for backend in crate::gen_error_class::EVERY_BACKEND {
            let (code, v) = crate::support::check(&spec, &conf, backend, &[]);
            assert_answer(&format!("{name} {backend}"), code, &v, &want);
        }
    }
}

fn compiled_refusal(interpreted: bool, code: Option<i32>, v: &Value, case: &str) -> bool {
    if interpreted || code != Some(1) {
        return false;
    }
    assert_eq!(v["result"], "stopped", "{case}: {v}");
    assert!(
        matches!(v["error"]["kind"].as_str(), Some("runner" | "generation")),
        "{case}: {v}"
    );
    assert!(v["stats"].is_null() && v["trace"].is_null(), "{case}: {v}");
    true
}

#[test]
fn unlisted_enumerations_and_java_functions_keep_the_comparison_receiver() {
    let cases = [
        (r"\E S \in {{SUBSET Nat}} : m1 \in S", None),
        (r"\E S \in {{UNION {Nat}}} : m1 \in S", None),
        (r"\E S \in {{{SUBSET Nat}}} : {m1} \in S", None),
        (r"m1 \in {SUBSET Nat : i \in {1}}", None),
        (r"m1 \in ({SUBSET Nat} \cup {})", None),
        (r"m1 \in UNION {{SUBSET Nat}}", None),
        (r"\E S \in {{m1, m2}} : F \in S", Some(false)),
        (r"\E S \in {{m1}} : F \in S", Some(false)),
        (
            r"\E S \in {{<<1, m1>>, <<1, m2>>}} : <<1, F>> \in S",
            Some(false),
        ),
        (r"m1 \in ({m1, m2} \cup {F})", Some(true)),
        (r"F \in ({m1} \cup {m2})", Some(false)),
        (r"F \in UNION {{m1}, {m2}}", Some(false)),
        (r"F \in Range(<<m1, m2>>)", Some(false)),
        (r"<<F>> \in AllSubSeqs(<<m1>>)", Some(false)),
        (r"LET S == {m1,m2} IN (F \in S) \/ (F \in S)", Some(false)),
        (r"AntiFunction(<<m1, F>>)[m1] = 1", None),
        (r"~((F :> m1) \in Permutations({m1}))", Some(true)),
        (
            r"~(((m1 :> F) @@ (m2 :> m1)) \in Permutations({m1, m2}))",
            Some(true),
        ),
        (r"IsInjective((1 :> m1) @@ (2 :> F))", None),
        (
            r"\E P \in {Permutations({m1})} : Cardinality(P) = 1 /\ (F :> m1) \in P",
            None,
        ),
        (
            r"\E P \in {Permutations({m1,m2})} : Cardinality(P) = 2 /\ ((m1 :> F) @@ (m2 :> m1)) \in P",
            None,
        ),
    ];
    for (predicate, expected) in cases {
        let want = if expected == Some(true) { 1 } else { 2 };
        let spec = format!(
            r"---- MODULE M ----
EXTENDS Naturals, FiniteSets, TLC, Functions, SequencesExt
CONSTANTS m1, m2
VARIABLE x
F == [n \in Nat |-> n]
Init == x = 0
Next == x = 0 /\ x' = IF ({predicate}) THEN 1 ELSE 2
Inv == x = 0 \/ x = {want}
====
"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS m1 = m1 m2 = m2\n";
        for (at, (code, v)) in crate::support::check_modes(&spec, cfg, &[], "interp") {
            let case = format!("{at} {predicate}: {v}");
            if expected.is_some() {
                assert_eq!(code, Some(0), "{case}");
                assert_eq!(counts(&v), (2, 2, 2), "{case}");
            } else {
                assert_eq!(code, Some(75), "{case}");
                assert_eq!(v["error"]["kind"], "next_evaluation", "{case}");
                assert_eq!(v["trace"][0]["tla"]["x"], "0", "{case}");
            }
        }
    }
}

#[test]
fn asymmetric_literals_preserve_membership_order_until_forced() {
    use crate::support::check_modes;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANTS m1 = m1 m2 = m2\n";
    let module = |init: &str, next: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, FiniteSets
CONSTANTS m1, m2
VARIABLE x
F == [n \in Nat |-> n]
Init == {init}
Next == {next}
====
"
        )
    };
    for predicate in [
        r"m2 \in {F, m1, m2}",
        r"m2 \in {UNION {Nat}, m1, m2}",
        r"m2 \in {SUBSET Nat, m1, m2}",
        r"m1 \in UNION {{F, m1, m2}}",
        r"\E S \in {{F, m1, m2}} : m2 \in S",
    ] {
        let tla = module("x = 0", &format!(r"x = 0 /\ ({predicate}) /\ x' = 1"));
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in check_modes(&tla, cfg, &[], backend) {
                let case = format!("{at} {predicate}: {v}");
                if compiled_refusal(backend == "interp", code, &v, &case) {
                    continue;
                }
                assert_eq!(code, Some(75), "{case}");
                assert_eq!(v["error"]["kind"], "next_evaluation", "{case}");
                assert_eq!(v["trace"][0]["tla"]["x"], "0", "{case}");
            }
        }
    }
    let alias = module(
        "x = <<0, FALSE>>",
        r"x[1] = 0 /\ \E S \in {{F, m1, m2}} : x' = <<Cardinality(S), m2 \in S>>",
    );
    let stored = module("x = 0", r"x = 0 /\ x' = {F, m1, m2}");
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in check_modes(&alias, cfg, &[], backend) {
            if compiled_refusal(backend == "interp", code, &v, &at) {
                continue;
            }
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(counts(&v), (2, 2, 2), "{at}: {v}");
        }
        for (at, (code, v)) in check_modes(&stored, cfg, &[], backend) {
            if compiled_refusal(backend == "interp", code, &v, &at) {
                continue;
            }
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
            assert_eq!(v["trace"][0]["tla"]["x"], "0", "{at}: {v}");
        }
    }
}

#[test]
fn singleton_model_union_defers_search_but_difference_preserves_it() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANTS m1 = m1 m2 = m2 m3 = m3\n";
    for (expr, code) in [
        (r"x \cup {m1}", 0),
        (r"x \cup {m3}", 0),
        (r"x \ {m1}", 75),
        (r"x \ {m3}", 75),
    ] {
        let spec = format!(
            r"---- MODULE M ----
EXTENDS Naturals
CONSTANTS m1, m2, m3
VARIABLE x
F == [n \in Nat |-> n]
Init == x = {{m1, m2}}
Next == x /= {{}} /\ F \notin ({expr}) /\ x' = {{}}
====
"
        );
        for (at, (actual, v)) in crate::support::check_modes(&spec, cfg, &[], "interp") {
            let case = format!("{at}, {expr}: {v}");
            assert_eq!(actual, Some(code), "{case}");
            if code == 0 {
                assert_eq!(counts(&v), (2, 2, 2), "{case}");
            } else {
                assert_eq!(v["error"]["kind"], "next_evaluation", "{case}");
                assert_eq!(v["trace"][0]["tla"]["x"], "{m1, m2}", "{case}");
            }
        }
    }
}

#[test]
fn sorted_membership_compares_the_incoming_lambda_with_the_stored_model() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANTS m1 = m1 m2 = m2\n";
    for predicate in [r"F \in x", r"m1 \in (x \cup {F})"] {
        let spec = format!(
            r"---- MODULE M ----
EXTENDS Naturals
CONSTANTS m1, m2
VARIABLE x
F == [n \in Nat |-> n]
Init == x = {{m1, m2}}
Next == x /= {{}} /\ x' = IF {predicate} THEN {{}} ELSE {{}}
====
"
        );
        crate::evaluation_order::assert_verdict_declined(
            predicate,
            &spec,
            cfg,
            OPAQUE,
            Answer::error(75, "next_evaluation", (1, 1, 1), &[json!({"x":"{m1, m2}"})]),
        );
    }
}

/// TLC names the initial state for members of two kinds but not for module sets
#[test]
fn cardinality_forces_mixed_literals_in_invariants() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (predicate, names_state) in [
        (r#"LET S == {1, "a"} IN Cardinality(S) = 2"#, true),
        (r#"Cardinality({2, 1, "a"}) = 3"#, true),
        ("Cardinality({Nat, STRING}) = 2", false),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == {predicate}\n====\n"
        );
        for (at, code, v) in crate::support::check_every_run(&tla, cfg, &[], &[]) {
            let case = format!("{at:?} {predicate}: {v}");
            if compiled_refusal(matches!(at, crate::support::Run::Interp), code, &v, &case) {
                continue;
            }
            assert_eq!(code, Some(75), "{case}");
            assert_eq!(v["result"], "error", "{case}");
            assert!(v["stats"].is_null(), "{case}");
            if v["cpu_backend"] == "interp" {
                assert_eq!(v["error"]["kind"], "evaluation", "{case}");
                assert_eq!(v["error"]["invariant"], "Inv", "{case}");
                if names_state {
                    assert_eq!(v["trace"][0]["tla"]["x"], "0", "{case}");
                } else {
                    assert!(v["trace"].is_null(), "{case}");
                }
            } else {
                assert_eq!(v["error"]["kind"], "init_evaluation", "{case}");
                assert!(v["trace"].is_null(), "{case}");
            }
        }
    }
}

/// A model value can compare with a lambda without listing its domain. The incoming
/// lambda is the receiver here, so TLC must count Nat even after sorting a long prefix
#[test]
fn cardinality_forces_an_incoming_lambda_after_model_values() {
    for n in [1, 2, 22] {
        let mut names: Vec<_> = (1..=n).map(|i| format!("m{i}")).collect();
        let mut cfg = String::from("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
        for name in &names {
            cfg.push_str(&format!("CONSTANT {name} = {name}\n"));
        }
        let constants = names.join(", ");
        names.reverse();
        let prefix = names.join(", ");
        let tla = format!(
            r"---- MODULE M ----
EXTENDS Naturals, FiniteSets
CONSTANTS {constants}
VARIABLE x
F == [n \in Nat |-> n]
Init == x = 0
Next == x = 0 /\ x' = Cardinality({{{prefix}, F}})
====
"
        );
        crate::evaluation_order::assert_verdict_declined(
            &format!("{n} models"),
            &tla,
            &cfg,
            OPAQUE,
            Answer::error(75, "next_evaluation", (1, 1, 1), &[json!({"x":"0"})]),
        );
    }
}

/// The exit code and report of checking `Inv` over `VARIABLE v` with `init` and `next`, on
/// `backend`
fn check(
    dir: &Path,
    name: &str,
    init: &str,
    next: &str,
    defs: &str,
    backend: &str,
) -> (Option<i32>, Value) {
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE v\nInit == {init}\nNext == {next}\n{defs}\n====\n"
    );
    let (spec, conf) = write_spec(dir, name, &tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ]);
    (out.status.code(), json(&out))
}

fn applied_predicates_and_lazy_bounds() {
    let scratch = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\n";
    for (name, init, prints) in [
        (
            "RecInit",
            r"LET r[i \in {1}] == IF i = 1 THEN x = 1 ELSE r[i-1] IN r[1]",
            json!([]),
        ),
        (
            "RecEffects",
            r"LET r[i \in {1,2}] == IF i = 1 THEN Print(1, TRUE) ELSE Print(2, r[1]) IN r[1] /\ x = 1",
            json!(["1  TRUE"]),
        ),
        (
            "RecDomain",
            r"x = LET r[t \in {Print(7,1),2}] == IF t = 1 THEN 0 ELSE r[1] IN r[2]",
            json!(["7  1"]),
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\n====\n"
        );
        let (spec, conf) = write_spec(scratch.path(), name, &tla, cfg);
        for backend in ["interp"]
            .into_iter()
            .chain(BACKENDS.into_iter().filter(|_| name != "RecDomain"))
        {
            let (code, v) = crate::support::check(&spec, &conf, backend, &[]);
            if compiled_refusal(backend == "interp", code, &v, name) {
                continue;
            }
            assert_eq!(code, Some(0), "{name} {backend}: {v}");
            assert_eq!(counts(&v), (1, 2, 1));
            assert_eq!(v["prints"], prints, "{name} {backend}: {v}");
        }
    }
    for (name, init, exit) in [
        ("InitUnbuilt", r"[i \in SUBSET {1} |-> y = i][{}]", 0),
        (
            "InitBuilt",
            r"[i \in {1,2} |-> IF i = 1 THEN TRUE ELSE CASE FALSE -> TRUE][1] /\ y = 1",
            75,
        ),
        (
            "InitComplete",
            r"y = 1 /\ [i \in {1,2} |-> IF i = 1 THEN TRUE ELSE CASE FALSE -> TRUE][1]",
            0,
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE y\nInit == {init}\nNext == UNCHANGED y\n====\n"
        );
        let (spec, conf) = write_spec(scratch.path(), name, &tla, cfg);
        for backend in ["interp"]
            .into_iter()
            .chain(BACKENDS.into_iter().filter(|_| exit == 0))
        {
            let (code, v) = crate::support::check(&spec, &conf, backend, &[]);
            if compiled_refusal(backend == "interp", code, &v, name) {
                continue;
            }
            assert_eq!(code, Some(exit), "{name}: {v}");
            if exit == 0 {
                assert_eq!(counts(&v), (1, 2, 1));
            } else {
                assert_eq!(v["error"]["kind"], "init_evaluation");
                assert_eq!(v["stopped_bfs"]["generated"], 0);
            }
        }
    }
    for (expr, exit) in [
        (r"LET r[t \in {V}] == Len(t) IN r[<<1, 2, 3>>]", 0),
        (r"LET r[t \in {Len(V)}] == t IN r[3]", 0),
        (r"[t \in {V} |-> Len(t)][<<1, 2, 3>>]", 0),
        (r"LET r == [t \in {V} |-> Len(t)] IN r[<<1, 2, 3>>]", 0),
        ("LenOf(V)", 0),
        ("GlobalLen[<<1, 2, 3>>]", 0),
        (r"LET r[t \in {V}] == Len(t) IN 3", 0),
        (r"LET r[t \in {Print(7, V)}] == Len(t) IN r[<<1, 2, 3>>]", 0),
        (
            r"LET r[t \in {Print(7, V)}] == Len(t) IN <<r>>[1][<<1, 2, 3>>]",
            0,
        ),
        ("Len(V)", 75),
    ] {
        let tla = r#"---- MODULE LazyBound ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Variant(tag, val) == [t \in {tag} |-> val]
VariantGetOrElse(tag, v, d) == IF tag \in DOMAIN v THEN v[tag] ELSE d
V == VariantGetOrElse("A", Variant("B", CASE FALSE -> <<1>>), <<1, 2, 3>>)
LenOf(s) == LET r[t \in {s}] == Len(t) IN r[s]
GlobalLen[t \in {V}] == Len(t)
Init == x = EXPR
Next == UNCHANGED x
===="#
            .replace("EXPR", expr);
        let (spec, conf) = write_spec(scratch.path(), "LazyBound", &tla, cfg);
        let (code, v) = crate::support::check(&spec, &conf, "interp", &[]);
        assert_eq!(code, Some(exit), "{expr}: {v}");
        if exit == 0 {
            assert_eq!(counts(&v), (1, 2, 1));
        } else {
            assert_eq!(v["error"]["kind"], "init_evaluation");
            assert_eq!(v["stopped_bfs"]["generated"], 0);
        }
        if expr.contains("Print") {
            assert_eq!(v["prints"], json!(["7  <<1, 2, 3>>"]));
        }
    }
    for (name, init, next, exit) in [
        (
            "ApplyInit",
            r"x = 1 /\ [i \in {1} |-> y = i][1]",
            "UNCHANGED <<x,y>>",
            75,
        ),
        (
            "ApplyNext",
            r"x = 1 /\ y = 0",
            r"[i \in {1} |-> y' = i][1] /\ UNCHANGED x",
            0,
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x,y\nInit == {init}\nNext == {next}\n====\n"
        );
        let verify = |at: &str, code: Option<i32>, v: &Value| {
            if compiled_refusal(at == "interp", code, v, at) {
                return;
            }
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(v["prints"], json!([]));
            if exit == 0 {
                assert_eq!(counts(v), (2, 3, 2));
            } else {
                assert_eq!(v["error"]["kind"], "init_evaluation");
                assert_eq!(v["stopped_bfs"]["generated"], 0);
                assert_eq!(v["stopped_bfs"]["distinct"], 0);
                assert!(v["trace"].is_null());
            }
        };
        let (spec, conf) = write_spec(scratch.path(), name, &tla, cfg);
        let (code, v) = crate::support::check(&spec, &conf, "interp", &[]);
        verify("interp", code, &v);
        if name == "ApplyInit" {
            check_all_modes(scratch.path(), name, &tla, cfg, verify);
        }
    }
}

/// TLC 2.19: no error, with the counts given (distinct, generated, depth)
#[test]
fn a_constructor_chosen_or_with_several_bounds_is_applied_at_the_key() {
    applied_predicates_and_lazy_bounds();
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        // the two cases of issue #57
        (
            "ByIf",
            r"v \in BOOLEAN",
            r"Inv == (IF v THEN [i \in {0, 1} |-> 1 \div (1 - i)] ELSE [i \in {0, 1} |-> 1])[0] = 1",
            (2, 4, 1),
        ),
        (
            "TwoBounds",
            r"v \in 0..1",
            r"Inv == [i \in {0, 1}, j \in {0} |-> v \div (1 - i)][0, 0] = v",
            (2, 4, 1),
        ),
        // a CASE named by a definition, a tuple bound, and a key known only at run time
        (
            "ByCase",
            r"v \in 0..2",
            "F == CASE v = 0 -> [i \\in {0, 1} |-> 1 \\div (1 - i)]\n          [] v = 1 -> [i \\in {0, 1} |-> 2]\n          [] OTHER -> [i \\in {0, 1} |-> 3]\nInv == F[0] >= 1",
            (3, 6, 1),
        ),
        (
            "TupleBound",
            r"v \in 0..1",
            r"Inv == [<<i, j>> \in {0, 1} \X {0} |-> v \div (1 - i)][<<0, 0>>] = v",
            (2, 4, 1),
        ),
        (
            "RuntimeKey",
            r"v \in 0..1",
            r"Inv == [i \in {0, 1}, j \in {0, 1} |-> 1 \div (1 - i + j)][v, v] = 1",
            (2, 4, 1),
        ),
    ];
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (name, init, defs, want) in cases {
            let (code, v) = check(dir.path(), name, init, "UNCHANGED v", defs, b);
            if matches!(name, "ByIf" | "ByCase") && forces_compiled(b) {
                assert_declined(name, code, &v, UNBUILT);
            } else {
                assert_answer(name, code, &v, &Answer::passed(want));
            }
        }
    }
}

/// TLC stops (exit 75) where the key it applies reaches the error, or lies outside the
/// domain: at the arm the IF takes where v is TRUE, and at the second bound's key 1
#[test]
fn an_error_at_the_applied_key_is_still_raised() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "TakenArm",
            r"v \in BOOLEAN",
            r"Inv == (IF v THEN [i \in {0, 1} |-> 1 \div i] ELSE [i \in {0, 1} |-> 1])[0] = 1",
            "TRUE",
        ),
        (
            "OutsideBound",
            r"v \in 0..1",
            r"Inv == [i \in {0, 1}, j \in {0} |-> v][v, 1] = v",
            "0",
        ),
    ];
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (name, init, defs, state) in cases {
            let (code, v) = check(dir.path(), name, init, "UNCHANGED v", defs, b);
            if name == "TakenArm" {
                if forces_compiled(b) {
                    assert_declined(name, code, &v, UNBUILT);
                } else {
                    // division fails before TLC attaches the initial state
                    assert_answer(
                        name,
                        code,
                        &v,
                        &Answer::invariant_error(75, "Inv", (2, 2, 1), &[]),
                    );
                }
            } else {
                assert_answer(
                    name,
                    code,
                    &v,
                    &Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"v":state})]),
                );
            }
        }
    }
}

/// TLC evaluates the key once, and the body at the key alone, so the registers a key or a
/// body sets are set once, for that key: TLC 2.19 passes both (exit 0)
#[test]
fn a_key_and_a_body_run_their_effects_once() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "KeyOnce",
            "v = 0",
            r"(v = 0 /\ v' = [i \in 0..100, j \in {0} |-> i][IF TLCSet(1, TLCGet(1) + 1) THEN TLCGet(1) ELSE 0, 0]) \/ UNCHANGED v",
            "ASSUME TLCSet(1, 0)\nInv == v < 2",
            (2, 4, 2),
        ),
        (
            "BodyOnce",
            r"v \in 0..100",
            "UNCHANGED v",
            r"Inv == [i \in 0..100 |-> IF TLCSet(1, i) THEN i ELSE 0][v] = v /\ TLCGet(1) = v",
            (101, 202, 1),
        ),
    ];
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (name, init, next, defs, want) in cases {
            let (code, v) = check(dir.path(), name, init, next, defs, b);
            if forces_compiled(b) {
                let why = if name == "KeyOnce" {
                    Decline::Effects
                } else {
                    Decline::Generation(
                        "unsupported feature: TLCSet in an invariant, a PROPERTY or the VIEW",
                    )
                };
                assert_declined(name, code, &v, why);
            } else {
                assert_answer(name, code, &v, &Answer::passed(want));
            }
        }
    }
}

/// A key `v` of 5001 values, too many to evaluate e at each: TLC still applies the function
/// at that key alone, so the division by zero at `i = 1` is no error where `v` is 0 (exit 0),
/// while the key 1, where e divides by zero, or a key outside the domain is its error (exit
/// 75). The generator once built the whole function and reported the error at `i = 1` as the
/// invariant's
#[test]
fn a_key_too_wide_to_enumerate_is_applied_at_the_domain() {
    let dir = tempfile::tempdir().expect("temp dir");
    let module = |name: &str, defs: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\n{defs}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let chosen =
        "F == IF v = 0 THEN [i \\in {0, 1} |-> 1 \\div (1 - i)] ELSE [i \\in {0, 1} |-> 1]";
    let passing = [
        (
            "WideIf",
            format!("{chosen}\nInv == v \\in 0..5000 /\\ F[v] = 1"),
        ),
        (
            "WideTwoBounds",
            r"Inv == v \in 0..5000 /\ [i \in {0, 1}, j \in {0} |-> 1 \div (1 - i)][v, 0] = 1"
                .to_string(),
        ),
    ];
    for (name, defs) in &passing {
        if *name == "WideIf" {
            check_all_modes_declined(
                dir.path(),
                name,
                &module(name, defs),
                cfg,
                FAILING_ENTRY,
                Answer::passed((1, 2, 1)),
            );
            continue;
        }
        check_all_modes(dir.path(), name, &module(name, defs), cfg, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (1, 2, 1), "{at}: {v}");
        });
    }
    let outside = [
        (
            "WideIfOutside",
            format!("{chosen}\nInv == v \\in 0..5000 /\\ F[v + 1] = 1"),
        ),
        (
            "WideOutside",
            r"Inv == v \in 0..5000 /\ [i \in {0, 1} |-> 1][v + 2] = 1".to_string(),
        ),
    ];
    for (name, defs) in &outside {
        if *name == "WideIfOutside" {
            check_all_modes_declined(
                dir.path(),
                name,
                &module(name, defs),
                cfg,
                FAILING_ENTRY,
                Answer::invariant_error(75, "Inv", (1, 1, 1), &[]),
            );
            continue;
        }
        check_all_modes(dir.path(), name, &module(name, defs), cfg, |at, code, v| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
            assert_eq!(v["trace"][0]["tla"]["v"], json!("0"), "{at}: {v}");
        });
    }
}

/// A lazy application over a mixed-kind literal domain follows TLC's written order:
/// `{1, TRUE}` matches `1` first and passes (exit 0), while `{TRUE, 1}` compares `1` with
/// `TRUE` first and stops with TLC's evaluation error (exit 75)
#[test]
fn lazy_apply_mixed_domain_follows_written_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let pass_tla = "---- MODULE LazyMixedDom ----\nEXTENDS Naturals\nVARIABLE v\nInit == v = 1\nNext == UNCHANGED v\nInv == [i \\in {1, TRUE} |-> i][1] = v\n====\n";
    check_all_modes_declined(
        dir.path(),
        "LazyMixedDom",
        pass_tla,
        cfg,
        Decline::Incomparable,
        Answer::passed((1, 2, 1)),
    );
    let err_tla = "---- MODULE LazyMixedDomRev ----\nEXTENDS Naturals\nVARIABLE v\nInit == v = 1\nNext == UNCHANGED v\nInv == [i \\in {TRUE, 1} |-> i][1] = v\n====\n";
    check_all_modes_declined(
        dir.path(),
        "LazyMixedDomRev",
        err_tla,
        cfg,
        Decline::Incomparable,
        Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"v": "1"})]),
    );
}

/// TLC applies a constructor lazily also through an EXCEPT of it and where an application
/// returns it: an EXCEPT key outside the domain leaves it as it is, and the body is
/// evaluated at the applied key alone. With several bounds it tests the key's parts against
/// their sets in order, stopping on a part it cannot compare with a member, and takes the
/// first parts of a longer tuple. The generator once built the whole function there, raising
/// errors at keys TLC never reaches or missing TLC's
#[test]
fn applications_through_except_and_nesting_stay_lazy() {
    let dir = tempfile::tempdir().expect("temp dir");
    let holds = Tlc::Holds((2, 3, 2));
    check_steps(
        dir.path(),
        [
            Step::new(
                "ApplyExceptOnSet",
                r"[[i \in {1, 2} |-> 1 \div (2 - i)] EXCEPT ![m] = 0][v] = 1",
                holds,
            ),
            Step::new(
                "ApplyExceptOnInterval",
                r"[[i \in 1..2 |-> 1 \div (2 - i)] EXCEPT ![2] = 0][v] = 1",
                Tlc::Errs,
            ),
            Step::new(
                "ApplyNestedReturned",
                r"[i \in {1} |-> [j \in {1, 2} |-> 1 \div (2 - j)]][v][v] = 1",
                holds,
            ),
            Step::new(
                "FailedNestedExcept",
                r"[[f \in {1, 2} |-> [i \in {1, 2} |-> IF i = 1 THEN f ELSE 1 \div 0]] EXCEPT ![2] = @][v][v] = 1",
                holds,
            ),
            // `{"a", v}` checks `"a"` first in written order, so comparing `1` with `"a"` is
            // TLC's evaluation error
            Step::new(
                "ApplyLazyMultiComparability",
                r#"[i \in {0, 1}, j \in {"a", v} |-> i][v,v] = 1"#,
                Tlc::Errs,
            ),
            Step::new(
                "ApplyLazyRecordFcnKey",
                r"[i \in {1}, j \in {2} |-> 1][[a |-> v, b |-> v+1]] = 1",
                Tlc::Errs,
            ),
            Step::new(
                "ApplyLazyConstOverride",
                r"[i \in IF v = 1 THEN {1, 2} ELSE {} |-> 1 \div (2 - i)][v] = 1",
                holds,
            ),
            Step::new(
                "ApplyModelDomain",
                r"([i \in 1..2 |-> i])[m] = 1",
                Tlc::Errs,
            ),
        ],
    );
}
#[test]
fn a_long_tuple_applies_the_first_keys_of_a_lazy_function() {
    let dir = tempfile::tempdir().unwrap();
    let case = Step::new(
        "ApplyLazyListDomainWrongLength",
        r"[i \in {1}, j \in {2} |-> 1][<<1,2,v>>] = 1",
        Tlc::Holds((2, 3, 2)),
    );
    let (tla, cfg) = case.spec();
    let pass = Answer::passed((2, 3, 2));
    check_kept_function(dir.path(), case.name, &tla, &cfg, pass);
}

/// TLC binds the first parts of a key longer than the bounds while it holds a function of several
/// bounds unbuilt, and looks the whole key up in the graph once any use converted it. Each case
/// fixes at which use TLC converts the function: a comparison, a sort or formatting a set does,
/// while holding it in a tuple, reading its domain or comparing a model value with it does not.
/// TLC 2026.11.28 gives each answer. Startup computes `F` without converting it
#[test]
fn a_long_key_reads_what_an_earlier_use_converted() {
    const POWER: &str = r"F == [i \in SUBSET {1}, j \in {1} |-> 0]";
    const USE: &str = r"F[<<{}, 1, 2>>] = 0";
    const LISTED: &str = r"[i \in {1}, j \in {1} |-> 0]";
    let dir = tempfile::tempdir().expect("temp dir");
    let module = |name: &str, defs: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nCONSTANT m\nVARIABLE v\n{defs}\nInit == v = 0\nNext == v = 0 /\\ v' = 1\nInv == IF v = 0 THEN TRUE ELSE {inv}\n====\n"
        )
    };
    let passes = [
        ("LongHeld", POWER, format!(r"Len(<<F>>) = 1 /\ {USE}")),
        ("LongDomain", POWER, format!(r"DOMAIN F # {{}} /\ {USE}")),
        ("LongModelReceiver", POWER, format!(r"m # F /\ {USE}")),
        (
            "LongOneMember",
            POWER,
            format!(r"Cardinality({{F}}) = 1 /\ {USE}"),
        ),
        (
            "LongUpdate",
            POWER,
            r"[F EXCEPT ![<<{}, 1, 2>>] = 7][<<{}, 1, 2>>] = 7".into(),
        ),
        (
            "LongUpdateDropped",
            POWER,
            r"LET G == [F EXCEPT ![<<{}, 1, 2>>] = 7] IN G = F /\ G[<<{}, 1>>] = 0".into(),
        ),
        (
            "LongNested",
            r"F == [i \in SUBSET {1}, j \in {1} |-> [k \in SUBSET {1} |-> 0]]",
            r"[F EXCEPT ![<<{}, 1, 2>>][{}] = 3][<<{}, 1, 2>>][{}] = 3".into(),
        ),
        (
            "LongTupleBound",
            r"F == [<<a, b>> \in (SUBSET {1}) \X {1}, j \in {1} |-> 0]",
            r"F[<<<<{}, 1>>, 1, 2>>] = 0".into(),
        ),
        (
            "LongInfinite",
            r"F == [i \in Nat, j \in {1} |-> i]",
            r"Len(<<F>>) = 1 /\ F[<<3, 1, 2>>] = 3".into(),
        ),
        (
            "LongPassed",
            "Ap(g) == g[<<1, 1, 2>>]",
            format!("Ap({LISTED}) = 0"),
        ),
        (
            "LongInTuple",
            "",
            format!("<<{LISTED}, 0>>[1][<<1, 1, 2>>] = 0"),
        ),
        (
            "LongRecursive",
            "",
            r"LET F[i \in {1}, j \in {1}] == IF i = 0 THEN F[i, j] ELSE 0 IN F[<<1, 1, 2>>] = 0"
                .into(),
        ),
        (
            "LongRecursiveHeld",
            "",
            r"LET F[i \in {1}, j \in {1}] == IF i = 0 THEN F[i, j] ELSE 0 IN Len(<<F>>) = 1 /\ F[<<1, 1, 2>>] = 0".into(),
        ),
        (
            "LongHeldAfterUse",
            "",
            format!(r"LET F == {LISTED} IN F[<<1, 1, 2>>] = 0 /\ Len(<<F>>) = 1 /\ F[<<1, 1, 2>>] = 0"),
        ),
        (
            "LongRecursiveKept",
            r"F[i \in {1}, j \in {1}] == IF i = 0 THEN F[i, j] ELSE 0",
            "F[<<1, 1, 2>>] = 0".into(),
        ),
    ];
    for (name, defs, inv) in &passes {
        check_long_key(
            dir.path(),
            name,
            &module(name, defs, inv),
            Ok(Answer::passed((2, 2, 2))),
        );
    }
    let trace = [json!({"v":"0"}), json!({"v":"1"})];
    let fails = [
        (
            "LongStartup",
            format!("{POWER}\nASSUME F = F"),
            USE.to_string(),
        ),
        (
            "LongModelArgument",
            POWER.into(),
            format!(r"F # m /\ {USE}"),
        ),
        (
            "LongTwoMembers",
            POWER.into(),
            format!(r"Cardinality({{F, F}}) = 1 /\ {USE}"),
        ),
        (
            "LongThroughTuple",
            POWER.into(),
            format!(r"LET g == <<F>> IN g[1][<<{{}}, 1, 2>>] = 0 /\ g = g /\ {USE}"),
        ),
        (
            "LongBuilt",
            String::new(),
            format!(r"LET F == {LISTED} IN Len(<<F>>) = 1 /\ F[<<1, 1, 2>>] = 0"),
        ),
        (
            "LongBetween",
            String::new(),
            format!(r"LET F == {LISTED} IN F[<<1, 1, 2>>] = 0 /\ F = F /\ F[<<1, 1, 2>>] = 0"),
        ),
        ("ShortKey", POWER.into(), r"F[<<{}>>] = 0".into()),
    ];
    for (name, defs, inv) in &fails {
        let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
        check_long_key(dir.path(), name, &module(name, defs, inv), Ok(want));
    }
}

/// TLC evaluates the definition of a `LET` in an action again at each use, so a comparison builds
/// a function that no later use sees. Once the step has assigned every variable, and in an operand
/// or under `ENABLED`, it holds the value of the first use. TLC 2026.11.28 gives each answer
#[test]
fn a_long_key_sees_the_function_this_use_of_a_let_makes() {
    const ONE: &str = r"[i \in {1}, j \in {1} |-> 0]";
    let dir = tempfile::tempdir().expect("temp dir");
    let defs = "Id(f) == f\nUse(f) == f[<<1, 1, 2>>]";
    let passes = [
        (
            "LetKey",
            format!(r"LET F == {ONE} IN F = F /\ F[<<1, 1, 2>>] = 0"),
        ),
        (
            "LetAlias",
            format!(r"LET F == {ONE} G == F IN G = G /\ G[<<1, 1, 2>>] = 0"),
        ),
        (
            "LetIf",
            format!(r"LET F == IF x = 0 THEN {ONE} ELSE {ONE} IN F = F /\ F[<<1, 1, 2>>] = 0"),
        ),
        (
            "LetQuant",
            format!(r"LET F == {ONE} IN F = F /\ \E q \in {{2}} : F[<<1, 1, q>>] = 0"),
        ),
        (
            "LetState",
            r"LET F == [i \in {1}, j \in {1} |-> x] IN F = F /\ F[<<1, 1, 2>>] = x".into(),
        ),
        (
            "LetTuple",
            format!(r"LET R == <<{ONE}>> IN R = R /\ R[1][<<1, 1, 2>>] = 0"),
        ),
        (
            "LetHead",
            format!(r"LET R == <<{ONE}>> IN R = R /\ Head(R)[<<1, 1, 2>>] = 0"),
        ),
        (
            "LetField",
            format!(r"LET R == [a |-> {ONE}] IN R = R /\ R.a[<<1, 1, 2>>] = 0"),
        ),
        (
            "LetNested",
            format!(r"LET F == [a \in {{1}} |-> {ONE}] IN F = F /\ F[1][<<1, 1, 2>>] = 0"),
        ),
        (
            "LetPassed",
            format!(r"LET F == {ONE} IN F = F /\ Id(F) = F /\ Use(F) = 0"),
        ),
        (
            "LetInner",
            format!(r"LET F == {ONE} IN (LET G == F IN G = G /\ F[<<1, 1, 2>>] = 0)"),
        ),
        (
            "LetParameter",
            format!(r"LET F == {ONE} G(k) == F[k] IN F = F /\ G(<<1, 1, 2>>) = 0"),
        ),
        (
            "LetUpdate",
            format!(r"LET F == {ONE} IN F = F /\ [F EXCEPT ![1, 1] = 0][<<1, 1, 2>>] = 0"),
        ),
        (
            "LetUpdateLong",
            format!(r"LET F == {ONE} IN F = F /\ [F EXCEPT ![<<1, 1, 2>>] = 7][1, 1] = 0"),
        ),
    ];
    let model =
        |name: &str, init: &str, next: &str| shared_model(name, defs, init, next, r"x \in 0..2");
    let (step, pass) = (r"x' = x + 1", Answer::passed((3, 3, 3)));
    for (name, test) in &passes {
        let tla = model(name, "x = 0", &format!(r"x < 2 /\ ({test}) /\ {step}"));
        check_long_key(dir.path(), name, &tla, Ok(pass));
    }
    let key = passes[0].1.as_str();
    let init = format!(r"({key}) /\ x = 0");
    let tla = model("LetInit", &init, &format!(r"x < 2 /\ {step}"));
    check_long_key(dir.path(), "LetInit", &tla, Ok(pass));

    let trace = [json!({"x":"0"})];
    let held = [
        ("LetAssigned", format!(r"{step} /\ ({key})")),
        ("LetOperand", format!(r"(({key}) = TRUE) /\ {step}")),
        (
            "LetEnabled",
            format!(r"ENABLED (({key}) /\ x' = 1) /\ {step}"),
        ),
        (
            "LetMember",
            format!(r"(LET F == {ONE} IN F = F /\ \E f \in {{F}} : f[<<1, 1, 2>>] = 0) /\ {step}"),
        ),
        (
            "LetMerged",
            format!(r"(LET F == {ONE} IN (F @@ (<<1, 1>> :> 1))[<<1, 1, 2>>] = 0) /\ {step}"),
        ),
    ];
    for (name, next) in &held {
        let tla = model(name, "x = 0", &format!(r"x < 2 /\ {next}"));
        let want = Answer::error(75, "next_evaluation", (1, 1, 1), &trace);
        check_long_key(dir.path(), name, &tla, Ok(want));
    }
    let tla = model("LetInitAssigned", &format!(r"x = 0 /\ ({key})"), step);
    let want = Answer::error(75, "init_evaluation", (0, 0, 0), &[]);
    check_long_key(dir.path(), "LetInitAssigned", &tla, Ok(want));
}

/// Startup keeps a recursive constant function unbuilt and every use shares it, so it stays so
/// unless some expression reads it whole. Where one does, whether TLC has evaluated it first can
/// depend on the workers, and a longer key is refused. TLC 2026.11.28 gives each answer
#[test]
fn a_long_key_of_a_kept_recursive_function_asks_whether_any_use_reads_it_whole() {
    const F: &str = r"F[i \in 0..2, j \in {1}] == IF i = 0 THEN 0 ELSE F[i - 1, j] + 1";
    const ONE: &str = r"F[k \in {1}] == IF k = 0 THEN F[k] ELSE [i \in {1}, j \in {1} |-> 0]";
    const CALLED: &str =
        "RECURSIVE G(_)\nG(k) == IF k = 0 THEN G(k) ELSE [i \\in {1}, j \\in {1} |-> 0]";
    const LONG: &str = "F[<<x, 1, 2>>] = x";
    let dir = tempfile::tempdir().expect("temp dir");
    let model = |name: &str, defs: &str, next: &str, inv: &str| {
        let (next, inv) = (
            format!(r"x < 2 /\ ({next}) /\ x' = x + 1"),
            format!(r"x \in 0..2 /\ {inv}"),
        );
        shared_model(name, defs, "x = 0", &next, &inv)
    };
    let check = |name: &str, defs: &str, next: &str, inv: &str, want| {
        check_long_key(dir.path(), name, &model(name, defs, next, inv), Ok(want));
    };
    let pass = Answer::passed((3, 3, 3));
    for (name, defs, next, inv) in [
        ("KeptLong", F, "TRUE", LONG),
        ("KeptStep", F, LONG, "TRUE"),
        ("KeptDomain", F, "DOMAIN F # {}", LONG),
        ("KeptHeld", F, "Len(<<F>>) = 1", LONG),
        (
            "KeptEnabled",
            F,
            "TRUE",
            r"(ENABLED (F[<<x, 1, 2>>] = x /\ x' = 1))",
        ),
        ("KeptNested", ONE, "TRUE", "F[1][<<1, 1, x>>] = 0"),
        ("CalledNested", CALLED, "TRUE", "G(1)[<<1, 1, x>>] = 0"),
    ] {
        check(name, defs, next, inv, pass);
    }
    let trace = [json!({"x":"0"})];
    let error = Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
    let converted = format!("{F}\nASSUME F = F");
    check("KeptAssumed", &converted, "TRUE", LONG, error);
    check("KeptShort", F, "TRUE", "F[<<x>>] = x", error);
    for (name, next, inv) in [
        ("KeptReadAfter", "TRUE", format!(r"{LONG} /\ F = F")),
        ("KeptReadElsewhere", "F = F", LONG.to_string()),
    ] {
        let tla = model(name, F, next, &inv);
        KEPT_WIDTH.check(dir.path(), name, &tla, SHARED_CFG);
    }
}

/// A definition with several bounds that calls itself compiles as one with a single bound does:
/// startup keeps the domain of each bound, and each part of a key is tested against its own.
/// TLC 2026.11.28 gives each answer
#[test]
fn a_recursive_function_of_several_bounds_compiles() {
    let choose = |n: u32| {
        format!(
            r"B[n, k \in 0..{n}] == IF k = 0 THEN 1 ELSE IF n = 0 THEN 0 ELSE B[n - 1, k - 1] + B[n - 1, k]"
        )
    };
    let dir = tempfile::tempdir().expect("temp dir");
    let pass = Answer::passed((4, 4, 4));
    let trace: Vec<_> = (0..4).map(|x| json!({"x": x.to_string()})).collect();
    let outside = Answer::invariant_error(76, "Inv", (4, 4, 4), &trace);
    for (name, defs, inv, want) in [
        ("BoundsShared", choose(4), "B[4, x] = <<1, 4, 6, 4>>[x + 1]", pass),
        ("BoundsKey", choose(4), "B[<<4, x>>] = <<1, 4, 6, 4>>[x + 1]", pass),
        ("BoundsOutside", choose(2), "B[2, x] > 0", outside),
        (
            "BoundsThree",
            r"T[a, b \in 0..2, c \in {0, 1}] == IF a = 0 THEN b + c ELSE T[a - 1, b, 1 - c] + 1".into(),
            "T[2, x % 3, 1] = (x % 3) + 3",
            pass,
        ),
        (
            "BoundsPattern",
            r"G[<<a, b>> \in (0..3) \X (0..3)] == IF a = 0 THEN b ELSE G[<<a - 1, b>>] + 1".into(),
            "G[<<x, 2>>] = x + 2",
            pass,
        ),
        (
            "BoundsTuple",
            r"H[a \in 0..3, t \in {<<1, 2>>, <<2, 1>>}] == IF a = 0 THEN t[1] ELSE H[a - 1, t] + t[2]".into(),
            "H[x, <<1, 2>>] = 1 + 2 * x",
            pass,
        ),
    ] {
        let inv = format!(r"x \in 0..3 /\ {inv}");
        let tla = shared_model(name, &defs, "x = 0", r"x < 3 /\ x' = x + 1", &inv);
        check_function(dir.path(), name, &tla, want);
    }
}

/// TLC evaluates a failed check again with a tool that copies each unbuilt function an expression
/// gives (`CallStackTool.eval`), so `f = f` builds a copy and `f` itself takes the long key. The
/// error does not come back, and TLC exits 255 with the counts of that second pass. A function the
/// first pass left built, as startup's or a listed one, fails again. TLC 2026.11.28 gives each answer
#[test]
fn a_replay_builds_only_its_copies_of_an_unbuilt_function() {
    const POWER: &str = r"[i \in SUBSET {1}, j \in {1} |-> 0]";
    const LONG: &str = "F[<<{}, 1, 2>>] = 0";
    let dir = tempfile::tempdir().expect("temp dir");
    let fails = format!(r"(LET F == {POWER} IN F = F /\ {LONG})");
    let compared = format!("Test(F) == F = F /\\ {LONG}");
    let at = |x: u32| [json!({"x": x.to_string()})];
    let (first, second, third) = (at(0), at(1), at(2));
    for (name, defs, init, inv, want) in [
        (
            "ReplayLet",
            "",
            "x = 0",
            fails.clone(),
            Answer::invariant_error(255, "Inv", (1, 1, 1), &first),
        ),
        (
            "ReplayArgument",
            compared.as_str(),
            "x = 0",
            format!("Test({POWER})"),
            Answer::invariant_error(255, "Inv", (1, 1, 1), &first),
        ),
        (
            "ReplayMember",
            "",
            "x = 0",
            format!(r"\E F \in {{{POWER}}} : F = F /\ {LONG}"),
            Answer::invariant_error(255, "Inv", (1, 1, 1), &first),
        ),
        (
            "ReplayAlias",
            "",
            "x = 0",
            format!(r"LET F == {POWER} IN LET G == F IN G = G /\ {LONG}"),
            Answer::invariant_error(255, "Inv", (1, 1, 1), &first),
        ),
        (
            "ReplayLast",
            "",
            r"x \in 0..2",
            format!(r"x < 2 \/ {fails}"),
            Answer::invariant_error(255, "Inv", (3, 3, 1), &third),
        ),
        (
            "ReplayRepeated",
            "",
            r"x = 0 \/ x = 0 \/ x = 1",
            format!(r"x = 0 \/ {fails}"),
            Answer::invariant_error(255, "Inv", (2, 3, 1), &second),
        ),
        (
            "ReplayListed",
            "",
            "x = 0",
            r"LET F == [i \in {1}, j \in {1} |-> 0] IN F = F /\ F[<<1, 1, 2>>] = 0".into(),
            Answer::invariant_error(75, "Inv", (1, 1, 1), &first),
        ),
        (
            "ReplayKept",
            r"F == [i \in SUBSET {1}, j \in {1} |-> 0]",
            "x = 0",
            format!(r"F = F /\ {LONG}"),
            Answer::invariant_error(75, "Inv", (1, 1, 1), &first),
        ),
    ] {
        let tla = shared_model(name, defs, init, "x' = x", &inv);
        check_long_key(dir.path(), name, &tla, Ok(want));
    }
    let next = format!(r"x' = (LET F == {POWER} IN IF F = F THEN {LONG} ELSE TRUE)");
    let tla = shared_model("ReplayStep", "", "x = 0", &next, "TRUE");
    let want = Answer::error(255, "next_evaluation", (2, 1, 1), &first);
    check_long_key(dir.path(), "ReplayStep", &tla, Ok(want));

    let init = format!(r"x \in 0..2 /\ (x = 0 \/ {fails})");
    let tla = shared_model("ReplayInit", "", &init, "x' = x", "TRUE");
    let want = Answer::error(255, "init_evaluation", (3, 3, 1), &[]);
    check_long_key(dir.path(), "ReplayInit", &tla, Ok(want));

    // the second pass of `-dfid` meets no error either, and TLC exits 0
    let (spec, cfg) = write_spec(dir.path(), "ReplayInit", &tla, SHARED_CFG);
    let flags = ["--dfid", "5"].map(String::from);
    let (code, v) = crate::support::check(&spec, &cfg, "interp", &flags);
    let why = Decline::Runner(
        "an error evaluating Init under --dfid that TLC's second pass does not meet again",
    );
    assert_declined("--dfid", code, &v, why);
}

/// Each use of a definition that reads the state is a function of its own. TLC holds the one in
/// `Next` unbuilt, whatever the invariant did with the one it read in the same state. An interpreter
/// once applied the graph it kept for the invariant and failed where TLC 2026.11.28 passes
#[test]
fn a_long_key_ignores_the_graph_another_use_built() {
    let dir = tempfile::tempdir().expect("temp dir");
    let module = |name: &str, next: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nCONSTANT m\nVARIABLES v, w\nF == [i \\in {{1}}, j \\in {{1}} |-> v - v]\nInit == v = 0 /\\ w = 0\nNext == v < 2 /\\ {next} /\\ v' = v + 1 /\\ w' = w\nInv == {inv}\n====\n"
        )
    };
    for (name, next, inv) in [
        ("LongFresh", "F[<<1, 1, 2>>] = 0", "DOMAIN F # {}"),
        ("LongFreshCompared", "F[<<1, 1, 2>>] = 0", "F = F"),
        (
            "LongFreshHeld",
            "Head(<<F>>)[<<1, 1, 2>>] = 0",
            "DOMAIN F # {}",
        ),
        (
            "LongFreshUpdate",
            "[F EXCEPT ![<<1, 1, 2>>] = 7][<<1, 1, 2>>] = 7",
            "DOMAIN F # {}",
        ),
    ] {
        check_long_key(
            dir.path(),
            name,
            &module(name, next, inv),
            Ok(Answer::passed((3, 3, 3))),
        );
    }
    let built = "v = 1 => LET g == F IN g = g /\\ g[<<1, 1, 2>>] = 0";
    let trace = [json!({"v":"0","w":"0"}), json!({"v":"1","w":"0"})];
    check_long_key(
        dir.path(),
        "LongFreshBuilt",
        &module("LongFreshBuilt", "TRUE", built),
        Ok(Answer::invariant_error(76, "Inv", (2, 2, 2), &trace)),
    );
}

/// The cases a compiled search asked for by name stops on. It cannot tell there whether TLC has
/// built the function, follow it through the value that holds it, or count the states of TLC's
/// second pass
const STOPS: &[&str] = &[
    "CalledNested",
    "KeptAssumed",
    "KeptNested",
    "LetField",
    "LetHead",
    "LetIf",
    "LetMember",
    "LetNested",
    "LetPassed",
    "LetTuple",
    "LetUpdate",
    "LetUpdateLong",
    "LongFreshHeld",
    "LongFreshUpdate",
    "LongHeldAfterUse",
    "LongInTuple",
    "LongInfinite",
    "LongModelReceiver",
    "LongNested",
    "LongThroughTuple",
    "LongUpdate",
    "LongUpdateDropped",
    "OrderNever",
    "OrderOr",
    "OrderQuant",
    "ReplayArgument",
    "ReplayMember",
    "ReplayStep",
    "StepActionConstraint",
    "StepConstraint",
    "StepEnabled",
    "StepGuard",
    "TemporalEqual",
    "TemporalLabel",
    "TemporalLet",
    "TemporalNested",
    "TemporalRepeated",
    "UnderPrime",
    "UnderView",
];

/// Checks every engine gives `want`, but a compiled search asked for by name on one of [`STOPS`],
/// which stops with no part of an answer
fn check_long_key(dir: &Path, name: &str, tla: &str, want: Result<Answer, Decline>) {
    check_long_key_under(dir, name, tla, SHARED_CFG, want);
}

fn check_long_key_under(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    want: Result<Answer, Decline>,
) {
    crate::gen_error_class::check_every_mode(dir, name, tla, cfg, |at, code, v| match &want {
        _ if STOPS.contains(&name) && crate::gen_error_class::forced_run(at) => {
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}: {v}");
        }
        Ok(answer) => assert_answer(at, code, v, answer),
        Err(why) => assert_declined(at, code, v, *why),
    });
}

/// TLC 2.19 evaluates a function constructor's lazy bound expression once and reuses that
/// evaluated domain across `EXCEPT` updates: `Init` sees `v = 1` (register incremented once),
/// `Next` sees `v = 1`, and `Print` fires once even with multiple updates in one `EXCEPT`
#[test]
fn except_reuses_evaluated_lazy_bounds_once() {
    struct Case {
        name: &'static str,
        body: &'static str,
        want: (u64, u64, u64),
        prints: Option<&'static [&'static str]>,
    }
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cases = [
        Case {
            name: "ExceptLazyInitRegister",
            body: r"EXTENDS Integers, Sequences, TLC
VARIABLE v
ASSUME TLCSet(0, 0)
Init == /\ DOMAIN [[k \in SUBSET {IF TLCSet(0, TLCGet(0) + 1) THEN 1 ELSE 0} |-> 0] EXCEPT ![{}] = 1] = SUBSET {1}
        /\ v = TLCGet(0)
Next == UNCHANGED v
Inv == v = 1",
            want: (1, 2, 1),
            prints: None,
        },
        Case {
            name: "ExceptLazyBoundPrint",
            body: r"EXTENDS Integers, Sequences, TLC
VARIABLE v
ASSUME TLCSet(0, 0)
Init == v = 0
Next == v < 1 /\ v' = 1
Inv == IF v = 0 THEN TRUE ELSE DOMAIN [[k \in SUBSET {Print(123, 1)} |-> 0] EXCEPT ![{}] = 1] = SUBSET {1}",
            want: (2, 2, 2),
            prints: Some(&["123  1"]),
        },
        Case {
            name: "ExceptLazyBoundTwice",
            body: r"EXTENDS Integers, Sequences, TLC
VARIABLE v
ASSUME TLCSet(0, 0)
Init == v = 0
Next == v < 1 /\ v' = 1
Inv == IF v = 0 THEN TRUE ELSE DOMAIN [[k \in SUBSET {Print(123, 1)} |-> 0] EXCEPT ![{}] = 1, ![{1}] = 2] = SUBSET {1}",
            want: (2, 2, 2),
            prints: Some(&["123  1"]),
        },
        Case {
            name: "NextExceptBoundPrint",
            body: r"EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE v
ASSUME TLCSet(0, 0)
Init == v = 0
Next == /\ v = 0
        /\ v' = Cardinality(DOMAIN [[k \in SUBSET {Print(123, 1)} |-> 0] EXCEPT ![{}] = 1])
Inv == v \in {0, 2}",
            want: (2, 2, 2),
            prints: Some(&["123  1"]),
        },
        Case {
            name: "NextExceptBoundRegister",
            body: r"EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE v
ASSUME TLCSet(0, 0)
Init == v = 0
Next == /\ v = 0
        /\ DOMAIN [[k \in SUBSET {IF TLCSet(0, TLCGet(0) + 1) THEN 1 ELSE 0} |-> 0] EXCEPT ![{}] = 1] = SUBSET {1}
        /\ v' = TLCGet(0)
Inv == v \in {0, 1}",
            want: (2, 2, 2),
            prints: None,
        },
    ];
    for case in cases {
        let tla = format!("---- MODULE {} ----\n{}\n====\n", case.name, case.body);
        let (spec, conf) = crate::support::write_spec(dir.path(), case.name, &tla, cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = crate::harness::run(&[
                "check",
                crate::support::arg(&spec),
                crate::support::arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ]);
            let v = crate::harness::json(&out);
            let at = format!("{} {backend}", case.name);
            if forces_compiled(backend) {
                assert_declined(&at, out.status.code(), &v, Decline::Effects);
            } else {
                assert_answer(
                    &at,
                    out.status.code(),
                    &v,
                    &Answer::passed(case.want).printing(case.prints.unwrap_or_default()),
                );
            }
        }
    }
}

/// A constructor an operator returns, applied at a key wider than the generator lists (`v`
/// may take 101 values), is built whole, in the operator's own scope: `F(x)` reaches
/// `G(y, 1)`, whose `x` is 1, while the `x` the call `F(x)` passes is the `LET`'s 2. The
/// generator once rebuilt the function by evaluating the call `F(x)` in `G`'s scope, so
/// `F(2)[1]` read 1, passing where TLC finds the violation and failing where TLC passes. The
/// same held through an EXCEPT of the call and an `@` standing for it
#[test]
fn a_wide_key_builds_the_function_in_its_own_scope() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cases = [
        ("WideCall", r"F(x)[v]"),
        ("WideExcept", r"[F(x) EXCEPT ![2] = 7][v]"),
        ("WideAt", r"[[k \in {1, 2} |-> F(x)] EXCEPT ![1] = @][1][v]"),
    ];
    for (name, app) in cases {
        // TLC: `F(2)[1]` is 2, so `= 1` is violated at `v = 1` (exit 12) and `= 2` holds
        for (rhs, violated) in [(1, true), (2, false)] {
            let name = format!("{name}{rhs}");
            let tla = format!(
                "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE v\nG(y, x) == [i \\in 1..100 |-> y]\nF(y) == G(y, 1)\nTypeOK == v \\in 0..100\nInit == v = 0\nNext == v = 0 /\\ v' = 1\nInv == IF v = 0 THEN TRUE ELSE (LET x == 2 IN {app} = {rhs})\n====\n"
            );
            check_all_modes(dir.path(), &name, &tla, cfg, |at, code, v| {
                if violated {
                    assert_eq!(code, Some(12), "{at}: {v}");
                    assert_eq!(v["result"], "violation", "{at}: {v}");
                    assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                    let trace = v["trace"].as_array().expect("a trace");
                    assert_eq!(trace.len(), 2, "{at}: {v}");
                    assert_eq!(trace[0]["tla"]["v"], "0", "{at}: {v}");
                    assert_eq!(trace[1]["tla"]["v"], "1", "{at}: {v}");
                } else {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    assert_eq!(counts(v), (2, 2, 2), "{at}: {v}");
                }
            });
        }
    }
}

/// TLC caches constant module definitions, LET definitions, and operator arguments, so once
/// an operation normalizes a cached `FcnLambdaValue` (via `=`, `{F} = {F}`, function-set
/// membership, `CHOOSE`, etc., or startup materialization for reducible constant domains),
/// subsequent applications and `EXCEPT`s on that same cached value use the materialized
/// `FcnRcdValue` form:
/// - `F == [i \in {1}, j \in {1} |-> 0]`, `F = F /\ F[<<1,1,2>>] = 0`: TLC exits 76
///   (2 distinct, 2 generated, depth 2, trace `v = 0 -> v = 1`) because `<<1,1,2>>` is
///   outside the domain `(<<1,1>> :> 0)`
/// - `F == [i \in SUBSET {1} |-> 0]`, `F = F /\ [F EXCEPT ![m] = 1][{}] = 0`: TLC exits 0
///   (2 distinct, 2 generated, depth 2) because normalizing `F` lists its domain
/// - Without normalization (`[F EXCEPT ![m] = 1][{}] = 0` alone), TLC exits 76
/// - A state-dependent module definition `F == [i \in {v}, j \in {1} |-> 0]` is evaluated
///   afresh on each use, so `F = F /\ F[<<v,1,2>>] = 0` exits 0 in TLC
#[test]
fn normalized_cached_functions_use_materialized_form() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
    let module = |name: &str, defs: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nCONSTANT m\nVARIABLE v\nInit == v = 0\nNext == v = 0 /\\ v' = 1\n{defs}\n====\n"
        )
    };

    // cases where TLC exits 76 at v = 1 (2 distinct, 2 generated, depth 2, trace v = 0 -> v = 1)
    let eval_err_cases = [
        (
            "StoredWide",
            r"F == [i \in {1}, j \in {1} |-> 0]
ASSUME F = F
Inv == IF v = 0 THEN TRUE ELSE F = F /\ F[<<1,1,2>>] = 0",
        ),
        (
            "NormalizedFnRepro",
            r"F == [i \in {1}, j \in {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE F = F /\ F[<<1,1,2>>] = 0",
        ),
        (
            "NormalizedFnLet",
            r"Inv == IF v = 0 THEN TRUE ELSE LET F == [i \in {1}, j \in {1} |-> 0] IN F = F /\ F[<<1,1,2>>] = 0",
        ),
        (
            "NormalizedFnSetEq",
            r"F == [i \in SUBSET {1}, j \in {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE {F} = {F} /\ F[<<{},1,2>>] = 0",
        ),
        (
            "NormalizedFnFuncSetMem",
            r"F == [i \in SUBSET {1}, j \in {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE F \in [((SUBSET {1}) \X {1}) -> {0}] /\ F[<<{},1,2>>] = 0",
        ),
        (
            "NormalizedFnChoose",
            r"F == [i \in SUBSET {1}, j \in {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE (CHOOSE x \in {F} : TRUE) = F /\ F[<<{},1,2>>] = 0",
        ),
        (
            "NormalizedFnAlias",
            r"G == [i \in SUBSET {1}, j \in {1} |-> 0]
F == G
Inv == IF v = 0 THEN TRUE ELSE G = G /\ F[<<{},1,2>>] = 0",
        ),
        (
            "NormalizedFnSubsetExceptUnnorm",
            r"F == [i \in SUBSET {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE [F EXCEPT ![m] = 1][{}] = 0",
        ),
    ];
    for (name, defs) in eval_err_cases {
        let tla = module(name, defs);
        let why = match name {
            "NormalizedFnLet" | "NormalizedFnFuncSetMem" => Some(UNBUILT),
            _ => None,
        };
        let trace = [json!({"v":"0"}), json!({"v":"1"})];
        let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
        check_compiled(dir.path(), name, &tla, cfg, why, want);
    }

    // cases where TLC exits 0 (2 distinct, 2 generated, depth 2)
    let pass_cases = [
        (
            "NormalizedFnSubsetExcept",
            r"F == [i \in SUBSET {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE F = F /\ [F EXCEPT ![m] = 1][{}] = 0",
        ),
        (
            "NormalizedFnSubsetExceptDomain",
            r"F == [i \in SUBSET {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE F = F /\ DOMAIN [F EXCEPT ![m] = 1] = SUBSET {1}",
        ),
        (
            "NormalizedFnLetSubsetExcept",
            r"Inv == IF v = 0 THEN TRUE ELSE LET F == [i \in SUBSET {1} |-> 0] IN F = F /\ [F EXCEPT ![m] = 1][{}] = 0",
        ),
        (
            "NormalizedFnStateDepControl",
            r"F == [i \in {v}, j \in {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE F = F /\ F[<<v,1,2>>] = 0",
        ),
        (
            "NormalizedFnUnnormSubsetMulti",
            r"F == [i \in SUBSET {1}, j \in {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE F[<<{},1,2>>] = 0",
        ),
    ];
    for (name, defs) in pass_cases {
        let tla = module(name, defs);
        let why = (name == "NormalizedFnLetSubsetExcept").then_some(UNBUILT);
        check_compiled(dir.path(), name, &tla, cfg, why, Answer::passed((2, 2, 2)));
    }

    // the same definition retains its completed conversion across states
    let across_states = module(
        "NormalizedFnAcrossStates",
        r"F == [i \in SUBSET {1} |-> 0]
Inv == IF v = 0 THEN F = F ELSE [F EXCEPT ![m] = 1][{}] = 0",
    );
    check_conversion(
        dir.path(),
        "NormalizedFnAcrossStates",
        &across_states,
        cfg,
        UNBUILT,
        Answer::passed((2, 2, 2)),
    );
}

/// TLC normalizes a cached `FcnLambdaValue` a state variable holds when it fingerprints the
/// state, however the action stored it: by `f = F` or by `f \in S`, directly or nested in a
/// tuple, and a set of two or more members it ranges over is sorted first, converting each
/// member that is itself such a function. The generator once tracked only `f = F`, so
/// `f \in {F}` left `F` lazy for the invariant (TLC 2.19's answers, from `tla2tools.jar`):
/// - `F == [i \in SUBSET {1}, j \in {1} |-> 0]` stored by `f \in {F}`, `f \in {F, <<>>}` or
///   `f \in {<<F>>}`, then `F[<<{}, 1, 2>>]` at `v = 1`: exit 76, as the normalized `F`
///   lacks the key
/// - `F == [i \in SUBSET {1} |-> 0]` stored by `f \in {F}`, then `[F EXCEPT ![m] = 1][{}]`
///   at `v = 1`: exit 0 (2 distinct, 2 generated, depth 2), as the normalized `F` lists its
///   domain
#[test]
fn a_member_a_state_stores_is_normalized_when_the_state_is_fingerprinted() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
    let module = |name: &str, init: &str, inv: &str, f_def: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nCONSTANT m\nVARIABLES v, f\n{f_def}\nInit == v = 0 /\\ {init}\nNext == v = 0 /\\ v' = 1 /\\ UNCHANGED f\nInv == IF v = 0 THEN TRUE ELSE {inv}\n====\n"
        )
    };
    let two = r"F == [i \in SUBSET {1}, j \in {1} |-> 0]";
    let graph = "(<<{}, 1>> :> 0 @@ <<{1}, 1>> :> 0)";
    let cases = [
        (
            "GlobalKeepMember",
            r"f \in {F}",
            graph.to_string(),
            (2, 2, 2),
        ),
        // the sorted set gives the empty tuple first, and its step fails
        (
            "GlobalMemberEnriched",
            r"f \in {F, <<>>}",
            "<<>>".to_string(),
            (3, 3, 2),
        ),
        (
            "GlobalMemberTuple",
            r"f \in {<<F>>}",
            format!("<<{graph}>>"),
            (2, 2, 2),
        ),
    ];
    for (name, init, f, counts) in cases {
        let tla = module(name, init, r"F[<<{}, 1, 2>>] = 0", two);
        let trace = [json!({"v":"0","f":f}), json!({"v":"1","f":f})];
        let want = Answer::invariant_error(76, "Inv", counts, &trace);
        check_kept_function(dir.path(), name, &tla, cfg, want);
    }
    let name = "ExceptAfterMemberFingerprint";
    let tla = module(
        name,
        r"f \in {F}",
        r"[F EXCEPT ![m] = 1][{}] = 0",
        r"F == [i \in SUBSET {1} |-> 0]",
    );
    check_kept_function(dir.path(), name, &tla, cfg, Answer::passed((2, 2, 2)));
}

/// A state's fingerprint normalizes what it stores only once the action that built it and
/// the CONSTRAINT on it finished, so a conjunct after the store, or the CONSTRAINT, still
/// applies the lazy `F`, while a later state or branch of the same run sees it normalized.
/// The first application must see the original domain even if the same function is stored
#[test]
fn a_use_before_the_fingerprint_of_a_store_keeps_the_original_domain() {
    let dir = tempfile::tempdir().expect("temp dir");
    let module = |name: &str, defs: &str, init: &str, next: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nCONSTANT m\nVARIABLES v, f\n{defs}\nInit == {init}\nNext == {next}\nInv == TRUE\n====\n"
        )
    };
    let two = r"F == [i \in SUBSET {1}, j \in {1} |-> 0]";
    let one = r"F == [i \in SUBSET {1} |-> 0]";
    let keep = r"v = 0 /\ v' = 1 /\ UNCHANGED f";
    let cases = [
        // TLC exits 0: the lazy F applies at a key it lacks once normalized
        (
            "PreFingerprintInit",
            two.to_string(),
            r"v = 0 /\ f = F /\ F[<<{}, 1, 2>>] = 0",
            keep,
            "",
        ),
        (
            "PreFingerprintNext",
            two.to_string(),
            r"v = 0 /\ f = <<>>",
            r"v = 0 /\ v' = 1 /\ f' = <<F>> /\ F[<<{}, 1, 2>>] = 0",
            "",
        ),
        // TLC exits 75: the EXCEPT of the lazy F tests the model value against its domain
        (
            "ExceptBeforeFingerprint",
            one.to_string(),
            r"v = 0 /\ f = F /\ [F EXCEPT ![m] = 1][{}] = 0",
            keep,
            "",
        ),
        (
            "ExceptBeforeNextFingerprint",
            one.to_string(),
            r"v = 0 /\ f = <<>>",
            r"v = 0 /\ v' = 1 /\ f' = <<F>> /\ [F EXCEPT ![m] = 1][{}] = 0",
            "",
        ),
        // TLC exits 255: the first initial state's CONSTRAINT runs before its fingerprint
        (
            "ExceptBeforeConstraintFingerprint",
            format!("{one}\nKeep == [F EXCEPT ![m] = 1][{{}}] = 0"),
            r"v = 0 /\ f = F",
            keep,
            "CONSTRAINT Keep\n",
        ),
    ];
    for (name, defs, init, next, extra) in cases {
        let cfg = format!(
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n{extra}"
        );
        match name {
            "PreFingerprintInit" | "PreFingerprintNext" => {
                let tla = module(name, &defs, init, next);
                let pass = Answer::passed((2, 2, 2));
                let why = Decline::Generation(if name == "PreFingerprintInit" {
                    "Init fails before the first state"
                } else {
                    "a key longer than the bounds of a function that another operation may have built"
                });
                check_conversion(dir.path(), name, &tla, &cfg, why, pass);
                continue;
            }
            "ExceptBeforeFingerprint" | "ExceptBeforeNextFingerprint" => {
                let trace = [json!({"v":"0","f":"<<>>"})];
                let (why, want) = if name == "ExceptBeforeFingerprint" {
                    let want = Answer::error(75, "init_evaluation", (0, 0, 0), &[]);
                    (DIFFERS, want)
                } else {
                    let want = Answer::error(75, "next_evaluation", (1, 1, 1), &trace);
                    (UNBUILT, want)
                };
                check_conversion(
                    dir.path(),
                    name,
                    &module(name, &defs, init, next),
                    &cfg,
                    why,
                    want,
                );
                continue;
            }
            "ExceptBeforeConstraintFingerprint" => {
                // the trace builds `f`, so the second pass meets no error
                let trace = [json!({"v":"0","f":"({} :> 0 @@ {1} :> 0)"})];
                let want = Answer::error(255, "init_evaluation", (1, 1, 1), &trace);
                let tla = module(name, &defs, init, next);
                check_conversion(dir.path(), name, &tla, &cfg, DIFFERS, want);
            }
            _ => unreachable!(),
        }
    }
}

/// Short-circuiting comparisons, membership, subset tests, and `Print`/`PrintT` leave a
/// nested or returned cached `FcnLambdaValue` unnormalized when TLC never compares it:
/// - `<<f>> # <<f, 0>>` (differing tuple length) and `<<0, f>> # <<1, f>>` (earlier mismatch)
/// - `[a |-> f] # [b |-> f]` (differing fields) and `[a |-> 0, b |-> f] # [a |-> 1, b |-> f]`
/// - `0 \in {0, f}` (first literal member matches)
/// - `{} \subseteq {f}` (empty left set) and `{0} \subseteq {0, f}` (first member matches)
/// - `[i \in {0} |-> f] # [i \in {1} |-> f]` (differing outer domains)
/// - `Print(TRUE, f)[{}] = 0` and `PrintT(f)` (`toString` does not normalize `f`)
///
/// TLC 2.19 exits 76 on all of these when `[f EXCEPT ![m] = 1][{}] = 0` follows, whereas a
/// 2+-element set `{f, f}` normalized by `PrintT({f, f})` or `\E x \in {f, f} : TRUE`
/// normalizes `f` and exits 0 (2 distinct, 2 generated, depth 2). `--spill` refuses the cases
/// that print as the search checks `Inv`
#[test]
fn short_circuit_ops_and_print_keep_unreached_functions_lazy() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
    let module = |name: &str, first: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC, FiniteSets\nCONSTANT m\nVARIABLE v\nInit == v = 0\nNext == v = 0 /\\ v' = 1\nInv == IF v = 0 THEN TRUE ELSE\n  LET f == [i \\in SUBSET {{1}} |-> 0]\n  IN ({first}) /\\ [f EXCEPT ![m] = 1][{{}}] = 0\n====\n"
        )
    };
    let stay_lazy = [
        ("TupleLengthNorm", r"<<f>> # <<f, 0>>"),
        ("TupleFirstDiffNorm", r"<<0, f>> # <<1, f>>"),
        ("RecordFieldsNorm", r"[a |-> f] # [b |-> f]"),
        (
            "RecordFirstDiffNorm",
            r"[a |-> 0, b |-> f] # [a |-> 1, b |-> f]",
        ),
        ("ShortMemberNorm", r"0 \in {0, f}"),
        ("SubsetEmptyNorm", r"{} \subseteq {f}"),
        ("SubsetFirstHitNorm", r"{0} \subseteq {0, f}"),
        ("FuncDomainNorm", r"[i \in {0} |-> f] # [i \in {1} |-> f]"),
        ("PrintReturn", r"Print(TRUE, f)[{}] = 0"),
        ("PrintTArgLazy", r"PrintT(f)"),
    ];
    for (name, first) in stay_lazy {
        let (why, prints): (_, &[&str]) = match name {
            "PrintReturn" => (Decline::SetOrder, &["TRUE  ({} :> 0 @@ {1} :> 0)"]),
            "PrintTArgLazy" => (Decline::SetOrder, &["({} :> 0 @@ {1} :> 0)"]),
            "FuncDomainNorm" | "SubsetFirstHitNorm" => (Decline::SetOrder, &[]),
            _ => (UNBUILT, &[]),
        };
        let trace = [json!({"v":"0"}), json!({"v":"1"})];
        let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &trace).printing(prints);
        check_conversion(dir.path(), name, &module(name, first), cfg, why, want);
    }
    // duplicate 2-element set literals `{f, f}` still trigger `SetEnumValue.normalize` in TLC
    for (name, first) in [
        ("DupSetEqNorm", r"{f, f} # {}"),
        ("DupSetQuantNorm", r"\E x \in {f, f} : TRUE"),
        ("DupSetPrintTNorm", r"PrintT({f, f})"),
    ] {
        let pass = Answer::passed((2, 2, 2));
        let (why, want) = if name == "DupSetPrintTNorm" {
            (
                Decline::SetOrder,
                pass.printing(&["{({} :> 0 @@ {1} :> 0)}"]),
            )
        } else {
            (UNBUILT, pass)
        };
        check_conversion(dir.path(), name, &module(name, first), cfg, why, want);
    }
}

/// Projecting or overwriting a container drops cached functions held only in discarded
/// fields/slots/elements so storing the result does not mark them normalized, while a
/// `VIEW` that directly contains a cached function normalizes it when fingerprinting the
/// initial state. TLC 2.19 answers:
/// - dropped functions (`RecordDropsFunction`, `TupleDropsFunction`, `TupleBoundDropsFunction`,
///   `ExceptDropsFunction`, `SetFilterRejectsFunction`, `SetMapDropsFunction`,
///   `FunctionDropsFunction`, `ViewDropsFunction`): exit 0 (2 distinct, 2 generated, depth 2)
/// - `ViewDirectFunction` (`View == <<v, F>>`) and `ViewFilterWithFunction` (`View == <<v, {F}>>`):
///   exit 76 evaluation error at `v = 1`
#[test]
fn container_projections_drop_unused_origins_and_view_normalizes_direct_functions() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
    let module = |name: &str, defs: &str, init: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nCONSTANT m\nVARIABLES v, f\nF == [i \\in SUBSET {{1}}, j \\in {{1}} |-> 0]\n{defs}\nInit == {init}\nNext == v = 0 /\\ v' = 1 /\\ UNCHANGED f\nInv == IF v = 0 THEN TRUE ELSE F[<<{{}}, 1, 2>>] = 0\n====\n"
        )
    };
    let dropped = [
        (
            "RecordDropsFunction",
            r"v = 0 /\ f = [kept |-> 0, dropped |-> F].kept",
        ),
        ("TupleDropsFunction", r"v = 0 /\ f = <<F, 0>>[2]"),
        (
            "TupleBoundDropsFunction",
            r"v = 0 /\ (\E <<a, b>> \in {<<F, 0>>} : f = b)",
        ),
        (
            "FunctionDropsFunction",
            r"v = 0 /\ f = [i \in {1, 2} |-> IF i = 1 THEN F ELSE 0][2]",
        ),
        (
            "ExceptDropsFunction",
            r"v = 0 /\ f = [[a |-> F] EXCEPT !.a = 0]",
        ),
        (
            "SetFilterRejectsFunction",
            r"v = 0 /\ f = {x \in {F} : FALSE}",
        ),
        ("SetMapDropsFunction", r"v = 0 /\ f = {0 : x \in {F}}"),
    ];
    for (name, init) in dropped {
        let tla = module(name, "", init);
        let pass = Answer::passed((2, 2, 2));
        let why = match name {
            "FunctionDropsFunction" | "SetFilterRejectsFunction" => Some(UNBUILT),
            _ => None,
        };
        check_compiled(dir.path(), name, &tla, cfg, why, pass);
    }

    let view_cfg = format!("{cfg}VIEW View\n");
    for (name, view_def, init) in [
        ("ViewDirectFunction", "View == <<v, F>>", r"v = 0 /\ f = 0"),
        (
            "ViewFilterWithFunction",
            "View == <<v, {F}>>",
            r"v = 0 /\ f = 0",
        ),
        ("ViewDropsFunction", "View == <<v, 0>>", r"v = 0 /\ f = F"),
    ] {
        let (spec, conf) = write_spec(dir.path(), name, &module(name, view_def, init), &view_cfg);
        for backend in crate::gen_error_class::EVERY_BACKEND {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--threads".into(), "1".into()]);
            let at = format!("{name} {backend}");
            if name == "ViewDropsFunction" {
                if crate::gen_error_class::forced_run(&at) {
                    assert_declined(&at, code, &v, UNBUILT);
                } else {
                    assert_answer(&at, code, &v, &Answer::passed((2, 2, 2)));
                }
            } else {
                let trace = [json!({"v":"0","f":"0"}), json!({"v":"1","f":"0"})];
                let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
                assert_answer(&at, code, &v, &want);
            }
        }
    }
}

/// TLC 2026.11.28 evaluates both arguments of `Print(out, val)` before it formats `out`,
/// which normalizes a function `out` holds. So `val` sees the function lazy: over one bound
/// the lazy EXCEPT tests `m` against the domain and stops (exit 76 at `v = 1`), and over two
/// bounds the lazy application at a key outside the domain passes (2 distinct, 2 generated,
/// depth 2). `PrintT({f, f})` in an earlier conjunct normalizes `f` first and passes. The
/// generator once recorded the formatting before evaluating `val`, with both verdicts
/// reversed. `--spill` refuses each case, as `Inv` prints
#[test]
fn print_formats_its_first_argument_after_evaluating_its_second() {
    let dir = tempfile::tempdir().expect("temp dir");
    // the inner line is printed again during error replay. The outer line
    // cannot start because formatting its first argument fails
    let (spec, config) = write_spec(
        dir.path(),
        "PrintReplay",
        r#"---- MODULE PrintReplay ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == Print({1, "a"}, PrintT("first")) /\ x' = x
===="#,
        "INIT Init NEXT Next",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) =
            crate::support::check(&spec, &config, backend, &["--threads".into(), "1".into()]);
        if forces_compiled(backend) {
            assert_declined(backend, code, &v, Decline::Incomparable);
        } else {
            assert_answer(
                backend,
                code,
                &v,
                &Answer::error(75, "next_evaluation", (1, 1, 1), &[json!({"x":"0"})])
                    .printing(&["\"first\"", "\"first\""]),
            );
        }
    }
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
    let module = |name: &str, f: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC, FiniteSets\nCONSTANT m\nVARIABLE v\nInit == v = 0\nNext == v = 0 /\\ v' = 1\nInv == IF v = 0 THEN TRUE ELSE\n  LET f == {f}\n  IN {inv}\n====\n"
        )
    };
    let one = r"[i \in SUBSET {{1}} |-> 0]";
    let two = r"[i \in SUBSET {{1}}, j \in {1} |-> 0]";
    let name = "PrintArgumentOrder";
    let tla = module(name, one, r"Print({f, f}, [f EXCEPT ![m] = 1][{}] = 0)");
    let trace = [json!({"v":"0"}), json!({"v":"1"})];
    check_conversion(
        dir.path(),
        name,
        &tla,
        cfg,
        UNBUILT,
        Answer::invariant_error(76, "Inv", (2, 2, 2), &trace),
    );
    for (name, f, inv) in [
        (
            "PrintArgumentOrderMulti",
            two,
            r"Print({f, f}, f[<<{}, 1, 2>>] = 0)",
        ),
        (
            "PrintArgumentOrderControl",
            one,
            r"PrintT({f, f}) /\ [f EXCEPT ![m] = 1][{}] = 0",
        ),
    ] {
        let tla = module(name, f, inv);
        if name == "PrintArgumentOrderMulti" {
            let pass = Answer::passed((2, 2, 2))
                .printing(&["{(<<{}, 1>> :> 0 @@ <<{{1}}, 1>> :> 0)}  TRUE"]);
            check_conversion(dir.path(), name, &tla, cfg, UNBUILT, pass);
        } else {
            check_conversion(
                dir.path(),
                name,
                &tla,
                cfg,
                Decline::SetOrder,
                Answer::passed((2, 2, 2)).printing(&["{({} :> 0 @@ {{1}} :> 0)}"]),
            );
        }
    }
}

/// TLC 2026.11.28 sorts a set literal before ranging over it (`ValueVec.sort`), inserting
/// each element after the first by comparing it, as the receiver, with the members already
/// placed. A function receiver normalizes itself, and the argument too, while an untyped
/// model value receiver touches neither. With `f` over two bounds, applied at a key outside
/// its domain, `{f, m}` and `{f, m, m}` leave `f` lazy and pass (2 distinct, 2 generated,
/// depth 2), as `{f}` does with no comparison, while `{m, f}` and `{f, <<1>>}` normalize it
/// and stop (exit 76 at `v = 1`). In `{f, m, <<1>>}` whether the tuple reaches `f` depends
/// on the order of the comparisons, which warpspec refuses rather than guess (TLC exits 76).
/// The generator once took every function a literal holds as normalized (exit 76 on `{f, m}`)
#[test]
fn sorting_a_literal_normalizes_the_functions_it_compares() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
    let module = |name: &str, set: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC, FiniteSets\nCONSTANT m\nVARIABLE v\nInit == v = 0\nNext == v = 0 /\\ v' = 1\nInv == IF v = 0 THEN TRUE ELSE\n  LET f == [i \\in SUBSET {{{{1}}}}, j \\in {{1}} |-> 0]\n  IN (\\E n \\in {set} : TRUE) /\\ f[<<{{}}, 1, 2>>] = 0\n====\n"
        )
    };
    for (name, set) in [
        ("SortFnFirst", "{f, m}"),
        ("SortFnThree", "{f, m, m}"),
        ("SortFnSingle", "{f}"),
        ("SortFnLast", "{m, f}"),
        ("SortFnTupleAfter", "{f, <<1>>}"),
        ("SortFnModelThenTuple", "{f, m, <<1>>}"),
    ] {
        let why = match name {
            "SortFnTupleAfter" | "SortFnModelThenTuple" => Decline::SetOrder,
            _ => UNBUILT,
        };
        let trace = [json!({"v":"0"}), json!({"v":"1"})];
        let want = match name {
            "SortFnFirst" | "SortFnThree" | "SortFnSingle" => Answer::passed((2, 2, 2)),
            _ => Answer::invariant_error(76, "Inv", (2, 2, 2), &trace),
        };
        check_conversion(dir.path(), name, &module(name, set), cfg, why, want);
    }
}

/// TLC keeps an EXCEPT update's value lazy, so an update whose key a later one overwrites is
/// never evaluated where the later one does not read `@`, and where it reads `@[k]` only at
/// key k. TLC 2026.11.28 passes each (2 distinct, 3 generated, depth 2). The generator once
/// built the overwritten value whole to bind `@` when a runtime key might match an earlier
/// update, raising its division by zero (exit 76)
#[test]
fn an_overwritten_except_value_is_evaluated_only_where_at_reads_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let holds = Tlc::Holds((2, 3, 2));
    let base = r"[[i \in {1, 2} |-> [j \in {1, 2} |-> i]] EXCEPT ![v] = ";
    let cases = [
        (
            "NestedExceptDiscarded",
            r"[j \in {1, 2} |-> IF j = v THEN 4 ELSE 1 \div 0], ![v] = [j \in {1, 2} |-> 5]][v][v] = 5",
        ),
        (
            "NestedExceptAtOneKey",
            r"[j \in {1, 2} |-> IF j = 1 THEN 4 ELSE 1 \div 0], ![v] = [j \in {1, 2} |-> @[1] + 1]][v][v] = 5",
        ),
        (
            "NestedExceptAtEachKey",
            r"[j \in {1, 2} |-> j + 1], ![v] = [j \in {1, 2} |-> @[j] * 10]][v][2] = 30",
        ),
        (
            "NestedExceptAtWhole",
            r"[j \in {1, 2} |-> j * 3], ![v] = IF v > 0 THEN @ ELSE 0][v][2] = 6",
        ),
        (
            "NestedExceptAtInnerExcept",
            r"[j \in {1, 2} |-> j + 1], ![v] = [@ EXCEPT ![1] = @ + 100]][v][1] = 102",
        ),
    ];
    let invs: Vec<(&str, String)> = cases
        .iter()
        .map(|(name, rest)| (*name, format!("{base}{rest}")))
        .collect();
    let steps: Vec<Step<'_>> = invs
        .iter()
        .map(|(name, inv)| Step::new(name, inv, holds))
        .collect();
    check_steps(dir.path(), steps);
}

/// An overwritten EXCEPT value that writes a register runs only where a later update reads
/// it through `@`. TLC 2026.11.28: `NestedExceptRegisterTrace` violates `v # 2` at `v = 1, 2`
/// (the overwritten `TLCSet` never runs, so `TLCGet(0)` stays 0), `NestedExceptRegister
/// Discarded` passes `v \in 1..2` (2 distinct, 2 generated, depth 2), and
/// `NestedExceptRegisterAtKey`, whose later update reads `@[2]`, violates `v # 4` at
/// `v = 1, 4`. The generator once ran the overwritten `TLCSet` at every key, stepping to
/// `v = 4` in the first two. Compact and spill refuse `TLCSet`
#[test]
fn an_overwritten_except_value_writes_no_register() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let spec = |name: &str, later: &str, inv: &str| {
        format!(
            r"---- MODULE {name} ----
EXTENDS Integers, TLC
VARIABLE v
ASSUME TLCSet(0, 0)
Init == v = 1
Next ==
  /\ v = 1
  /\ [[i \in {{1, 2}} |-> [j \in {{1, 2}} |-> i]]
      EXCEPT ![v] = [j \in {{1, 2}} |-> IF TLCSet(0, j) THEN 4 ELSE 4],
             ![v] = {later}][v][v] \in {{4, 5}}
  /\ v' = TLCGet(0) + 2
Inv == {inv}
====
"
        )
    };
    /// What TLC answers: a violation with the values of `v` along its trace, or no error with
    /// the distinct, generated and depth counts
    enum Want {
        Violates([i64; 2]),
        Holds((u64, u64, u64)),
    }
    // the spec's name, its later update and invariant, and TLC's answer
    let cases = [
        (
            "NestedExceptRegisterTrace",
            r"[j \in {1, 2} |-> 5]",
            "v # 2",
            Want::Violates([1, 2]),
        ),
        (
            "NestedExceptRegisterDiscarded",
            r"[j \in {1, 2} |-> 5]",
            r"v \in 1..2",
            Want::Holds((2, 2, 2)),
        ),
        (
            "NestedExceptRegisterAtKey",
            r"[j \in {1, 2} |-> @[2]]",
            "v # 4",
            Want::Violates([1, 4]),
        ),
    ];
    for (name, later, inv, want) in cases {
        let (spec, conf) = write_spec(dir.path(), name, &spec(name, later, inv), cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ]);
            let v = json(&out);
            let at = format!("{name} {backend}");
            if forces_compiled(backend) {
                assert_declined(&at, out.status.code(), &v, Decline::Effects);
                continue;
            }
            match want {
                Want::Violates(trace) => {
                    assert_eq!(out.status.code(), Some(12), "{at}: {v}");
                    assert_answer(
                        &at,
                        out.status.code(),
                        &v,
                        &Answer::violated(
                            "Inv",
                            (2, 2, 2),
                            &trace.map(|i| json!({"v":i.to_string()})),
                        ),
                    );
                    assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                    let vs: Vec<i64> = v["trace"]
                        .as_array()
                        .expect("a trace")
                        .iter()
                        .map(|s| s["vars"]["v"].as_i64().expect("v"))
                        .collect();
                    assert_eq!(vs, trace, "{at}: {v}");
                }
                Want::Holds(want) => {
                    assert_eq!(out.status.code(), Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    assert_eq!(counts(&v), want, "{at}: {v}");
                }
            }
        }
    }
}

/// Non-lazy `LET` bindings (tuples and `CHOOSE` over Cartesian products) have no lazy vs
/// normalized `FcnLambdaValue` state in TLC, so applying them in a short-circuited branch
/// condition and again in an arm must compile cleanly on `jit`, `rustc`, `AUTO_COLD`, and
/// `conform` (TLC 2026.11.28: exit 0, 2 distinct, 3 generated, depth 2 on all shapes).
/// Genuinely lazy `LET` function constructors whose normalization differs across branches
/// still fail closed cleanly rather than guessing TLC's verdict.
#[test]
fn let_bound_non_lazy_tuple_and_choose_compile_and_conform() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let log = dir.path().join("repro.jsonl");
    std::fs::write(&log, "{\"y\": 0}\n{\"y\": 1}\n").expect("write log");

    let shapes = [
        (
            "LetTupleReport",
            r"IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]",
        ),
        (
            "LetTupleSwapped",
            r"IF a[1] = 0 /\ y = 0 THEN y' = 1 ELSE y' = a[1]",
        ),
        ("LetTupleNoCondRead", r"IF y = 0 THEN y' = 1 ELSE y' = a[1]"),
        (
            "LetTupleNoElseRead",
            r"IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = 0",
        ),
        (
            "LetTupleDisjThen",
            r"IF y = 1 \/ a[1] = 1 THEN y' = a[1] ELSE y' = 1",
        ),
    ];

    for (name, line5) in shapes {
        let tla = format!(
            "---- MODULE {name} ----\nVARIABLE y\nInit == y = 0\nNext == LET a == <<0>> IN\n        {line5}\nTypeOK == y \\in {{0, 1}}\n====\n"
        );
        check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (2, 3, 2), "{at}: {v}");
        });
        let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
        let out = run(&["conform", "--json", arg(&spec), arg(&conf), arg(&log)]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{name} conform: {v}");
        assert_eq!(v["verdict"], "conforms", "{name} conform: {v}");
        assert_eq!(v["matched"], 2, "{name} conform: {v}");
        assert_eq!(v["observations"], 2, "{name} conform: {v}");
    }

    // CHOOSE over a Cartesian product of scalars (same pattern as MultiPaxos_MC)
    let choose_tla = "---- MODULE LetChooseTuple ----\nEXTENDS Integers\nVARIABLE y\nInit == y = 0\nNext == LET bc == CHOOSE bc \\in ((0..1) \\X (0..1)) : bc[1] = y /\\ bc[2] = 0 IN\n        IF y = 0 /\\ bc[1] = 0 THEN y' = 1 ELSE y' = bc[2]\nTypeOK == y \\in {0, 1}\n====\n";
    check_all_modes(
        dir.path(),
        "LetChooseTuple",
        choose_tla,
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (2, 3, 2), "{at}: {v}");
        },
    );

    // Nested projection through a constructor returning a tuple of a lazy function:
    // TLC applies only key 0 and never visits i = 1 (1 \div 0).
    let nested_tla = "---- MODULE NestedProjLazy ----\nEXTENDS Integers\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == [k \\in {1} |-> <<[i \\in {0, 1} |-> 1 \\div (1 - i)]>>][1][1] IN f[0] = 1\n====\n";
    let nested_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    check_all_modes(
        dir.path(),
        "NestedProjLazy",
        nested_tla,
        nested_cfg,
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (1, 2, 1), "{at}: {v}");
        },
    );

    // Wide key (v \in 0..64, exceeding the 64-key initial build limit) where unvisited key 65
    // invokes FromCBOR: whole-function pure probe must fall through to the key-only fallback.
    let wide_tla = "---- MODULE WideKeyPureEffectFallback ----\nEXTENDS Integers, CBOR\nVARIABLE v\nInit == v \\in 0..64\nNext == UNCHANGED v\nInv == [i \\in 0..65 |-> IF i = 65 THEN FromCBOR(<<0>>) ELSE i][v] = v\n====\n";
    check_all_modes(
        dir.path(),
        "WideKeyPureEffectFallback",
        wide_tla,
        nested_cfg,
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (65, 130, 1), "{at}: {v}");
        },
    );
}

/// TLC never sorts the mixed domain when the function is discarded or
/// when an EXCEPT update supplies the only key read
#[test]
fn mixed_domains_stay_lazy_until_a_function_is_listed() {
    // equality forces both domains before it checks their sizes, then visits
    // corresponding compound keys only until the first difference
    let merge = Some(Decline::Receiver("merge the domains of"));
    for (inv, exit, decline) in [
        (r#"~((<<1>> :> 1) = (<<"a">> :> 1))"#, 75, None),
        (r#"~(([a |-> 1] :> 1) = ([a |-> "x"] :> 1))"#, 75, None),
        (r#"~(({1} :> 1) = ({"a"} :> 1))"#, 75, None),
        (r#"~((<<1>> :> x) = (<<"a">> :> 1))"#, 75, None),
        ("~(f = (1 :> x))", 75, merge),
        (r"~(f \in {1 :> x})", 75, merge),
        (r"~(f = [i \in {} |-> 1])", 75, merge),
        (r"~(f = [i \in {j \in {1, 2}: j <= x} |-> 0])", 75, merge),
        ("PrintT(([a |-> 1] :> x) @@ (<<1, 2>> :> 1))", 75, merge),
        (
            r#"~((<<1, 2>> :> x) = (<<2, "a">> :> 1))"#,
            0,
            Some(Decline::Receiver("check equality of")),
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, Naturals\nVARIABLE x\nf == ([a |-> 1] :> 2) @@ (<<1, 2>> :> 1)\nInit == x = 1\nNext == x' = x\nInv == {inv}\n===="
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        for (run, code, v) in crate::support::check_every_run(&tla, cfg, &[], &[]) {
            let at = format!("{inv} {run:?}");
            use crate::support::Run;
            if let Some(why) = decline {
                if matches!(run, Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc) {
                    assert_declined(&at, code, &v, why);
                } else if exit == 75 {
                    assert_answer(
                        &at,
                        code,
                        &v,
                        &Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"x":"1"})]),
                    );
                } else {
                    assert_answer(&at, code, &v, &Answer::passed((1, 2, 1)));
                }
                continue;
            }
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(v["prints"], json!([]), "{at}");
            if exit == 75 {
                assert_eq!(v["result"], "error", "{at}");
                assert!(v["stats"].is_null(), "{at}");
            } else {
                assert_eq!(counts(&v), (1, 2, 1), "{at}");
            }
        }
    }
    for (definition, inv) in [
        ("", r#"<<[y \in {1, "a"} |-> 0], 1>>[2] = 1"#),
        (r#"f == [y \in {1, "a"} |-> 0]"#, "<<f, 1>>[2] = 1"),
        (
            "",
            r#"LET f == [y \in {1, "a"} |-> 0] IN ([f EXCEPT ![1] = 2][1] = 2)"#,
        ),
        (
            r#"f == [y \in {1, "a"} |-> 0]"#,
            "[f EXCEPT ![1] = 2][1] = 2",
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{definition}\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in crate::support::check_modes(&tla, cfg, &[], b) {
                assert_eq!(code, Some(0), "{inv} on {at}: {v}");
                assert_eq!(counts(&v), (1, 2, 1), "{inv} on {at}: {v}");
                assert!(v["trace"].is_null(), "{inv} on {at}: {v}");
            }
        }
    }
}

/// TLC passes KeepLazy through the entire target of an application, including
/// operator bodies, selected fields and arguments evaluated by a Java override
#[test]
fn application_targets_inherit_lazy_evaluation() {
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, Sequences, TLC, FiniteSets
VARIABLE x
f == [y \in {1, "a"} |-> 0]
R == [a |-> [k \in {1, "a"} |-> 0]]
G(n) == [a |-> [k \in {n, "a"} |-> 0]]
F == [i \in {1} |-> [k \in {1, "a"} |-> 0]]
H == [i \in 1..1 |-> [k \in {1, "a"} |-> 0]]
T == [i \in {1} |-> <<[k \in {1, "a"} |-> 0]>>]
Init == x = 0
Next == UNCHANGED x
Inv ==
    /\ R.a[1] = 0
    /\ G(1).a[1] = 0
    /\ [a |-> [k \in {1, "a"} |-> 0]].a[1] = 0
    /\ F[1][1] = 0
    /\ H[1][1] = 0
    /\ T[1][1][1] = 0
    /\ ([a |-> f, b |-> 1])["b"] = 1
    /\ ([a |-> f, b |-> 1])["a"][1] = 0
    /\ ([[a |-> f, b |-> 1] EXCEPT !.b = 2])["b"] = 2
    /\ (LET r == [a |-> f, b |-> 1] IN r["b"]) = 1
    /\ (1 :> f @@ 2 :> 1)[2] = 1
    /\ (1 :> f)[1][1] = 0
    /\ ([a |-> [b |-> f, c |-> 1]]).a["c"] = 1
    /\ Tail(<<f, 1>>)[1] = 1
    /\ Append(<<f>>, 1)[2] = 1
    /\ (<<f>> \o <<1>>)[2] = 1
    /\ SubSeq(<<f, 1>>, 2, 2)[1] = 1
    /\ (IF x = 0 THEN <<f, 1>> ELSE <<1, 1>>)[2] = 1
    /\ (CASE x = 0 -> <<f, 1>> [] OTHER -> <<1, 1>>)[2] = 1
    /\ Len(<<([a |-> [y \in {1, "a"} |-> 0], b |-> 1])["a"]>>) = 1
    /\ Len(<< <<[y \in {1, "a"} |-> 0]>>[1] >>) = 1
    /\ Cardinality({([a |-> [y \in {1, "a"} |-> 0], b |-> 1])["a"]}) = 1
    /\ ([a |-> [b |-> [y \in {1, "a"} |-> 0], c |-> 1]])["a"].c = 1
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in crate::support::check_modes(tla, cfg, &[], b) {
            if forces_compiled(b) {
                assert_declined(
                    &at,
                    code,
                    &v,
                    Decline::Identity("a shared record selected with a lazy function target"),
                );
                continue;
            }
            assert_answer(&at, code, &v, &Answer::passed((1, 2, 1)));
        }
    }
}

/// Picking a function leaves its body unforced even without a second application
#[test]
fn picking_a_function_does_not_execute_its_body() {
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == Len(<<([a |-> [y \in {1, "a"} |-> 1 \div 0], b |-> 1])["a"]>>) = 1
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in crate::support::check_modes(tla, cfg, &[], b) {
            if matches!(b, "jit" | "rustc") && code == Some(1) {
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert!(
                    v["stats"].is_null() && v["violation"].is_null(),
                    "{at}: {v}"
                );
                assert_eq!(v["prints"], json!([]), "{at}: {v}");
            } else {
                assert_eq!(code, Some(0), "{at}: {v}");
                assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
            }
            assert!(v["trace"].is_null(), "{at}: {v}");
        }
    }
}

/// DOMAIN inherits KeepLazy through arguments and unselected tuple and record members
#[test]
fn domain_in_an_application_target_keeps_its_operand_lazy() {
    let tla = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE v
D(f) == DOMAIN f
Init == v = 0
Next == UNCHANGED v
Inv == /\ <<DOMAIN [x \in {0, "a"} |-> 1], 2>>[2] = 2
       /\ <<D([x \in {0, "a"} |-> 1]), 2>>[2] = 2
       /\ [a |-> DOMAIN [x \in {v, "a"} |-> 1], b |-> v]["b"] = v
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in crate::support::check_modes(tla, cfg, &[], b) {
            if forces_compiled(b) {
                assert_declined(&at, code, &v, Decline::Incomparable);
                continue;
            }
            assert_answer(&at, code, &v, &Answer::passed((1, 2, 1)));
        }
    }
}

/// Outside an application TLC sorts the mixed domain even when a sequence
/// operation, record projection or EXCEPT would discard the function
#[test]
fn mixed_domains_are_sorted_outside_an_application() {
    let mixed = [
        r#"Len(<<[y \in {1, "a"} |-> 0], 1>>) = 2"#,
        r#"1 \in DOMAIN [y \in {1, "a"} |-> 0]"#,
        r#"IsFiniteSet(DOMAIN [y \in {0, "a"} |-> 1])"#,
        r#"1 \in DOMAIN TopF"#,
        "Len(<<DOMAIN TopF, 1>>) = 2",
        "Len(<<[TopF EXCEPT ![1] = 2], 1>>) = 2",
        r#"1 \in DOMAIN [TopF EXCEPT ![1] = 2]"#,
        r#"[a |-> [y \in {1, "a"} |-> 0], b |-> 1].b = 1"#,
        r#"Head(Tail(<<[y \in {1, "a"} |-> 0], 1>>)) = 1"#,
        r#"SubSeq(<<[y \in {1, "a"} |-> 0], 1>>, 2, 2) = <<1>>"#,
        r#"Cardinality({<<[y \in {1, "a"} |-> 0], 1>>}) = 1"#,
        "[TopF EXCEPT ![1] = 2] # TopF",
        r#"<<[y \in {1, "a"} |-> 0]>> # <<1>>"#,
        "<<TopF>> # <<>>",
        "Len(<<TopF>>) = 1",
        "{TopF} # {}",
        r#"([a \in {}, b \in {1, "a"} |-> 0]) = <<>>"#,
        r#"LET f == [y \in {1,"a"} |-> 0] IN [f EXCEPT ![1] = 2] # [f EXCEPT ![1] = 3]"#,
        r#"LET f == [y \in {1,"a"} |-> 0] IN Cardinality(DOMAIN [f EXCEPT ![1] = 2]) = 2"#,
    ];
    for inv in mixed {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, FiniteSets
VARIABLE x
TopF == [y \in {{1, "a"}} |-> 0]
Init == x = 0
Next == UNCHANGED x
Inv == {inv}
====
"#
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in crate::support::check_modes(&tla, cfg, &[], b) {
                let at = format!("{inv} on {at}");
                if forces_compiled(b) {
                    assert_declined(&at, code, &v, Decline::Incomparable);
                    continue;
                }
                let trace = [json!({"x": "0"})];
                let want = Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
                assert_answer(&at, code, &v, &want);
                assert!(v["stats"].is_null(), "{at}: {v}");
            }
        }
    }
}

/// Sequence operators evaluate their arguments under KeepLazy and then call toTuple
#[test]
fn sequence_operators_convert_lazy_functions_in_application_targets() {
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, SequencesExt
VARIABLE x
Init == x = (Append([i \in 1..2 |-> i], Print(3, 3)))[3]
Next == UNCHANGED x
Inv ==
    /\ x = 3
    /\ Append([i \in 1..2 |-> i], 3)[3] = 3
    /\ Tail([i \in 1..2 |-> i])[1] = 2
    /\ (<<0>> \o [i \in 1..2 |-> i])[2] = 1
    /\ SubSeq([i \in 1..2 |-> i], 1, 2)[2] = 2
    /\ SortSeq([i \in 1..2 |-> i], <)[1] = 1
    /\ SelectSeq([i \in 1..2 |-> i], LAMBDA a : a > 0)[1] = 1
    /\ (IF Len([i \in 1..2 |-> i]) = 2 THEN <<1>> ELSE <<2>>)[1] = 1
    /\ (IF \A y \in {[i \in 1..2 |-> i]} : Len(y) = 2 THEN <<1>> ELSE <<2>>)[1] = 1
    /\ Reverse([i \in 1..2 |-> i])[1] = 2
    /\ Head([i \in 1..2 |-> <<i>>])[1] = 1
    /\ Append([i \in {2,1} |-> i], 3)[1] = 1
====
"#;
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in
            crate::support::check_modes(tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", &[], b)
        {
            if forces_compiled(b) {
                assert_declined(&at, code, &v, Decline::Effects);
                continue;
            }
            let want = Answer::passed((1, 2, 1)).printing(&["3  3"]);
            assert_answer(&at, code, &v, &want);
        }
    }
}

/// A user operator can pass a lazy function through a formal parameter to Append
#[test]
fn a_lazy_sequence_argument_reaches_append_in_a_successor_invariant() {
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, TLC, Sequences
VARIABLE q
MkSeq(n) == [i \in 1..n |-> i * 10]
Push(s, v) == Append(s, v)
Init == q = <<>>
Next == Len(q) < 2 /\ q' = Push(MkSeq(Len(q) + 1), 0)
Inv == Len(q) = 0 \/ Push(MkSeq(1), 7)[2] = 7
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in crate::support::check_modes(tla, cfg, &[], b) {
            if matches!(b, "jit" | "rustc") && code == Some(1) {
                // the packed sequence can have only the length seen in Init
                assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}: {v}");
                assert!(
                    v["stats"].is_null() && v["violation"].is_null(),
                    "{at}: {v}"
                );
                continue;
            }
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(counts(&v), (2, 2, 2), "{at}: {v}");
            assert!(v["trace"].is_null(), "{at}: {v}");
        }
    }
}

// the interpreter checks Inv on the initial state. A constant failure during
// generation precedes the search and cannot carry a trace
fn initial_invariant_error(at: &str, v: &Value) {
    assert!(v["stats"].is_null(), "{at}: {v}");
    if v["cpu_backend"] == "interp" {
        assert_eq!(v["error"]["kind"], "evaluation", "{at}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
        assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{at}: {v}");
        assert_eq!(v["trace"][0]["vars"], json!({"x": 0}), "{at}: {v}");
    } else {
        assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
        assert!(v["trace"].is_null(), "{at}: {v}");
    }
}

/// A tuple needs every entry on 1..n, even when the caller reads only the appended value
#[test]
fn lazy_tuple_conversion_checks_the_domain_and_each_selected_body() {
    for (f, decline) in [
        (r"[i \in 2..3 |-> i]", None),
        (r"[i \in Nat |-> i]", Some(Decline::InfiniteSet)),
        (r"[i \in 1..2 |-> 1 \div (2-i)]", Some(FAILING_ENTRY)),
        (r"[i \in 2..3 |-> 1 \div 0]", Some(FAILING_ENTRY)),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == Append({f}, 3)[3] = 3\n====\n"
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in
                crate::support::check_modes(&tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", &[], b)
            {
                if let Some(why) = decline.filter(|_| forces_compiled(b)) {
                    assert_declined(&at, code, &v, why);
                } else {
                    let state = [json!({"x":"0"})];
                    let trace = if matches!(decline, Some(Decline::InfiniteSet)) {
                        &state[..]
                    } else {
                        &[]
                    };
                    assert_answer(
                        &at,
                        code,
                        &v,
                        &Answer::invariant_error(75, "Inv", (1, 1, 1), trace),
                    );
                }
            }
        }
    }
}

/// TLC can evaluate a rejected function again to render the sequence error. An invariant that
/// reads no variable is evaluated at startup, whose prints a stopped check keeps, and one that
/// reads `x` only in the search, whose prints it drops
#[test]
fn a_sequence_error_must_not_report_partial_prints() {
    for (domain, want, expected, prints) in [
        ("1..2", "1", 0, json!(["1  1", "2  2"])),
        ("{1,3}", "1", 1, json!(["1  1"])),
        ("{1,3}", "1 + x", 1, json!([])),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, Sequences\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == Append([i \\in {domain} |-> Print(i, i)], 3)[1] = {want}\n====\n"
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in
                crate::support::check_modes(&tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", &[], b)
            {
                assert_eq!(code, Some(expected), "{at}: {v}");
                assert!(
                    v["trace"].is_null() && v["violation"].is_null(),
                    "{at}: {v}"
                );
                if expected == 0 {
                    assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
                } else {
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert!(v["stats"].is_null(), "{at}: {v}");
                }
                assert_eq!(v["prints"], prints, "{at}: {v}");
            }
        }
    }
}

/// TLC can apply a picked lambda at one key but cannot enumerate its mixed domain
#[test]
fn listing_a_picked_lambda_requires_a_sortable_domain() {
    let picked = r#"([a |-> [y \in {1, "a"} |-> 0], b |-> 1])["a"]"#;
    let bag = r#"([a |-> [y \in {1, "a"} |-> 1], b |-> 1])["a"]"#;
    for inv in [
        format!(r#"{picked} \in [{{1, "a"}} -> {{0}}]"#),
        format!(r"{picked} \in [{{1}} -> {{0}}]"),
        format!("Cardinality(DOMAIN ({picked})) = 2"),
        format!("IsABag({bag})"),
        format!("FoldBag(LAMBDA a,b : a + 1, 0, {bag}) = 2"),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, FiniteSets, Bags, BagsExt\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n====\n"
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in
                crate::support::check_modes(&tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", &[], b)
            {
                // TLC raises 75. A backend that cannot attribute the sort failure must stop
                if code == Some(75) {
                    initial_invariant_error(&at, &v);
                    continue;
                }
                assert_eq!(code, Some(1), "{inv} on {at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                for field in ["stats", "trace", "violation"] {
                    assert_eq!(v[field], json!(null), "{at}: {v}");
                }
                assert_eq!(v["prints"], json!([]), "{at}: {v}");
            }
        }
    }
}

#[test]
fn workers_keep_normalized_literals_inside_deferred_differences() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        r"---- MODULE M ----
EXTENDS Naturals, FiniteSets
CONSTANTS m1, m2
VARIABLES id, step, x
Init == id \in 1..64 /\ step = 0 /\ x = {}
Next ==
  \/ step = 0 /\ \E S \in {{SUBSET Nat, m1, m2}} :
        Cardinality(S) = 3 /\ x' = ((UNION (SUBSET {m2})) \ S) /\ step' = 1 /\ id' = id
  \/ step = 1 /\ ~(m2 \in x) /\ x' = {} /\ step' = 2 /\ id' = id
====
",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANTS m1 = m1 m2 = m2\n",
    );
    for threads in ["1", "4"] {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            "interp",
            "--threads",
            threads,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{threads}: {v}");
        assert_eq!(counts(&v), (192, 192, 3));
    }
}

/// TLC evaluates only the selected key after the sibling update
#[test]
fn projected_function_survives_calls_and_except() {
    let dir = tempfile::tempdir().unwrap();
    for key in [0, 1] {
        let defs = format!(
            r"Pass(x) == x
Wrap(x) == LET r == [keep |-> x, n |-> 0] IN [r EXCEPT !.n = @ + 1].keep
Inv == Wrap(Pass([i \in 0..1 |-> v \div (1 - i)]))[{key}] = v"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, report) = check(
                dir.path(),
                "Project",
                "v = 1",
                "UNCHANGED v",
                &defs,
                backend,
            );
            if forces_compiled(backend) {
                assert_declined(backend, code, &report, FAILING_ENTRY);
            } else {
                let want = if key == 0 {
                    Answer::passed((1, 2, 1))
                } else {
                    Answer::invariant_error(75, "Inv", (1, 1, 1), &[])
                };
                assert_answer(backend, code, &report, &want);
            }
        }
    }
}

/// Action-level application of conditional, operator-argument, constant, and stored unbuilt
/// function constructors matches TLC's lazy entry evaluation or stops cleanly without
/// returning wrong counts or print order (TLC 2026.11.28)
#[test]
fn action_function_application_matches_tlc() {
    let dir = tempfile::tempdir().unwrap();
    let solved_cases = [
        (
            "CondAct",
            r"---- MODULE CondAct ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ (IF x < 2 THEN [i \in 0..3 |-> x' = i + 1 \/ x' = i + 2] ELSE [i \in 0..3 |-> x' = 5])[x]
====
",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (5u64, 7u64, 3u64),
            json!([]),
        ),
        (
            "OpArgAct",
            r"---- MODULE OpArgAct ----
EXTENDS Naturals
VARIABLE x
Apply(f, a) == f[a]
Init == x = 0
Next == x < 3 /\ Apply([i \in 0..3 |-> x' = i + 1 \/ x' = i + 2], x)
====
",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (5u64, 7u64, 3u64),
            json!([]),
        ),
        (
            "ConstNextFork",
            r"---- MODULE ConstNextFork ----
EXTENDS Naturals
VARIABLE y
G == [s \in 1..2 |-> TRUE \/ TRUE]
Init == y = 0
Next == G[1] /\ y' = y
====
",
            "INIT Init\nNEXT Next\n",
            (1u64, 2u64, 1u64),
            json!([]),
        ),
        (
            "InitArg",
            r"---- MODULE InitArg ----
EXTENDS Naturals, TLC
VARIABLE x
Apply(f) == f[0] /\ f[0]
Init == x = 0 /\ Apply([i \in 0..1 |-> PrintT(i) /\ x = i])
Next == UNCHANGED x
====
",
            "INIT Init\nNEXT Next\n",
            (1u64, 2u64, 1u64),
            json!(["0", "0"]),
        ),
    ];
    for (name, tla, cfg, expected_counts, expected_prints) in solved_cases {
        let (spec, conf) = write_spec(dir.path(), name, tla, cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let code = out.status.code();
            let v = json(&out);
            let case = format!("{name} on {backend}");
            if forces_compiled(backend) {
                let why = match name {
                    "OpArgAct" => Decline::SetOrder,
                    "InitArg" => Decline::Generation(
                        "unsupported effect: an argument with effects, which TLC evaluates at each use",
                    ),
                    _ => Decline::Identity(
                        "an action applies a function TLC may or may not have built",
                    ),
                };
                assert_declined(&case, code, &v, why);
                continue;
            }
            assert!(v["trace"].is_null(), "{case}: {v}");
            assert_eq!(code, Some(0), "{case}: {v}");
            assert_eq!(counts(&v), expected_counts, "{case}: {v}");
            assert_eq!(v["prints"], expected_prints, "{case}: {v}");
        }
    }

    // a stored or nested constructor must keep all the action's alternatives
    let stored_unbuilt_cases = [
        (
            "NestedUnbuilt",
            r"---- MODULE NestedUnbuilt ----
EXTENDS Naturals
VARIABLE y
G == [s \in 1..2 |-> [t \in SUBSET {1} |-> TRUE \/ TRUE]]
Init == y = 0
Next == G[1][{}] /\ y' = y
====
",
            "INIT Init\nNEXT Next\n",
            Decline::Identity("an action applies a function TLC may or may not have built"),
            (1, 3, 1),
        ),
        (
            "StoredUnbuilt",
            r"---- MODULE StoredUnbuilt ----
EXTENDS Naturals
VARIABLE x
F == [S \in SUBSET {1, 2} |-> TRUE \/ TRUE]
Init == x = 0
Next == x = 0 /\ F[{1}] /\ x' = 1
====
",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            Decline::SetOrder,
            (2, 3, 2),
        ),
    ];
    for (name, tla, cfg, why, totals) in stored_unbuilt_cases {
        check_conversion(dir.path(), name, tla, cfg, why, Answer::passed(totals));
    }
}

#[test]
fn a_tuple_binder_requires_a_tuple_not_just_an_equal_function() {
    let dir = tempfile::tempdir().unwrap();
    for (member, tuple) in [(r"[i \in 1..2 |-> i]", false), ("<<1,2>>", true)] {
        let source = format!(
            r"---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (\E <<a,b>> \in {{{member}}} : TRUE) /\ x' = (x+1)%3
===="
        );
        let (spec, cfg) = write_spec(dir.path(), "M", &source, "INIT Init\nNEXT Next\n");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = crate::support::check(&spec, &cfg, backend, &[]);
            let case = format!("{backend} {member}: {v}");
            if tuple {
                assert_eq!(code, Some(0), "{case}");
                assert_eq!(counts(&v), (3, 4, 3), "{case}");
                assert!(v["trace"].is_null(), "{case}");
            } else if matches!(backend, "jit" | "rustc") {
                assert!(compiled_refusal(false, code, &v, &case), "{case}");
                assert!(
                    v["stopped_bfs"].is_null() && v["violation"].is_null(),
                    "{case}"
                );
                assert_eq!(v["error"]["reason"], "unsupported", "{case}");
                assert!(v["cpu_backend"].is_null(), "{case}");
                assert_eq!(v["prints"], json!([]), "{case}");
            } else {
                assert_eq!(code, Some(75), "{case}");
                assert_eq!(counts(&v), (1, 1, 1), "{case}");
                assert_eq!(v["error"]["kind"], "next_evaluation", "{case}");
                assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{case}");
                assert_eq!(v["trace"][0]["vars"], json!({"x":0}), "{case}");
            }
        }
    }
}

/// While `Init` still has a variable to assign, TLC builds a function over a listed set before
/// it applies it, so an entry the key does not select can fail. It builds no function over a
/// set it keeps lazily, nor one in a value, after the last assignment or in `Next`
#[test]
fn init_fails_where_an_entry_it_does_not_select_fails() {
    let applied = |set: &str, first: &str, other: &str| {
        format!(r"[i \in {set} |-> IF i = {first} THEN TRUE ELSE {other}][{first}]")
    };
    let zero = r"1 \div 0 = 1";
    let kept = applied("{1,2}", "1", zero);
    let fails = |n| Ends::Fails {
        code: 75,
        kind: "init_evaluation",
        counts: (n, n, n),
    };
    let passes = Ends::Passes(1, 2, 1);
    for (what, init, want, refused) in [
        (
            "a listed set",
            format!(r"x = 0 /\ {kept} /\ y = 1"),
            fails(0),
            None,
        ),
        (
            "an entry that reads an assigned variable",
            format!(
                r"x = 0 /\ {} /\ y = 1",
                applied("1..2", "1", r"1 \div x = 1")
            ),
            fails(0),
            None,
        ),
        (
            "a second start",
            format!(
                r"x \in {{0, 1}} /\ {} /\ y = 1",
                applied("{1,2}", "1", r"1 \div (x - 1) = 1")
            ),
            fails(1),
            None,
        ),
        (
            "an argument its operator reads twice",
            format!(
                r"x \in {{1, 0}} /\ Ap([i \in {{1,2}} |-> IF i = 1 THEN TRUE ELSE {}]) /\ y = 1",
                r"1 \div x = 1"
            ),
            Ends::Passes(2, 4, 1),
            Some("generation"),
        ),
        (
            "entries that all evaluate",
            format!(r"x = 0 /\ {} /\ y = 1", applied("{1,2}", "1", "x = 1")),
            passes,
            None,
        ),
        (
            "a set TLC keeps lazily",
            format!(r"x = 0 /\ {} /\ y = 1", applied("SUBSET {1}", "{}", zero)),
            passes,
            None,
        ),
        ("a value", format!(r"x = 0 /\ y = {kept}"), passes, None),
        (
            "after the last assignment",
            format!(r"x = 0 /\ y = 1 /\ {kept}"),
            passes,
            None,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\n\
             Ap(g) == (IF g[1] THEN TRUE ELSE FALSE) /\\ g[1]\nInit == {init}\n\
             Next == UNCHANGED <<x, y>>\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        every_run_ends(what, (&tla, cfg, &[]), want, refused);
    }
}

#[test]
fn a_single_product_bound_consumes_the_entire_update_key() {
    let dir = tempfile::tempdir().unwrap();
    check_all_modes(
        dir.path(),
        "WholeKey",
        r"---- MODULE WholeKey ----
EXTENDS Naturals
VARIABLE f
Keys == (1..2) \X (1..2) \X (1..2)
Init == f = [t \in Keys |-> FALSE]
Toggle == /\ f[<<1,2,1>>] \in BOOLEAN
          /\ f' = [f EXCEPT ![<<1,2,1>>] = ~@]
Next == Toggle
Inv == ENABLED Toggle
====",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (2, 3, 2), "{at}: {v}");
            assert!(v["trace"].is_null(), "{at}: {v}");
            assert_eq!(v["prints"], json!([]), "{at}: {v}");
        },
    );
}
