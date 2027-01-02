//! A function TLC holds unbuilt, stored in a variable the VIEW leaves out. An action that
//! applies it walks the body of the entry, so it takes a step for each way the body holds and
//! meets an error a Boolean would hide. Fingerprinting the variable builds the function, and
//! then the entry is one Boolean. Answers are TLC's (tla2tools.jar, one worker)

use crate::support::{Run, Tlc, assert_report, check_every_run};
use serde_json::{Value, json};

const TWO_PATHS: &str = r"TRUE \/ TRUE";
const FAILING: &str = r"TRUE \/ (1 \div 0 = 1)";

const RECURSIVE: &str = r"R[i \in 0..2] == IF i = 0 THEN @B ELSE R[i - 1]";

/// How a spec comes to store the function its action applies
struct Stored {
    name: &'static str,
    definitions: &'static str,
    init: &'static str,
    guard: &'static str,
}

const STORED: [Stored; 6] = [
    Stored {
        name: "a recursive function",
        definitions: RECURSIVE,
        init: "f = R",
        guard: "f[1]",
    },
    Stored {
        name: "a recursive function of a LET",
        definitions: "",
        init: r"f = LET g[i \in 0..2] == IF i = 0 THEN @B ELSE g[i - 1] IN g",
        guard: "f[1]",
    },
    Stored {
        name: "a LET name applied first",
        definitions: "",
        init: r"f = LET g == [i \in 0..2 |-> @B] IN <<g[0], g>>",
        guard: "f[2][1]",
    },
    Stored {
        name: "an operator argument applied first",
        definitions: r"Op(g) == g[0] = TRUE /\ f = g",
        init: r"Op([i \in 0..2 |-> @B])",
        guard: "f[1]",
    },
    Stored {
        name: "a pending EXCEPT at another key",
        definitions: RECURSIVE,
        init: "f = [R EXCEPT ![2] = FALSE]",
        guard: "f[1]",
    },
    Stored {
        name: "a function inside a tuple",
        definitions: RECURSIVE,
        init: "f = <<R>>",
        guard: "f[1][1]",
    },
];

impl Stored {
    fn spec(&self, body: &str) -> String {
        let Self {
            definitions,
            init,
            guard,
            ..
        } = self;
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLES f, x\n{definitions}\n\
             Init == x = 0 /\\ {init}\nNext == {guard} /\\ x < 2 /\\ x' = x + 1 /\\ f' = f\n\
             Short == x < 2\nV == x\n====\n"
        )
        .replace("@B", body)
    }
}

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// Checks the spec on every backend and storage mode. The interpreter and automatic selection
/// report `want`. A compiled backend reports it too or declines with no part of an answer
fn every_run(what: &str, tla: &str, cfg: &str, want: &Tlc) -> Vec<(Run, Value)> {
    let mut answered = Vec::new();
    for (run, code, report) in check_every_run(tla, cfg, &[], &[]) {
        let at = format!("{what} on {run:?}");
        let declines = match run {
            Run::Interp | Run::AutoCold | Run::AutoWarm => false,
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => code == Some(1),
        };
        if declines {
            assert_eq!(report["result"], "stopped", "{at}: {report}");
            let reason = report["error"]["reason"].as_str();
            let typed = matches!(reason, Some("unsupported" | "unsettled"));
            assert!(typed, "{at}: {report}");
            for answer in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
                assert!(report[answer].is_null(), "{answer} on {at}: {report}");
            }
        } else {
            answered.push((run, assert_report(&at, code, report, want)));
        }
    }
    answered
}

#[test]
fn an_action_takes_every_path_of_a_stored_function_the_view_leaves_out() {
    for stored in &STORED {
        let spec = stored.spec(TWO_PATHS);
        every_run(
            stored.name,
            &spec,
            &format!("{CFG}VIEW V\n"),
            &Tlc::Passed((3, 5, 3)),
        );
        // without the VIEW the fingerprint builds the function
        every_run(stored.name, &spec, CFG, &Tlc::Passed((3, 3, 3)));
    }
}

#[test]
fn an_action_meets_the_error_on_a_path_of_a_stored_function() {
    let built = json!({"0": true, "1": true, "2": true});
    let updated = json!({"0": true, "1": true, "2": false});
    for stored in &STORED {
        let f = match stored.name {
            "a LET name applied first" => json!([true, built]),
            "a pending EXCEPT at another key" => updated.clone(),
            "a function inside a tuple" => json!([built]),
            _ => built.clone(),
        };
        let spec = stored.spec(FAILING);
        let initial = [json!({"f": f, "x": 0})];
        every_run(
            stored.name,
            &spec,
            &format!("{CFG}VIEW V\n"),
            &Tlc::Successor(255, "next_evaluation", &initial),
        );
        every_run(stored.name, &spec, CFG, &Tlc::Passed((3, 3, 3)));
    }
}

/// A function passed on as an argument is one object, which a comparison inside the operator it
/// is passed to builds for the guard after it
#[test]
fn a_guard_finds_an_argument_built_where_it_was_passed_on() {
    for body in [TWO_PATHS, FAILING] {
        let spec = r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
R[i \in 0..1] == IF i = 0 THEN @B ELSE R[i - 1]
Same(h) == h[1] = TRUE /\ h = h
Step(h) == Same(h) /\ IF x < 9 THEN h[1] ELSE FALSE
Init == x = 0
Next == x < 2 /\ Step(R) /\ x' = x + 1
====
"
        .replace("@B", body);
        every_run("an argument", &spec, CFG, &Tlc::Passed((3, 3, 3)));
    }
}

/// A violation found past a stored function prints the function as built
#[test]
fn a_violation_past_a_stored_function_has_tlcs_trace() {
    let built = json!({"0": true, "1": true, "2": true});
    let trace = [0, 1, 2].map(|x| json!({"f": built, "x": x}));
    for view in ["VIEW V\n", ""] {
        every_run(
            "a violation",
            &STORED[0].spec(TWO_PATHS),
            &format!("{CFG}{view}INVARIANT Short\n"),
            &Tlc::Violated("Short", &trace),
        );
    }
}

/// TLC walks the original body of an entry a pending EXCEPT replaced and answers 5 states
/// generated, or the error of the body it replaced. The spec defines the entry as the new value
#[test]
fn an_updated_entry_is_its_new_value() {
    let updated = |value: &'static str| Stored {
        name: "an updated entry",
        definitions: RECURSIVE,
        init: value,
        guard: "f[1]",
    };
    for body in [TWO_PATHS, FAILING] {
        for (init, want) in [
            ("f = [R EXCEPT ![1] = FALSE]", (1, 1, 1)),
            ("f = [R EXCEPT ![1] = ~@]", (1, 1, 1)),
            ("f = [R EXCEPT ![1] = TRUE]", (3, 3, 3)),
        ] {
            let runs = every_run(
                init,
                &updated(init).spec(body),
                &format!("{CFG}VIEW V\n"),
                &Tlc::Passed(want),
            );
            assert!(runs.iter().any(|(run, _)| matches!(run, Run::Interp)));
        }
    }
}

/// TLC compares a state with its images one variable at a time in the order of SANY's symbol
/// table, and builds the function only where that reaches it. The table lists `a` before `f`
/// and `b` before `z`
#[test]
fn symmetry_builds_a_stored_function_where_its_comparison_reaches_it() {
    let spec = |permuted: &str, stored: &str, value: &str, guard: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nCONSTANTS p1, p2\n\
             VARIABLES {permuted}, {stored}, x\n{}\nPerms == Permutations({{p1, p2}})\n\
             Init == {permuted} \\in {{p1, p2}} /\\ x = 0 /\\ {stored} = {value}\n\
             Next == x < 3 /\\ {stored}{guard} /\\ x' = x + 1 /\\ UNCHANGED <<{permuted}, {stored}>>\n\
             V == x\n====\n",
            RECURSIVE.replace("@B", TWO_PATHS)
        )
    };
    let cfg = format!("{CFG}CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Perms\n");
    let own = format!(r"[S \in SUBSET {{1}} |-> {TWO_PATHS}]");
    for (permuted, stored, value, guard, generated) in [
        ("a", "f", own.as_str(), "[{}]", 8),
        ("z", "b", &own, "[{}]", 5),
        // both initial states hold the one function of the definition
        ("a", "f", "R", "[1]", 5),
        ("z", "b", "R", "[1]", 5),
    ] {
        let spec = spec(permuted, stored, value, guard);
        for (view, generated) in [("VIEW V\n", generated), ("", 5)] {
            every_run(
                &format!("{value} beside {permuted}, {view:?}"),
                &spec,
                &format!("{cfg}{view}"),
                &Tlc::Passed((4, generated, 4)),
            );
        }
    }
}

/// A definition of a LET keeps its value for the state it was computed in. Reading it again in
/// that state finds the same state, holding the same function, and compares neither
#[test]
fn reading_a_kept_value_again_leaves_a_stored_function_unbuilt() {
    for guard in [
        r"(LET z == x IN z + z) < 9 /\ f[1]",
        r"(LET g == f IN g[1] = g[2]) /\ f[1]",
    ] {
        let stored = Stored { guard, ..STORED[0] };
        let view = format!("{CFG}VIEW V\n");
        let spec = stored.spec(TWO_PATHS);
        every_run(guard, &spec, &view, &Tlc::Passed((3, 5, 3)));
        every_run(guard, &spec, CFG, &Tlc::Passed((3, 3, 3)));
        let initial = [json!({"f": {"0": true, "1": true, "2": true}, "x": 0})];
        every_run(
            guard,
            &stored.spec(FAILING),
            &view,
            &Tlc::Successor(255, "next_evaluation", &initial),
        );
    }
}

/// A later step of the same search applies the function again, after an invariant, a print or
/// a comparison in an earlier state has or has not built it
#[test]
fn a_use_that_compares_the_function_builds_it_for_every_later_step() {
    let spec = |invariant: &str| {
        STORED[0]
            .spec(TWO_PATHS)
            .replace("V == x", &format!("Use == {invariant}\nV == x"))
    };
    let cfg = format!("{CFG}VIEW V\nINVARIANT Use\n");
    for (invariant, generated) in [
        ("f = f", 3),
        ("f[1]", 5),
        ("DOMAIN f = 0..2", 5),
        (r"f \in [0..2 -> BOOLEAN]", 3),
    ] {
        every_run(
            invariant,
            &spec(invariant),
            &cfg,
            &Tlc::Passed((3, generated, 3)),
        );
    }
}

/// TLC's queue keeps its first 8,192 states as they are and writes a full page to disk once
/// another comes, where it lists the stored set. `{"a", "b"} \in SUBSET {1}` fails until then
#[test]
fn a_stored_set_is_listed_once_the_queue_wrote_its_page() {
    for (set, part, value) in [
        ("SUBSET {1}", "s", json!([[], [1]])),
        ("<<SUBSET {1}>>", "s[1]", json!([[[], [1]]])),
    ] {
        let initial = [json!({"x": 0, "b": 0, "s": value})];
        for (last, want) in [
            ("", Tlc::Successor(75, "next_evaluation", &initial)),
            (r" \/ (x = 4096 /\ b = 0)", Tlc::Passed((8194, 8194, 2))),
        ] {
            let spec = format!(
                "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, b, s\n\
                 Init == ((x \\in 0..4095 /\\ b \\in 0..1){last}) /\\ s = {set}\n\
                 Next == x = 0 /\\ b = 0 /\\ ~({{\"a\", \"b\"}} \\in {part})\n\
                 \x20       /\\ x' = 5000 /\\ b' = b /\\ s' = s\n====\n"
            );
            every_run(&format!("{set}{last}"), &spec, CFG, &want);
        }
    }
}
