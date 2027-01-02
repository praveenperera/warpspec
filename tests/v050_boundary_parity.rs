//! Checks of the built `warpspec` on the interpreter, a cold default check and both forced CPU
//! compilers, where each model's answer depends on how TLC reads a value: a tuple with more parts
//! than its names, a local copy of a Java module, a lazy filter with effects, a cfg set in
//! error and a temporal atom in error on an initial state. Every exit, count, trace and print is TLC 2026.11.28.004411's with `-workers 1`

#[path = "support/harness.rs"]
mod harness;

use serde_json::{Value, json};

use harness::{AUTO_COLD, counts, json, run, stdout};

const ENGINES: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// The whole answer a check gives, or its refusal
#[derive(Clone, Copy, Debug)]
enum Want<'a> {
    Passed {
        counts: (u64, u64, u64),
        prints: &'a [&'a str],
    },
    /// `Inv` is false on the last state of `trace`
    Violated {
        counts: (u64, u64, u64),
        trace: &'a [Value],
        prints: &'a [&'a str],
    },
    /// `Inv` raised on the initial state
    InitialRaise { trace: &'a [Value] },
    /// A temporal atom raised on the first initial state, and TLC's second pass over Init kept
    /// `states` states, the first of which fails `Inv` where `violated`
    AtomRaise {
        states: u64,
        violated: bool,
        prints: &'a [&'a str],
    },
    /// Reading the cfg raised, before any state
    Startup { message: &'a str },
    /// Exit 1 for this reason, with no part of an answer
    Refused {
        kind: &'a str,
        reason: &'a str,
        message: &'a str,
    },
}

/// A compiled search may not run a model whose steps print or set a register
const NO_EFFECTS: Want<'_> = Want::Refused {
    kind: "generation",
    reason: "unsupported",
    message: "the compilation is granted no effects",
};

impl Want<'_> {
    fn assert(self, at: &str, code: Option<i32>, v: &Value) {
        let at = format!("{at}: {self:?}: {v}");
        let (exit, result) = match self {
            Self::Passed { .. } => (0, "ok"),
            Self::Violated { .. } => (12, "violation"),
            Self::InitialRaise { .. } => (75, "error"),
            Self::AtomRaise { .. } | Self::Startup { .. } => (255, "error"),
            Self::Refused { .. } => (1, "stopped"),
        };
        assert_eq!(code, Some(exit), "{at}");
        assert_eq!(v["exit_code"], exit, "{at}");
        assert_eq!(v["result"], result, "{at}");
        let zero = counting(0);
        let (totals, states, printed): (_, &[Value], &[&str]) = match self {
            Self::Passed { counts, prints } => (Some(counts), &[], prints),
            Self::Violated {
                counts,
                trace,
                prints,
            } => (Some(counts), trace, prints),
            Self::InitialRaise { trace } => (Some((1, 1, 1)), trace, &[]),
            Self::AtomRaise {
                states,
                violated,
                prints,
            } => (
                Some((states, states, 1)),
                if violated { &zero } else { &[] },
                prints,
            ),
            Self::Startup { .. } | Self::Refused { .. } => (None, &[], &[]),
        };
        match totals {
            Some(totals) => assert_eq!(counts(v), totals, "{at}"),
            None => {
                for part in ["stats", "stopped_bfs", "compiled_bfs", "simulation"] {
                    assert!(v[part].is_null(), "{part}: {at}");
                }
            }
        }
        let trace: Vec<_> = (v["trace"].as_array().into_iter().flatten())
            .map(|state| state["tla"].clone())
            .collect();
        assert_eq!(trace, states, "{at}");
        assert!(v["lasso_trace"].is_null(), "{at}");
        assert_eq!(v["prints"], json!(printed), "{at}");
        let property = match self {
            Self::Violated { .. } | Self::AtomRaise { violated: true, .. } => json!("Inv"),
            Self::Passed { .. }
            | Self::InitialRaise { .. }
            | Self::AtomRaise {
                violated: false, ..
            }
            | Self::Startup { .. }
            | Self::Refused { .. } => Value::Null,
        };
        assert_eq!(v["violation"]["property"], property, "{at}");
        let (kind, reason, message) = match self {
            Self::Passed { .. } | Self::Violated { .. } => {
                assert!(v["error"].is_null(), "{at}");
                return;
            }
            Self::InitialRaise { .. } => ("evaluation", Value::Null, ""),
            Self::AtomRaise { .. } => (
                "temporal_evaluation",
                Value::Null,
                r"The second argument of \div is 0.",
            ),
            Self::Startup { message } => ("spec_evaluation", Value::Null, message),
            Self::Refused {
                kind,
                reason,
                message,
            } => (kind, json!(reason), message),
        };
        assert_eq!(v["error"]["kind"], kind, "{at}");
        assert_eq!(v["error"]["reason"], reason, "{at}");
        let said = v["error"]["message"].as_str().expect("an error message");
        assert!(said.contains(message), "{at}");
    }
}

/// Checks module `M` beside the local modules `files` on every engine. The interpreter and the
/// default check give `want`, and the forced compilers `compiled`
fn check(
    name: &str,
    (tla, cfg): (&str, &str),
    files: &[(&str, &str)],
    flags: &[&str],
    want: Want<'_>,
    compiled: Want<'_>,
) {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = |file: &str| {
        let path = dir.path().join(file);
        path.to_str().expect("a UTF-8 path").to_owned()
    };
    for (file, text) in [("M.tla", tla), ("M.cfg", cfg)].iter().chain(files) {
        std::fs::write(path(file), text).expect("write a model file");
    }
    let (spec, conf) = (path("M.tla"), path("M.cfg"));
    for engine in ENGINES {
        let mut args = vec![
            "check",
            &spec,
            &conf,
            "--cpu",
            "--cpu-backend",
            engine,
            "--json",
        ];
        args.extend(flags);
        let out = run(&args);
        let v = json(&out);
        let forced = matches!(engine, "jit" | "rustc");
        let want = if forced { compiled } else { want };
        want.assert(&format!("{name} on {engine}"), out.status.code(), &v);
        let searched = matches!(
            want,
            Want::Passed { .. }
                | Want::Violated { .. }
                | Want::InitialRaise { .. }
                | Want::AtomRaise { .. }
        );
        if searched && engine != AUTO_COLD {
            assert_eq!(v["cpu_backend"], engine, "{name}: {v}");
        }
    }
}

/// Checks on every engine a model that all of them answer alike
fn check_all(name: &str, model: (&str, &str), files: &[(&str, &str)], want: Want<'_>) {
    check(name, model, files, &[], want, want);
}

/// The states of a model whose one variable `x` counts from 0 to `last`
fn counting(last: u64) -> Vec<Value> {
    (0..=last).map(|x| json!({"x": x.to_string()})).collect()
}

/// `s` starts as `{<<1, 2, 3>>}` and takes `<<1, 2>>` in at the first step
fn long_tuples(inv: &str) -> String {
    format!(
        r"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLES x, s
F == <<1, 2, 3>>
Init == x = 0 /\ s = {{F}}
Next == x < 2 /\ x' = x + 1 /\ s' = {{F, <<1, 2>>}}
Inv == {inv}
====
"
    )
}

/// A quantifier takes a member apart into exactly its names. A filter TLC lists and the graph of
/// a function it builds read the first parts and leave the rest unread
#[test]
fn a_longer_tuple_binds_only_where_tlc_leaves_its_extra_parts_unread() {
    let passed = Want::Passed {
        counts: (3, 3, 3),
        prints: &[],
    };
    let first = json!({"x": "0", "s": "{<<1, 2, 3>>}"});
    let later = |x: &str| json!({"x": x, "s": "{<<1, 2>>, <<1, 2, 3>>}"});
    let trace = [first.clone(), later("1"), later("2")];
    for (name, inv, want) in [
        (
            "exact quantifier",
            r"\A <<a, b>> \in s : a = 1",
            Want::InitialRaise { trace: &[first] },
        ),
        ("listed filter", r"{<<a, b>> \in s : a = 1} = s", passed),
        (
            "listed filter that drops members",
            r"{<<a, b>> \in s : a = 1 /\ x < 2} = s",
            Want::Violated {
                counts: (3, 3, 3),
                trace: &trace,
                prints: &[],
            },
        ),
        (
            "built function",
            r"(LET f == [<<a, b>> \in s |-> a] IN DOMAIN f) = s",
            passed,
        ),
    ] {
        check_all(name, (&long_tuples(inv), CFG), &[], want);
    }
}

/// TLC lists the state's set but not the product, so the compiler cannot tell which width the
/// filter asks for and stops at the longer member
#[test]
fn a_filter_over_a_set_of_unsettled_form_stops_only_a_compiled_search() {
    let inv = r"{<<a, b>> \in (IF x = 0 THEN s ELSE (1..2) \X (1..2)) : a = 1} # {}";
    check(
        "unsettled filter",
        (&long_tuples(inv), CFG),
        &[],
        &[],
        Want::Passed {
            counts: (3, 3, 3),
            prints: &[],
        },
        Want::Refused {
            kind: "runner",
            reason: "unsupported",
            message: "unsupported construct in compiled model",
        },
    );
}

/// A model that counts `x` from 0 to 2 and extends `module`
fn counter(module: &str, defs: &str, inv: &str) -> String {
    format!(
        r"---- MODULE M ----
EXTENDS Integers, {module}
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
{defs}
Inv == {inv}
====
"
    )
}

/// TLC computes `Bags!IsABag` in Java whatever a local copy says of it, so a count of 0 is no
/// bag. A copy that also defines operators of its own, or needs other modules to define a Java
/// one, is refused rather than read as written
#[test]
fn a_local_bags_keeps_the_java_operator_or_is_refused() {
    let bag = counter("Bags", "", r"IsABag([i \in {1} |-> 2 - x])");
    let violated = Want::Violated {
        counts: (3, 3, 3),
        trace: &counting(2),
        prints: &[],
    };
    let redefined = "---- MODULE Bags ----\nIsABag(B) == TRUE\n====\n";
    check_all(
        "redefined",
        (&bag, CFG),
        &[("Bags.tla", redefined)],
        violated,
    );

    let refused = Want::Refused {
        kind: "generation",
        reason: "unsupported",
        message: "the local copy of the module Bags, which differs from the built-in one",
    };
    let importing = "---- MODULE Bags ----\nEXTENDS TLC, Naturals\nIsABag(B) == TRUE\n\
                     EmptyBag == [e \\in {} |-> 0]\n====\n";
    check_all(
        "importing",
        (&bag, CFG),
        &[("Bags.tla", importing)],
        refused,
    );
    let mixed = "---- MODULE Bags ----\nEXTENDS Naturals\nIsABag(B) == TRUE\n\
                 Heavy(B) == \\E e \\in DOMAIN B : B[e] > 1\n====\n";
    let heavy = counter("Bags", "", r"~Heavy([i \in {1} |-> 2 * x])");
    check_all("mixed", (&heavy, CFG), &[("Bags.tla", mixed)], refused);
}

/// A copy that defines no operator TLC has in Java runs as written, under the name of a module
/// that has some (`Bags`) and of one that has none (`Relation`)
#[test]
fn a_local_module_without_java_operators_runs_as_written() {
    let bags = "---- MODULE Bags ----\nEXTENDS Naturals\n\
                Heavy(B) == \\E e \\in DOMAIN B : B[e] > 1\nTwice(n) == 2 * n\n====\n";
    check_all(
        "Bags",
        (
            &counter("Bags", "", r"~Heavy([i \in {1} |-> Twice(x)])"),
            CFG,
        ),
        &[("Bags.tla", bags)],
        Want::Violated {
            counts: (2, 2, 2),
            trace: &counting(1),
            prints: &[],
        },
    );

    // the built-in IsReflexive asks for every element, which fails at x = 1
    let relation = "---- MODULE Relation ----\nEXTENDS Naturals, FiniteSets\n\
                    IsReflexive(R, S) == \\E x \\in S : R[x, x]\n\
                    Loops(R, S) == Cardinality({x \\in S : R[x, x]})\n====\n";
    let model = counter(
        "Relation",
        r"R == [p \in {1, 2} \X {1, 2} |-> p[1] = p[2] /\ p[1] > x]",
        r"IsReflexive(R, {1, 2}) /\ Loops(R, {1, 2}) = 2 - x",
    );
    check_all(
        "Relation",
        (&model, CFG),
        &[("Relation.tla", relation)],
        Want::Violated {
            counts: (3, 3, 3),
            trace: &counting(2),
            prints: &[],
        },
    );
}

/// One step from `x = <<0, 0>>`. `Once` and `Shown` hold `<<2, 0>>` only when TLC tests it after
/// register 1 is set, and `Shown` prints each member it tests
fn filtered(next: &str, inv: &str) -> String {
    format!(
        r"---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC
VARIABLES x, y
ASSUME TLCSet(1, 0)
Once == {{t \in {{1, 2}} \X {{0}} : t = <<1, 0>> \/ TLCGet(1) = 1}}
Shown == {{t \in {{1, 2}} \X {{0}} : PrintT(t[1]) /\ (t[1] = 1 \/ TLCGet(1) = 1)}}
Init == x = <<0, 0>> /\ y = 0
Next == y = 0 /\ {next} /\ y' = 1
Inv == {inv}
====
"
    )
}

/// TLC tests a member of a lazy filter when the action's walk reaches it, after the rest of the
/// action ran on the member before: the write lets `<<2, 0>>` in, and a filter that writes its
/// own register stops itself at the third member
#[test]
fn a_walked_filter_tests_each_member_after_the_action_on_the_one_before() {
    let order = Want::Refused {
        kind: "runner",
        reason: "unsettled",
        message: "result depends on TLC's Java set enumeration order",
    };
    let trace = [
        json!({"x": "<<0, 0>>", "y": "0"}),
        json!({"x": "<<2, 0>>", "y": "1"}),
    ];
    let own = r"x' \in {t \in {1, 2, 3} \X {0} : TLCGet(1) < 2 /\ TLCSet(1, TLCGet(1) + 1)}";
    for (name, next, inv, want, compiled) in [
        (
            "violated",
            r"x' \in Once /\ TLCSet(1, 1)",
            "x # <<2, 0>>",
            Want::Violated {
                counts: (3, 3, 2),
                trace: &trace,
                prints: &[],
            },
            order,
        ),
        (
            "printed",
            r"x' \in Shown /\ TLCSet(1, 1)",
            "TRUE",
            Want::Passed {
                counts: (3, 3, 2),
                prints: &["1", "2"],
            },
            order,
        ),
        (
            "own register",
            own,
            "TRUE",
            Want::Passed {
                counts: (3, 3, 2),
                prints: &[],
            },
            NO_EFFECTS,
        ),
    ] {
        check(name, (&filtered(next, inv), CFG), &[], &[], want, compiled);
    }
}

/// `Cardinality` tests every member before the action goes on, so a write after it comes too late
/// and one before it lets both in. A filter nothing reads tests none
#[test]
fn a_listed_filter_tests_every_member_at_once_and_a_discarded_one_none() {
    let trace = [
        json!({"x": "<<0, 0>>", "y": "0"}),
        json!({"x": "<<2, 0>>", "y": "1"}),
    ];
    for (name, next, want) in [
        (
            "listed before the write",
            r"x' = <<Cardinality(Shown), 0>> /\ TLCSet(1, 1)",
            Want::Passed {
                counts: (2, 2, 2),
                prints: &["1", "2"],
            },
        ),
        // the search lists the filter once, and TLC's walk of the trace twice more
        (
            "listed after the write",
            r"TLCSet(1, 1) /\ x' = <<Cardinality(Shown), 0>>",
            Want::Violated {
                counts: (2, 2, 2),
                trace: &trace,
                prints: &["1", "2", "1", "2", "1", "2"],
            },
        ),
        (
            "discarded",
            r"x' = x /\ (LET unread == Shown IN TLCSet(1, 1))",
            Want::Passed {
                counts: (2, 2, 2),
                prints: &[],
            },
        ),
    ] {
        let tla = filtered(next, "x # <<2, 0>>");
        check(name, (&tla, CFG), &[], &[], want, NO_EFFECTS);
    }
}

/// The cfg gives the constant `S` and the definitions `D` and `None` their values
fn assigned(inv: &str) -> String {
    format!(
        r"---- MODULE M ----
EXTENDS Integers, FiniteSets
CONSTANT S
VARIABLE x
D == {{1}}
None == {{5}}
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == {inv}
====
"
    )
}

fn constants(lines: &str) -> String {
    format!("{CFG}{lines}")
}

/// TLC cannot sort `{1, "a"}` or read eleven entries under `-maxSetSize 10`. The error ends the
/// check even beside an empty set another name takes, and never reads as an empty set itself
#[test]
fn a_cfg_set_in_error_is_no_empty_set() {
    let empty = r"None = {} /\ Cardinality(S) = 0";
    let incomparable = Want::Startup {
        message: "Attempted to compare string \"a\" with non-string:\n1",
    };
    let cfg = constants("CONSTANT S = {1, \"a\"}\nCONSTANT None = {}\n");
    check_all("constant", (&assigned(empty), &cfg), &[], incomparable);

    let eleven = "{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}";
    let oversized = Want::Startup {
        message: "Attempted to construct a set with too many elements (>10).",
    };
    let limit = ["--max-set-size", "10"];
    for (name, lines) in [
        (
            "oversized constant",
            format!("CONSTANT S = {eleven}\nCONSTANT None = {{}}\n"),
        ),
        (
            "oversized unread definition",
            format!("CONSTANT S = {{}}\nCONSTANT D = {eleven}\nCONSTANT None = {{}}\n"),
        ),
    ] {
        let model = (&*assigned(r"None = {} /\ x < 2"), &*constants(&lines));
        check(name, model, &[], &limit, oversized, oversized);
    }

    // TLC sorts a definition's set only when something reads it
    let lines = "CONSTANT S = {}\nCONSTANT D = {1, \"a\"}\nCONSTANT None = {}\n";
    check(
        "read definition",
        (&assigned(r"None = {} /\ D = {}"), &constants(lines)),
        &[],
        &[],
        Want::InitialRaise {
            trace: &counting(0),
        },
        Want::Refused {
            kind: "generation",
            reason: "unsupported",
            message: "startup constant D is not canonical",
        },
    );
    check_all(
        "unread definition",
        (&assigned(r"None = {} /\ x < 2"), &constants(lines)),
        &[],
        Want::Violated {
            counts: (3, 3, 3),
            trace: &counting(2),
            prints: &[],
        },
    );
}

/// The same names holding real sets, the empty ones equal to `{}` and the other not
#[test]
fn a_real_empty_cfg_set_stays_empty_beside_a_full_one() {
    let cfg = constants("CONSTANT S = {}\nCONSTANT D = {1, 2}\nCONSTANT None = {}\n");
    check_all(
        "empty",
        (
            &assigned(r"None = {} /\ S = {} /\ D = {1, 2} /\ x < 2"),
            &cfg,
        ),
        &[],
        Want::Violated {
            counts: (3, 3, 3),
            trace: &counting(2),
            prints: &[],
        },
    );
}

/// The atom divides by zero on the first of three initial states. TLC reports that, then computes
/// Init again: it prints again, and stops at the first state where `Inv` is listed and false. The
/// second pass's prints come after the atom's error and before the invariant's
#[test]
fn an_initial_atom_error_is_followed_by_a_second_pass_over_init() {
    let tla = r"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..2 /\ PrintT(100 + x)
Next == UNCHANGED x
Inv == x # 0
Prop == <>((1 \div x) = 0)
====
";
    let raised = r"Error: The second argument of \div is 0.";
    let violated = "Error: Invariant Inv is violated by the initial state:";
    let closing = |n: u64| {
        format!("{n} states generated, {n} distinct states found, {n} states left on queue.")
    };
    for (name, invariant, want, lines) in [
        (
            "with an invariant",
            "INVARIANT Inv\n",
            Want::AtomRaise {
                states: 1,
                violated: true,
                prints: &["100", "100"],
            },
            &["100", raised, "100", violated, "x = 0", "", &closing(1)][..],
        ),
        (
            "without one",
            "",
            Want::AtomRaise {
                states: 3,
                violated: false,
                prints: &["100", "100", "101", "102"],
            },
            &["100", raised, "100", "101", "102", &closing(3)],
        ),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nPROPERTY Prop\n{invariant}");
        check(name, (tla, &cfg), &[], &[], want, NO_EFFECTS);

        let dir = tempfile::tempdir().expect("temp dir");
        let path = |file: &str| dir.path().join(file).to_str().unwrap().to_owned();
        std::fs::write(path("M.tla"), tla).expect("write the module");
        std::fs::write(path("M.cfg"), &cfg).expect("write the cfg");
        for engine in ["interp", AUTO_COLD] {
            let (spec, conf) = (path("M.tla"), path("M.cfg"));
            let out = run(&["tlc", "--cpu-backend", engine, "-config", &conf, &spec]);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(255), "{name} on {engine}: {text}");
            let printed: Vec<_> = text
                .lines()
                .skip_while(|line| !line.starts_with("Computing initial states"))
                .skip(1)
                .take(lines.len())
                .collect();
            assert_eq!(printed, lines, "{name} on {engine}: {text}");
        }
    }
}
