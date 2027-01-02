//! Answers TLC gives where the interpreter once gave another or none: comparisons and EXCEPTs
//! on values it holds unlisted, properties that are no Boolean, DFID's second pass over Init,
//! the simulator's POSTCONDITION, and a cfg substitution that writes a file

use crate::gen_error_class::Decline;
use crate::harness::AUTO_COLD;
use crate::support::{arg, case_tests, check, tlc};

const STEPS: &str = "INIT Init\nNEXT Next\n";

/// One check TLC answers with `exit`, having shown each of `has` in order
#[derive(Clone, Copy)]
struct Answer<'a> {
    body: &'a str,
    cfg: &'a str,
    args: &'a [&'a str],
    exit: i32,
    has: &'a [&'a str],
}

/// The directory holding module `M` with the body `body`, and its cfg
fn module(body: &str, cfg: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("temp dir");
    let text = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt, CSV\n{body}\n====\n"
    );
    std::fs::write(dir.path().join("M.tla"), text).expect("write the module");
    std::fs::write(dir.path().join("M.cfg"), format!("{STEPS}{cfg}")).expect("write the config");
    dir
}

impl Answer<'_> {
    /// Whether warpspec answers as TLC on `backend`
    fn assert_on(&self, backend: &str) {
        let dir = module(self.body, self.cfg);
        let args = [self.args, &["-deadlock", "M"]].concat();
        let (code, text) = tlc(dir.path(), backend, &args);
        let at = format!("{} on {backend}: {text}", self.body);
        assert_eq!(code, Some(self.exit), "{at}");
        let mut rest = text.as_str();
        for want in self.has {
            let (_, after) = rest
                .split_once(want)
                .unwrap_or_else(|| panic!("{want:?} missing in {at}"));
            rest = after;
        }
    }

    /// The interpreter and the default backend answer, and a forced compiler answers alike or
    /// declines before giving any part of an answer
    fn assert_everywhere(&self) {
        for backend in ["interp", AUTO_COLD] {
            self.assert_on(backend);
        }
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let dir = module(self.body, self.cfg);
            let at = |name: &str| dir.path().join(name);
            let (code, v) = check(&at("M.tla"), &at("M.cfg"), backend, &[]);
            if code != Some(1) {
                self.assert_on(backend);
                continue;
            }
            let what = format!("{} on {backend}: {v}", self.body);
            assert_eq!(v["result"], "stopped", "{what}");
            assert_eq!(v["error"]["reason"], "unsupported", "{what}");
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{what}");
        }
    }
}

/// An invariant over `x`, which stays what `init` lets it be
fn invariant(init: &str, inv: &str) -> String {
    format!("VARIABLE x\nInit == x {init}\nNext == UNCHANGED x\nInv == {inv}")
}

fn fails((inv, why): (&str, &str)) {
    Answer {
        body: &invariant("= 0", inv),
        cfg: "INVARIANT Inv\n",
        args: &[],
        exit: 75,
        has: &[why],
    }
    .assert_everywhere();
}

fn holds(inv: &str) {
    Answer {
        body: &invariant(r"\in 0..1", inv),
        cfg: "INVARIANT Inv\n",
        args: &[],
        exit: 0,
        has: &["2 distinct states found"],
    }
    .assert_everywhere();
}

case_tests! {
    /// TLC cannot compare an infinite set to one it holds in another form, whichever side
    /// either is on, but tells two sets of sequences apart by their elements
    infinite_sets, fails;
    a_listed_set_and_nat => ("{x} # Nat", "Nat"),
    nat_and_an_interval => ("Nat # 0..x", "Nat"),
    a_record_and_nat => ("[a |-> 1] # Nat", "Nat"),
    a_powerset_and_nat => ("(SUBSET {x}) # Nat", "Nat"),
    a_function_set => ("Nat # [{x} -> {1}]", "Nat"),
    a_member_of_a_set_of_them => (r"{x} \in {Nat, {5}}", "Nat"),
}

/// TLC compares what the two sequence sets range over
#[test]
fn sets_of_sequences_compare_by_their_elements() {
    holds("Seq({x}) # Seq({2})");
}

case_tests! {
    /// A function TLC built on an interval takes only an integer key, a tuple alike
    except_keys_of_another_kind, fails;
    a_function_on_an_interval => (
        r#"[[i \in 0..x |-> i] EXCEPT !["a"] = 3] = [i \in 0..x |-> i]"#,
        "\"a\"",
    ),
    a_tuple => (
        r#"[<<1, 2>> EXCEPT !["a"] = 3] = <<1, 2>>"#,
        "Attempted to access tuple at a non integral index: \"a\"",
    ),
    a_record => (
        "[[a |-> x] EXCEPT ![1] = 3] = [a |-> x]",
        "Attempted to access record by a non-string argument: 1",
    ),
}

/// A key of the domain's kind outside it leaves the function unchanged, as does any key of a
/// function on a listed set
#[test]
fn except_outside_the_domain_changes_nothing() {
    holds(
        r#"/\ [[i \in 0..x |-> i] EXCEPT ![7] = 3] = [i \in 0..x |-> i]
           /\ [[i \in {"a"} |-> x] EXCEPT !["b"] = 3] = [i \in {"a"} |-> x]"#,
    );
}

/// Whether an error stops TLC's second pass at the first initial state or TLC goes past it and
/// counts them all depends on whether the value that raised it holds a source. A function on an
/// interval holds none, nor does `Seq(S)`, but the set written as its `S` does
#[test]
fn an_error_on_an_initial_state_counts_by_what_raised_it() {
    let refusal = "Attempted to apply function with integer domain to the non-integer argument";
    // an error that stops the first pass is followed by the call stack, with no state between
    let of_seq = "is an element of Seq(Nat).\nError: The error occurred when";
    let of_nat = "is an element of Nat.\nError: The error occurred when";
    for (inv, why, state, counted) in [
        (
            "[[k \\in 0..1 |-> x] EXCEPT ![A] = 2] /= <<>>",
            refusal,
            "x = 0",
            1,
        ),
        (
            r#"[[k \in 0..1 |-> x] EXCEPT !["a"] = 2] /= <<>>"#,
            refusal,
            "x = 0",
            1,
        ),
        (
            "[[k \\in 1..2 |-> x] EXCEPT ![A] = 2] /= <<>>",
            refusal,
            "x = 0",
            1,
        ),
        (
            "[[k \\in 0..1 |-> x] EXCEPT ![0] = 5, ![A] = 2] /= <<>>",
            refusal,
            "x = 0",
            1,
        ),
        (
            "[[k \\in 0..1 |-> [j \\in 0..1 |-> x]] EXCEPT ![0][A] = 2] /= <<>>",
            refusal,
            "x = 0",
            1,
        ),
        (r"x \notin Seq(Nat)", of_seq, "", 1),
        (r"{x} \notin Seq(Nat)", of_seq, "", 1),
        (r#"<<x, "a">> \notin Seq(Nat)"#, of_nat, "", 1),
        (r#"<<x>> \notin Seq({"a"})"#, "Attempted to", "x = 0", 2),
        (
            r#"<<"a", x>> \notin Seq({"a"})"#,
            "Attempted to",
            "x = 0",
            2,
        ),
        (r"<<x>> \notin Seq(SUBSET {1})", "Attempted to", "x = 0", 2),
    ] {
        let body = invariant(r"\in 0..1", inv);
        Answer {
            body: &format!("CONSTANT A\n{body}"),
            cfg: "INVARIANT Inv\nCONSTANT A = A\n",
            args: &[],
            exit: 75,
            has: &[why, state, &format!("{counted} states generated")],
        }
        .assert_everywhere();
    }
}

/// The body of a function TLC lists fails where it is, whether the set it is on is written
/// there, named, given by the cfg or filtered from one of these. On a set TLC holds unlisted it
/// computes no entry and the invariant holds
#[test]
fn a_function_on_a_named_set_reports_its_body() {
    let body = |set: &str| {
        format!(
            "CONSTANT C\nVARIABLE x\nS == {{1, 2}}\nInit == x = 0\nNext == UNCHANGED x\n\
             Inv == {{[i \\in {set} |-> i \\div x]}} # {{}}"
        )
    };
    let cfg = "INVARIANT Inv\nCONSTANT C = {1, 2}\n";
    for set in ["S", "C", r"{i \in S : i > x}", r"S \cup C", r"S \ {1}"] {
        Answer {
            body: &body(set),
            cfg,
            args: &[],
            exit: 75,
            has: &[r"The second argument of \div is 0."],
        }
        .assert_everywhere();
    }
    let lazy = body("SUBSET S");
    let dir = module(&lazy, cfg);
    for backend in crate::gen_error_class::EVERY_BACKEND {
        let (code, v) = check(
            &dir.path().join("M.tla"),
            &dir.path().join("M.cfg"),
            backend,
            &[],
        );
        if crate::gen_error_class::forced(backend) {
            crate::evaluation_order::assert_declined(
                backend,
                code,
                &v,
                crate::evaluation_order::Decline::Generation("a function entry that fails"),
            );
        } else {
            crate::gen_error_class::Answer::new(0, (1, 2, 1)).assert(backend, code, &v);
            Answer {
                body: &lazy,
                cfg,
                args: &[],
                exit: 0,
                has: &[
                    "2 states generated, 1 distinct states found",
                    "depth of the complete state graph search is 1",
                ],
            }
            .assert_on(backend);
        }
    }
}

const PREDICATES: &str = r"VARIABLE x
Init == x \in 1..2
Next == UNCHANGED x
Num == 5
Q == x + 1
Two == x > 0 /\ x
Ref == Q
RefConj == x > 0 /\ Q
Wrap == LET y == x IN y
Mixed == x /\ <>(x > 0)
P(a) == a + x
App == P(1)
If == IF x > 0 THEN x ELSE TRUE";

/// One of [`PREDICATES`] as a PROPERTY
#[derive(Clone, Copy)]
enum Property<'a> {
    /// Checked on the initial states alone
    Predicate(&'a str),
    /// With a temporal part, whose events a compiled search lacks for `warpspec tlc`'s messages
    Temporal(&'a str),
}

fn no_boolean((property, at): (Property<'_>, &str)) {
    let (Property::Predicate(name) | Property::Temporal(name)) = property;
    let why = format!("TLC expected a boolean value, but did not find one. {at}");
    let answer = Answer {
        body: PREDICATES,
        cfg: &format!("PROPERTY {name}\n"),
        args: &[],
        exit: 75,
        has: &[&why],
    };
    match property {
        Property::Predicate(_) => answer.assert_everywhere(),
        Property::Temporal(_) => {
            for backend in ["interp", AUTO_COLD] {
                answer.assert_on(backend);
            }
            for backend in crate::harness::active_backends(&["jit", "rustc"]) {
                let dir = module(answer.body, answer.cfg);
                let at = |file: &str| dir.path().join(file);
                let (code, v) = check(&at("M.tla"), &at("M.cfg"), backend, &[]);
                assert_eq!(code, Some(answer.exit), "{name} on {backend}: {v}");
                assert_eq!(v["error"]["message"], why, "{name} on {backend}: {v}");
                let (code, text) = tlc(dir.path(), backend, &["-deadlock", "M"]);
                Decline::Transcript.assert_tlc(&format!("{name} on {backend}"), code, &text);
                assert!(!text.contains(&why), "{name} on {backend}: {text}");
            }
        }
    }
}

case_tests! {
    /// TLC evaluates each conjunct of a PROPERTY that is a state predicate on the initial
    /// states, and names the conjunct that is no Boolean
    properties_that_are_no_boolean, no_boolean;
    a_sum => (Property::Predicate("Q"), "line 7, col 6 to line 7, col 10 of module M"),
    a_conjunct => (Property::Predicate("Two"), "line 8, col 17 to line 8, col 17 of module M"),
    a_definition => (Property::Predicate("Ref"), "line 7, col 6 to line 7, col 10 of module M"),
    a_conjunct_naming_one => (Property::Predicate("RefConj"), "line 7, col 6 to line 7, col 10 of module M"),
    a_let => (Property::Predicate("Wrap"), "line 11, col 18 to line 11, col 18 of module M"),
    beside_a_temporal_one => (Property::Temporal("Mixed"), "line 12, col 10 to line 12, col 10 of module M"),
    an_application => (Property::Predicate("App"), "line 13, col 9 to line 13, col 13 of module M"),
    an_if => (Property::Predicate("If"), "line 15, col 7 to line 15, col 31 of module M"),
}

const DFID: &str = r#"VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
FirstLast == IF x \in {0, 2} THEN (<<>>)[x] = 0 ELSE TRUE
Middle == IF x = 1 THEN (<<>>)[x] = 0 ELSE PrintT(<<"ok", x>>)"#;

/// TLC reports an initial check's error under `-dfid`, then generates the initial states again
/// and skips those it kept. It fails where the last of them does, which it had not kept, and
/// where another does it goes on to exit 0 past the error it printed, which warpspec refuses
#[test]
fn dfid_passes_over_init_twice() {
    let answer = |inv: &'static str| Answer {
        body: DFID,
        cfg: inv,
        args: &["-dfid", "3"],
        exit: 75,
        has: &["Attempted to access index 0 of tuple"],
    };
    answer("INVARIANT FirstLast\n").assert_on("interp");
    answer("INVARIANT FirstLast\n").assert_on(AUTO_COLD);

    let dir = module(DFID, "INVARIANT Middle\n");
    let path = |name: &str| dir.path().join(name);
    let extra = ["--dfid".to_owned(), "3".to_owned()];
    for backend in ["interp", AUTO_COLD] {
        let (code, v) = check(&path("M.tla"), &path("M.cfg"), backend, &extra);
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        assert!(v["stats"].is_null(), "{backend}: {v}");
        let why = v["error"]["message"].as_str().unwrap_or_default();
        assert!(why.contains("TLC's second pass skips"), "{backend}: {v}");
    }
}

const WALK: &str = r#"VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Boom == x < 2 /\ x' = (IF x = 1 THEN 1 \div 0 ELSE x + 1)
Small == x < 2
Bad == x < 2 \/ x = <<>>
Not0 == x # 0
Bad0 == x = <<>>
Al == [y |-> x, p |-> PrintT(<<"alias", x>>)]
P == PrintT(ToTrace(CounterExample))"#;

fn simulated((cfg, exit, has): (&str, i32, &[&str])) {
    let dir = module(WALK, cfg);
    if cfg.contains("NEXT Boom") {
        std::fs::write(dir.path().join("M.cfg"), cfg).expect("write the config");
    }
    for backend in ["interp", AUTO_COLD] {
        let args = ["-simulate", "num=1", "-depth", "10", "-deadlock", "M"];
        let (code, text) = tlc(dir.path(), backend, &args);
        assert_eq!(code, Some(exit), "{backend}: {text}");
        let printed: Vec<_> = text.lines().filter(|l| l.starts_with("<<")).collect();
        assert_eq!(printed, has, "{backend}: {text}");
    }
}

case_tests! {
    /// TLC's simulator evaluates the POSTCONDITION after a behavior it reported, on that
    /// behavior's states, whether a check or an evaluation error ended it, and not after an
    /// error on an initial state
    simulated_postconditions, simulated;
    a_violated_invariant => (
        "INVARIANT Small\nPOSTCONDITION P\n",
        12,
        &["<<[x |-> 0], [x |-> 1], [x |-> 2]>>"],
    ),
    an_invariant_that_fails => (
        "INVARIANT Bad\nPOSTCONDITION P\n",
        76,
        &["<<[x |-> 0], [x |-> 1], [x |-> 2]>>"],
    ),
    a_step_that_fails => (
        "INIT Init\nNEXT Boom\nPOSTCONDITION P\n",
        255,
        &["<<[x |-> 0], [x |-> 1]>>"],
    ),
    a_violated_initial_state => (
        "INVARIANT Not0\nPOSTCONDITION P\n",
        12,
        &["<<[x |-> 0]>>"],
    ),
    an_alias_leaves_its_states => (
        "INVARIANT Not0\nALIAS Al\nPOSTCONDITION P\n",
        12,
        &["<<\"alias\", 0>>", "<<[x |-> 0]>>"],
    ),
    an_initial_state_that_fails => (
        "INVARIANT Bad0\nPOSTCONDITION P\n",
        255,
        &[],
    ),
}

/// TLC computes a definition a constant is replaced by once for the replacement and once for
/// itself, in the module's order, so each writes its line again
#[test]
fn a_replacement_that_writes_a_file_writes_twice() {
    let body = r#"CONSTANT C
VARIABLE x
A == CSVWrite("%s", <<1>>, "F.csv")
B == CSVWrite("%s", <<2>>, "F.csv")
ASSUME C
Init == x = 0
Next == x' = x"#;
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let dir = module(body, "CONSTANT C <- B\n");
        let (code, text) = tlc(dir.path(), backend, &["M"]);
        assert_eq!(code, Some(0), "{backend}: {text}");
        assert!(text.contains("2 states generated, 1 distinct"), "{text}");
        let file = dir.path().join("F.csv");
        let lines = std::fs::read_to_string(arg(&file)).expect("TLC writes F.csv");
        assert_eq!(lines, "2\n1\n2\n", "{backend}: {text}");
    }
}
