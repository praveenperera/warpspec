//! `SYMMETRY` groups of more than 40,320 permutations, which every engine takes one independent
//! factor at a time where no value of a state relates model values of two factors, and groups
//! that look like a product and are none
//!
//! Every count and trace is TLC's with one worker. TLC lists the whole group, so it answers the
//! models WarpSpec stops on too

use std::path::Path;

use serde_json::{Value, json};

use crate::harness::{AUTO_COLD, counts, json as report, run};
use crate::support::{arg, check, write_spec};

const ENGINES: [&str; 4] = [AUTO_COLD, "jit", "rustc", "interp"];

struct Model {
    name: &'static str,
    /// The sizes of `S1`, `S2` and so on, sets of model values `a1`, `a2`, `b1` and so on
    sets: &'static [usize],
    /// The module after the definitions of those sets and of `S`, their union
    body: &'static str,
    /// The checks of the cfg beside `INIT`, `NEXT` and `SYMMETRY Perms`
    checks: &'static str,
}

/// The subsets of `S`, grown a member at a time
const SUBSETS: &str = r"VARIABLE s
Init == s = {}
Next == \E v \in S \ s : s' = s \cup {v}
";

impl Model {
    fn write(&self, dir: &Path) -> (std::path::PathBuf, std::path::PathBuf) {
        let Self { name, body, .. } = self;
        let sets: Vec<Vec<String>> = (self.sets.iter().zip('a'..))
            .map(|(&n, letter)| (1..=n).map(|k| format!("{letter}{k}")).collect())
            .collect();
        let constants = sets.concat();
        let defined: String = (sets.iter().zip(1..))
            .map(|(set, n)| format!("S{n} == {{{}}}\n", set.join(", ")))
            .collect();
        let union: Vec<_> = (1..=sets.len()).map(|n| format!("S{n}")).collect();
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences, FiniteSets, TLC\n\
             CONSTANTS {}\n{defined}S == {}\n{body}\n====\n",
            constants.join(", "),
            union.join(r" \cup "),
        );
        let assigned: Vec<_> = constants.iter().map(|c| format!("{c} = {c}")).collect();
        let cfg = format!(
            "CONSTANTS {}\nINIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n{}\n",
            assigned.join("\n"),
            self.checks
        );
        write_spec(dir, name, &tla, &cfg)
    }

    /// The report of every engine, in every storage mode it has unless `exact_only`
    fn reports(&self, exact_only: bool) -> Vec<(String, Option<i32>, Value)> {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, cfg) = self.write(dir.path());
        let spill = dir.path().join("spill");
        let modes: [(&str, &[&str]); 3] = [
            ("exact", &[]),
            ("compact", &["--compact", "1024"]),
            (
                "spill",
                &[
                    "--compact",
                    "64",
                    "--spill",
                    arg(&spill),
                    "--spill-ram",
                    "0",
                ],
            ),
        ];
        let mut out = Vec::new();
        for engine in crate::harness::active_backends(&ENGINES) {
            for (mode, flags) in modes {
                if mode != "exact" && (exact_only || engine == "interp") {
                    continue;
                }
                let _ = std::fs::remove_dir_all(&spill);
                let flags: Vec<String> = flags.iter().map(|f| f.to_string()).collect();
                let (code, v) = check(&spec, &cfg, engine, &flags);
                out.push((format!("{} {engine} {mode}", self.name), code, v));
            }
        }
        out
    }

    /// Asserts that no error is found, with these distinct and generated states and depth
    fn passes(&self, want: (u64, u64, u64)) {
        self.passes_in(false, want);
    }

    fn passes_in(&self, exact_only: bool, want: (u64, u64, u64)) {
        for (at, code, v) in self.reports(exact_only) {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(&v), want, "{at}: {v}");
        }
    }

    /// Asserts that the invariant `Inv` is violated after these counts by this trace
    fn violates(&self, want: (u64, u64, u64), trace: &[Value]) {
        for (at, code, v) in self.reports(false) {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(counts(&v), want, "{at}: {v}");
            let states = v["trace"].as_array().expect("a trace");
            let got: Vec<&Value> = states.iter().map(|s| &s["vars"]).collect();
            assert_eq!(got, trace.iter().collect::<Vec<_>>(), "{at}: {v}");
        }
    }

    /// Asserts that every engine stops, names the group's order and gives no part of an answer
    fn stops_with_order(&self, order: &str) {
        for (at, code, v) in self.reports(true) {
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or_default();
            let named = format!("a SYMMETRY whose group has {order} permutations");
            assert!(message.contains(&named), "{at}: {v}");
            for part in [
                "stats",
                "violation",
                "trace",
                "lasso_trace",
                "compiled_bfs",
                "stopped_bfs",
            ] {
                assert!(v[part].is_null(), "{at}: {part} in {v}");
            }
            assert_eq!(v["prints"], json!([]), "{at}: {v}");
        }
    }
}

/// `SUBSETS` under every permutation of each set
macro_rules! products {
    ($($name:ident: $module:literal, $sets:expr, $perms:literal => $want:expr;)+) => {$(
        #[test]
        fn $name() {
            let body = [SUBSETS, "Perms == ", $perms].concat();
            Model { name: $module, sets: &$sets, body: body.leak(), checks: "" }.passes($want);
        }
    )+};
}

products! {
    sets_of_5_5_and_3: "Sets553", [5, 5, 3],
        r"Permutations(S1) \cup Permutations(S2) \cup Permutations(S3)" => (144, 937, 14);
    sets_of_4_4_4_and_3: "Sets4443", [4, 4, 4, 3],
        r"Permutations(S1) \cup Permutations(S2) \cup Permutations(S3) \cup Permutations(S4)"
        => (500, 3751, 16);
    sets_of_6_and_5: "Sets65", [6, 5],
        r"Permutations(S1) \cup Permutations(S2)" => (42, 232, 12);
    // one factor as large as any may be
    sets_of_8_and_3: "Sets83", [8, 3],
        r"Permutations(S1) \cup Permutations(S2)" => (36, 199, 12);
}

/// Two variables that a sort cannot order, each of which holds values of both factors, and one
/// that pairs a model value of each
#[test]
fn a_state_that_members_are_walked_over() {
    let model = Model {
        name: "Walked",
        sets: &[6, 5],
        body: r"VARIABLES q, p, f
Init == q = <<>> /\ p \in S1 \X S2 /\ f = [x \in S1 |-> x]
Next == /\ Len(q) < 2
        /\ \E v \in S : q' = Append(q, v)
        /\ \E v \in S1 : p' = <<v, p[2]>> /\ f' = [f EXCEPT ![p[1]] = v]
Perms == Permutations(S1) \cup Permutations(S2)",
        checks: "",
    };
    model.passes((120, 690, 3));
}

/// TLC evaluates a VIEW on the least image of a state
#[test]
fn a_view_of_a_large_group() {
    let model = Model {
        name: "Viewed",
        sets: &[5, 5, 3],
        body: r"VARIABLES s, n
Init == s = {} /\ n = 0
Next == /\ Cardinality(s) < 4
        /\ \E v \in S \ s : s' = s \cup {v}
        /\ n' \in {n, 1 - n}
View == <<s, 0>>
Perms == Permutations(S1) \cup Permutations(S2) \cup Permutations(S3)",
        checks: "VIEW View",
    };
    // a compact run refuses every VIEW
    model.passes_in(true, (34, 431, 5));
}

/// A set of pairs relates the two sets, so taking them one after another would split an orbit
#[test]
fn a_relation_between_two_factors() {
    let body = r"VARIABLE r
Init == r = {}
Next == Cardinality(r) < 3 /\ \E p \in (S1 \X S2) \ r : r' = r \cup {p}
Perms == Permutations(S1) \cup Permutations(S2)";
    let model = |name, sets| Model {
        name,
        sets,
        body,
        checks: "",
    };
    model("Related", &[2, 3]).passes((8, 24, 4));
    model("RelatedLarge", &[6, 5]).stops_with_order("86400");
}

/// A function from one set to the other relates them as the set of its pairs does
#[test]
fn a_function_from_one_factor_to_another() {
    let body = r"VARIABLE f
Init == f = [x \in S1 |-> b1]
Next == \E x \in S1, y \in S2 : f' = [f EXCEPT ![x] = y]
Perms == Permutations(S1) \cup Permutations(S2)";
    let model = |name, sets| Model {
        name,
        sets,
        body,
        checks: "",
    };
    model("Mapped", &[3, 3]).passes((3, 28, 3));
    model("MappedLarge", &[6, 5]).stops_with_order("86400");
}

/// Every pair and every entry is of one set, which the types of `s` and `f` do not say: a pair of
/// theirs may hold any two members of `S`. What counts is the state, whichever engine has it
#[test]
fn a_state_that_keeps_the_factors_apart_in_types_that_do_not() {
    let model = Model {
        name: "OwnPairs",
        sets: &[5, 5, 3],
        body: r"VARIABLES s, f
Init == s = {} /\ f = [x \in S |-> {}]
Next == \E T \in {S1, S2, S3} : \E x, y \in T :
    \/ Cardinality(s) < 2 /\ s' = s \cup {{x, y}} /\ UNCHANGED f
    \/ /\ Cardinality(s) = 1 /\ \A z \in S : f[z] = {}
       /\ f' = [f EXCEPT ![x] = {y}] /\ UNCHANGED s
Perms == Permutations(S1) \cup Permutations(S2) \cup Permutations(S3)",
        checks: "",
    };
    model.passes((409, 4072, 4));
}

/// More independent sets than a word has bits. TLC cannot list 2^70 permutations; its counts are
/// those of the four sets the states use
#[test]
fn a_state_that_keeps_seventy_factors_apart() {
    let pairs: Vec<_> = (1..=70)
        .map(|i| format!("{{a{}, a{}}}", 2 * i - 1, 2 * i))
        .collect();
    let perms: Vec<_> = (pairs.iter())
        .map(|p| format!("Permutations({p})"))
        .collect();
    let model = Model {
        name: "OwnMany",
        sets: &[140],
        body: format!(
            r"VARIABLE s
Init == s = {{}}
Next == Cardinality(s) < 2 /\ \E T \in {{{}}} : \E x, y \in T : s' = s \cup {{{{x, y}}}}
Perms == {}",
            pairs[..4].join(", "),
            perms.join(r" \cup ")
        )
        .leak(),
        checks: "",
    };
    model.passes((41, 145, 3));
}

/// The first two steps keep the factors apart and the third relates them, so a search has kept
/// states by the time it stops, and reports none of them
#[test]
fn a_state_that_relates_two_factors_later() {
    let model = Model {
        name: "RelatedLater",
        sets: &[5, 5, 3],
        body: r"VARIABLES s, n
Init == s = {} /\ n = 0
Next == /\ n < 3 /\ n' = n + 1
        /\ \E x \in S1, y \in S2 : s' = s \cup {IF n < 2 THEN <<x, x>> ELSE <<x, y>>}
Perms == Permutations(S1) \cup Permutations(S2) \cup Permutations(S3)",
        checks: "",
    };
    model.stops_with_order("86400");

    // a simulation keeps no state, so only the compiled code it shares with the search stops
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = model.write(dir.path());
    let flags = ["--simulate", "--num-traces", "20", "--seed", "1"].map(String::from);
    for engine in [AUTO_COLD, "interp"] {
        let (code, v) = check(&spec, &cfg, engine, &flags);
        assert_eq!(code, Some(0), "{engine}: {v}");
        assert_eq!(v["result"], "ok", "{engine}: {v}");
    }
    for engine in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check(&spec, &cfg, engine, &flags);
        assert_eq!(code, Some(1), "{engine}: {v}");
        assert_eq!(v["result"], "stopped", "{engine}: {v}");
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(message.contains("has 86400 permutations"), "{engine}: {v}");
    }
}

/// Sets that share a model value generate every permutation of their union
#[test]
fn overlapping_sets_are_one_factor() {
    let model = |name, sets, perms: &str| Model {
        name,
        sets,
        body: [SUBSETS, "Perms == ", perms].concat().leak(),
        checks: "",
    };
    model(
        "Overlap",
        &[3, 2],
        r"Permutations(S1) \cup Permutations({a3, b1, b2})",
    )
    .passes((6, 16, 6));
    model(
        "OverlapLarge",
        &[5, 4],
        r"Permutations(S1) \cup Permutations(S2 \cup {a5})",
    )
    .stops_with_order("362880");
}

/// One permutation that moves two sets at once leaves `{a1, b1}` and `{a1, b2}` apart, which
/// the product of the two sets' own permutations would merge
#[test]
fn a_permutation_that_moves_two_sets_at_once() {
    let model = Model {
        name: "Together",
        sets: &[2, 2, 4, 4, 4, 3],
        body: r"VARIABLE s
Init == s = {}
Next == Cardinality(s) < 3 /\ \E v \in S \ s : s' = s \cup {v}
Both == (a1 :> a2) @@ (a2 :> a1) @@ (b1 :> b2) @@ (b2 :> b1)
Perms == {Both} \cup Permutations(S3) \cup Permutations(S4) \cup Permutations(S5)
    \cup Permutations(S6)",
        checks: "",
    };
    model.passes((87, 502, 4));
    let model = Model {
        name: "TogetherLarge",
        sets: &[5, 5],
        body: [
            SUBSETS,
            r"Link == (a1 :> b1) @@ (b1 :> a1)
Perms == Permutations(S1) \cup Permutations(S2) \cup {Link}",
        ]
        .concat()
        .leak(),
        checks: "",
    };
    model.stops_with_order("3628800");
}

/// An invariant is checked on the state of an orbit met first, so one that tells the states of
/// an orbit apart holds or fails as it does there
#[test]
fn an_asymmetric_invariant() {
    let body = r"VARIABLE s
Init == s = {}
Next == Cardinality(s) < 2 /\ \E v \in S \ s : s' = s \cup {v}
Perms == Permutations(S1) \cup Permutations(S2)
Inv == /\ Cardinality(s \cap S1) = 1 => a1 \in s
       /\ Cardinality(s \cap S2) = 1 => b1 \in s";
    let holds = Model {
        name: "AsymmetricHolds",
        sets: &[6, 5],
        body,
        checks: "INVARIANT Inv",
    };
    holds.passes((6, 32, 3));

    // a full or nearly full table must not take an orbit it lost for a new one that fails
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = holds.write(dir.path());
    let spill = dir.path().join("spill");
    let stored: [&[&str]; 3] = [
        &[],
        &["--compact", "64"],
        &[
            "--compact",
            "64",
            "--spill",
            arg(&spill),
            "--spill-ram",
            "0",
        ],
    ];
    for engine in crate::harness::active_backends(&["jit", "rustc"]) {
        for storage in stored {
            let _ = std::fs::remove_dir_all(&spill);
            let mut args = vec!["check", arg(&spec), arg(&cfg), "--cpu", "--json"];
            args.extend(["--cpu-backend", engine, "--slots", "4"]);
            args.extend(storage);
            let out = run(&args);
            let v = report(&out);
            let at = format!("{engine} {storage:?}");
            match out.status.code() {
                Some(0) => assert_eq!(counts(&v), (6, 32, 3), "{at}: {v}"),
                code => {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
                }
            }
        }
    }

    let fails = Model {
        name: "AsymmetricFails",
        sets: &[6, 5],
        body: [
            SUBSETS,
            r"Perms == Permutations(S1) \cup Permutations(S2)
Inv == ~({a1, a2} \subseteq s /\ b1 \in s)",
        ]
        .concat()
        .leak(),
        checks: "INVARIANT Inv",
    };
    fails.violates(
        (8, 37, 4),
        &[
            json!({"s": []}),
            json!({"s": ["a1"]}),
            json!({"s": ["a1", "a2"]}),
            json!({"s": ["a1", "a2", "b1"]}),
        ],
    );
}

/// The trace goes through the states met first, not through the least images: each action adds
/// the last member of a set
#[test]
fn a_violation_keeps_the_states_met_first() {
    let model = Model {
        name: "Violated",
        sets: &[5, 5, 3],
        body: r"VARIABLES s, last
Init == s = {} /\ last = a1
Next == \E v \in S \ s :
    /\ v \in {a5, a4, b5, c3, c2}
    /\ s' = s \cup {v}
    /\ last' = v
Perms == Permutations(S1) \cup Permutations(S2) \cup Permutations(S3)
Inv == ~(Cardinality(s) = 3 /\ last \in S3)",
        checks: "INVARIANT Inv",
    };
    model.violates(
        (14, 20, 4),
        &[
            json!({"last": "a1", "s": []}),
            json!({"last": "a4", "s": ["a4"]}),
            json!({"last": "a5", "s": ["a4", "a5"]}),
            json!({"last": "c2", "s": ["a4", "a5", "c2"]}),
        ],
    );
}

/// 64 swapped pairs make 2^64 permutations, more than a 64-bit number holds
#[test]
fn an_order_past_64_bits() {
    const PAIRS: usize = 64;
    let pairs: Vec<_> = (1..=PAIRS)
        .map(|i| format!("a{i}, a{}", i + PAIRS))
        .collect();
    let perms: Vec<_> = pairs
        .iter()
        .map(|p| format!("Permutations({{{p}}})"))
        .collect();
    let perms = format!("Perms == {}", perms.join(r" \cup "));
    let model = |name, body: &str| Model {
        name,
        sets: &[2 * PAIRS],
        body: [body, &perms].concat().leak(),
        checks: "",
    };
    model(
        "Pairs",
        r"VARIABLE s
Init == s = {}
Next == s = {} /\ \E v \in S : s' = {v}
",
    )
    .passes((65, 129, 2));
    model(
        "PairsRelated",
        r"VARIABLE r
Init == r = {}
Next == r = {} /\ \E p \in {a1, a65} \X {a2, a66} : r' = {p}
",
    )
    .stops_with_order("18446744073709551616");
}

/// A set whose permutations are too many to list is refused with the group's order, by itself,
/// beside another set and through a definition of its own
#[test]
fn a_set_too_large_to_list() {
    let model = |name, sets, perms: &str| Model {
        name,
        sets,
        body: [SUBSETS, perms].concat().leak(),
        checks: "",
    };
    model("Nine", &[9], "Perms == Permutations(S)").stops_with_order("362880");
    model("Twelve", &[12], "Perms == Permutations(S)").stops_with_order("479001600");
    model(
        "ThirtyAndThree",
        &[30, 3],
        "Large == Permutations(S1)\nPerms == Large \\cup Permutations(S2)",
    )
    .stops_with_order("1591517158873146351817850880000000");

    // written in a way that leaves the set to its own evaluation, which counts its permutations
    for perms in [
        "Every(of) == Permutations(of)\nPerms == Every(S)",
        "Perms == UNION {Permutations(S)}",
    ] {
        for (at, code, v) in model("TwelveHidden", &[12], perms).reports(true) {
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(message.contains("479001600"), "{at}: {v}");
        }
    }
}
