//! TLC's simulator checks the PROPERTIES of each random walk: the initial predicates and the
//! `[][A]_v` conjuncts as it walks, and the temporal ones on the finished behavior, one
//! solution after another (`LiveCheck1.checkTrace`). A compiled walk once refused every one of
//! them, and the interpreter read each atom at one level and on every state, so an atom TLC
//! never reads could end the run. A raised atom
//! ends the run as the whole behavior, and the POSTCONDITION still runs

use crate::harness::AUTO_COLD;
use crate::support::{BACKENDS, check, tlc, write_spec};

struct Case {
    name: &'static str,
    next: &'static str,
    defs: &'static str,
    properties: &'static str,
    exit: i32,
    /// Lines TLC prints
    says: &'static [&'static str],
    /// States of the behavior TLC prints, its closing step not among them
    states: usize,
    generated: u64,
}

const CYCLE: &str = "x' = (x + 1) % 4";
const FINITE: &str = "x < 3 /\\ x' = x + 1";
const RAISED: &str = "TLC threw an unexpected exception.";
const BEHAVIOR: &str = "The behavior up to this point is:";
const DIV: &str = ": The second argument of \\div is 0.";
const VIOLATED: &str = "Temporal property P was violated.";
const BOTH: &str = "Temporal properties P and Q were violated.";
const STUTTERING: &str = "Stuttering";

crate::support::case_tests! {
    /// The answers of TLC 2026.12.05 under `-simulate num=50 -depth 12`
    walks, run;
    // The atom of an error TLC meets on the behavior ends the run, which shows all of it
    state_atom_raises => Case {
        name: "AtomDiv", next: CYCLE, defs: "P == []<>(1 \\div (x - 2) = 5)", properties: "P",
        exit: 255, says: &[RAISED, DIV, BEHAVIOR], states: 13, generated: 13,
    },
    // A false Assert too, where the breadth-first search exits 14
    state_atom_asserts => Case {
        name: "AtomAssert", next: CYCLE, defs: "P == []<>(Assert(x # 2, \"boom\"))", properties: "P",
        exit: 255, says: &[RAISED, "\"boom\"", BEHAVIOR], states: 13, generated: 13,
    },
    step_atom_raises => Case {
        name: "StepAtom", next: CYCLE, defs: "P == []<><<1 \\div (x - 2) = 5>>_x", properties: "P",
        exit: 255, says: &[RAISED, DIV, BEHAVIOR], states: 13, generated: 13,
    },
    first_state_raises => Case {
        name: "FirstOnly", next: FINITE, defs: "P == <>(1 \\div x = 5)", properties: "P",
        exit: 255, says: &[RAISED, DIV, BEHAVIOR], states: 4, generated: 4,
    },
    last_state_raises => Case {
        name: "LastOnly", next: FINITE, defs: "P == []<>(1 \\div (x - 3) = 5)", properties: "P",
        exit: 255, says: &[RAISED, DIV, BEHAVIOR], states: 4, generated: 4,
    },
    // No behavior satisfies the antecedent, so TLC never divides
    unreached_atom_is_not_read => Case {
        name: "AtomDivNotAsked", next: CYCLE, defs: "P == (x = 1) => <>(1 \\div (x - 2) = 5)", properties: "P",
        exit: 0, says: &[], states: 0, generated: 601,
    },
    // The first conjunct is violated before the second one's atom raises
    earlier_solution_is_reported => Case {
        name: "AtomDivAfterBad", next: "x' = IF x < 3 THEN x + 1 ELSE x",
        defs: "P == <>(x = 9) /\\ [](x = 7 => <>(1 \\div (x - 2) = 5))", properties: "P",
        exit: 13, says: &[VIOLATED, STUTTERING], states: 4, generated: 13,
    },
    earlier_property_is_reported => Case {
        name: "TwoOneRaises", next: CYCLE, defs: "P == <>(x = 9)\nQ == []<>(1 \\div (x - 2) = 5)", properties: "P Q",
        exit: 13, says: &[BOTH, STUTTERING], states: 1, generated: 13,
    },
    several_properties => Case {
        name: "StutterEnd", next: FINITE, defs: "P == <>(x = 9)\nQ == []<>(x = 0)", properties: "P Q",
        exit: 13, says: &[BOTH, STUTTERING], states: 4, generated: 4,
    },
    // in the order the cfg lists them, whichever check found the cycle
    three_properties => Case {
        name: "LoopName", next: CYCLE, defs: "P == <>[](x = 1)\nQ == <>(x = 2)\nR == []<>(x = 9)", properties: "R Q P",
        exit: 13, says: &["Temporal properties R, Q, and P were violated.", STUTTERING], states: 1, generated: 13,
    },
    // both conjuncts of P fail, and TLC names it once
    repeated_property => Case {
        name: "Conj", next: FINITE, defs: "P == <>(x = 9) /\\ []<>(x = 0)\nQ == []<>(x = 7)", properties: "P Q",
        exit: 13, says: &[BOTH, STUTTERING], states: 4, generated: 4,
    },
    // the first behavior fails on its third step
    step_property => Case {
        name: "StepFalse", next: CYCLE, defs: "P == [][x' # 3]_x", properties: "P",
        exit: 13, says: &["Action property P is violated."], states: 4, generated: 4,
    },
}

fn spec(name: &str, next: &str, defs: &str, cfg: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == {next}\n{defs}\n====\n"
    );
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n");
    write_spec(dir.path(), name, &tla, &cfg);
    dir
}

fn walk(module: &str, cfg: &str, backend: &str) -> (Option<i32>, String) {
    let read = |file: String| std::fs::read_to_string(&file).expect(&file);
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = read(format!("specs/regress/{module}.tla"));
    write_spec(
        dir.path(),
        module,
        &tla,
        &read(format!("specs/regress/{cfg}.cfg")),
    );
    tlc(
        dir.path(),
        backend,
        &["-simulate", "num=100", "-depth", "30", module],
    )
}

/// A walk checks the cycles of the states it reached, whatever SYMMETRY says of them. TLC
/// 2026.12.27 agrees on all but `SymEdges`, where it drops the second of two steps between
/// the same symmetry classes and passes
#[test]
fn symmetry_hides_no_cycle_of_a_walk() {
    for (module, cfg, exit, says) in [
        (
            "SymEdges",
            "SymEdges",
            13,
            "Temporal property Prop was violated.",
        ),
        (
            "SymTwist",
            "SymTwist",
            13,
            "Temporal property Prop was violated.",
        ),
        (
            "SymReplay",
            "SymReplay",
            13,
            "Temporal property Prop was violated.",
        ),
        (
            "SymTableau",
            "SymTableau",
            13,
            "Temporal property Prop was violated.",
        ),
        (
            "SnapshotFold",
            "SnapshotFoldUnfair",
            13,
            "Temporal property Terminates was violated.",
        ),
        ("SymFairExit", "SymFairExit", 0, "Progress(100) at "),
        ("SnapshotFold", "SnapshotFold", 0, "Progress(100) at "),
    ] {
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let (code, text) = walk(module, cfg, b);
            assert_eq!(code, Some(exit), "{cfg} {b}: {text}");
            assert!(text.contains(says), "{cfg} {b}: {text}");
        }
    }
}

/// The step from `x = b` raises and the walk from `x = a` violates `Live`. TLC exits 13 on
/// whichever it draws first
#[test]
fn a_symmetric_walk_reports_the_failure_it_reaches() {
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, text) = walk("SymActError", "SymActError", b);
        assert_eq!(code, Some(13), "{b}: {text}");
        let raised = text.contains("Evaluating action property Safety failed.");
        let violated = text.contains("Temporal property Live was violated.");
        assert!(raised || violated, "{b}: {text}");
    }
}

/// A SPECIFICATION with no Next gives a walk no step to take, so it deadlocks on its first
/// state, or passes with `-deadlock`. The breadth-first search stops with exit 75 instead
#[test]
fn a_walk_without_a_next_state_action_ends_on_its_first_state() {
    for (module, cfg) in [
        ("SpecLevels", "SpecLevelsEnabled"),
        ("SpecParts", "SpecPartsInitOnly"),
        ("SpecParts", "SpecPartsInitOnlyStarts"),
    ] {
        for b in [AUTO_COLD, "interp"] {
            let (code, text) = walk(module, cfg, b);
            assert_eq!(code, Some(11), "{cfg} {b}: {text}");
            assert!(
                text.contains("Error: Deadlock reached."),
                "{cfg} {b}: {text}"
            );
            assert!(
                text.contains("The number of states generated: 1\n"),
                "{cfg} {b}: {text}"
            );
        }
    }
    let tla = "---- MODULE NoNext ----\nVARIABLE x\nSpec == x = 0\nLive == <>(x = 0)\nStep == [][x' = x]_x\n====\n";
    for (cfg, args, exit) in [
        (
            "",
            &["-simulate", "num=5", "-depth", "6", "-deadlock"][..],
            0,
        ),
        ("", &["-generate", "num=5", "-depth", "6"], 11),
        ("PROPERTY Live", &["-simulate", "num=5", "-depth", "6"], 151),
        ("PROPERTY Step", &["-simulate", "num=5", "-depth", "6"], 151),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        write_spec(
            dir.path(),
            "NoNext",
            tla,
            &format!("SPECIFICATION Spec\n{cfg}\n"),
        );
        for b in [AUTO_COLD, "interp"] {
            let (code, text) = tlc(dir.path(), b, &[args, &["NoNext"]].concat());
            assert_eq!(code, Some(exit), "{cfg} {args:?} {b}: {text}");
        }
    }
    for (cfg, exit) in [
        ("PROPERTY Live", 151),
        ("PROPERTY Step", 151),
        ("PROPERTY Spec", 75),
        ("", 75),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, config) = write_spec(
            dir.path(),
            "NoNext",
            tla,
            &format!("SPECIFICATION Spec\n{cfg}\n"),
        );
        for b in [AUTO_COLD, "interp"] {
            let (code, v) = check(&spec, &config, b, &["--skip-liveness".into()]);
            assert_eq!(code, Some(exit), "{cfg} {b}: {v}");
        }
    }
}

/// The breadth-first search names every property its lasso violates too, in the
/// cfg's order (TLC 2026.12.27: 4 states generated). A forced compiler cannot give TLC's
/// messages about temporal checks, so those engines are held to `check`'s report
#[test]
fn a_search_names_every_violated_property() {
    let defs = "P == <>(x = 9) /\\ []<>(x = 0)\nQ == []<>(x = 1)\nR == <>(x = 3)\nS == <>[](x = 1)\nV == <<x>>";
    for (cfg, violated, end) in [
        ("PROPERTIES P Q R S", ["P", "Q", "S"], 5),
        ("PROPERTIES S R P", ["S", "R", "P"], 4),
        ("PROPERTIES S R P\nVIEW V", ["S", "R", "P"], 4),
    ] {
        let dir = spec("SearchNames", FINITE, defs, cfg);
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let file = |ext: &str| dir.path().join(format!("SearchNames.{ext}"));
            let (code, report) = check(&file("tla"), &file("cfg"), b, &[]);
            assert_eq!(code, Some(13), "{cfg} {b}: {report}");
            assert_eq!(
                report["violation"]["properties"],
                serde_json::json!(violated),
                "{cfg} {b}"
            );
            assert_eq!(report["stats"]["generated"], 4, "{cfg} {b}");
        }
        for b in [AUTO_COLD, "interp"] {
            let (code, text) = tlc(dir.path(), b, &["SearchNames"]);
            let at = format!("{cfg} {b}: {text}");
            assert_eq!(code, Some(13), "{at}");
            let [first, second, third] = violated;
            let says = format!(
                "Error: Temporal properties {first}, {second}, and {third} were violated.\n"
            );
            assert!(text.contains(&says), "{at}");
            assert!(text.contains(&format!("State {end}: Stuttering")), "{at}");
            assert!(
                text.contains("4 states generated, 4 distinct states found"),
                "{at}"
            );
        }
    }
}

fn run(case: Case) {
    let Case {
        name,
        next,
        defs,
        properties,
        exit,
        says,
        states,
        generated,
    } = case;
    let dir = spec(name, next, defs, &format!("PROPERTIES {properties}"));
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, text) = tlc(
            dir.path(),
            b,
            &["-simulate", "num=50", "-depth", "12", name],
        );
        let at = format!("{name} {b}: {text}");
        assert_eq!(code, Some(exit), "{at}");
        for line in says {
            assert!(text.contains(line), "{line}: {at}");
        }
        let shown = text
            .lines()
            .filter(|l| l.starts_with("State ") && !l.ends_with(STUTTERING))
            .count();
        assert_eq!(shown, states, "{at}");
        assert!(
            text.contains(&format!("The number of states generated: {generated}\n")),
            "{at}"
        );
    }
}

/// A repeated run answers from its saved startup, with the report of the first
#[test]
fn a_repeated_walk_reports_its_temporal_checks() {
    let dir = spec(
        "Repeated",
        "x' = (x + 1) % 3",
        "P == []<>(x = 0) /\\ []<>(x = 1)\nFair == WF_x(x' = (x + 1) % 3)\nSpec == x = 0 /\\ [][Next]_x /\\ Fair",
        "",
    );
    let (tla, cfg) = (
        dir.path().join("Repeated.tla"),
        dir.path().join("Repeated.cfg"),
    );
    std::fs::write(
        &cfg,
        "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("cfg");
    let args = [
        "--simulate",
        "--num-traces",
        "5",
        "--depth",
        "9",
        "--seed",
        "3",
    ]
    .map(String::from);
    let walked = |backend: &str| {
        let (code, mut report) = check(&tla, &cfg, backend, &args);
        assert_eq!(code, Some(0), "{backend}: {report}");
        let walks = report["simulation"].as_object_mut().expect("simulation");
        walks.remove("seconds");
        walks.remove("states_per_s");
        report["simulation"].take()
    };
    let interpreted = walked("interp");
    assert!(
        interpreted["temporal_checks"].as_u64() > Some(0),
        "{interpreted}"
    );
    for run in ["jit", "jit", "auto"] {
        assert_eq!(walked(run), interpreted, "{run}");
    }
}

/// Initial states a constraint prunes still print, and set registers, before the first
/// behavior: TLC 2026.12.27 computes all of Init, then checks and constrains each state
#[test]
fn a_walk_has_the_effects_of_pruned_initial_states() {
    let defs = "Shown == x \\in 0..3 /\\ PrintT(<<\"n\", x>>)\nSet == x' = (x + 1) % 4 /\\ TLCSet(1, x)\nKeep == x < 3\nKeepShown == PrintT(<<\"c\", x>>) /\\ x < 3\nKeepSet == TLCSet(2, x) /\\ x < 3\nFine == x < 9\nSeen == PrintT(<<\"i\", x>>)\nLow == PrintT(<<\"i\", x>>) /\\ x < 3\nAny == x \\in 0..3";
    let next = "x' = (x + 1) % 4 /\\ PrintT(x)";
    let each = |name: &str| (0..4).map(|x| format!("<<\"{name}\", {x}>>")).collect();
    let (n, c, i): (Vec<String>, Vec<String>, Vec<String>) = (each("n"), each("c"), each("i"));
    let pairs: Vec<String> = i
        .iter()
        .zip(&c)
        .flat_map(|(i, c)| [i.clone(), c.clone()])
        .collect();
    for (init, next_name, constraint, invariant, exit, before) in [
        ("Any", "Next", "Keep", "Fine", 0, vec![]),
        ("Any", "Set", "Keep", "Fine", 0, vec![]),
        ("Any", "Set", "KeepShown", "Fine", 0, c.clone()),
        ("Any", "Set", "KeepShown", "Seen", 0, pairs),
        ("Shown", "Next", "Keep", "Seen", 0, [&n[..], &i].concat()),
        ("Shown", "Next", "KeepSet", "Seen", 0, [&n[..], &i].concat()),
        ("Shown", "Next", "KeepSet", "Low", 12, [&n[..], &i].concat()),
    ] {
        let dir = spec("PrunedShown", next, defs, "");
        let file = |ext: &str| dir.path().join(format!("PrunedShown.{ext}"));
        let cfg = format!(
            "INIT {init}\nNEXT {next_name}\nCONSTRAINT {constraint}\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n"
        );
        std::fs::write(file("cfg"), &cfg).expect("cfg");
        for mode in ["--simulate", "--generate"] {
            let args = [mode, "--num-traces", "4", "--depth", "3", "--seed", "1"].map(String::from);
            let walked = |backend: &str| {
                let (code, report) = check(&file("tla"), &file("cfg"), backend, &args);
                assert_eq!(code, Some(exit), "{backend} {mode} {cfg}: {report}");
                let prints = report["prints"].as_array().expect("prints").clone();
                let init = &report["simulation"];
                assert_eq!(init["init_generated"], 4, "{backend} {mode} {cfg}");
                (prints, init["states_generated"].clone())
            };
            let interpreted = walked("interp");
            assert!(
                interpreted.0.len() >= before.len()
                    && interpreted
                        .0
                        .iter()
                        .zip(&before)
                        .all(|(got, want)| got == want),
                "{mode} {cfg}: {interpreted:?}"
            );
            for b in BACKENDS {
                assert_eq!(walked(b), interpreted, "{b} {mode} {cfg}");
            }
        }
    }
}
