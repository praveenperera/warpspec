//! Scoped and unscoped cfg overrides of standard and user operators (`Nat <- [M]X`,
//! `Ballot <-[M] X`, `Nat <- X`), on the corpus specs that need them and on small specs
//! whose answers come from tla2tools.jar. Each scoped override has a control without it,
//! where TLC stops on the built-in `Nat`.

use std::path::{Path, PathBuf};
use std::time::Duration;

use warpspec_interp::{Limits, Options, Report, Stop, Verdict, check};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/interp/ sits under the repository root")
        .to_path_buf()
}

fn limits() -> Limits {
    Limits {
        max_elapsed: Some(Duration::from_secs(300)),
        ..Limits::default()
    }
}

/// A directory under the system temp dir, removed when dropped
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "warpspec_scoped_corpus_{name}_{}_{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temp dir");
        Scratch(dir)
    }

    fn write(&self, file: &str, text: &str) -> PathBuf {
        let path = self.0.join(file);
        std::fs::write(&path, text).expect("write spec file");
        path
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Checks `M.tla` under `M.cfg` with the other modules beside it
fn check_files(name: &str, files: &[(&str, &str)]) -> Result<Report, Stop> {
    let dir = Scratch::new(name);
    for (file, text) in files {
        dir.write(file, text);
    }
    check(
        &dir.0.join("M.tla"),
        &dir.0.join("M.cfg"),
        &Options::default(),
        limits(),
    )
}

/// Checks a corpus spec copied beside a cfg that drops the `drop` line of `cfg`
fn check_corpus_without(dir: &str, spec: &str, cfg: &str, drop: &str) -> Result<Report, Stop> {
    let from = repo().join(dir);
    let to = Scratch::new(spec);
    for entry in std::fs::read_dir(&from).expect("corpus directory") {
        let path = entry.expect("corpus entry").path();
        if path.extension().is_some_and(|e| e == "tla") {
            std::fs::copy(&path, to.0.join(path.file_name().expect("file name")))
                .expect("copy module");
        }
    }
    let text = std::fs::read_to_string(from.join(cfg)).expect("corpus cfg");
    let kept: Vec<&str> = text.lines().filter(|l| l.trim() != drop).collect();
    assert_eq!(
        kept.len() + 1,
        text.lines().count(),
        "{cfg} has the line {drop:?} once"
    );
    let cfg = to.write("Control.cfg", &kept.join("\n"));
    check(
        &to.0.join(format!("{spec}.tla")),
        &cfg,
        &Options::default(),
        limits(),
    )
}

fn counts(r: &Report) -> (u64, u64, u64) {
    (r.stats.distinct, r.stats.generated, r.stats.depth)
}

#[test]
fn least_circular_substring_reads_nat_through_its_scoped_override() {
    let base = repo().join("corpus/examples/specifications/LeastCircularSubstring");
    let r = check(
        &base.join("MCLeastCircularSubstring.tla"),
        &base.join("MCLeastCircularSubstringSmall.cfg"),
        &Options::default(),
        limits(),
    )
    .expect("MCLeastCircularSubstring checks");
    assert_eq!(r.verdict, Verdict::Passed);
    // tla2tools.jar: 8681 states generated, 8554 distinct states found, depth 95
    assert_eq!(counts(&r), (8554, 8681, 95));
}

#[test]
fn least_circular_substring_without_its_override_meets_the_builtin_nat() {
    let r = check_corpus_without(
        "corpus/examples/specifications/LeastCircularSubstring",
        "MCLeastCircularSubstring",
        "MCLeastCircularSubstringSmall.cfg",
        "Nat <- [ZSequences]ZSeqNat",
    )
    .expect("the control checks");
    // tla2tools.jar exits 75: "TLC encountered the non-enumerable quantifier bound Nat"
    // in ZSequences, computing the initial states
    assert!(
        matches!(r.verdict, Verdict::InitError { .. }),
        "{:?}",
        r.verdict
    );
    assert_eq!(counts(&r), (0, 0, 0));
}

#[test]
fn paxos_models_read_ballot_through_the_voting_override() {
    let base = repo().join("corpus/examples/specifications/Paxos");
    // tla2tools.jar: (distinct, generated, depth) for each model
    for (spec, want) in [
        ("MCPaxos", (25, 82, 9)),
        ("MCVoting", (77, 451, 11)),
        ("MCConsensus", (4, 7, 1)),
    ] {
        let r = check(
            &base.join(format!("{spec}.tla")),
            &base.join(format!("{spec}.cfg")),
            &Options::default(),
            limits(),
        )
        .unwrap_or_else(|e| panic!("{spec} checks: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{spec}");
        assert_eq!(counts(&r), want, "{spec}");
    }
}

#[test]
fn paxos_without_the_voting_override_meets_the_builtin_nat() {
    let r = check_corpus_without(
        "corpus/examples/specifications/Paxos",
        "MCPaxos",
        "MCPaxos.cfg",
        "Ballot <-[Voting] MCBallot",
    )
    .expect("the control checks");
    // tla2tools.jar exits 75 on the first initial state: "TLC encountered the
    // non-enumerable quantifier bound Nat" in Voting, as the unscoped override leaves
    // Voting's own Ballot == Nat in place
    assert!(
        matches!(r.verdict, Verdict::InvariantError { .. }),
        "{:?}",
        r.verdict
    );
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 1));
}

const SMALL_SPEC: &str = "---- MODULE M ----
EXTENDS Naturals, Z, TLC
VARIABLE x
Small == 0..100
Init == x = (1 :> 200)
Next == UNCHANGED x
Inv == x \\in Pos
ASSUME PrintT(<<200 \\in Nat, InZ(200)>>)
====
";

const LOCAL_Z: &str = "---- MODULE Z ----
LOCAL INSTANCE Naturals
InZ(n) == n \\in Nat
Pos == [{1} -> {n \\in Nat : n > 0}]
====
";

const EXTENDED_Z: &str = "---- MODULE Z ----
EXTENDS Naturals
InZ(n) == n \\in Nat
Pos == [{1} -> {n \\in Nat : n > 0}]
====
";

const UNSCOPED_CFG: &str = "INIT Init\nNEXT Next\nCONSTANT Nat <- Small\nINVARIANT Inv\n";

#[test]
fn an_unscoped_override_misses_a_local_instance_of_naturals() {
    // tla2tools.jar exits 0 printing <<FALSE, TRUE>>: the root's Nat is 0..100, while Z's
    // LOCAL INSTANCE keeps the built-in Nat, so 200 \in Pos
    let r = check_files(
        "unscoped_local",
        &[
            ("M.tla", SMALL_SPEC),
            ("Z.tla", LOCAL_Z),
            ("M.cfg", UNSCOPED_CFG),
        ],
    )
    .expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (1, 2, 1));
    assert_eq!(r.prints.values(), vec![vec!["<<FALSE, TRUE>>".to_string()]]);
}

#[test]
fn an_unscoped_override_misses_a_local_copy_of_naturals_too() {
    let naturals = std::fs::read_to_string(repo().join("crates/syntax/stdlib/Naturals.tla"))
        .expect("the standard Naturals module");
    // tla2tools.jar exits 0 printing <<FALSE, TRUE>> with Naturals.tla beside the spec
    let r = check_files(
        "unscoped_local_copy",
        &[
            ("M.tla", SMALL_SPEC),
            ("Z.tla", LOCAL_Z),
            ("Naturals.tla", &naturals),
            ("M.cfg", UNSCOPED_CFG),
        ],
    )
    .expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (1, 2, 1));
    assert_eq!(r.prints.values(), vec![vec!["<<FALSE, TRUE>>".to_string()]]);
}

#[test]
fn an_unscoped_override_reaches_naturals_extended_by_another_module() {
    // tla2tools.jar exits 12 printing <<FALSE, FALSE>>: EXTENDS shares the root's Nat, so
    // Pos's range is 1..100 and x = (1 :> 200) violates Inv in the initial state
    let r = check_files(
        "unscoped_extends",
        &[
            ("M.tla", SMALL_SPEC),
            ("Z.tla", EXTENDED_Z),
            ("M.cfg", UNSCOPED_CFG),
        ],
    )
    .expect("checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(
        r.prints.values(),
        vec![vec!["<<FALSE, FALSE>>".to_string()]]
    );
}

#[test]
fn a_scoped_override_reaches_the_local_instance_it_names() {
    // tla2tools.jar exits 12 printing <<FALSE, FALSE>>: the body Nat <-[Z] replaces is
    // shared by every copy of Nat, the root's included
    let r = check_files(
        "scoped_local",
        &[
            ("M.tla", SMALL_SPEC),
            ("Z.tla", LOCAL_Z),
            (
                "M.cfg",
                "INIT Init\nNEXT Next\nCONSTANT Nat <- [Z]Small\nINVARIANT Inv\n",
            ),
        ],
    )
    .expect("checks");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(
        r.prints.values(),
        vec![vec!["<<FALSE, FALSE>>".to_string()]]
    );
}

#[test]
fn without_an_override_every_module_reads_the_builtin_nat() {
    // tla2tools.jar exits 0 printing <<TRUE, TRUE>>
    let r = check_files(
        "no_override",
        &[
            ("M.tla", SMALL_SPEC),
            ("Z.tla", LOCAL_Z),
            ("M.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        ],
    )
    .expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (1, 2, 1));
    assert_eq!(r.prints.values(), vec![vec!["<<TRUE, TRUE>>".to_string()]]);
}

#[test]
fn a_named_instance_keeps_its_local_builtin_nat() {
    // tla2tools.jar exits 0: V!Pos reads Z's built-in Nat through the LOCAL INSTANCE
    let r = check_files(
        "named_local",
        &[
            (
                "M.tla",
                "---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Small == 0..100
V == INSTANCE Z
Init == x = (1 :> 200)
Next == UNCHANGED x
Inv == x \\in V!Pos
====
",
            ),
            ("Z.tla", LOCAL_Z),
            ("M.cfg", UNSCOPED_CFG),
        ],
    )
    .expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (1, 2, 1));
}

/// The values a report's trace gives `x`, as TLC prints them
fn trace_of_x(r: &Report) -> Vec<String> {
    let trace = r.trace.as_ref().expect("a trace");
    let states = trace.json["trace"].as_array().expect("trace states");
    states
        .iter()
        .map(|s| s["tla"]["x"].as_str().expect("x in each state").to_string())
        .collect()
}

/// Checks the root module `root` beside Z under `cfg`, with A beside them when `a` is given,
/// once with each of `Nat <- Small` and `Nat = {0, 1}`
fn check_each_override(
    name: &str,
    root: &str,
    z: &str,
    others: &[(&str, &str)],
    cfg: &str,
) -> Vec<(String, Result<Report, Stop>)> {
    ["Nat <- Small", "Nat = {0, 1}"]
        .into_iter()
        .enumerate()
        .map(|(k, replace)| {
            let cfg = format!("{cfg}CONSTANT {replace}\n");
            let mut files = vec![("M.tla", root), ("Z.tla", z), ("M.cfg", cfg.as_str())];
            files.extend_from_slice(others);
            let r = check_files(&format!("{name}_{k}"), &files);
            (format!("{name}, {replace}"), r)
        })
        .collect()
}

const SMALL_ROOT_200: &str = "---- MODULE M ----
EXTENDS Naturals, Z
VARIABLE x
Small == 0..1
Init == x = 200
Next == UNCHANGED x
Inv == InZ(x)
====
";

#[test]
fn a_let_instance_reads_nat_as_the_instantiated_module_declares_it() {
    // tla2tools.jar exits 12 with x = 200 when A extends Naturals: A's Nat is the root's,
    // which the override replaces, though Z reads A through a LET INSTANCE behind its own
    // LOCAL INSTANCE of Naturals; with A's LOCAL INSTANCE it exits 0 (2 generated, 1 distinct)
    let z = "---- MODULE Z ----
LOCAL INSTANCE Naturals
InZ(n) == LET I == INSTANCE A IN I!Has(n)
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for import in ["EXTENDS", "LOCAL INSTANCE"] {
        let a = format!("---- MODULE A ----\n{import} Naturals\nHas(n) == n \\in Nat\n====\n");
        let name = format!("let_instance_{}", import.replace(' ', "_"));
        for (what, r) in check_each_override(&name, SMALL_ROOT_200, z, &[("A.tla", &a)], cfg) {
            let r = r.unwrap_or_else(|e| panic!("{what} checks: {e:?}"));
            if import == "EXTENDS" {
                let invariant = "Inv".into();
                assert_eq!(r.verdict, Verdict::Violated { invariant }, "{what}");
                assert_eq!(trace_of_x(&r), ["200"], "{what}");
            } else {
                assert_eq!(r.verdict, Verdict::Passed, "{what}");
                assert_eq!(counts(&r), (1, 2, 1), "{what}");
                assert!(r.trace.is_none(), "{what}");
            }
        }
    }
}

#[test]
fn a_cfg_substitution_reads_nat_as_the_substituted_definition_does() {
    // tla2tools.jar exits 0 (2 generated, 1 distinct) with Alias <- Large behind Z's LOCAL
    // INSTANCE, where 200 \in Nat reads the built-in Nat, and stops at startup with
    // "The invariant of Inv is equal to FALSE" (exit 151) when Z extends Naturals
    let root = "---- MODULE M ----
EXTENDS Naturals, Z
VARIABLE x
Small == 0..1
Alias == FALSE
Init == x = 0
Next == UNCHANGED x
Inv == Alias
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Alias <- Large\n";
    for import in ["LOCAL INSTANCE", "EXTENDS"] {
        let z = format!("---- MODULE Z ----\n{import} Naturals\nLarge == 200 \\in Nat\n====\n");
        let name = format!("alias_{}", import.replace(' ', "_"));
        for (what, r) in check_each_override(&name, root, &z, &[], cfg) {
            if import == "EXTENDS" {
                assert!(
                    matches!(&r, Err(Stop::ConstantCheck { message })
                        if message == "The invariant of Inv is equal to FALSE"),
                    "{what}: {r:?}"
                );
            } else {
                let r = r.unwrap_or_else(|e| panic!("{what} checks: {e:?}"));
                assert_eq!(r.verdict, Verdict::Passed, "{what}");
                assert_eq!(counts(&r), (1, 2, 1), "{what}");
            }
        }
    }
}

#[test]
fn a_property_reads_nat_as_its_module_declares_it() {
    // tla2tools.jar exits 0 (2 generated, 1 distinct) for Z's Prop == [](x \in Nat) behind a
    // LOCAL INSTANCE, and reports "Invariant Prop is violated by the initial state" with
    // x = 200 (exit 12) when Z extends Naturals
    let root = "---- MODULE M ----
EXTENDS Naturals, Z
Small == 0..1
Init == x = 200
Next == UNCHANGED x
Spec == Init /\\ [][Next]_x
====
";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    for import in ["LOCAL INSTANCE", "EXTENDS"] {
        let z = format!(
            "---- MODULE Z ----\n{import} Naturals\nVARIABLE x\nProp == [](x \\in Nat)\n====\n"
        );
        let name = format!("property_{}", import.replace(' ', "_"));
        for (what, r) in check_each_override(&name, root, &z, &[], cfg) {
            let r = r.unwrap_or_else(|e| panic!("{what} checks: {e:?}"));
            if import == "EXTENDS" {
                let invariant = "Prop".into();
                assert_eq!(r.verdict, Verdict::Violated { invariant }, "{what}");
                assert_eq!(trace_of_x(&r), ["200"], "{what}");
            } else {
                assert_eq!(r.verdict, Verdict::Passed, "{what}");
                assert_eq!(counts(&r), (1, 2, 1), "{what}");
            }
        }
    }
}

#[test]
fn an_assume_reading_a_local_builtin_nat_holds() {
    // tla2tools.jar exits 0 (2 generated, 1 distinct): Z's ASSUME 200 \in Nat reads the
    // built-in Nat behind its LOCAL INSTANCE, whatever the root's Nat is
    let root = "---- MODULE M ----
EXTENDS Naturals, Z
VARIABLE x
Small == 0..100
Init == x = 0
Next == UNCHANGED x
====
";
    let z = "---- MODULE Z ----\nLOCAL INSTANCE Naturals\nASSUME 200 \\in Nat\n====\n";
    for (what, r) in check_each_override("assume_local", root, z, &[], "INIT Init\nNEXT Next\n") {
        let r = r.unwrap_or_else(|e| panic!("{what} checks: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{what}");
        assert_eq!(counts(&r), (1, 2, 1), "{what}");
    }
}

#[test]
fn a_module_instance_substitution_reads_nat_where_it_is_written() {
    // tla2tools.jar exits 0 (2 generated, 1 distinct) when Z's `S <- Nat` sits behind its
    // LOCAL INSTANCE of Naturals, and 12 with x = 200 when Z extends Naturals
    let b = "---- MODULE B ----\nCONSTANT S\nHas(n) == n \\in S\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for import in ["LOCAL INSTANCE", "EXTENDS"] {
        let z = format!(
            "---- MODULE Z ----\n{import} Naturals\nI == INSTANCE B WITH S <- Nat\n\
             InZ(n) == I!Has(n)\n====\n"
        );
        let name = format!("module_sub_{}", import.replace(' ', "_"));
        for (what, r) in check_each_override(&name, SMALL_ROOT_200, &z, &[("B.tla", b)], cfg) {
            let r = r.unwrap_or_else(|e| panic!("{what} checks: {e:?}"));
            if import == "EXTENDS" {
                let invariant = "Inv".into();
                assert_eq!(r.verdict, Verdict::Violated { invariant }, "{what}");
                assert_eq!(trace_of_x(&r), ["200"], "{what}");
            } else {
                assert_eq!(r.verdict, Verdict::Passed, "{what}");
                assert_eq!(counts(&r), (1, 2, 1), "{what}");
            }
        }
    }
}

#[test]
fn a_root_declaration_takes_priority_over_a_shared_body() {
    let z = "---- MODULE Z ----\nLOCAL INSTANCE Naturals\nInZ(n) == n \\in Nat\n====\n";
    let cfg =
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nat <- Small\nCONSTANT Nat <- [Z] Small\n";
    let r = check_files(
        "both_scopes",
        &[("M.tla", SMALL_ROOT_200), ("Z.tla", z), ("M.cfg", cfg)],
    );
    let r = r.expect("both overrides bind");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(counts(&r), (1, 1, 0));
    assert_eq!(trace_of_x(&r), ["200"]);
}

#[path = "../../../tests/support/module_bindings.rs"]
mod module_bindings;

#[test]
fn copied_references_keep_their_declarations() {
    use module_bindings::Outcome;
    module_bindings::cases(|case, root, cfg, z, b, want| {
        let files = [("M.tla", root), ("Z.tla", z), ("B.tla", b), ("M.cfg", cfg)];
        let result = check_files("bindings", &files);
        match want {
            Outcome::ConfigError => {
                assert!(matches!(result, Err(Stop::Config(_))), "{case}: {result:?}")
            }
            Outcome::Pass
            | Outcome::PassJava
            | Outcome::InitialViolation
            | Outcome::InfiniteArgument => {
                let r = result.unwrap_or_else(|e| panic!("{case}: {e:?}"));
                if matches!(want, Outcome::Pass | Outcome::PassJava) {
                    assert_eq!(r.verdict, Verdict::Passed, "{case}");
                    assert_eq!(counts(&r), (1, 2, 1), "{case}");
                    assert!(r.trace.is_none(), "{case}");
                } else {
                    assert_eq!(
                        r.verdict,
                        Verdict::Violated {
                            invariant: "Inv".into()
                        },
                        "{case}"
                    );
                    assert_eq!(counts(&r), (1, 1, 0), "{case}");
                    assert_eq!(trace_of_x(&r), ["200"], "{case}");
                }
            }
        }
    });
}

#[test]
fn standard_applications_and_operator_arguments_share_the_same_target() {
    let root = "---- MODULE M ----\nEXTENDS Sequences, Z\nVARIABLE x\nZero(s) == 0\nInit == x = <<200>>\nNext == UNCHANGED x\nInv == Has(x) /\\ Len(x) = 0\n====\n";
    let z = "---- MODULE Z ----\nLOCAL INSTANCE Sequences\nCall(F(_), s) == F(s)\nHas(s) == Call(Len, s) = 1 /\\ Len(s) = 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Len <- Zero\n";
    let r =
        check_files("operator", &[("M.tla", root), ("Z.tla", z), ("M.cfg", cfg)]).expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (1, 2, 1));
    assert!(r.trace.is_none());
}

#[test]
fn an_operator_table_binds_its_declared_constant() {
    let root = "---- MODULE M ----\nCONSTANT F(_)\nVARIABLE x\nInit == x = F(1)\nNext == UNCHANGED x\nInv == x = 200\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F(1) = 200\n";
    let r = check_files("table", &[("M.tla", root), ("M.cfg", cfg)]).expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (1, 2, 1));
    assert!(r.trace.is_none());
}

#[test]
fn scoped_ballot_reaches_an_instance_but_not_the_root_definition() {
    // tla2tools.jar exits 0 for both: with Ballot <-[Z] it prints <<5..6, 0..1, 0..1>>, as
    // the override replaces Z's Ballot, which V!Ballot and V!Bs read, while the root's own
    // Ballot stays 5..6; without it, <<5..6, 0..9, 0..9>>
    let spec = "---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Small == 0..1
Ballot == 5..6
V == INSTANCE Z
Init == x = 0
Next == x' = x
ASSUME PrintT(<<Ballot, V!Ballot, V!Bs>>)
====
";
    let z = "---- MODULE Z ----\nEXTENDS Naturals\nBallot == 0..9\nBs == Ballot\n====\n";
    for (name, cfg, want) in [
        (
            "scoped_ballot",
            "INIT Init\nNEXT Next\nCONSTANT Ballot <-[Z] Small\n",
            "<<5..6, 0..1, 0..1>>",
        ),
        (
            "no_ballot",
            "INIT Init\nNEXT Next\n",
            "<<5..6, 0..9, 0..9>>",
        ),
    ] {
        let r = check_files(name, &[("M.tla", spec), ("Z.tla", z), ("M.cfg", cfg)])
            .unwrap_or_else(|e| panic!("{name} checks: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{name}");
        assert_eq!(counts(&r), (1, 2, 1), "{name}");
        assert_eq!(r.prints.values(), vec![vec![want.to_string()]], "{name}");
    }
}

#[test]
fn native_and_builtin_replacements_keep_their_planned_types() {
    let root = r#"---- MODULE M ----
EXTENDS Integers
CONSTANT Text
VARIABLE x
Init == x = -1
Next == UNCHANGED x
Inv == x \in Nat /\ "s" \in Text
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nat <- Int\nCONSTANT Text <- STRING\n";
    let r = check_files("native", &[("M.tla", root), ("M.cfg", cfg)]).expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts(&r), (1, 2, 1));
    assert!(r.trace.is_none());
}

#[test]
fn lexical_names_win_before_a_module_import() {
    let z = r#"---- MODULE Z ----
Apply(F(_), v) == F(v)
F(v) == LET Nat == {0} IN v \in Nat
G(v) == \E Nat \in {{0}} : v \in Nat
H(v) == Apply(LAMBDA Nat : v \in Nat, {0})
LOCAL INSTANCE Naturals
InZ(v) == F(v) \/ G(v) \/ H(v)
====
"#;
    let root = SMALL_ROOT_200.replace("Inv == InZ(x)", "Inv == ~InZ(x)");
    for (case, result) in check_each_override(
        "locals",
        &root,
        z,
        &[],
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    ) {
        let r = result.unwrap_or_else(|e| panic!("{case}: {e:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{case}");
        assert_eq!(counts(&r), (1, 2, 1), "{case}");
        assert!(r.trace.is_none(), "{case}");
    }
}
