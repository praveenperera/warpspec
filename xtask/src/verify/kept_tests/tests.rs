//! Negative controls: a deleted, disabled or weakened test fails, and for that reason

use std::collections::{BTreeMap, BTreeSet};

use super::body::{Refused, Weaker};
use super::compare::{Change, Problem, problems};
use super::inventory::{Inventory, TestId};
use super::replaced::Replaced;
use super::tables;
use super::words::{Phrase, Sources};

const FILE: &str = "tests/check.rs";
const DELETED: Change = Change::Deleted {
    code: BTreeSet::new(),
};

/// A spec both engines answer, and a helper the test calls
const ORIGINAL: &str = r#"
    const CASES: [(&str, Answer); 2] = [
        ("PrintT(1)", Answer::Ok(1, 2)),
        ("TLCSet(1, 2)", Answer::Ok(3, 4)),
    ];
    fn agree(v: &Value) {
        assert_eq!(v["result"], "ok");
    }
    #[test]
    fn effects_match_tlc() {
        for (spec, answer) in CASES {
            agree(&check(spec, answer));
        }
    }
    #[test]
    fn an_assert_exits_75() {
        let out = run("Assert(FALSE, 1)");
        assert_eq!(out.status.code(), Some(75));
        assert_eq!(report(&out)["stats"]["distinct"], 9);
    }
"#;

fn inventory(source: &str) -> Inventory {
    Inventory::of_file(FILE, source).unwrap()
}

fn id(name: &str) -> TestId {
    TestId::from(format!("{FILE}::{name}").as_str())
}

/// The problems once `from` is replaced by `to` in the original
fn after(from: &str, to: &str) -> Vec<Problem> {
    assert!(ORIGINAL.contains(from), "{from}");
    let now = inventory(&ORIGINAL.replacen(from, to, 1));
    problems(&inventory(ORIGINAL), &now, &BTreeMap::new())
}

fn only(mut problems: Vec<Problem>) -> Problem {
    assert_eq!(problems.len(), 1, "{problems:?}");
    problems.remove(0)
}

#[test]
fn an_unchanged_moved_or_renamed_test_is_kept() {
    assert_eq!(after("", ""), []);
    assert_eq!(
        after("fn an_assert_exits_75", "fn a_false_assert_exits_75"),
        []
    );
    let moved = format!("mod inner {{ {ORIGINAL} }}");
    let found = problems(&inventory(ORIGINAL), &inventory(&moved), &BTreeMap::new());
    assert_eq!(found, []);
    assert_eq!(after("Some(75)", "Some(75), \"{out:?}\""), []);
    let grown = "(\"TLCSet(1, 2)\", Answer::Ok(3, 4)), (\"IOExec\", Answer::Refused),";
    assert_eq!(after("(\"TLCSet(1, 2)\", Answer::Ok(3, 4)),", grown), []);
}

#[test]
fn a_deleted_test_fails_by_name() {
    let (front, _) = ORIGINAL
        .split_once("    #[test]\n    fn an_assert")
        .unwrap();
    let found = problems(&inventory(ORIGINAL), &inventory(front), &BTreeMap::new());
    let deleted = only(found);
    assert_eq!(deleted.test, id("an_assert_exits_75"));
    assert_eq!(deleted.change, DELETED);
    assert_eq!(
        deleted.to_string(),
        "DELETED tests/check.rs::an_assert_exits_75"
    );
}

#[test]
fn a_test_that_no_longer_runs_fails() {
    for (attribute, by) in [
        ("#[ignore = \"slow\"]", "#[ignore]"),
        ("#[cfg(windows)]", "#[cfg(windows)] not met on linux, macos"),
        ("#[cfg(unix)]", "#[cfg(unix)] not met on windows"),
        (
            "#[cfg(feature = \"slow\")]",
            "#[cfg(feature = \"slow\")] not met on linux, macos, windows",
        ),
        (
            "#[cfg_attr(debug_assertions, ignore = \"slow\")]",
            "#[cfg(not (debug_assertions))] not met on linux, macos, windows",
        ),
    ] {
        let found = after(
            "#[test]\n    fn an_assert",
            &format!("#[test]\n    {attribute}\n    fn an_assert"),
        );
        assert_eq!(
            only(found).change,
            Change::NotRun {
                now: id("an_assert_exits_75"),
                by: by.to_owned(),
            }
        );
    }
    for met in ["#[cfg(any(not(unix), test))]", "#[cfg(not(miri))]"] {
        let found = after(
            "#[test]\n    fn an_assert",
            &format!("#[test]\n    {met}\n    fn an_assert"),
        );
        assert!(found.is_empty(), "{met}: {found:?}");
    }
    let undone = after("#[test]\n    fn an_assert", "fn an_assert");
    assert_eq!(only(undone).change, DELETED);
}

#[test]
fn an_answer_that_became_a_refusal_fails() {
    for (from, to, test, named) in [
        (
            "Answer::Ok(1, 2)",
            "Answer::ForcedDecline(\"unsupported effect\")",
            "CASES",
            &["\"PrintT(1)\""][..],
        ),
        (
            "v[\"result\"], \"ok\"",
            "v[\"result\"], \"stopped\"",
            "agree",
            &[],
        ),
        (
            "Some(75)",
            "Some(1)",
            "an_assert_exits_75",
            &["\"Assert(FALSE, 1)\""],
        ),
        (
            "assert_eq!(report(&out)[\"stats\"][\"distinct\"], 9)",
            "assert_declined(&out)",
            "an_assert_exits_75",
            &["\"Assert(FALSE, 1)\""],
        ),
    ] {
        let problem = only(after(from, to));
        assert_eq!(problem.test, id(test));
        let Change::Weakened {
            how: Weaker::AnswerBecameRefusal(refused),
            ..
        } = problem.change
        else {
            panic!("{from}: {problem}")
        };
        let [Refused { inputs, gone, now }] = refused.as_slice() else {
            panic!("{from}: {refused:?}")
        };
        assert_eq!((gone.len(), now.len()), (1, 1), "{from}");
        assert_eq!(inputs, named, "{from}");
    }
}

#[test]
fn a_test_that_also_accepts_a_stop_fails() {
    let source = |check: &str| {
        inventory(&format!(
            r#"
            #[test]
            fn exact_violation() {{
                let (code, v) = check();
                {check}
            }}
            #[test]
            fn model_answers() {{
                let (code, v) = check();
                assert_eq!(code, Some(0));
            }}
            "#
        ))
    };
    let was = source("assert_eq!(code, Some(12));");
    let either = source(
        r#"if code == Some(1) { assert_eq!(v["result"], "stopped"); } else { assert_eq!(code, Some(12)); }"#,
    );
    let problem = only(problems(&was, &either, &BTreeMap::new()));
    assert_eq!(problem.test, id("exact_violation"));
    assert!(
        problem.to_string().contains("+ if code = = Some ( 1 )"),
        "{problem}"
    );
    assert_eq!(problems(&either, &was, &BTreeMap::new()), []);
}

#[test]
fn an_edited_condition_fails_only_where_it_accepts_more_stops() {
    let source = |condition: &str| {
        inventory(&format!(
            r#"
            #[test]
            fn listings() {{
                let (code, v) = check(backend);
                if {condition} {{ assert_declined(&v); }} else {{ assert_eq!(code, Some(12)); }}
            }}
            "#
        ))
    };
    let was = source("BACKENDS.contains(&backend) && let Some(reason) = decline");
    for same in [
        "BACKENDS.all.contains(&backend) && let Some(reason) = decline",
        "BACKENDS.contains(&backend) && !storage && let Some(reason) = decline",
    ] {
        assert_eq!(
            problems(&was, &source(same), &BTreeMap::new()),
            [],
            "{same}"
        );
    }
    for wider in [
        "let Some(reason) = decline",
        "(BACKENDS.contains(&backend) || storage) && let Some(reason) = decline",
    ] {
        let problem = only(problems(&was, &source(wider), &BTreeMap::new()));
        assert_eq!(problem.test, id("listings"), "{wider}");
    }
}

#[test]
fn a_stop_that_became_an_answer_and_a_new_test_are_kept() {
    let source = |code: &str, result: &str, more: &str| {
        inventory(&format!(
            r#"
            #[test]
            fn restored() {{
                assert_eq!(code, Some({code}));
                assert_eq!(v["result"], "{result}");
            }}
            {more}
            "#
        ))
    };
    let was = source("1", "stopped", "");
    let added = "#[test] fn brand_new() { assert_eq!(code, Some(12)); }";
    assert_eq!(
        source("1", "stopped", added).tests.len(),
        was.tests.len() + 1
    );
    for now in [
        source("0", "ok", ""),
        source("1", "stopped", added),
        source("0", "ok", added),
    ] {
        assert_eq!(problems(&was, &now, &BTreeMap::new()), []);
    }
    let back = only(problems(&source("0", "ok", ""), &was, &BTreeMap::new()));
    assert_eq!(back.test, id("restored"));
}

/// A case of a table names its exit code by a field the check does not know
#[test]
fn an_exit_code_of_an_answer_that_became_a_stops_fails() {
    let source = |tlc: &str| {
        inventory(&format!(
            r#"
            macro_rules! exits {{
                ($($name:ident => $case:expr),+ $(,)?) => {{
                    $(#[test] fn $name() {{ check($case); }})+
                }};
            }}
            exits! {{
                core => Case {{ raise: Raise::Core, tlc: [{tlc}] }},
                module => Case {{ raise: Raise::Module, tlc: [255, 255, 255] }},
            }}
            "#
        ))
    };
    let was = source("75, 255, 255");
    for stop in ["1, 255, 255", "75, 1, 255", "1, 1, 1"] {
        let problem = only(problems(&was, &source(stop), &BTreeMap::new()));
        assert_eq!(problem.test, id("core"), "{stop}");
        let Change::Weakened {
            how: Weaker::AnswerBecameRefusal(refused),
            ..
        } = &problem.change
        else {
            panic!("{stop}: {problem}")
        };
        assert_eq!(refused.len(), 1, "{stop}: {problem}");
        assert_eq!(problems(&source(stop), &was, &BTreeMap::new()), []);
    }
}

/// As `b65000dca` did it: one spec of a test gained an answer and another lost its own
#[test]
fn an_answer_gained_does_not_hide_one_lost() {
    let source = |tuple: &str, listed: &str, each: &str, refused: &str| {
        inventory(&format!(
            r#"
            #[test]
            fn model_keys() {{
                let v = check("TupleKey");
                {tuple}
                let v = check("ListedKey");
                {listed}
                for spec in [{each}] {{
                    let v = check(spec);
                    assert_eq!(v["result"], "ok", "{{v}}");
                }}
                for spec in [{refused}] {{
                    let v = check(spec);
                    assert_eq!(v["result"], "stopped", "{{v}}");
                }}
            }}
            "#
        ))
    };
    let (error, stop) = (
        r#"assert_eq!(v["exit_code"], 75, "{v}");"#,
        r#"assert_eq!(v["exit_code"], 1, "{v}");"#,
    );
    let of = |was: &Inventory, now: &Inventory| {
        let problem = only(problems(was, now, &BTreeMap::new()));
        match problem.change {
            Change::Weakened {
                how: Weaker::AnswerBecameRefusal(refused),
                ..
            } => refused
                .into_iter()
                .flat_map(|r| r.inputs)
                .collect::<Vec<_>>(),
            _ => panic!("{problem}"),
        }
    };
    let was = source(error, stop, r#""A", "B""#, r#""C""#);
    let swapped = source(stop, error, r#""A", "B""#, r#""C""#);
    assert_eq!(of(&was, &swapped), [r#""TupleKey""#]);
    let moved = source(error, stop, r#""A", "C""#, r#""B""#);
    assert_eq!(of(&was, &moved), [r#""B""#]);
    let better = source(error, error, r#""A", "B", "C""#, r#""D""#);
    assert_eq!(problems(&was, &better, &BTreeMap::new()), []);
}

/// As `b65000dca` did it for 31 cfgs: no answer's row changed, and a branch wants a stop
#[test]
fn a_stop_a_condition_singles_out_fails() {
    let source = |list: &str, branch: &str| {
        inventory(&format!(
            r#"
            #[test]
            fn cfgs_match_tlc() {{
                let cases = [("CdotNested", 13), ("LiveFirst", 12), ("PropPass", 0)];
                {list}
                for (cfg, code) in cases {{
                    let out = check(cfg);
                    {branch}
                    assert_eq!(out.code, code);
                }}
            }}
            "#
        ))
    };
    let was = source("", "");
    let stops = r#"{ assert_eq!(v["result"], "stopped"); continue; }"#;
    let list = r#"let interpreted = ["CdotNested", "LiveFirst"]; let interpreted = &interpreted;"#;
    let both = [r#""CdotNested""#, r#""LiveFirst""#];
    for (list, condition, named) in [
        (list, "if interpreted.contains(&cfg)", &both[..]),
        ("", r#"if cfg == "LiveFirst""#, &both[1..]),
        ("", r#"if matches!(cfg, "CdotNested" | "LiveFirst")"#, &both),
    ] {
        let now = source(list, &format!("{condition} {stops}"));
        let problem = only(problems(&was, &now, &BTreeMap::new()));
        let Change::Weakened {
            how: Weaker::AnswerBecameRefusal(refused),
            ..
        } = problem.change
        else {
            panic!("{condition}: {problem}")
        };
        let inputs: Vec<_> = refused.into_iter().flat_map(|r| r.inputs).collect();
        assert_eq!(inputs, named, "{condition}");
    }
    let new = source("", &format!(r#"if cfg == "Unsupported" {stops}"#));
    assert_eq!(problems(&was, &new, &BTreeMap::new()), []);
}

#[test]
fn a_test_that_only_lost_checks_fails() {
    let problem = only(after(
        "assert_eq!(report(&out)[\"stats\"][\"distinct\"], 9);",
        "",
    ));
    assert_eq!(problem.test, id("an_assert_exits_75"));
    let Change::Weakened {
        how: Weaker::OnlyLostRows { gone },
        ..
    } = problem.change
    else {
        panic!("{problem}")
    };
    assert_eq!(
        gone,
        ["assert_eq ! ( report ( & out ) [ \"stats\" ] [ \"distinct\" ] , 9 )"]
    );
}

#[test]
fn a_test_that_no_longer_wants_a_stop_is_kept() {
    let source = |stop: &str, totals: &str| {
        inventory(&format!(
            r#"
            #[test]
            fn model_keys() {{
                {stop}
                let v = check("ListedKey");
                {totals}
                assert_eq!(v["exit_code"], 75);
            }}
            "#
        ))
    };
    let was = source(
        r#"use report::Outcome;
        let v = check("TupleKey");
        assert_eq!(v["result"], "stopped");
        assert_eq!(v["error"]["kind"], "generation");"#,
        "",
    );
    assert_eq!(problems(&was, &source("", ""), &BTreeMap::new()), []);
    let totals = "let stopped = stop_totals(&v); assert_eq!(stopped, (1, 1));";
    let was = source("", "assert_eq!(v.totals, (1, 1));");
    assert_eq!(problems(&was, &source("", totals), &BTreeMap::new()), []);
}

#[test]
fn each_test_a_macro_writes_is_known_by_name() {
    let source = |rows: &str| {
        format!(
            r#"
            macro_rules! case_tests {{
                ($(#[$attr:meta])* $group:ident, $check:ident; $($name:ident => $case:expr),+ $(,)?) => {{
                    $(#[$attr])*
                    mod $group {{ use super::*; $(#[test] fn $name() {{ $check($case); }})+ }}
                }};
            }}
            macro_rules! successor_cases {{
                ($($name:ident => $case:expr),+ $(,)?) => {{
                    crate::support::case_tests! {{ modes, check; $($name => $case,)+ first => 0 }}
                }};
            }}
            successor_cases! {{ {rows} }}
            "#
        )
    };
    let was = inventory(&source("module => Case { at: 1 }, core => Case { at: 2 },"));
    let names: Vec<_> = was.tests.keys().map(ToString::to_string).collect();
    assert_eq!(
        names,
        ["core", "first", "module"].map(|name| format!("{FILE}::modes::{name}"))
    );
    let now = inventory(&source("module => Case { at: 1 }"));
    let found = only(problems(&was, &now, &BTreeMap::new()));
    assert_eq!(found.test, id("modes::core"));
    assert_eq!(found.change, DELETED);
}

#[test]
fn an_entry_excuses_one_change_while_its_protecting_test_runs() {
    let (front, _) = ORIGINAL
        .split_once("    #[test]\n    fn an_assert")
        .unwrap();
    let now = inventory(front);
    let was = inventory(ORIGINAL);
    let deleted = only(problems(&was, &now, &BTreeMap::new()));
    let entry = |test: &str, change: &str, by: &str| {
        Replaced::parse(&format!(
            "[[replaced]]\ntest = \"{FILE}::{test}\"\nchange = {change}\n\
             protected_by = [\"{FILE}::{by}\"]\nreason = \"the same run\"\n"
        ))
        .unwrap()
    };
    let good = entry("an_assert_exits_75", "\"deleted\"", "effects_match_tlc");
    good.check(&now, &Sources::default()).unwrap();
    assert!(good.excuses(&deleted, &was));
    for other in [
        entry("effects_match_tlc", "\"deleted\"", "effects_match_tlc"),
        entry("an_assert_exits_75", "\"not_run\"", "effects_match_tlc"),
    ] {
        assert!(!other.excuses(&deleted, &was));
    }

    let gone = entry("an_assert_exits_75", "\"deleted\"", "an_assert_exits_75");
    let missing = gone
        .check(&now, &Sources::default())
        .unwrap_err()
        .to_string();
    assert!(
        missing.ends_with("an_assert_exits_75 does not exist"),
        "{missing}"
    );
    let off = inventory(&front.replace("#[test]", "#[test] #[ignore]"));
    let ignored = good
        .check(&off, &Sources::default())
        .unwrap_err()
        .to_string();
    assert!(
        ignored.ends_with("effects_match_tlc does not run"),
        "{ignored}"
    );
}

#[test]
fn an_entry_for_a_weaker_test_excuses_only_what_it_was_written_for() {
    let declined = "Answer::ForcedDecline(\"unsupported effect\")";
    let problem = only(after("Answer::Ok(1, 2)", declined));
    let Change::Weakened { now_sha256, .. } = &problem.change else {
        panic!("{problem}")
    };
    let entry = Replaced::parse(&format!(
        "[[replaced]]\ntest = \"{FILE}::CASES\"\nchange = {{ weakened = \"{now_sha256}\" }}\n\
         protected_by = [\"{FILE}::effects_match_tlc\"]\nreason = \"TLC refuses it\"\n"
    ))
    .unwrap();
    assert!(entry.excuses(&problem, &inventory(ORIGINAL)));
    let weaker_still = only(after("Answer::Ok(1, 2)", "Answer::Refused"));
    assert!(!entry.excuses(&weaker_still, &inventory(ORIGINAL)));
}

#[test]
fn a_tracked_answer_that_changed_or_went_fails() {
    let manifest = |result: &str| {
        format!(
            r#"{{"modules": [{{"models": [{{"path": "specs/regress/A.cfg", "result": "{result}"}}]}}]}}"#
        )
    };
    let suite = |class: &str| format!("# tlaplus x\nmodel\tclass\nT1\t{class}\n");
    let tables =
        |result: &str, class: &str| tables::parse(&manifest(result), &suite(class)).unwrap();
    let was = tables("success", "match");
    let changed = |now| -> Vec<String> {
        let found = tables::problems(&was, &now);
        found.into_iter().map(|p| p.test.to_string()).collect()
    };
    assert_eq!(changed(tables("success", "match")), Vec::<String>::new());
    assert_eq!(
        changed(tables("success", "tlc_bug:view_liveness")),
        Vec::<String>::new()
    );
    assert_eq!(
        changed(tables("deadlock failure", "match")),
        ["specs/regress/A.cfg"]
    );
    assert_eq!(
        changed(tables("success", "expected_unsupported")),
        ["results/tlc-suite/baseline.tsv:T1"]
    );
    let gone = tables::parse(r#"{"modules": []}"#, &suite("match")).unwrap();
    assert_eq!(changed(gone), ["specs/regress/A.cfg"]);
}

#[test]
fn an_entry_for_deleted_code_holds_only_while_the_code_is_gone() {
    const SOURCE: &str = "src/backend.rs";
    let read = |source: &str| Inventory::of_file(SOURCE, source).unwrap();
    let test =
        "#[cfg(test)] mod tests { #[test] fn a_driver_shows() { assert!(!driver_absent(1)); } }";
    let code = "fn driver_absent(n: u8) -> bool { n == 0 }";
    let was = read(&format!("{code} {test} fn load() {{}}"));
    let only_the_test_went = read(&format!("{code} fn load() {{}}"));
    let both_went = read("fn load() {}");
    let change = |now: &Inventory| only(problems(&was, now, &BTreeMap::new()));
    let entry = |ground: &str| {
        Replaced::parse(&format!(
            "[[replaced]]\ntest = \"{SOURCE}::tests::a_driver_shows\"\nchange = \"deleted\"\n\
             {ground}\nreason = \"the installer is gone\"\n"
        ))
    };
    let gone = entry("code_gone = [\"driver_absent\"]").unwrap();
    gone.check(&both_went, &Sources::default()).unwrap();
    assert!(gone.excuses(&change(&both_went), &was));
    assert!(!gone.excuses(&change(&only_the_test_went), &was));
    assert_eq!(
        change(&both_went).to_string(),
        "DELETED src/backend.rs::tests::a_driver_shows\n    the code is gone: driver_absent"
    );
    let untested = entry("code_gone = [\"load\"]").unwrap();
    assert!(!untested.excuses(&change(&both_went), &was));
    assert!(entry("").is_err(), "an entry needs a ground");
}

#[test]
fn an_entry_for_a_removed_command_holds_only_while_no_source_names_it() {
    const SOURCE: &str = "xtask/tests/cli.rs";
    let read = |source: &str| Inventory::of_file(SOURCE, source).unwrap();
    let was = read(
        "#[test] fn it_runs() { assert!(run(&[\"--root\", dir().path(), \"verify\", \"old-suite\"], &all)); } \
         #[test] fn it_is_kept() { assert!(parse([\"new\"]).is_ok()); }",
    );
    let now = read("#[test] fn it_is_kept() { assert!(parse([\"new\"]).is_ok()); }");
    let deleted = only(problems(&was, &now, &BTreeMap::new()));
    let entry = |change: &str, ground: &str| {
        Replaced::parse(&format!(
            "[[replaced]]\ntest = \"{SOURCE}::it_runs\"\nchange = \"{change}\"\n{ground}\n\
             reason = \"the command is gone\"\n"
        ))
    };
    let sources = |text: &str| Sources::of([("scripts/all.sh".to_owned(), text.to_owned())]);
    let none = sources("xtask verify new-suite");
    let gone = entry("deleted", "words_gone = [\"verify old-suite\"]").unwrap();
    gone.check(&now, &none).unwrap();
    assert!(gone.excuses(&deleted, &was));

    for still in [
        "xtask verify old-suite --all",
        "args([\"verify\", \"old-suite\"])",
        "//! verify\n//! old-suite",
        "\"first\\nverify old-suite\"",
    ] {
        let refused = gone.check(&now, &sources(still)).unwrap_err().to_string();
        assert!(
            refused.ends_with("scripts/all.sh still has \"verify old-suite\""),
            "{still}: {refused}"
        );
    }
    let script = entry("deleted", "words_gone = [\"scripts/all.sh\"]").unwrap();
    let there = script.check(&now, &none).unwrap_err().to_string();
    assert!(there.contains("scripts/all.sh still has"), "{there}");

    for accepting in [
        "#[derive(Debug, Subcommand)] enum Command { Verify(Suite), OldSuite }",
        "#[derive(clap::Subcommand)] enum Command { Verify { old_suite: bool } }",
        "#[derive(Args)] struct Verify { #[command(subcommand)] verify: Suite } \
         #[derive(ValueEnum)] enum Suite { #[value(name = \"old-suite\")] First }",
        "mod inner { #[derive(Parser)] struct Verify { verify: bool, \
         #[arg(long, visible_aliases = [\"old-suite\"])] first: bool } }",
    ] {
        let now = Inventory::of_file("xtask/src/cli.rs", accepting).unwrap();
        let named = gone.check(&now, &none).unwrap_err().to_string();
        assert!(named.contains("still accept each word"), "{named}");
    }
    let other_code = "fn verify() {} enum Suite { OldSuite } struct Run { old_suite: bool } \
         #[derive(Subcommand)] enum Command { /** verify old */ Verify }";
    let now_other = Inventory::of_file("xtask/src/cli.rs", other_code).unwrap();
    gone.check(&now_other, &none).unwrap();

    let option = entry("deleted", "words_gone = [\"--old-option\"]").unwrap();
    option.check(&now, &none).unwrap();
    assert!(!option.excuses(&deleted, &was), "the test never said it");
    let said = read("#[test] fn it_runs() { go(&[\"clean\", \"--old-option\"]); }");
    let gone_option = only(problems(&said, &read("fn go() {}"), &BTreeMap::new()));
    assert!(option.excuses(&gone_option, &said));
    assert!(option.check(&now, &sources("clean --old-option")).is_err());
    let field = "#[derive(Args)] struct Clean { #[arg(long)] old_option: bool }";
    let accepts = Inventory::of_file("src/clean.rs", field).unwrap();
    assert!(option.check(&accepts, &none).is_err());

    let commented = read(
        "/// verify other-suite\n#[test] fn it_runs() { /* verify other-suite */ go(\"new\"); }",
    );
    let gone_too = only(problems(&commented, &read("fn go() {}"), &BTreeMap::new()));
    let other = entry("deleted", "words_gone = [\"verify other-suite\"]").unwrap();
    other.check(&now, &none).unwrap();
    assert!(!other.excuses(&deleted, &was), "the test never said it");
    assert!(
        !other.excuses(&gone_too, &commented),
        "only its comments said it"
    );
    let one_of_two = "words_gone = [\"verify old-suite\", \"verify other-suite\"]";
    assert!(!(entry("deleted", one_of_two).unwrap()).excuses(&deleted, &was));

    for (text, because) in [
        ("", "shorter than 4 characters"),
        (" - ", "shorter than 4 characters"),
        ("a b", "shorter than 4 characters"),
        ("verify", "neither two words, a path nor an option"),
        ("-verify", "neither two words, a path nor an option"),
        ("- verify", "neither two words, a path nor an option"),
    ] {
        let refused = entry("deleted", &format!("words_gone = [\"{text}\"]"));
        let why = refused.unwrap_err().to_string();
        assert!(why.contains(because), "{why}");
    }
    let empty = entry("deleted", "words_gone = []").unwrap();
    let why = empty.check(&now, &none).unwrap_err().to_string();
    assert!(why.ends_with("names no words"), "{why}");
    let still_there = entry("not_run", "words_gone = [\"verify old-suite\"]").unwrap();
    assert!(still_there.check(&now, &none).is_err());
    let two = "words_gone = [\"verify old-suite\"]\ncode_gone = [\"old_suite\"]";
    assert!(entry("deleted", two).is_err(), "an entry has one ground");
}

#[test]
fn words_are_looked_for_in_sources_workflows_documents_and_command_lists() {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    let git = |args: &[&str]| {
        let mut git = std::process::Command::new("git");
        git.current_dir(root)
            .args(["-c", "user.name=t", "-c", "user.email=t@t"]);
        assert!(
            git.args(args).output().unwrap().status.success(),
            "{args:?}"
        );
    };
    git(&["init", "-q"]);
    let words = Phrase::try_from("verify old-suite".to_owned()).unwrap();
    let list = "results/kept-answers/options.toml";
    let write = |path: &str, text: &str| {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write(list, "ask = []\n");
    for history in [
        "CHANGELOG.md",
        "results/kept-tests/replaced.toml",
        "results/fuzz/a.json",
    ] {
        write(history, "verify old-suite\n");
    }
    for live in [
        ".github/workflows/ci.yml",
        "docs/a.md",
        "tests/a.rs",
        "justfile",
        list,
    ] {
        write(live, "run: xtask verify old-suite\n");
        git(&["add", "-A"]);
        git(&["commit", "-qm", "with"]);
        let sources = Sources::at(root, "HEAD").unwrap();
        assert_eq!(sources.find(&words), Some(live));
        write(live, "run: xtask verify new-suite\n");
        git(&["add", "-A"]);
        git(&["commit", "-qm", "without"]);
        assert_eq!(Sources::at(root, "HEAD").unwrap().find(&words), None);
    }
}

#[test]
fn a_condition_ci_meets_does_not_switch_a_test_off() {
    let runs = |attribute: &str| {
        let read = inventory(&format!("{attribute} #[test] fn t() {{ assert!(go()); }}"));
        read.tests[&id("t")].runs.in_ci()
    };
    for on in [
        "",
        "#[cfg(all(any(target_os = \"linux\", windows), not(miri)))]",
        "#[cfg(debug_assertions)]",
        "#[cfg_attr(windows, ignore)]",
    ] {
        assert!(runs(on), "{on}");
    }
    for off in [
        "#[ignore]",
        "#[cfg(not(debug_assertions))]",
        "#[cfg_attr(debug_assertions, ignore = \"slow\")]",
        "#[cfg(windows)]",
    ] {
        assert!(!runs(off), "{off}");
    }
}
