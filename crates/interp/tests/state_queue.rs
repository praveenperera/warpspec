//! TLC's state queue writes a full page of 8,192 states once another state comes, and reads it
//! back with every stored lazy set listed. An operation that fails on the lazy set can pass on
//! the listed one. Answers are TLC's (tla2tools.jar, one worker)

use warpspec_interp::{Limits, Options, Report, Stop, Verdict, check};

/// What the step from the first state does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum First {
    Steps,
    Errs,
}

use First::{Errs, Steps};

/// A search from `states` initial states that hold `set`, where only the first can take a step,
/// and only if `member \in part` can be decided
fn search(
    states: u64,
    set: &str,
    (member, part): (&str, &str),
    view: &str,
) -> Result<Report, Stop> {
    let dir = tempfile::tempdir().expect("a spec directory");
    let (spec, config) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
    let text = format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, s\n\
         Init == x \\in 1..{states} /\\ s = {set}\n\
         Next == x = 1 /\\ ~({member} \\in {part}) /\\ x' = 0 /\\ s' = s\nV == x\n====\n"
    );
    std::fs::write(&spec, text).expect("a spec");
    std::fs::write(&config, format!("INIT Init\nNEXT Next\n{view}")).expect("a cfg");
    let options = Options {
        no_deadlock: true,
        ..Options::default()
    };
    check(&spec, &config, &options, Limits::default())
}

#[test]
fn a_stored_set_is_listed_once_the_queue_wrote_its_page() {
    let strings = r#"{"a", "b"}"#;
    let mut wrong = Vec::new();
    for (set, member, part, [queued, written]) in [
        ("SUBSET {1}", strings, "s", [Errs, Steps]),
        (r"(SUBSET {1}) \cup {{2}}", strings, "s", [Errs, Steps]),
        (r"(SUBSET {1}) \ {{2}}", strings, "s", [Errs, Steps]),
        ("UNION {SUBSET {1}}", strings, "s", [Errs, Steps]),
        ("<<SUBSET {1}>>", strings, "s[1]", [Errs, Steps]),
        // either form of these gives one answer
        (r"(SUBSET {1}) \cap {{}, {1}}", strings, "s", [Steps, Steps]),
        (r"{e \in SUBSET {1} : TRUE}", strings, "s", [Steps, Steps]),
        ("[{1} -> {1}]", r#"[i \in {1} |-> "a"]"#, "s", [Errs, Errs]),
        ("[a : {1}]", r#"[a |-> "a"]"#, "s", [Errs, Errs]),
        (r"{1} \X {1}", r#"<<1, "a">>"#, "s", [Errs, Errs]),
        ("1..2", r#""a""#, "s", [Errs, Errs]),
    ] {
        for (states, want) in [(8192, queued), (8193, written)] {
            let report = search(states, set, (member, part), "")
                .unwrap_or_else(|stop| panic!("{set} in {states} states: {stop:?}"));
            let found = match report.verdict {
                Verdict::Passed => Steps,
                _ => Errs,
            };
            let count = match want {
                Steps => states + 1,
                Errs => states,
            };
            if (found, report.stats.generated, report.stats.distinct) != (want, count, count) {
                wrong.push(format!("{set} in {states} states: {found:?}, not {want:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A VIEW can leave a stored filter unlisted until the queue writes it
#[test]
fn the_queue_lists_a_filter_the_view_omits() {
    let stored = r"{e \in SUBSET {1} : TRUE}";
    for (states, member) in [(8192, "{2}"), (8193, "{2}"), (8193, r#"{"a", "b"}"#)] {
        let report = search(states, stored, (member, "s"), "VIEW V\n").expect("an answer");
        assert!(matches!(report.verdict, Verdict::Passed), "{member}");
        assert_eq!(report.stats.distinct, states + 1, "{member}");
    }
    let unlistable = r"{n \in Nat : n > 3}";
    let report = search(8192, unlistable, ("2", "s"), "VIEW V\n").expect("a page never written");
    assert!(matches!(report.verdict, Verdict::Passed));
    assert_eq!(report.stats.distinct, 8193);
    match search(8193, unlistable, ("2", "s"), "VIEW V\n") {
        Err(Stop::Unsupported(why)) => {
            assert!(why.contains("a stored filter VIEW omits"), "{why}");
        }
        other => panic!("{other:?}"),
    }
}
