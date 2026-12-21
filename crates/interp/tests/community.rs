//! The CommunityModules operators TLC computes in Java, against TLC 1.8.0 with
//! CommunityModules (2026.12.04): what each family gives, the error each raises, and where
//! tier 0 refuses rather than answer unlike TLC. Processes run only under
//! startup authority, and only where TLC runs them once, at startup

use std::path::PathBuf;

use warpspec_interp::{
    CapturedInputs, Limits, Options, Recorded, Report, RunConfig, RunGrant, Stop, Verdict,
    check_with,
};

fn spec(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/specs/{name}.tla"))
}

fn run<C: RunGrant + Send>(name: &str, grant: C) -> Result<Report, Stop> {
    let cfg = spec(name).with_extension("cfg");
    let config = RunConfig {
        grant,
        limits: Limits::default(),
        options: Options::default(),
    };
    check_with(&spec(name), &cfg, config)
}

/// The lines PrintT printed, each one value
fn printed(r: &Report) -> Vec<&str> {
    r.prints
        .iter()
        .map(|p| match p.as_slice() {
            [v] => v.as_str(),
            other => panic!("expected PrintT's one value, got {other:?}"),
        })
        .collect()
}

fn refusal(r: Result<Report, Stop>) -> String {
    match r {
        Err(Stop::Unsupported(m)) => m,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

#[test]
fn pure_operators_print_as_tlc_prints_them() {
    // IOUtils reads the environment as it initializes, which a recorded run takes from
    // what its caller captured
    let captured = CapturedInputs::with_environment(vec![("K".into(), "v".into())]);
    let r = run("CommunityPure", Recorded::with_inputs(captured)).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (2, 3));
    // TLC's output, line for line
    assert_eq!(
        printed(&r),
        [
            r#"<<m1, "m1", TRUE, TRUE>>"#,
            r#"<<"zz", "aa", "mm">>"#,
            "{<<1, 2, 3>>, <<1, 3, 2>>, <<2, 1, 3>>, <<2, 3, 1>>, <<3, 1, 2>>, <<3, 2, 1>>}",
            r#"<<42, -7, "007">>"#,
            r#""<<1, {1, 2}, <<\"s\">>>>""#,
            r#""{\"b\":[true],\"a\":[1,\"x\"]}""#,
            r#""[1,{\"k\":2}]""#,
            r#""{\"k\":1,\"j\":\"v\"}""#,
            r#"<<"{\"a\":1}", "[1,2]">>"#,
            "TRUE",
            r#""<g><rect x='1' fill='red' y='2' width='3' height='4'></rect><text x='0' y='0'>t<</text></g>""#,
            "[x |-> 10, y |-> 15]",
            "[x |-> 2, y |-> 5]",
            "<<162, 97, 97, 130, 1, 97, 101, 97, 98, 34>>",
            r#"[b |-> {m1}, a |-> <<1, "e">>]"#,
            r#""unset""#,
        ]
    );
}

#[test]
fn processes_in_assumes_run_once_each_as_tlc_runs_them() {
    let r = run("CommunityExec", effects::startup()).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    assert_eq!(
        printed(&r),
        [
            "4",
            "TRUE",
            r#"[exitValue |-> 0, stdout |-> "hi\n", stderr |-> ""]"#,
            r#""v2\n""#,
            r#""err\n""#,
            r#""a-7\n""#,
            r#""\n""#,
        ]
    );
}

#[test]
fn a_recorded_check_refuses_the_first_process() {
    // a recorded run reaches no host, whatever inputs it was given
    let captured = CapturedInputs::with_environment(Vec::new());
    let m = refusal(run("CommunityExec", Recorded::with_inputs(captured)));
    assert!(m.contains("IOUtils!IOExec"), "{m}");
    assert!(m.contains("may not change the host"), "{m}");
}

#[test]
fn a_process_for_each_state_is_refused() {
    let m = refusal(run("CommunityExecState", effects::startup()));
    assert!(m.contains("IOUtils!IOExec"), "{m}");
    assert!(m.contains("for each state"), "{m}");
}

/// TLC prints a record as built until something normalizes it, and builds a record set's
/// members and a function's records in the order of their names (TLC 2026.11.28: 2 states
/// generated, 1 distinct)
#[test]
fn tostring_of_records_in_names_order_prints_as_tlc_prints_it() {
    let r = run("CommunityRecordInOrder", Recorded::default()).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    let rec = r#""[a |-> 2, b |-> 1]""#;
    let json = r#""{\"a\":2,\"b\":1}""#;
    assert_eq!(
        printed(&r),
        [
            r#"<<"a", "b">>"#,
            rec,
            rec,
            json,
            json,
            r#""{[a |-> 2, b |-> 1]}""#,
            r#""<<[a |-> 2, b |-> 1]>>""#,
            r#""[a |-> 2, b |-> 3]""#,
            rec,
            r#""{[a |-> 2, b |-> 1]}""#,
            rec,
            r#""[a |-> 1, b |-> 1]""#,
            // the invariant's, on the one state
            rec,
        ]
    );
}

/// A record written out of TLC's order of its names prints, and converts to JSON, as
/// written until something normalizes it, while a record set's members and a state print
/// normalized (TLC 2026.11.28: 2 states generated, 1 distinct)
#[test]
fn a_record_written_out_of_names_order_prints_as_tlc_prints_it() {
    let r = run("CommunityRecordOrder", Recorded::default()).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    assert_eq!(
        printed(&r),
        [
            r#""[a |-> 2, b |-> 1]""#,
            r#""[b |-> 1, a |-> 2]""#,
            r#""{\"b\":1,\"a\":2}""#,
            "[a |-> 2, b |-> 1]",
            r#""{[b |-> 1, a |-> 2]}""#,
            r#""<<[b |-> 1, a |-> 2]>>""#,
            r#""{[a |-> 2, b |-> 1]}""#,
            r#""[b |-> 3, a |-> 2]""#,
            // the invariant's, on the one state
            r#""[a |-> 2, b |-> 1]""#,
        ]
    );
}

/// A record literal's written order survives comparisons, sets, sequences, EXCEPT and @@ as
/// TLC's does (TLC 2026.11.28: 3 states generated, 2 distinct)
#[test]
fn tostring_of_a_written_record_prints_as_tlc_prints_it() {
    let r = run("RecordWrittenOrder", Recorded::default()).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (2, 3));
    assert_eq!(
        printed(&r),
        [
            r#""{[b |-> 1, a |-> 2], [b |-> 2, a |-> 1]}""#,
            "TRUE",
            r#""[b |-> 1, a |-> 2]""#,
            r#""[b |-> 1, a |-> 2]""#,
            "TRUE",
            r#""[b |-> 1, a |-> 2]""#,
            "FALSE",
            r#""<<[b |-> 1, a |-> 2], [b |-> 2, a |-> 2]>>""#,
            "2",
            r#""<<[b |-> 1, a |-> 2]>>""#,
            r#""[b |-> 1, a |-> 2]""#,
            r#""[b |-> 1, a |-> 5]""#,
            r#""[b |-> 1, a |-> 2, c |-> 3]""#,
            r#""[b |-> 1, a |-> 2]""#,
            r#""1""#,
            r#""[b |-> 1, a |-> 2]""#,
            r#""[b |-> 1, a |-> 0]""#,
            r#""[b |-> 7, a |-> 2]""#,
            r#""[b |-> 7, a |-> 0]""#,
        ]
    );
}

/// ToJson writes a record's fields in the order it was written, as TLC's does (TLC
/// 2026.11.28: 2 states generated, 1 distinct)
#[test]
fn json_of_a_record_follows_its_written_order() {
    let r = run("CommunityRecordJsonOrder", Recorded::default()).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    assert_eq!(
        printed(&r),
        [r#""{\"a\":2,\"b\":1}""#, r#""{\"b\":1,\"a\":2}""#]
    );
}

/// Records written in TLC's order of their names convert to JSON as TLC converts them, at
/// startup and in the invariant (TLC 2026.11.28: 2 states generated, 1 distinct)
#[test]
fn a_record_written_in_tlcs_order_converts_to_json_as_tlc_does() {
    let r = run("CommunityJsonInOrder", Recorded::default()).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    let json = r#""{\"a\":2,\"b\":1}""#;
    assert_eq!(
        printed(&r),
        [
            r#"<<"a", "b">>"#,
            json,
            json,
            r#""[{\"a\":2,\"b\":1}]""#,
            r#""{\"a\":2,\"b\":3}""#,
            json,
            r#""<<1, {1, 2}, <<\"s\">>>>""#,
            // the invariant's, on the one state
            json,
        ]
    );
}

#[test]
fn each_family_raises_the_error_tlc_raises() {
    // TLC stops on each with an evaluation error in the ASSUME (exit 10)
    let cases = [
        (1, r#"atoi of "x""#),
        (2, "ChiSquare"),
        (
            3,
            "FromCBOR: the initial byte 0xff is not well-formed at byte 0",
        ),
        (4, "TLCModelValue of a non-string 1"),
        (5, "IOExec of an empty command"),
        (6, "missing-community.json"),
        (7, "SVGElemToString"),
        (8, "Format specifier '%1$s'"),
    ];
    let dir = std::env::temp_dir().join(format!("warpspec-community-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("make a cfg directory");
    for (case, want) in cases {
        let cfg = dir.join(format!("CommunityErrors{case}.cfg"));
        std::fs::write(
            &cfg,
            format!("CONSTANT Case = {case}\nINIT Init\nNEXT Next\n"),
        )
        .expect("write the cfg");
        // under Perform too, as each fails before it would start a process or write
        let r = check_with(
            &spec("CommunityErrors"),
            &cfg,
            RunConfig {
                grant: effects::startup(),
                limits: Limits::default(),
                options: Options::default(),
            },
        );
        match r {
            Ok(Report {
                verdict: Verdict::Assumption { message, .. },
                ..
            }) => assert!(message.contains(want), "case {case}: {message}"),
            other => panic!("case {case}: expected TLC's error, got {other:?}"),
        }
    }
    assert!(!std::path::Path::new("never-written.csv").exists());
    std::fs::remove_dir_all(&dir).ok();
}

#[path = "support/effects.rs"]
mod effects;
