//! The CommunityModules operators TLC computes in Java, against TLC 1.8.0 with
//! CommunityModules (2026.12.04): what each family gives, the error each raises, and where
//! tier 0 refuses rather than answer unlike TLC. Processes run only under
//! startup authority, and only where TLC runs them once, at startup

use std::path::PathBuf;

use warpspec_interp::{
    CapturedInputs, ConfigError, ConfigFault, Limits, Options, Recorded, Report, RunConfig,
    RunGrant, Stop, Verdict, check_with,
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
        .entries()
        .iter()
        .map(|p| match p.values.as_slice() {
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

/// A model with an isolated module path and working directory for the TLC oracle
struct Model {
    dir: PathBuf,
    name: &'static str,
}

impl Drop for Model {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

impl Model {
    fn new(name: &'static str, body: &str, cfg: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("warpspec-{name}-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let model = Self { dir, name };
        model.write(body);
        std::fs::write(model.dir.join(format!("{name}.cfg")), cfg).unwrap();
        model
    }

    fn write(&self, body: &str) {
        std::fs::write(
            self.dir.join(format!("{}.tla", self.name)),
            format!("---- MODULE {} ----\n{body}\n====\n", self.name),
        )
        .unwrap();
    }

    fn check(&self, grant: impl RunGrant + Send) -> Result<Report, Stop> {
        let p = self.dir.join(format!("{}.tla", self.name));
        check_with(
            &p,
            &p.with_extension("cfg"),
            RunConfig {
                grant,
                options: Options::default(),
                limits: Limits::default(),
            },
        )
    }

    fn compare_tlc(&self, plain: (i32, &str), community: (i32, &str)) {
        let tools = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tools");
        let jar = tools.join("tla2tools.jar");
        let cm = tools.join("CommunityModules-deps.jar");
        if !jar.is_file() || !cm.is_file() {
            eprintln!("skipping live TLC comparison without both pinned jars");
            return;
        }
        // TLC's manifest adds sibling CommunityModules jars even with an explicit -cp
        let isolated = self.dir.join("tla2tools.jar");
        std::fs::copy(jar, &isolated).unwrap();
        for (cp, (exit, line)) in [(vec![&isolated], plain), (vec![&isolated, &cm], community)] {
            let out = std::process::Command::new("java")
                .current_dir(&self.dir)
                .arg("-cp")
                .arg(std::env::join_paths(cp).unwrap())
                .args([
                    "tlc2.TLC", "-workers", "1", "-fp", "0", "-cleanup", self.name,
                ])
                .output()
                .unwrap();
            let text = String::from_utf8_lossy(&out.stdout);
            assert_eq!(out.status.code(), Some(exit), "{text}");
            assert!(text.contains(line), "{text}");
        }
    }
}

#[test]
fn transitive_closure_uses_local_definitions_unless_java_overrides_them() {
    let model = Model::new(
        "TransitiveClosure",
        "EXTENDS TLC\nTC(r) == r\nASSUME PrintT(TC({42}))",
        "",
    );
    let r = model.check(Recorded::default()).unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(printed(&r), ["{42}"]);
    model.compare_tlc((0, "{42}"), (0, "{42}"));

    model.write("EXTENDS TLC\nWarshall(R) == {}\nASSUME PrintT(Warshall({<<1,2>>, <<2,3>>}))");
    let expected = (0, "{<<1, 2>>, <<1, 3>>, <<2, 3>>}");
    model.compare_tlc(expected, expected);
    refusal(model.check(Recorded::default()));
}

/// TLC puts its Java Warshall in place of a definition of that name however the local module
/// writes or inherits it, so none of these may use the text
#[test]
fn a_local_warshall_is_refused_however_it_is_defined() {
    let root = "EXTENDS TransitiveClosure, TLC\nASSUME PrintT(TC({<<1, 2>>, <<2, 3>>}))";
    let instance = "EXTENDS TLC\nT == INSTANCE TransitiveClosure\n\
                    ASSUME PrintT(T!TC({<<1, 2>>, <<2, 3>>}))";
    let closed = (0, "{<<1, 2>>, <<1, 3>>, <<2, 3>>}");
    for (body, local, tlc) in [
        (
            root,
            "LOCAL Warshall(R) == {}\nTC(R) == Warshall(R)",
            closed,
        ),
        (
            root,
            "RECURSIVE Warshall(_)\nWarshall(R) == IF R = {} THEN {} ELSE Warshall({})\n\
             TC(R) == Warshall(R)",
            closed,
        ),
        (
            root,
            "Warshall[R \\in {{<<1, 2>>, <<2, 3>>}}] == {}\nTC(R) == Warshall[R]",
            (10, "overridden by the Java method"),
        ),
        (instance, "Warshall(R) == {}\nTC(R) == Warshall(R)", closed),
        (root, "EXTENDS Closures\nTC(R) == Warshall(R)", closed),
    ] {
        let model = Model::new("LocalClosure", body, "");
        for (name, text) in [
            ("TransitiveClosure", local),
            ("Closures", "Warshall(R) == {}"),
        ] {
            std::fs::write(
                model.dir.join(format!("{name}.tla")),
                format!("---- MODULE {name} ----\n{text}\n====\n"),
            )
            .unwrap();
        }
        model.compare_tlc(tlc, tlc);
        refusal(model.check(Recorded::default()));
    }
}

#[test]
fn a_passing_search_never_reads_its_alias_layout() {
    let body = r#"EXTENDS SVG, TLC
G == NodesOfDirectedMultiGraph({1, 2}, {<<1, 2>>}, [algo |-> "Sugiyama",
     view_width |-> 1000, view_height |-> 1800, layering |-> "LONGEST_PATH",
     node_width |-> 96, node_height |-> 96])
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Alias == [p |-> G]"#;
    let model = Model::new("Layout", body, "INIT Init\nNEXT Next\nALIAS Alias\n");
    let r = model.check(Recorded::default()).unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (2, 1, 1)
    );
    assert!(r.trace.is_none());
    let plain = (150, "Cannot find source file for module SVG");
    model.compare_tlc(plain, (0, "2 states generated, 1 distinct states found"));
    model.write(&format!("{body}\nASSUME PrintT(G)"));
    model.compare_tlc(
        plain,
        (0, "<<[x |-> 900, y |-> 454], [x |-> 900, y |-> 909]>>"),
    );
    refusal(model.check(Recorded::default()));
}

/// TLC computes a constant definition nothing uses, and the strings it makes there rank before
/// the search's own. CHOOSE then takes the earlier of two strings, which decides the verdict
#[test]
fn a_string_an_unused_constant_makes_is_ranked_at_startup() {
    let sized = "algo |-> \"Sugiyama\", view_width |-> 1000, node_width |-> 96, node_height |-> 96";
    let layout =
        |opts: &str| format!("NodesOfDirectedMultiGraph({{1, 2}}, {{<<1, 2>>}}, [{sized}{opts}])");
    let dot = |graph: &str| format!("DotDiGraph([{graph}], LAMBDA v : v, LAMBDA e : e)");
    // the module, the unused definition, how the step spells the string, and the string where
    // the definition makes it
    let prefix = "LongestCommonPrefix({\"reviewprefix1\", \"reviewprefix2\"})".to_owned();
    let cut = "SubSeq(\"reviewprefix1\", 1, 12)";
    let height = r#""view_" \o "height""#;
    let layering = r#""layer" \o "ing""#;
    let tall = ", view_height |-> 1800";
    let full = ", view_height |-> 1800, layering |-> \"LONGEST_PATH\"";
    let cases = [
        ("SequencesExt", prefix, cut, Some("reviewprefix")),
        ("SequencesExt", "TRUE".to_owned(), cut, None),
        // an option the layout looks up and does not find
        ("SVG", layout(""), height, Some("view_height")),
        ("SVG", layout(tall), layering, Some("layering")),
        ("SVG", layout(full), r#""layer" \o "s""#, None),
        // a field the graph lacks
        (
            "GraphViz",
            dot("a |-> {1}"),
            r#""no" \o "de""#,
            Some("node"),
        ),
        (
            "GraphViz",
            dot("node |-> {1}"),
            r#""ed" \o "ge""#,
            Some("edge"),
        ),
        ("GraphViz", "TRUE".to_owned(), r#""ed" \o "ge""#, None),
    ];
    let model = Model::new("Ranked", "", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    for (module, unused, spelled, made) in cases {
        model.write(&format!(
            "EXTENDS {module}, Sequences, Naturals\nVARIABLE x\nUnused == {unused}\nInit == x = \"\"\n\
             Next == x' = CHOOSE s \\in {{\"z\" \\o \"z\", {spelled}}} : TRUE\n\
             Inv == x = \"\" \\/ Len(x) = 2"
        ));
        let plain = (150, "Cannot find source file for module");
        let r = model.check(Recorded::default());
        let Some(made) = made else {
            model.compare_tlc(plain, (0, "3 states generated, 2 distinct states found"));
            let r = r.unwrap();
            assert_eq!(r.verdict, Verdict::Passed, "{unused}");
            assert_eq!((r.stats.generated, r.stats.distinct), (3, 2), "{unused}");
            continue;
        };
        let last = format!("x = \"{made}\"");
        model.compare_tlc(plain, (12, &last));
        model.compare_tlc(plain, (12, "2 states generated, 2 distinct states found"));
        // the layout itself is Java's, so its refusal must come before any answer
        if module == "SVG" {
            assert!(refusal(r).contains("Java graph layout"), "{unused}");
            continue;
        }
        let r = r.unwrap();
        let violated = Verdict::Violated {
            invariant: "Inv".into(),
        };
        assert_eq!(r.verdict, violated, "{unused}");
        assert_eq!((r.stats.generated, r.stats.distinct), (2, 2), "{unused}");
        assert!(r.trace.expect("a trace").text.contains(&last), "{unused}");
    }

    model.write(
        "EXTENDS SequencesExt\nVARIABLE x\n\
         Prefix == LongestCommonPrefix({\"reviewprefix1\", \"reviewprefix2\"})\n\
         Init == x = Prefix\nNext == UNCHANGED x\nInv == x = SubSeq(\"reviewprefix1\", 1, 12)",
    );
    let plain = (150, "Cannot find source file for module");
    model.compare_tlc(plain, (0, "2 states generated, 1 distinct states found"));
    let r = model.check(Recorded::default()).unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.generated, r.stats.distinct), (2, 1));
}

#[test]
fn a_failed_nonconstant_substitution_is_a_configuration_error() {
    let model = Model::new(
        "TraceFail",
        "EXTENDS Naturals
CONSTANT N
VARIABLE x
TraceN == x
Init == x = N
Next == UNCHANGED x",
        "CONSTANT N <- TraceN\nINIT Init\nNEXT Next\n",
    );
    let expected = "The configuration file substitutes constant N with non-constant TraceN - specifically: In evaluation, the identifier x is either undefined or not an operator.\nline 5, col 11 to line 5, col 11 of module TraceFail";
    model.compare_tlc((151, expected), (151, expected));
    assert_eq!(
        model.check(Recorded::default()),
        Err(Stop::Config(ConfigError::new(
            ConfigFault::NonConstantReplacement,
            expected
        )))
    );

    model.write(
        "EXTENDS Naturals
CONSTANT N
VARIABLE x
TraceN == x + 1
Init == x = N
Next == UNCHANGED x",
    );
    model.compare_tlc((151, expected), (151, expected));
    assert_eq!(
        model.check(Recorded::default()),
        Err(Stop::Config(ConfigError::new(
            ConfigFault::NonConstantReplacement,
            expected
        )))
    );

    // SpecProcessor suppresses the cause of a Java EvalException
    model.write(
        r#"EXTENDS Naturals, TLC
CONSTANT N
VARIABLE x
TraceN == IF TRUE THEN Assert(FALSE, "bad") ELSE x
Init == x = N
Next == UNCHANGED x"#,
    );
    let expected = "The configuration file substitutes constant N with non-constant TraceN";
    model.compare_tlc((151, expected), (151, expected));
    assert_eq!(
        model.check(Recorded::default()),
        Err(Stop::Config(ConfigError::new(
            ConfigFault::NonConstantReplacement,
            expected
        )))
    );

    model.write(
        r#"EXTENDS Naturals, TLC
CONSTANT N
VARIABLE x
TraceN == IF TRUE THEN Print("effect", 1) ELSE x
Init == x = N
Next == x' = N"#,
    );
    let counts = (0, "2 states generated, 1 distinct states found");
    model.compare_tlc(counts, counts);
    let r = model.check(Recorded::default()).unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(r.prints.values(), vec![vec!["\"effect\"", "1"]; 3]);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (2, 1, 1)
    );
}

#[test]
fn json_and_ndjson_keep_numeric_record_names_as_strings() {
    let model = Model::new("Keys", "", "");
    let json = model.dir.join("data.json");
    let ndjson = model.dir.join("data.ndjson");
    std::fs::write(&json, "{\"0\":42}\n").unwrap();
    std::fs::write(&ndjson, "{\"0\":7}\n").unwrap();
    model.write(&format!(
        r#"EXTENDS Json, TLC
A == JsonDeserialize({json:?})
B == ndJsonDeserialize({ndjson:?})
ASSUME PrintT(<<A, B, A["0"], B[1]["0"]>>)"#
    ));
    let expected = "<<[0 |-> 42], <<[0 |-> 7]>>, 42, 7>>";
    model.compare_tlc((0, expected), (0, expected));
    let r = model.check(effects::read_only()).unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(printed(&r), [expected]);
    refusal(model.check(Recorded::default()));
}

/// TLC leaves a constant unset when its substitution reads a log that is not there, and fails
/// at the first use of it
#[test]
fn a_substitution_reading_a_missing_log_fails_where_it_is_used() {
    let model = Model::new(
        "MissingLog",
        "",
        "CONSTANT C <- Log\nINIT Init\nNEXT Next\n",
    );
    let log = model.dir.join("none.json");
    let body = |init: &str| {
        format!(
            "EXTENDS Json\nCONSTANT C\nVARIABLE x\nLog == JsonDeserialize({log:?})\n\
             Init == x = {init}\nNext == UNCHANGED x"
        )
    };

    model.write(&body("0"));
    let counts = (0, "2 states generated, 1 distinct states found");
    model.compare_tlc(counts, counts);
    let r = model.check(effects::read_only()).unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.generated, r.stats.distinct), (2, 1));

    model.write(&body("C"));
    let cause = format!("{} (No such file or directory)", log.display());
    model.compare_tlc((75, &cause), (75, &cause));
    let r = model.check(effects::read_only()).unwrap();
    let Verdict::InitError { message, .. } = &r.verdict else {
        panic!("{:?}", r.verdict)
    };
    assert!(message.to_string().contains(&cause), "{message}");
    assert_eq!((r.stats.generated, r.stats.distinct), (0, 0));
}

/// A separate process gives IOEnv the trace path without changing other tests' inputs
#[test]
fn trace_n_and_vector_clocks_use_the_log_read_at_startup() {
    use warpspec_interp::{PostconditionHeld, Postconditions};

    let spec = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../corpus/examples/specifications/ewd998/EWD998ChanTrace.tla");
    let log = spec.with_extension("ndjson");
    if std::env::var_os("WARPSPEC_TEST_EWD998").is_none() {
        let scratch = Model::new("TraceLog", "", "");
        let bad = scratch.dir.join("failure.ndjson");
        let mut lines = std::fs::read_to_string(&log)
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect::<Vec<_>>();
        assert_eq!(lines[300].pop(), Some('}'));
        lines[300].push_str(",\"failure\":1}");
        std::fs::write(&bad, lines.join("\n") + "\n").unwrap();
        for file in [log, bad] {
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .arg("--exact")
                .arg(std::thread::current().name().unwrap())
                .env("WARPSPEC_TEST_EWD998", "1")
                .env("JSON", file)
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stdout)
            );
        }
        return;
    }
    let check = |fp, counts, held| {
        let r = check_with(
            &spec,
            &spec.with_extension("cfg"),
            RunConfig {
                grant: effects::read_only(),
                options: Options {
                    fp: Some(fp),
                    ..Options::default()
                },
                limits: Limits::default(),
            },
        )
        .unwrap();
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!((r.stats.generated, r.stats.distinct, r.stats.depth), counts);
        assert!(r.trace.is_none());
        let Postconditions::Ran { outcomes } = r.finalized.unwrap().postconditions else {
            panic!("expected TraceAccepted");
        };
        assert_eq!(outcomes.len(), 1);
        assert_eq!(outcomes[0].name, "TraceAccepted");
        assert_eq!(outcomes[0].held, held);
    };
    if std::env::var_os("JSON").unwrap() == log {
        check(0, (11169, 659, 655), PostconditionHeld::True);
        check(7, (11202, 659, 655), PostconditionHeld::True);
    } else {
        check(0, (9823, 543, 539), PostconditionHeld::False);
    }
}
