//! TLC model configs: every config in the repo's specs and corpus parses, representative ones
//! parse to the exact entries TLC reads, and malformed ones fail at the right place

use std::fs;
use std::path::{Path, PathBuf};

use warpspec_syntax::Phase;
use warpspec_syntax::cfg::{self, Config, Constant, ErrorKind, Name, Value};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("the crate is in the repository")
        .to_path_buf()
}

fn configs(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries =
        fs::read_dir(dir).unwrap_or_else(|err| panic!("cannot read {}: {err}", dir.display()));
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            configs(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "cfg") {
            out.push(path);
        }
    }
}

fn parse_repo(path: &str) -> Config {
    cfg::parse_file(&repo().join(path)).unwrap_or_else(|err| panic!("{path}: {err}"))
}

fn names(list: &[Name]) -> Vec<&str> {
    list.iter().map(Name::as_str).collect()
}

fn name(n: &Option<Name>) -> Option<&str> {
    n.as_ref().map(Name::as_str)
}

fn model(m: &str) -> Value {
    Value::Model(m.to_owned())
}

/// Every entry as text, `X = v`, `X = [M] v`, `X <- Y`, `X <- [M] Y` or `F(a, b) = v`
fn entries(config: &Config) -> Vec<String> {
    config
        .constants
        .iter()
        .map(|c| match c {
            Constant::Value {
                name,
                module: None,
                value,
            } => format!("{name} = {value}"),
            Constant::Value {
                name,
                module: Some(m),
                value,
            } => format!("{name} = [{m}] {value}"),
            Constant::Replace {
                name,
                module: None,
                by,
            } => format!("{name} <- {by}"),
            Constant::Replace {
                name,
                module: Some(m),
                by,
            } => format!("{name} <- [{m}] {by}"),
            Constant::Point {
                name,
                args,
                module,
                value,
            } => {
                let args: Vec<String> = args.iter().map(Value::to_string).collect();
                let scope = module.as_ref().map_or(String::new(), |m| format!("[{m}] "));
                format!("{name}({}) = {scope}{value}", args.join(", "))
            }
        })
        .collect()
}

#[test]
fn every_repo_config_parses() {
    let root = repo();
    let mut files = Vec::new();
    for dir in ["specs", "corpus/examples"] {
        configs(&root.join(dir), &mut files);
    }
    assert!(
        files.len() >= 400,
        "expected the corpus's configs, found {} (is corpus/examples checked out?)",
        files.len()
    );
    let mut failed: Vec<String> = files
        .iter()
        .filter_map(|f| cfg::parse_file(f).err().map(|e| e.to_string()))
        .collect();
    failed.sort();
    // the Disruptor configs written for Apalache give negative values, which TLC rejects
    // and warpspec reads
    assert!(failed.is_empty(), "{failed:#?}");
    // only the configs with no entries at all, which TLC runs to check ASSUMEs, parse empty
    let mut empty: Vec<String> = files
        .iter()
        .filter(|f| cfg::parse_file(f).is_ok_and(|c| c == Config::default()))
        .map(|f| f.file_name().unwrap().to_string_lossy().into_owned())
        .collect();
    empty.sort();
    assert_eq!(
        empty,
        [
            "AssumeBase.cfg",
            "AssumeFilter.cfg",
            "AssumeLazy.cfg",
            "BlockDagTest.cfg",
            "PrintValues.cfg",
            "QualNative.cfg",
            "QualWrapper.cfg",
            "SmokeEWD998_SC.cfg",
            "TheoremTuple.cfg",
            "TransitiveClosure.cfg",
        ]
    );
}

#[test]
fn substitutions_and_scoped_replacements() {
    let c = parse_repo("specs/regress/SubstScope.cfg");
    assert_eq!(entries(&c), ["Seq <- Short", "Step <- [SubstCounter] Two"]);
    assert_eq!(
        c.replacements()
            .map(|(x, y)| (x.as_str(), y.as_str()))
            .collect::<Vec<_>>(),
        [("Seq", "Short")]
    );
    assert_eq!(
        c.scoped_replacements()
            .map(|(m, x, y)| (m.as_str(), x.as_str(), y.as_str()))
            .collect::<Vec<_>>(),
        [("SubstCounter", "Step", "Two")]
    );
    assert_eq!(name(&c.init), Some("Init"));
    assert_eq!(name(&c.next), Some("Next"));
    assert_eq!(names(&c.invariants), ["Inv"]);
    assert_eq!(c.deadlock, Some(false));
    assert!(!c.check_deadlock());
    // the name's range is where it is written: `  Step <-[SubstCounter] Two` on line 3
    let (module, step, two) = c.scoped_replacements().next().unwrap();
    assert_eq!(
        (
            step.range.begin_line,
            step.range.begin_col,
            step.range.end_col
        ),
        (3, 3, 6)
    );
    assert_eq!((module.range.begin_col, module.range.end_col), (11, 22));
    assert_eq!((two.range.begin_col, two.range.end_col), (25, 27));
}

#[test]
fn scoped_values_and_keyword_model_values() {
    let c = parse_repo("specs/regress/ScopedBoth.cfg");
    assert_eq!(
        entries(&c),
        [
            "Tag = {NEXT, INIT}",
            "Val <- [ScopedBothLib] One",
            "Other = [ScopedBothLib] 2",
            "Val = [ScopedBothLib] 5",
        ]
    );
    // a section keyword inside a value is a model value, not a new section
    assert_eq!(
        c.values()
            .map(|(x, v)| (x.as_str(), v.clone()))
            .collect::<Vec<_>>(),
        [("Tag", Value::Set(vec![model("NEXT"), model("INIT")]))]
    );
    assert_eq!(
        c.scoped_values()
            .map(|(m, x, v)| (m.as_str(), x.as_str(), v.clone()))
            .collect::<Vec<_>>(),
        [
            ("ScopedBothLib", "Other", Value::Int(2)),
            ("ScopedBothLib", "Val", Value::Int(5)),
        ]
    );
    assert_eq!(name(&c.init), Some("Init"));
    assert_eq!(c.deadlock, None);
    assert!(c.check_deadlock());
}

/// Values given for one module stay beside the plain ones, each in the order it is written,
/// whichever module or section they are in
#[test]
fn scoped_values_are_kept_apart_in_order() {
    let c = cfg::parse(
        "Main.cfg",
        "CONSTANTS\n  A = 1\n  B = [M]b\n  F <- G\n  C = [N]{1, 2}\n  D = {x}\nCONSTANT E = [M]2\n  T = {NEXT, INIT}\n  N = NEXT\n  V = [M]3\nINIT Init\nNEXT Next\n",
    )
    .unwrap();
    assert_eq!(
        c.values()
            .map(|(x, v)| (x.as_str(), v.clone()))
            .collect::<Vec<_>>(),
        [
            ("A", Value::Int(1)),
            ("D", Value::Set(vec![model("x")])),
            ("T", Value::Set(vec![model("NEXT"), model("INIT")])),
            ("N", model("NEXT")),
        ]
    );
    assert_eq!(
        c.scoped_values()
            .map(|(m, x, v)| (m.as_str(), x.as_str(), v.clone()))
            .collect::<Vec<_>>(),
        [
            ("M", "B", model("b")),
            ("N", "C", Value::Set(vec![Value::Int(1), Value::Int(2)])),
            ("M", "E", Value::Int(2)),
            ("M", "V", Value::Int(3)),
        ]
    );
    assert_eq!(
        c.replacements()
            .map(|(x, y)| (x.as_str(), y.as_str()))
            .collect::<Vec<_>>(),
        [("F", "G")]
    );
    assert_eq!(name(&c.init), Some("Init"));
    assert_eq!(name(&c.next), Some("Next"));
    let err = cfg::parse("Main.cfg", "CONSTANT Val = [M]{1 2}\nINIT Init\n").unwrap_err();
    assert!(err.to_string().contains("Main.cfg"), "{err}");
}

#[test]
fn model_values_symmetry_and_trailing_comments() {
    let c = parse_repo("specs/sym/Paxos/MCPaxos.cfg");
    assert_eq!(name(&c.specification), Some("Spec"));
    assert_eq!(
        entries(&c),
        [
            "a1 = a1",
            "a2 = a2",
            "a3 = a3",
            "v1 = v1",
            "v2 = v2",
            "Acceptor <- MCAcceptor",
            "Value <- MCValue",
            "Quorum <- MCQuorum",
            "Ballot <- MCBallot",
            "None = None",
            "Ballot <- [Voting] MCBallot",
        ]
    );
    assert_eq!(names(&c.invariants), ["Inv1", "Inv2", "Inv3", "Inv4"]);
    assert_eq!(names(&c.properties), ["VotingSpecBar"]);
    assert_eq!(name(&c.symmetry), Some("MCSymmetry"));
}

#[test]
fn trace_config_sections() {
    let c = parse_repo("corpus/examples/specifications/ewd998/EWD998ChanTrace.cfg");
    assert_eq!(name(&c.specification), Some("TraceSpec"));
    assert_eq!(entries(&c), ["N <- TraceN"]);
    assert_eq!(name(&c.view), Some("TraceView"));
    assert_eq!(names(&c.action_constraints), ["TraceNextConstraint"]);
    assert_eq!(names(&c.postconditions), ["TraceAccepted"]);
    // the file ends without a newline after the alias
    assert_eq!(name(&c.alias), Some("TraceAlias"));
}

#[test]
fn periodic_section() {
    let c = parse_repo("corpus/examples/specifications/CCF/tla/consensus/SIMccfraft.cfg");
    assert_eq!(name(&c.periodic), Some("Periodically"));
    assert_eq!(c.deadlock, Some(false));
    assert!(names(&c.properties).contains(&"CommittedLogAppendOnlyProp"));
}

#[test]
fn rl_reward_section() {
    let c = cfg::parse(
        "Calc.cfg",
        "INIT Init\nNEXT Next\nPOSTCONDITION Stats\n_RL_REWARD Reward",
    )
    .unwrap();
    assert_eq!(names(&c.postconditions), ["Stats"]);
    assert_eq!(name(&c.rl_reward), Some("Reward"));
}

#[test]
fn values_of_every_kind() {
    let src = r#"
(* a (* nested *) comment *)
CONSTANTS
  N = 3 \* a trailing comment
  Max = 2147483647
  S = "a 'quoted' string"
  B = FALSE
  E = {}
  T = {1, {}, {a, b}, "x"}
  Neg = -5
  Min = - 2147483648
  Pair = <<1, <<>>, {-1}>>
  F <- G
  I ! D <- H
  Table(1, a) = "one"
  Table({2}, TRUE) = 2
  Table(3) = [Lib] 4
  ++ <- Plus
  J!** <- Times
  \oplus <- Plus
  K <- 3
INVARIANT Inv1 Inv2
INVARIANTS Inv3
CONSTRAINT Bound
ACTION_CONSTRAINTS Step
POSTCONDITION Done
POSTCONDITIONS Checked
_POSSIBLE AtOne Wrap
_POSSIBLE Done
CHECK_DEADLOCK TRUE
INIT NEXT
NEXT Step
"#;
    let c = cfg::parse("Test.cfg", src).unwrap();
    assert_eq!(
        c.values()
            .map(|(x, v)| (x.as_str(), v.clone()))
            .collect::<Vec<_>>(),
        [
            ("N", Value::Int(3)),
            ("Max", Value::Int(2147483647)),
            ("S", Value::Str("a 'quoted' string".to_owned())),
            ("B", Value::Bool(false)),
            ("E", Value::Set(vec![])),
            (
                "T",
                Value::Set(vec![
                    Value::Int(1),
                    Value::Set(vec![]),
                    Value::Set(vec![model("a"), model("b")]),
                    Value::Str("x".to_owned()),
                ])
            ),
            ("Neg", Value::Int(-5)),
            ("Min", Value::Int(i64::from(i32::MIN))),
            (
                "Pair",
                Value::Tuple(vec![
                    Value::Int(1),
                    Value::Tuple(vec![]),
                    Value::Set(vec![Value::Int(-1)]),
                ])
            ),
        ]
    );
    assert_eq!(
        c.values().map(|(_, v)| v.to_string()).collect::<Vec<_>>()[6..],
        ["-5", "-2147483648", "<<1, <<>>, {-1}>>"]
    );
    assert_eq!(
        entries(&c)[9..],
        [
            "F <- G",
            "I!D <- H",
            "Table(1, a) = \"one\"",
            "Table({2}, TRUE) = 2",
            "Table(3) = [Lib] 4",
            // TLC reads an operator symbol as a name, and a number as a replacement's name
            "++ <- Plus",
            "J!** <- Times",
            "\\oplus <- Plus",
            "K <- 3",
        ]
    );
    // a qualified name spans its parts
    let qualified = c.constants[10].name();
    assert_eq!((qualified.range.begin_col, qualified.range.end_col), (3, 7));
    // a list section given twice adds to the first
    assert_eq!(names(&c.invariants), ["Inv1", "Inv2", "Inv3"]);
    assert_eq!(names(&c.constraints), ["Bound"]);
    assert_eq!(names(&c.action_constraints), ["Step"]);
    assert_eq!(names(&c.postconditions), ["Done", "Checked"]);
    assert_eq!(names(&c.possible), ["AtOne", "Wrap", "Done"]);
    // a single-name section takes the name after it even when it is a keyword
    assert_eq!(name(&c.init), Some("NEXT"));
    assert_eq!(name(&c.next), Some("Step"));
    assert_eq!(c.deadlock, Some(true));
}

/// The error for `src`: its message and where it starts
fn error(src: &str) -> (String, Option<(u32, u32)>) {
    let err = cfg::parse("Bad.cfg", src)
        .expect_err("the config is malformed")
        .diagnostic;
    assert_eq!(err.phase, Phase::Config);
    assert_eq!(err.module, "Bad.cfg");
    (err.message, err.range.map(|r| (r.begin_line, r.begin_col)))
}

#[test]
fn malformed_configs_get_tlcs_message_codes() {
    // the code TLC 2026.11.28 frames each with under -tool
    let cases: &[(&str, ErrorKind, u16)] = &[
        ("CONSTANT N 3\n", ErrorKind::Expected, 5006),
        ("INIT Init\nFOO BAR\n", ErrorKind::Expected, 5006),
        ("CONSTANT N = {1, 2\nINIT Init\n", ErrorKind::Expected, 5006),
        ("CHECK_DEADLOCK 3\n", ErrorKind::Expected, 5006),
        ("TYPE T\n", ErrorKind::Expected, 5006),
        ("NEXT Next\nINIT\n", ErrorKind::MissingName, 5003),
        ("VIEW\n", ErrorKind::MissingName, 5003),
        ("INIT Init\nINIT Init\n", ErrorKind::Twice, 5004),
        // TLC lexes as it parses, so an error before a lexical one is the error
        (
            "INIT Init\nINIT Init\nCONSTANT N = \"abc\n",
            ErrorKind::Twice,
            5004,
        ),
        ("INIT Init\nCONSTANT N = \"abc\n", ErrorKind::Lexical, 5007),
        // TLC reads a repeated section's value before it finds the section repeated
        ("INIT Init\nINIT", ErrorKind::MissingName, 5003),
        (
            "CHECK_DEADLOCK TRUE\nCHECK_DEADLOCK x\n",
            ErrorKind::Expected,
            5006,
        ),
        ("CONSTANT N = \"abc\n", ErrorKind::Lexical, 5007),
        ("CONSTANT N = 99999999999\n", ErrorKind::General, 5002),
    ];
    for &(src, kind, code) in cases {
        let err = cfg::parse("Bad.cfg", src).expect_err("the config is malformed");
        assert_eq!((err.kind, err.kind.tlc_code()), (kind, code), "{src:?}");
    }
    let unread = cfg::parse_file(Path::new("/nonexistent/Missing.cfg")).unwrap_err();
    assert_eq!(unread.kind.tlc_code(), 5001);
}

#[test]
fn malformed_configs_fail_where_they_go_wrong() {
    // each one TLC rejects too
    let cases: &[(&str, &str, (u32, u32))] = &[
        (
            "CONSTANT Val = {1 2}\n",
            "expected `,` or `}` in a value, found 2",
            (1, 19),
        ),
        (
            "Init\n",
            "expected a section keyword such as INIT or CONSTANTS, found Init",
            (1, 1),
        ),
        ("CONSTANTS\n  N 3\n", "expected `=`, found 3", (2, 5)),
        ("CONSTANTS N = \"open\n", "unterminated string", (1, 15)),
        (
            "CONSTANTS N = \"a\\n\"\n",
            "escape sequences are not supported in strings",
            (1, 17),
        ),
        (
            "INIT Init ; NEXT Next\n",
            "unexpected character ';'",
            (1, 11),
        ),
        ("INIT\u{a0}Init\n", "unexpected character '\\u{a0}'", (1, 5)),
        (
            "CHECK_DEADLOCK maybe\n",
            "CHECK_DEADLOCK takes TRUE or FALSE, not maybe",
            (1, 16),
        ),
        (
            "CHECK_DEADLOCK FALSE Next\n",
            "expected a section keyword after CHECK_DEADLOCK's value, found Next",
            (1, 22),
        ),
        (
            "CHECK_DEADLOCK FALSE\nCHECK_DEADLOCK TRUE\n",
            "the section CHECK_DEADLOCK is given twice",
            (2, 1),
        ),
        (
            "INIT Init Init2\n",
            "expected a section keyword after INIT's name, found Init2",
            (1, 11),
        ),
        (
            "INIT Init\nINIT Init2\n",
            "the section INIT is given twice",
            (2, 1),
        ),
        (
            "INIT\nNEXT Next\n",
            "expected a section keyword after INIT's name, found Next",
            (2, 6),
        ),
        (
            "INIT\n",
            "expected a name after INIT, found the end of the file",
            (2, 1),
        ),
        (
            "_PERIODIC P Q\n",
            "expected a section keyword after _PERIODIC's name, found Q",
            (1, 13),
        ),
        (
            "_RL_REWARD R Q\n",
            "expected a section keyword after _RL_REWARD's name, found Q",
            (1, 14),
        ),
        (
            "_RL_REWARD R\n_RL_REWARD S\n",
            "the section _RL_REWARD is given twice",
            (2, 1),
        ),
        (
            "_RL_REWARD\n",
            "expected a name after _RL_REWARD, found the end of the file",
            (2, 1),
        ),
        ("TYPE T\n", "the TYPE section is not supported", (1, 1)),
        (
            "CONSTANT N = 2147483648\n",
            "the number 2147483648 is larger than TLC's largest integer, 2147483647",
            (1, 14),
        ),
        (
            "CONSTANT N = -2147483649\n",
            "the number -2147483649 is smaller than TLC's smallest integer, -2147483648",
            (1, 14),
        ),
        (
            "CONSTANT N = -x\n",
            "expected a number after `-`, found x",
            (1, 15),
        ),
        (
            "CONSTANT N = <<1 2>>\n",
            "expected `,` or `>>` in a value, found 2",
            (1, 18),
        ),
        (
            "CONSTANT N = <<1,\n",
            "expected a value, found the end of the file",
            (2, 1),
        ),
        ("CONSTANT N <- {}\n", "expected a name, found {", (1, 15)),
        (
            "CONSTANT N <- I!D\n",
            "expected a name or a section keyword, found !",
            (1, 16),
        ),
        ("CONSTANT F() = 1\n", "expected a value, found )", (1, 12)),
        ("CONSTANT F(1) <- G\n", "expected `=`, found <-", (1, 15)),
        ("(* open\nINIT Init\n", "unterminated comment", (1, 1)),
        (
            "CONSTANT N = {1,\n",
            "expected a value, found the end of the file",
            (2, 1),
        ),
    ];
    for &(src, message, at) in cases {
        assert_eq!(error(src), (message.to_owned(), Some(at)), "{src:?}");
    }
}

#[test]
fn a_set_is_bounded_as_each_entry_is_read() {
    let limits = cfg::Limits {
        integers: -9..=9,
        set: &|n| match n > 2 {
            true => Err(format!("{n} entries")),
            false => Ok(()),
        },
    };
    let parse = |src: &str| {
        cfg::parse_within("M.cfg", src, limits.clone()).map_err(|e| (e.kind, e.diagnostic.message))
    };
    let oversized = || Err((cfg::ErrorKind::OversizedSet, "3 entries".to_owned()));
    for src in [
        "CONSTANT S = {1, 1, 1}\n",
        "CONSTANT S = {1, {1, 2, 3}}\n",
        "CONSTANT F({1, 2, 3}) = 1\n",
        "CONSTANT S = {1, 2, 3 INIT\n",
        "CONSTANT S = {1, 2, 3}\nCONSTANT T = 10\n",
    ] {
        assert_eq!(parse(src), oversized(), "{src:?}");
    }
    let kind = |src: &str| parse(src).unwrap_err().0;
    assert_eq!(kind("CONSTANT S = {1, 2, 10}\n"), cfg::ErrorKind::General);
    assert_eq!(
        kind("INIT A INIT B CONSTANT S = {1, 2, 3}\n"),
        cfg::ErrorKind::Twice
    );
    for src in ["CONSTANT S = {{1, 2}, {3}}\n", "CONSTANT S = <<1, 2, 3>>\n"] {
        assert_eq!(parse(src).unwrap().constants.len(), 1, "{src:?}");
    }
}

#[test]
fn unreadable_file() {
    let err = cfg::parse_file(Path::new("/nonexistent/Missing.cfg"))
        .unwrap_err()
        .diagnostic;
    assert_eq!(err.phase, Phase::Config);
    assert_eq!(err.module, "Missing.cfg");
    assert_eq!(err.range, None);
    assert!(
        err.message
            .starts_with("cannot read /nonexistent/Missing.cfg")
    );
}
