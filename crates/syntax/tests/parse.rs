//! The parser against SANY's verdicts on the fixture modules and the standard modules
//!
//! Each fixture under `tests/fixtures/parse` was run through SANY (tla2tools.jar, revision
//! 40a7882): the ones listed in [`SANY_PARSE_ERRORS`] are the ones SANY rejects while parsing,
//! and every other fixture gets past SANY's parser (a few then fail its semantic checks)

use std::fs;
use std::path::Path;

use warpspec_syntax::ast::{AssumeProveOrExpr, DefKind, ExprKind, Fact, Proof, Theorem, Unit};
use warpspec_syntax::{Phase, parse};

/// Fixtures SANY's parser rejects
const SANY_PARSE_ERRORS: &[&str] = &[
    "BulletInsideParens",
    "FairnessAlone",
    "JunctionElseLeft",
    "LabelNoName",
    "MinusPrefixDecl",
    "MissingEnd",
    "OpArgBare",
    "PrecAndOr",
    "PrecEqChain",
    "PrecImplies",
    "PrecInIn",
    "PrecPrefixAfterExpr",
    "PrecSubsetBackslash",
    "PrecTimesNeg",
    "PrecUnionMinus",
    "ProofBadLevel",
    "StepOutsideProof",
    "StringBadEscape",
    "TimesAsArg",
    "TrailingOp",
    "TwoExprs",
    "UnterminatedComment",
];

fn fixtures() -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/parse");
    let mut out: Vec<(String, String)> = fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "tla"))
        .map(|path| {
            let name = path.file_stem().unwrap().to_string_lossy().into_owned();
            (name, fs::read_to_string(&path).unwrap())
        })
        .collect();
    out.sort();
    out
}

#[test]
fn fixtures_match_sany_parse_verdicts() {
    let all = fixtures();
    assert_eq!(all.len(), 63);
    let mut mismatches = Vec::new();
    for (name, src) in &all {
        let expect_error = SANY_PARSE_ERRORS.contains(&name.as_str());
        match parse(name, src) {
            Ok(module) => {
                assert_eq!(&*module.name.name, name.as_str());
                if expect_error {
                    mismatches.push(format!("{name}: parsed, SANY rejects"));
                }
            }
            Err(err) => {
                assert_eq!(err.phase, Phase::Parse);
                assert_eq!(err.module, *name);
                if !expect_error {
                    mismatches.push(format!("{name}: {err}"));
                }
            }
        }
    }
    assert!(mismatches.is_empty(), "{mismatches:#?}");
}

#[test]
fn standard_modules_parse() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib");
    let mut names = Vec::new();
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
        let src = fs::read_to_string(&path).unwrap();
        let module = parse(&name, &src).unwrap_or_else(|err| panic!("{err}"));
        assert_eq!(&*module.name.name, name.as_str());
        names.push(name);
    }
    names.sort();
    assert_eq!(names.len(), 21);
    assert_eq!(&names[..4], ["Bags", "FiniteSets", "Integers", "Json"]);
}

#[test]
fn precedence_and_junctions_shape_the_tree() {
    let src = "---- MODULE Shape ----\n\
               A == 1 + 2 * 3\n\
               B == /\\ TRUE\n     /\\ \\/ FALSE\n        \\/ TRUE\n\
               ====\n";
    let module = parse("Shape", src).unwrap();
    let bodies: Vec<&ExprKind> = module
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Def(def) => match &def.kind {
                DefKind::Op { body, .. } => Some(&body.kind),
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(bodies.len(), 2);

    // `*` binds tighter than `+`
    let ExprKind::Infix(plus, _, right) = bodies[0] else {
        panic!("{:?}", bodies[0]);
    };
    assert_eq!(&*plus.name, "+");
    let ExprKind::Infix(times, _, _) = &right.kind else {
        panic!("{right:?}");
    };
    assert_eq!(&*times.name, "*");

    // the disjunction list is the second conjunct
    let ExprKind::Conj(items) = bodies[1] else {
        panic!("{:?}", bodies[1]);
    };
    assert_eq!(items.len(), 2);
    let ExprKind::Disj(disjuncts) = &items[1].kind else {
        panic!("{:?}", items[1]);
    };
    assert_eq!(disjuncts.len(), 2);
}

#[test]
fn errors_carry_sany_positions() {
    let src = "---- MODULE Bad ----\nA == 1 +\n====\n";
    let err = parse("Bad", src).unwrap_err();
    let range = err.range.expect("a located error");
    // SANY: Encountered "====" at line 3, column 1
    assert_eq!(
        (range.begin_line, range.begin_col, err.module.as_str()),
        (3, 1, "Bad")
    );
}

/// Small modules whose verdicts and error positions were taken from SANY: `None` when SANY
/// accepts the module, else the phase and the line and column it reports
/// What SANY reports for a module: the phase, line and column of its first error
type SanyError = (Phase, u32, u32);

const SANY_CASES: &[(&str, &str, Option<SanyError>)] = &[
    // SANY tests the spelling `\X`/`\times`, so `×` may be an operator argument
    ("UniTimes", "F(G(_, _)) == TRUE\nX == F(×)", None),
    // and the spelling `\in`, so `∈` may come before the colon
    ("UniIn", "X == {1 ∈ {1} : x ∈ {1}}", None),
    (
        "AsciiIn",
        "X == {1 \\in {1} : x \\in {1}}",
        Some((Phase::Parse, 2, 17)),
    ),
    ("BoxMatch", "THEOREM []ASSUME TRUE []PROVE TRUE", None),
    // the binding `\in` is not an operator, so the label check uses `\/`
    (
        "LabelQuant",
        "X == ~ tag :: FALSE \\/ \\E y \\in {TRUE} : y",
        Some((Phase::Parse, 2, 8)),
    ),
    (
        "LabelParams",
        "X == ~ tag(y) :: FALSE \\/ \\E y \\in {TRUE} : y",
        Some((Phase::Parse, 2, 8)),
    ),
    (
        "StarStep",
        "THEOREM TRUE\n<1>a. TRUE OBVIOUS\n<1> QED BY <*>a",
        None,
    ),
    // SANY's parser takes these and its semantic pass rejects them
    ("BracketBare", "X == [TRUE]", Some((Phase::Semantic, 2, 6))),
    (
        "FairLambda",
        "VARIABLE v\nX == WF_v(LAMBDA x: x)",
        Some((Phase::Semantic, 3, 11)),
    ),
    ("UseModuleIf", "USE MODULE IF", Some((Phase::Parse, 2, 12))),
    // the syntax error comes before the lexer reaches the bad string
    (
        "LexAfterSyntax",
        "THEOREM (TRUE TRUE)\nTHEOREM \"a\\q\"",
        Some((Phase::Parse, 2, 15)),
    ),
    // a bad escape is reported at the escaped character, tab stops applied
    ("BadEscape", "A == \"a\\qb\"", Some((Phase::Parse, 2, 9))),
    ("TabEscape", "A == \"a\\\tb\"", Some((Phase::Parse, 2, 16))),
    // and a definition marker before the error does not hide it
    (
        "DefThenLex",
        "A == TRUE\nTHEOREM (TRUE TRUE)\nTHEOREM \"a\\q\"",
        Some((Phase::Parse, 3, 15)),
    ),
    // a semantic error waits until the whole module has parsed
    (
        "DeferBracket",
        "X == [TRUE]\nTHEOREM (TRUE TRUE)",
        Some((Phase::Parse, 3, 15)),
    ),
    (
        "DeferFair",
        "VARIABLE v\nX == WF_v(LAMBDA x: x)\nTHEOREM (TRUE TRUE)",
        Some((Phase::Parse, 4, 15)),
    ),
    (
        "SubBracket",
        "X == [TRUE]_[TRUE]",
        Some((Phase::Semantic, 2, 13)),
    ),
    // SANY's parser takes a named step with an implicit level; its semantic pass rejects it
    (
        "StarNamed",
        "THEOREM TRUE\n<1> TRUE OBVIOUS\n<*>a. TRUE OBVIOUS\n<1> QED",
        None,
    ),
    // a bare bracket makes function application the last operator, which binds tighter than
    // `~`, so the label stands and the bracket fails in the semantic pass
    (
        "LabelBracket",
        "X == ~tag :: FALSE \\/ [TRUE]",
        Some((Phase::Semantic, 2, 23)),
    ),
    // SANY's generator stops at the outer of two nested bare brackets
    (
        "NestedBracket",
        "X == [[TRUE]]",
        Some((Phase::Semantic, 2, 6)),
    ),
    // and the outer bracket also comes before an operator as a fairness action inside it
    (
        "BracketFair",
        "VARIABLE v\nX == [WF_v(LAMBDA x: x)]",
        Some((Phase::Semantic, 3, 6)),
    ),
    // an action can't be attached to a bare bracket after `WF_`, as with a name
    (
        "FairBracket",
        "X == WF_[TRUE](TRUE)",
        Some((Phase::Parse, 2, 6)),
    ),
    // `UNION` and `SUBSET` rank with `\cup` and `\cap` and associate with nothing, so SANY
    // 2026.12.01 rejects an operand of theirs followed by one of those (older SANYs took it
    // as `(UNION A) \cup B`); parenthesized, or with nothing after, it parses
    (
        "UnionCup",
        "X == UNION {{3}} \\cup {4}",
        Some((Phase::Parse, 2, 6)),
    ),
    (
        "UnionCupChain",
        "X == {1} \\cup UNION {{3}} \\cup {4}",
        Some((Phase::Parse, 2, 15)),
    ),
    (
        "SubsetCup",
        "X == SUBSET {1} \\cup {{2}}",
        Some((Phase::Parse, 2, 6)),
    ),
    (
        "UnionCap",
        "X == UNION {{3}} \\cap {3}",
        Some((Phase::Parse, 2, 6)),
    ),
    ("CupUnion", "X == {1} \\cup UNION {{3}}", None),
    ("UnionParen", "X == (UNION {{3}}) \\cup {4}", None),
    // the same holds against `\`, so `SUBSET S \ T` needs parentheses either way, while
    // DOMAIN ranks above the set operators and `\X`, `\o` and `..` rank above SUBSET; the
    // whole grid of SUBSET, UNION and DOMAIN against each infix set operator matches SANY
    // 2026.12.01 in verdict and tree
    (
        "SubsetSetminus",
        "X == SUBSET {1} \\ {{1}}",
        Some((Phase::Parse, 2, 6)),
    ),
    (
        "UnionSetminus",
        "X == UNION {{1}} \\ {1}",
        Some((Phase::Parse, 2, 6)),
    ),
    ("SetminusSubset", "X == {{1}} \\ SUBSET {1}", None),
    ("SubsetSetminusParen", "X == SUBSET ({1} \\ {2})", None),
    (
        "DomainRange",
        "X == DOMAIN <<1>> .. 2",
        Some((Phase::Parse, 2, 6)),
    ),
    ("DomainSetminus", "X == DOMAIN <<1>> \\ {2}", None),
    ("SubsetTimes", "X == SUBSET {1} \\X {2}", None),
    ("SubsetIn", "X == SUBSET {1} \\in {{}}", None),
];

/// Modules that end inside a string: at the end of the text, JavaCC reports one column
/// past the last character, or column 0 of the next line after a line break
const SANY_EOF_CASES: &[(&str, &str, Option<SanyError>)] = &[
    ("EofString", "X == \"abc", Some((Phase::Parse, 2, 10))),
    ("EofEscape", "X == \"abc\\q", Some((Phase::Parse, 2, 12))),
    ("EofNewline", "X == \"abc\n", Some((Phase::Parse, 3, 0))),
    ("LineEscape", "X == \"abc\\q\n", Some((Phase::Parse, 2, 11))),
];

#[test]
fn small_modules_match_sany_verdicts_and_positions() {
    let mut mismatches = Vec::new();
    let modules = SANY_CASES
        .iter()
        .map(|&(name, body, expected)| {
            (
                name,
                format!("---- MODULE {name} ----\n{body}\n====\n"),
                expected,
            )
        })
        .chain(SANY_EOF_CASES.iter().map(|&(name, body, expected)| {
            (name, format!("---- MODULE {name} ----\n{body}"), expected)
        }));
    for (name, src, expected) in modules {
        let got = match parse(name, &src) {
            Ok(_) => None,
            Err(err) => {
                let range = err.range.expect("a located error");
                Some((err.phase, range.begin_line, range.begin_col))
            }
        };
        if got != expected {
            mismatches.push(format!("{name}: got {got:?}, SANY {expected:?}"));
        }
    }
    assert!(mismatches.is_empty(), "{mismatches:#?}");
}

#[test]
fn proof_trees_keep_what_semantic_analysis_needs() {
    let src = "---- MODULE Proofs ----\n\
               THEOREM []ASSUME TRUE PROVE TRUE\n\
               THEOREM TRUE\n<1>a. TRUE OBVIOUS\n<01> QED BY <*>a\n\
               ====\n";
    let module = parse("Proofs", src).unwrap();
    let theorems: Vec<&Theorem> = module
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Theorem(theorem) => Some(&**theorem),
            _ => None,
        })
        .collect();
    assert_eq!(theorems.len(), 2);

    // SANY reports the mismatched `[]ASSUME ... PROVE` in its semantic pass
    let AssumeProveOrExpr::AssumeProve(ap) = &theorems[0].body else {
        panic!("{:?}", theorems[0].body);
    };
    assert_eq!((ap.boxed, ap.box_prove), (true, false));

    // numbered steps are canonical, so `<1>a.` defines `<1>a` and `<*>a` names it, while a
    // bare `<01>` keeps its spelling
    let Some(Proof::Steps { steps, .. }) = &theorems[1].proof else {
        panic!("{:?}", theorems[1].proof);
    };
    let labels: Vec<&str> = steps.iter().map(|step| &*step.label.name).collect();
    assert_eq!(labels, ["<1>a", "<01>"]);
    let written: Vec<&str> = steps.iter().map(|step| &*step.written).collect();
    assert_eq!(written, ["<1>a.", "<01>"]);
    let Some(Proof::By(by)) = &steps[1].proof else {
        panic!("{:?}", steps[1].proof);
    };
    let [Fact::Expr(fact)] = by.facts.as_slice() else {
        panic!("{:?}", by.facts);
    };
    let ExprKind::Name(id) = &fact.kind else {
        panic!("{fact:?}");
    };
    assert_eq!(&*id.simple().expect("a plain name").name, "<1>a");
}
