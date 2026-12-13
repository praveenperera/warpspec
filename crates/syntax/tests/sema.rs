//! The semantic pass against SANY's verdicts, errors and graphs on the fixture modules
//!
//! Every fixture under `tests/fixtures/sema` and the parse fixtures named here were run
//! through SANY (tla2tools.jar, revision 40a7882). The expected errors are SANY's semantic
//! errors in its order, with their locations and messages (whitespace collapsed). The graph
//! sizes are the entry counts of SANY's XMLExporter output for the root module, which the
//! dump renders entry for entry

use std::fs;
use std::path::{Path, PathBuf};

use warpspec_syntax::{Checked, Library, Phase, check_file};

/// A location as `(begin line, begin column, end line, end column)`
type Span = (u32, u32, u32, u32);

/// SANY's semantic errors for the rejected fixtures: the fixture, the location in it, and
/// the message; an error without a location is in SANY's pseudo-module of built-ins
const SANY_ERRORS: &[(&str, Option<Span>, &str)] = &[
    (
        "AssumeProveAsExpr",
        Some((3, 6, 3, 6)),
        "ASSUME/PROVE used where an expression is required.",
    ),
    (
        "AtOutside",
        Some((2, 6, 2, 6)),
        "@ used where its meaning is not defined.",
    ),
    (
        "BoxAssume",
        Some((2, 9, 2, 16)),
        "[]ASSUME matched by PROVE instead of []PROVE",
    ),
    (
        "ConstantArity",
        Some((3, 6, 3, 6)),
        "The operator C requires 1 arguments.",
    ),
    (
        "DefNotOperator",
        Some((3, 9, 3, 9)),
        "DEF clause entry should describe a defined operator.",
    ),
    (
        "DefNotOperator",
        Some((3, 1, 3, 9)),
        "Empty USE or HIDE statement.",
    ),
    (
        "ExprForOperator",
        Some((3, 8, 3, 8)),
        "An expression appears as argument number 1 (counting from 1) to operator 'F', in a position an operator is required.",
    ),
    (
        "ExprForOperator",
        Some((3, 6, 3, 9)),
        "Argument number 1 to operator 'F' should be a 1-parameter operator.",
    ),
    (
        "FunctionArgs",
        Some((3, 6, 3, 15)),
        "Function 'f' is defined with 2 parameters, but is applied to 3 arguments.",
    ),
    (
        "FunctionRedefined",
        Some((3, 1, 3, 17)),
        "Function name `G' already defined or declared.",
    ),
    (
        "HideExpression",
        Some((2, 6, 2, 10)),
        "The only expression allowed as a fact in a HIDE is the name of a theorem, assumption, or step.",
    ),
    (
        "HigherOrderArity",
        Some((4, 8, 4, 8)),
        "Expected arity 1 but found operator of arity 2.",
    ),
    (
        "HigherOrderArity",
        Some((4, 6, 4, 9)),
        "Argument number 1 to operator 'F' should be a 1-parameter operator.",
    ),
    (
        "InstanceBadTarget",
        Some((5, 26, 5, 28)),
        "Identifier 'Foo' is not a legal target of a substitution. A legal target must be a declared CONSTANT or VARIABLE in the module being instantiated. (Also, check for warnings about multiple declarations of this same identifier.)",
    ),
    (
        "InstanceIncomplete",
        Some((6, 6, 6, 6)),
        "Operator name I is incomplete.",
    ),
    (
        "InstanceMissing",
        Some((6, 1, 6, 19)),
        "Substitution missing for symbol N declared at line 3, col 10 to line 3, col 10 of module InstanceMissing and instantiated in module InstanceMissing.",
    ),
    (
        "InstanceOpArity",
        Some((6, 32, 6, 32)),
        "Arity 1 operator (not an expression) is expected to substitute for CONSTANT 'Op'.",
    ),
    (
        "InstanceOpArity",
        None,
        "An operator must be substituted for symbol 'Op', and it must have arity 1.",
    ),
    (
        "InstanceTwice",
        Some((6, 39, 6, 39)),
        "Multiple substitutions for symbol 'N' in substitution.",
    ),
    (
        "LabelDuplicate",
        Some((3, 9, 3, 19)),
        "Duplicate label `l1'.",
    ),
    (
        "LabelInExcept",
        Some((2, 30, 2, 35)),
        "Labels inside EXCEPT clauses are not yet implemented.",
    ),
    (
        "LabelOutside",
        Some((2, 8, 2, 18)),
        "Label not in definition or proof step.",
    ),
    (
        "LabelParamMissing",
        Some((2, 21, 2, 30)),
        "Label l must contain formal parameter `x'.",
    ),
    (
        "LambdaArity",
        Some((3, 6, 3, 6)),
        "Lambda expression with arity 2 used as argument 1 of operator `F', but an operator of arity 1 is required.",
    ),
    (
        "LambdaArity",
        Some((3, 6, 3, 23)),
        "Argument number 1 to operator 'F' should be a 1-parameter operator.",
    ),
    (
        "LambdaAsExpr",
        Some((3, 8, 3, 19)),
        "LAMBDA expression used where an expression is required.",
    ),
    (
        "ModuleNotExtended",
        Some((2, 12, 2, 14)),
        "Module `Foo' used without being extended or instantiated.",
    ),
    (
        "ModuleNotExtended",
        Some((2, 1, 2, 14)),
        "Empty USE or HIDE statement.",
    ),
    (
        "ModuleRedefined",
        Some((4, 1, 5, 4)),
        "Multiply-defined module 'A': this definition or declaration conflicts with the one at line 2, col 1 to line 3, col 4 of module ModuleRedefined.",
    ),
    (
        "NamedImplicitStep",
        Some((3, 1, 3, 5)),
        "<*> and <+> cannot be used for a named step.",
    ),
    (
        "ParamRedefined",
        Some((2, 6, 2, 6)),
        "Multiply-defined symbol 'x': this definition or declaration conflicts with the one at line 2, col 3 to line 2, col 3 of module ParamRedefined.",
    ),
    (
        "RecordFields",
        Some((2, 16, 2, 16)),
        "Non-unique fields in constructor.",
    ),
    (
        "RecursiveArity",
        Some((3, 1, 3, 12)),
        "Definition of F has different arity than its RECURSIVE declaration.",
    ),
    (
        "RecursiveSectionVariable",
        Some((3, 1, 3, 10)),
        "A VARIABLE declaration may not appear within a recursive definition section.",
    ),
    (
        "RecursiveUndefined",
        Some((2, 11, 2, 14)),
        "Symbol F declared in RECURSIVE statement but not defined.",
    ),
    (
        "RecursiveWrongLevel",
        Some((3, 10, 3, 18)),
        "Recursive operator F defined at wrong LET/IN level.",
    ),
    (
        "Redefined",
        Some((3, 1, 3, 6)),
        "Operator F already defined or declared.",
    ),
    (
        "SelectorLabel",
        Some((3, 8, 3, 14)),
        "Cannot find label `nolabel'.",
    ),
    (
        "SelectorOperand",
        Some((3, 8, 3, 8)),
        "Nonexistent operand specified by `argument selector 3'.",
    ),
    (
        "StepAsExpression",
        Some((4, 7, 4, 10)),
        "Step number of non-expression step used as an expression.",
    ),
    (
        "UnknownSymbol",
        Some((2, 7, 2, 7)),
        "Unknown operator: `y'.",
    ),
    (
        "WrongArity",
        Some((3, 7, 3, 12)),
        "The operator F requires 1 arguments.",
    ),
    (
        "NotFollowedByMinus",
        Some((3, 8, 3, 8)),
        "Could not find declaration or definition of symbol '-.'.",
    ),
    (
        "NotFollowedByMinus",
        Some((3, 8, 3, 9)),
        "Couldn't resolve prefix operator symbol `-.'.",
    ),
    (
        "PrecNegNeg",
        Some((3, 6, 3, 6)),
        "Could not find declaration or definition of symbol '-.'.",
    ),
    (
        "PrecNegNeg",
        Some((3, 6, 3, 10)),
        "Couldn't resolve prefix operator symbol `-.'.",
    ),
    (
        "PrimeAfterParen",
        Some((3, 9, 3, 9)),
        "Could not find declaration or definition of symbol '+'.",
    ),
    (
        "PrimeAfterParen",
        Some((3, 7, 3, 11)),
        "Couldn't resolve infix operator symbol `+'.",
    ),
    ("SetEnumIn", Some((2, 7, 2, 7)), "Unknown operator: `x'."),
];

/// Fixtures SANY accepts, with the number of entries its XMLExporter writes for the root module
const SANY_ACCEPTS: &[(&str, usize)] = &[
    ("HigherOrder", 20),
    ("Instances", 30),
    ("LetInstanceOrder", 17),
    ("OpArgToBuiltin", 4),
    ("Proofs", 31),
    ("RecursiveOps", 21),
    ("Selectors", 22),
];

fn fixture(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let sema = dir.join(format!("sema/{name}.tla"));
    if sema.exists() {
        sema
    } else {
        dir.join(format!("parse/{name}.tla"))
    }
}

fn check(name: &str) -> Checked {
    check_file(&fixture(name), &Library::new(Vec::new()))
}

fn collapse(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn rejected_fixtures_report_sany_errors() {
    let mut names: Vec<&str> = SANY_ERRORS.iter().map(|&(name, _, _)| name).collect();
    names.dedup();
    assert_eq!(names.len(), 40);
    let mut mismatches = Vec::new();
    for name in names {
        let expected: Vec<String> = SANY_ERRORS
            .iter()
            .filter(|&&(n, _, _)| n == name)
            .map(|&(_, range, message)| match range {
                Some((bl, bc, el, ec)) => format!("{bl}:{bc}-{el}:{ec} {}", collapse(message)),
                None => format!("--TLA+ BUILTINS-- {}", collapse(message)),
            })
            .collect();
        let checked = check(name);
        assert!(!checked.accepted(), "{name} was accepted");
        assert!(checked.dump().is_none());
        let got: Vec<String> = checked
            .errors()
            .iter()
            .map(|e| {
                assert_eq!(e.phase, Phase::Semantic, "{name}: {e}");
                match e.range {
                    Some(r) => {
                        assert_eq!(e.module, name);
                        format!(
                            "{}:{}-{}:{} {}",
                            r.begin_line,
                            r.begin_col,
                            r.end_line,
                            r.end_col,
                            collapse(&e.message)
                        )
                    }
                    None => format!("{} {}", e.module, collapse(&e.message)),
                }
            })
            .collect();
        if got != expected {
            mismatches.push(format!("{name}:\n  sany {expected:#?}\n  rust {got:#?}"));
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[test]
fn accepted_fixtures_build_sany_sized_graphs() {
    for &(name, entries) in SANY_ACCEPTS {
        let checked = check(name);
        assert!(checked.accepted(), "{name}: {:?}", checked.errors());
        assert_eq!(checked.root(), name);
        let dump = checked.dump().expect("an accepted spec has a dump");
        assert_eq!(dump.len(), entries, "{name}: {dump:#?}");
    }
}

#[test]
fn instance_definitions_follow_sany_hash_table_order() {
    // SANY copies an instantiated module's definitions in the order of its context's Java
    // hash table, whose layout depends on the built-ins every module context starts with
    let checked = check("LetInstanceOrder");
    let dump = checked.dump().expect("accepted");
    let let_in = dump
        .iter()
        .find(|line| line.starts_with("(AssumeNode"))
        .expect("the ASSUME entry");
    let order = [
        "RandomElement",
        "JavaTime",
        "TLCEval",
        "Print",
        ":>",
        "Assert",
        "@@",
        "TLCGet",
        "Permutations",
        "Any",
        "SortSeq",
        "ToString",
        "TLCSet",
        "PrintT",
    ]
    .map(|name| format!("UserDefinedOpKind:T!{name}@2:12"))
    .join(" ");
    assert!(
        let_in.contains(&format!("(opDefs {order} ModuleInstanceKind:T@2:12)")),
        "{let_in}"
    );
}

#[test]
fn selectors_resolve_to_sany_subexpressions() {
    // SANY turns a selection with parameters into a LAMBDA over them applied to the
    // arguments; these entries match its XMLExporter output, levels included
    let checked = check("Selectors");
    let dump = checked.dump().expect("accepted");
    let has = |line: &str| dump.iter().any(|l| l == line);
    // references to root-module entries carry the entry's position, so each LAMBDA is the
    // one SANY builds at the selection on the definition's line
    let applies = |name: &str, line: u32, args: &str| {
        has(&format!(
            "(UserDefinedOpKind level=\"0\" uniquename=\"{name}\" arity=\"0\" (originalOperator UserDefinedOpKind:{name}@{line}:1) (originallyDefinedInModule ModuleNode:Selectors@1:1) (body (OpApplNode level=\"0\" (operator UserDefinedOpKind:LAMBDA@{line}:6) (operands {args}))) (params))"
        ))
    };
    // `F(2)!2!(3)`: the second conjunct instantiated with x = 2 and y = 3
    assert!(applies(
        "I",
        7,
        "(NumeralNode level=\"0\" IntValue=\"2\") (NumeralNode level=\"0\" IntValue=\"3\")"
    ));
    assert!(has(
        "(UserDefinedOpKind level=\"0\" uniquename=\"LAMBDA\" arity=\"2\" (originalOperator UserDefinedOpKind:LAMBDA@7:6) (originallyDefinedInModule ModuleNode:Selectors@1:1) (body (LabelNode level=\"0\" uniquename=\"inner\" arity=\"1\" (body (OpApplNode level=\"0\" (operator UserDefinedOpKind:<@Naturals:20:1) (operands (OpApplNode level=\"0\" (operator FormalParamNode:y@4:15) (operands)) (OpApplNode level=\"0\" (operator FormalParamNode:x@3:3) (operands))))) (params FormalParamNode:y@4:15))) (params (leibnizparam FormalParamNode:x@3:3 (leibniz)) (leibnizparam FormalParamNode:y@4:15 (leibniz))))"
    ));
    // `F(3)!2!(4)!<<`: the first operand of `y < x`
    assert!(applies(
        "T",
        13,
        "(NumeralNode level=\"0\" IntValue=\"3\") (NumeralNode level=\"0\" IntValue=\"4\")"
    ));
    assert!(has(
        "(UserDefinedOpKind level=\"0\" uniquename=\"LAMBDA\" arity=\"2\" (originalOperator UserDefinedOpKind:LAMBDA@13:6) (originallyDefinedInModule ModuleNode:Selectors@1:1) (body (OpApplNode level=\"0\" (operator FormalParamNode:y@4:15) (operands))) (params (leibnizparam FormalParamNode:x@3:3 (leibniz)) (leibnizparam FormalParamNode:y@4:15 (leibniz))))"
    ));
}

#[test]
fn dump_keeps_binding_identity_and_string_spaces() {
    // the parity dump must tell apart same-named parameters of two definitions and strings
    // that differ only in spaces; SANY's XMLExporter output renders to these same lines
    let checked = check("SameNames");
    let dump = checked.dump().expect("accepted");
    let body = |name: &str, line: u32, body: &str, params: &str| {
        format!(
            "(UserDefinedOpKind level=\"0\" uniquename=\"{name}\" arity=\"{arity}\" (originalOperator UserDefinedOpKind:{name}@{line}:1) (originallyDefinedInModule ModuleNode:SameNames@1:1) (body {body}) (params{params}))",
            arity = usize::from(!params.is_empty()),
        )
    };
    let param = |line: u32| {
        (
            format!("(OpApplNode level=\"0\" (operator FormalParamNode:x@{line}:3) (operands))"),
            format!(" (leibnizparam FormalParamNode:x@{line}:3 (leibniz))"),
        )
    };
    let (a_body, a_params) = param(2);
    let (b_body, b_params) = param(3);
    let expected = [
        body("A", 2, &a_body, &a_params),
        body("B", 3, &b_body, &b_params),
        body("E", 4, "(StringNode level=\"0\" (StringValue))", ""),
        body("S", 5, "(StringNode level=\"0\" StringValue=\" \")", ""),
    ];
    for line in &expected {
        assert!(dump.contains(line), "missing {line}\nin {dump:#?}");
    }
}

#[test]
fn unreadable_local_module_is_missing_not_standard() {
    // SANY takes the first `Naturals.tla` that exists; when it is a directory, the module is
    // missing, and the embedded standard `Naturals` is never tried
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("sema-unreadable-local");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("Naturals.tla")).unwrap();
    let root = dir.join("M.tla");
    std::fs::write(
        &root,
        "---- MODULE M ----\nEXTENDS Naturals\nX == Nat\n====\n",
    )
    .unwrap();
    let checked = check_file(&root, &Library::new(Vec::new()));
    let errors: Vec<(Phase, &str)> = checked
        .errors()
        .iter()
        .map(|e| (e.phase, e.message.as_str()))
        .collect();
    assert_eq!(
        errors,
        [(
            Phase::Load,
            "cannot find source file for module Naturals imported in module M"
        )]
    );
}

#[test]
fn dump_keeps_binding_identity_across_files() {
    // a reference into another file carries that file's module name and position, so the
    // instantiated `I!A` and `I!B` bind different parameters named `x`, as in SANY's export
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/sema/load/OtherParams");
    let checked = check_file(&dir.join("M.tla"), &Library::new(Vec::new()));
    let dump = checked.dump().expect("accepted");
    for (name, line) in [("A", 2), ("B", 3)] {
        let x = format!("FormalParamNode:x@Other:{line}:3");
        let def = format!(
            "(UserDefinedOpKind level=\"0\" uniquename=\"I!{name}\" arity=\"1\" (originalOperator UserDefinedOpKind:{name}@Other:{line}:1) (originallyDefinedInModule ModuleNode:M@1:1) (body (OpApplNode level=\"0\" (operator {x}) (operands))) (params (leibnizparam {x} (leibniz))))"
        );
        assert!(dump.contains(&def), "missing {def}\nin {dump:#?}");
    }
}

#[test]
fn selector_lambda_keeps_the_imported_parameter_location() {
    let spec = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../specs/regress/Selectors.tla");
    let checked = check_file(&spec, &Library::new(Vec::new()));
    let dump = checked.dump().expect("accepted");
    let lambda = dump
        .iter()
        .find(|line| line.contains("originalOperator UserDefinedOpKind:LAMBDA@48:10"))
        .unwrap();
    assert!(lambda.contains("(body (SubstInNode"));
    assert_eq!(
        lambda.matches("FormalParamNode:b@SelectorsM:11:12").count(),
        2
    );
}

#[test]
fn local_instance_copies_start_at_local() {
    // SANY gives the definitions a LOCAL INSTANCE copies the location of the whole statement,
    // LOCAL included, as its XMLExporter output for this module shows
    let checked = check("LocalInstance");
    let dump = checked.dump().expect("accepted");
    let two = "(UserDefinedOpKind level=\"0\" uniquename=\"Two\" arity=\"0\" (originalOperator UserDefinedOpKind:Two@3:1) (originallyDefinedInModule ModuleNode:LocalInstance@1:1) (body (OpApplNode level=\"0\" (operator UserDefinedOpKind:+@2:3) (operands (NumeralNode level=\"0\" IntValue=\"1\") (NumeralNode level=\"0\" IntValue=\"1\")))) (params))";
    assert!(dump.iter().any(|line| line == two), "{dump:#?}");
}

#[test]
fn duplicate_definition_warns_like_sany() {
    let checked = check("Redefined");
    let warnings: Vec<String> = checked
        .warnings()
        .iter()
        .map(|w| collapse(&w.message))
        .collect();
    assert_eq!(
        warnings,
        [
            "Multiple declarations or definitions for symbol F. This duplicates the one at line 2, col 1 to line 2, col 6 of module Redefined."
        ]
    );
}

#[test]
fn level_errors_come_from_level_checking() {
    // SANY rejects `x''` only when level checking: "Level error in applying operator '"
    let checked = check("PrecPrimePrime");
    let phases: Vec<Phase> = checked.errors().iter().map(|e| e.phase).collect();
    assert_eq!(phases, [Phase::Level], "{:?}", checked.errors());
}

#[test]
fn modules_after_the_root_come_from_the_root_file() {
    // SANY copies a module it finds in no file out of the root file, from an exact
    // `---- MODULE Name ----` line to the next `====` line, as TLC's trace files need
    let checked = check("Monolith");
    assert!(checked.accepted(), "{:?}", checked.errors());
    let dump = checked.dump().expect("an accepted spec has a dump");
    assert!(
        dump.iter().any(|entry| entry.contains("I!Twice")),
        "{dump:#?}"
    );
    // a module copied out of the root file was read from it
    let copied = checked
        .sources()
        .iter()
        .find(|s| &*s.name == "MonolithInst")
        .expect("MonolithInst is loaded");
    assert_eq!(copied.path.as_deref(), Some(&*fixture("Monolith")));
    assert!(copied.text.starts_with("---- MODULE MonolithInst ----"));

    // trailing text after the dashes keeps the line from matching, so SANY finds nothing
    let checked = check("MonolithHeader");
    let errors: Vec<(Phase, &str)> = checked
        .errors()
        .iter()
        .map(|e| (e.phase, e.message.as_str()))
        .collect();
    assert_eq!(
        errors,
        [(
            Phase::Load,
            "cannot find source file for module Hidden imported in module MonolithHeader"
        )]
    );
}

/// One error: phase, module, the error's first line and column, and the message
type ErrorAt<'a> = (Phase, &'a str, Option<(u32, u32)>, &'a str);

/// SANY's errors for the multi-file specs under `tests/fixtures/sema/load`, each checked from
/// its `M.tla`
const SANY_LOAD_CASES: &[(&str, &[ErrorAt])] = &[
    // the inner modules of an extended file are visible to the modules that extend it
    ("InheritedInner", &[]),
    // a malformed local module shadows the standard one, and its bad byte is a lexical error
    (
        "BadByte",
        &[(
            Phase::Parse,
            "Naturals",
            Some((2, 6)),
            "lexical error: unexpected character '\u{fffd}'",
        )],
    ),
    // every module is generated, so each one's errors are reported
    (
        "EveryModule",
        &[
            (
                Phase::Semantic,
                "BadOne",
                Some((2, 6)),
                "Unknown operator: `U1'.",
            ),
            (
                Phase::Semantic,
                "BadTwo",
                Some((2, 6)),
                "Unknown operator: `U2'.",
            ),
            (
                Phase::Semantic,
                "M",
                Some((3, 6)),
                "Unknown operator: `U3'.",
            ),
        ],
    ),
    // a bare bracket is a semantic error in its place, after an earlier one
    (
        "BracketAfterError",
        &[
            (
                Phase::Semantic,
                "M",
                Some((2, 6)),
                "Unknown operator: `Undefined'.",
            ),
            (
                Phase::Semantic,
                "M",
                Some((3, 6)),
                "Unsupported expression type `['.",
            ),
        ],
    ),
    // and a missing module stops loading before the semantic pass reaches it
    (
        "MissingBeforeBracket",
        &[(
            Phase::Load,
            "M",
            None,
            "cannot find source file for module NoSuchModule imported in module M",
        )],
    ),
];

#[test]
fn multi_file_specs_load_and_fail_like_sany() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/sema/load");
    let mut mismatches = Vec::new();
    for &(case, expected) in SANY_LOAD_CASES {
        let checked = check_file(&dir.join(case).join("M.tla"), &Library::new(Vec::new()));
        let got: Vec<ErrorAt> = checked
            .errors()
            .iter()
            .map(|e| {
                (
                    e.phase,
                    e.module.as_str(),
                    e.range.map(|r| (r.begin_line, r.begin_col)),
                    e.message.as_str(),
                )
            })
            .collect();
        if got != expected {
            mismatches.push(format!("{case}:\n  sany {expected:?}\n  rust {got:?}"));
        }
        assert_eq!(checked.accepted(), expected.is_empty(), "{case}");
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// Writes `modules` as `Name.tla` files into a fresh directory named `case` under the test
/// tmpdir and returns that directory
fn write_modules(case: &str, modules: &[(String, String)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(case);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    for (name, text) in modules {
        fs::write(dir.join(format!("{name}.tla")), text).unwrap();
    }
    dir
}

#[test]
fn a_diamond_of_extends_loads_each_file_once_in_sany_order() {
    // `D_n` extends `D_{n-1}` and `D_{n-2}`, so a walk that revisits a file it already placed
    // would take Fibonacci-many steps and never finish
    const N: usize = 45;
    let mut modules: Vec<(String, String)> = (0..N)
        .map(|n| {
            let extends = match n {
                0 => String::new(),
                1 => "EXTENDS D0\n".to_owned(),
                _ => format!("EXTENDS D{}, D{}\n", n - 1, n - 2),
            };
            (
                format!("D{n}"),
                format!("---- MODULE D{n} ----\n{extends}V{n} == {n}\n====\n"),
            )
        })
        .collect();
    modules.push((
        "M".to_owned(),
        format!("---- MODULE M ----\nEXTENDS D{}\nW == V0\n====\n", N - 1),
    ));
    let dir = write_modules("sema-extends-diamond", &modules);
    let start = std::time::Instant::now();
    let checked = check_file(&dir.join("M.tla"), &Library::new(Vec::new()));
    let elapsed = start.elapsed();
    assert!(checked.accepted(), "{:?}", checked.errors());
    let order: Vec<&str> = checked.sources().iter().map(|f| &*f.name).collect();
    let expected: Vec<String> = (0..N)
        .map(|n| format!("D{n}"))
        .chain(["M".to_owned()])
        .collect();
    assert_eq!(order, expected);
    assert!(elapsed.as_secs() < 5, "{elapsed:?}");
}

#[test]
fn a_diamond_of_inner_modules_resolves_the_inherited_instance_once() {
    let mut root = String::from("---- MODULE Inner ----\n");
    for n in 0..39 {
        root.push_str(&format!("---- MODULE D{n} ----\n"));
        match n {
            0 => {}
            1 => root.push_str("EXTENDS D0\n"),
            _ => root.push_str(&format!("EXTENDS D{}, D{}\n", n - 1, n - 2)),
        }
        // each peer must export an inner module to exercise context inheritance
        root.push_str(&format!("---- MODULE L{n} ----\nV{n} == {n}\n====\n====\n"));
    }
    root.push_str("---- MODULE Last ----\nEXTENDS D38\nINSTANCE L0\n====\n====\n");
    let dir = write_modules("sema-inner-diamond", &[("Inner".into(), root)]);
    let start = std::time::Instant::now();
    let checked = check_file(&dir.join("Inner.tla"), &Library::new(Vec::new()));
    assert!(checked.accepted(), "{:?}", checked.errors());
    assert_eq!(checked.sources().len(), 1);
    assert!(start.elapsed().as_secs() < 5);
}

#[test]
fn a_diamond_of_extends_copies_assumptions_as_sany_does() {
    // SANY's `copyAssumes` appends an extendee's assumptions without dropping repeats, so TLC
    // evaluates an ASSUME once per path it arrives by: for this spec TLC 2026.11.28 prints
    // "d0" "d1" "d0" "d2" "d0" "d1" "m" from `ASSUME PrintT(..)`s in that order
    let modules = [
        ("D0", "EXTENDS Naturals\nASSUME A0 == TRUE\n"),
        ("D1", "EXTENDS D0\nASSUME A1 == TRUE\n"),
        ("D2", "EXTENDS D1, D0\nASSUME A2 == TRUE\n"),
        ("M", "EXTENDS D2, D1\nASSUME Am == TRUE\n"),
    ]
    .map(|(name, body)| {
        (
            name.to_owned(),
            format!("---- MODULE {name} ----\n{body}====\n"),
        )
    });
    let dir = write_modules("sema-extends-diamond-assume", &modules);
    let checked = check_file(&dir.join("M.tla"), &Library::new(Vec::new()));
    let spec = checked.spec().expect("accepted");
    let assumptions: Vec<Option<&str>> = spec.root().assumptions().map(|a| a.name()).collect();
    assert_eq!(
        assumptions,
        [
            Some("A0"),
            Some("A1"),
            Some("A0"),
            Some("A2"),
            Some("A0"),
            Some("A1"),
            Some("Am")
        ]
    );
}

#[test]
fn deeply_nested_except_at_does_not_blow_up_check() {
    // chained `[... EXCEPT ![i] = @]` expressions expand exponentially in SANY's XML dump,
    // so checking the spec must stay fast and bounded without computing the dump eagerly
    let mut expr = "f".to_owned();
    for i in 0..30 {
        expr = format!("[{expr} EXCEPT ![{i}] = [@ EXCEPT ![0] = @]]");
    }
    let src = format!("---- MODULE DeepExcept ----\nCONSTANT f\nOp == {expr}\n====\n");
    let dir = write_modules("sema-deep-except", &[("DeepExcept".to_owned(), src)]);
    let start = std::time::Instant::now();
    let checked = check_file(&dir.join("DeepExcept.tla"), &Library::new(Vec::new()));
    let elapsed = start.elapsed();
    assert!(checked.accepted(), "{:?}", checked.errors());
    assert!(elapsed.as_secs() < 5, "took {elapsed:?}");
}

#[test]
fn qualified_labels_follow_sany_is_label_rule() {
    let cases: &[(&str, &str, Option<Phase>)] = &[
        (
            "QualLabelArgs",
            "op == \\A x \\in {} : A!B!lbl(x) :: x",
            None,
        ),
        (
            "QualLabelAppliedPrefix",
            "op == \\A x \\in {} : A(1)!B!lbl(x) :: x",
            None,
        ),
        ("QualLabelBare", "op == A!lbl :: TRUE", Some(Phase::Parse)),
        (
            "QualLabelAt",
            "op == \\A x \\in {} : A!B!@(x) :: x",
            Some(Phase::Parse),
        ),
    ];
    for &(name, body, expected) in cases {
        let src = format!("---- MODULE {name} ----\n{body}\n====\n");
        let dir = write_modules(&format!("sema-{name}"), &[(name.to_owned(), src)]);
        let checked = check_file(&dir.join(format!("{name}.tla")), &Library::new(Vec::new()));
        let got = checked.errors().first().map(|e| e.phase);
        assert_eq!(got, expected, "{name}: {:?}", checked.errors());
    }
}

#[test]
fn defbreak_token_is_lexed_like_sany() {
    let cases: &[(&str, &str, Option<Phase>)] = &[
        ("DefBreakOp", "-|- x == \"s\"", None),
        ("DefBreakLocal", "LOCAL -|- x == \"s\"", None),
        ("DefBreakAssumption", "ASSUMPTION -|- x == \"s\"", None),
        ("DefBreakFcn", "-|- x [ << >> \\in \"s\" ] == \"s\"", None),
        ("DefBreakPlus", "-|- x ^+ == \"s\"", None),
        ("DefBreakStar", "-|- x ^* == \"s\"", None),
        ("DefBreakHash", "-|- x ^# == \"s\"", None),
        ("DefBreakDouble", "-|- -|- x == \"s\"", Some(Phase::Parse)),
    ];
    for &(name, body, expected) in cases {
        let src = format!("---- MODULE {name} ----\n{body}\n====\n");
        let dir = write_modules(&format!("sema-{name}"), &[(name.to_owned(), src)]);
        let checked = check_file(&dir.join(format!("{name}.tla")), &Library::new(Vec::new()));
        let got = checked.errors().first().map(|e| e.phase);
        assert_eq!(got, expected, "{name}: {:?}", checked.errors());
    }
}

#[test]
fn formal_operator_param_synonyms_match_sany() {
    let cases: &[(&str, &str, Option<Phase>)] = &[
        ("InstPrefixTilde", "M(~ _) == INSTANCE Naturals", None),
        (
            "InstPrefixLnot",
            "M(\\lnot _) == INSTANCE Naturals",
            Some(Phase::Semantic),
        ),
        ("InstInfixAnd", "M(_ /\\ _) == INSTANCE Naturals", None),
        ("OpPrefixTilde", "Op(~ _) == TRUE", None),
        ("OpInfixAnd", "Op(_ /\\ _) == TRUE", Some(Phase::Semantic)),
        ("ConstPrefixTilde", "CONSTANT ~ _", Some(Phase::Semantic)),
    ];
    for &(name, body, expected) in cases {
        let src = format!("---- MODULE {name} ----\n{body}\n====\n");
        let dir = write_modules(&format!("sema-{name}"), &[(name.to_owned(), src)]);
        let checked = check_file(&dir.join(format!("{name}.tla")), &Library::new(Vec::new()));
        let got = checked.errors().first().map(|e| e.phase);
        assert_eq!(got, expected, "{name}: {:?}", checked.errors());
    }
}

#[test]
fn set_enum_tuple_membership_fails_semantically_like_sany() {
    let bad = "---- MODULE SetEnumTuple ----\n\
               CONSTANTS a, e, S\n\
               THEOREM {<<a, e>> \\in S} = {}\n\
               OBVIOUS\n\
               ====\n";
    let dir = write_modules(
        "sema-set-enum-tuple",
        &[("SetEnumTuple".to_owned(), bad.to_owned())],
    );
    let checked = check_file(&dir.join("SetEnumTuple.tla"), &Library::new(Vec::new()));
    let got: Vec<_> = checked
        .errors()
        .iter()
        .map(|e| {
            (
                e.phase,
                e.range
                    .map(|r| (r.begin_line, r.begin_col, r.end_line, r.end_col)),
                e.message.as_str(),
            )
        })
        .collect();
    assert_eq!(
        got,
        [
            (
                Phase::Semantic,
                Some((3, 10, 3, 17)),
                "Unexpected token found."
            ),
            (
                Phase::Semantic,
                Some((3, 10, 3, 17)),
                "Need name or step number here, not `N_IdentifierTuple'."
            ),
        ]
    );

    // subset-of with a tuple binder and single-ident set-enum membership stay accepted
    let ok = "---- MODULE SetEnumTupleOk ----\n\
              CONSTANTS a, S\n\
              A == {<<x, y>> \\in S : x = y}\n\
              B == {a \\in S}\n\
              ====\n";
    let dir = write_modules(
        "sema-set-enum-tuple-ok",
        &[("SetEnumTupleOk".to_owned(), ok.to_owned())],
    );
    let checked = check_file(&dir.join("SetEnumTupleOk.tla"), &Library::new(Vec::new()));
    assert!(checked.accepted(), "{:?}", checked.errors());
}

#[test]
fn pcal_uncomment_validation_matches_sany() {
    let bad = "---- MODULE PcalBad ----\n\
               x == \"--algorithm foo\"\n\
               \\* BEGIN TRANSLATION\n\
               y == x\n\
               \\* END TRANSLATION\n\
               ====\n";
    let dir = write_modules("sema-pcal-bad", &[("PcalBad".to_owned(), bad.to_owned())]);
    let checked = check_file(&dir.join("PcalBad.tla"), &Library::new(Vec::new()));
    let errors: Vec<ErrorAt> = checked
        .errors()
        .iter()
        .map(|e| {
            (
                e.phase,
                e.module.as_str(),
                e.range.map(|r| (r.begin_line, r.begin_col)),
                e.message.as_str(),
            )
        })
        .collect();
    assert_eq!(
        errors,
        [(
            Phase::Parse,
            "PcalBad",
            None,
            "An unexpected problem was encountered attempting to validate the specification for PcalBad"
        )]
    );

    // an EXTENDS dependency is validated too, while an INSTANCE dependency is not
    let ext_root = "---- MODULE PcalExtRoot ----\nEXTENDS PcalBad\nz == y\n====\n";
    let dir = write_modules(
        "sema-pcal-ext",
        &[
            ("PcalBad".to_owned(), bad.to_owned()),
            ("PcalExtRoot".to_owned(), ext_root.to_owned()),
        ],
    );
    let checked = check_file(&dir.join("PcalExtRoot.tla"), &Library::new(Vec::new()));
    assert!(!checked.accepted());
    assert_eq!(checked.errors()[0].phase, Phase::Parse);
    assert_eq!(checked.errors()[0].module, "PcalBad");

    let inst_root = "---- MODULE PcalInstRoot ----\nI == INSTANCE PcalBad\nz == I!y\n====\n";
    let dir = write_modules(
        "sema-pcal-inst",
        &[
            ("PcalBad".to_owned(), bad.to_owned()),
            ("PcalInstRoot".to_owned(), inst_root.to_owned()),
        ],
    );
    let checked = check_file(&dir.join("PcalInstRoot.tla"), &Library::new(Vec::new()));
    assert!(checked.accepted(), "{:?}", checked.errors());

    // without translation markers or inside a valid comment, validation succeeds
    let no_markers = "---- MODULE PcalNoMarkers ----\nx == \"--algorithm foo\"\n====\n";
    let dir = write_modules(
        "sema-pcal-no-markers",
        &[("PcalNoMarkers".to_owned(), no_markers.to_owned())],
    );
    let checked = check_file(&dir.join("PcalNoMarkers.tla"), &Library::new(Vec::new()));
    assert!(checked.accepted(), "{:?}", checked.errors());

    let valid_comment = "---- MODULE PcalValid ----\n\
                         (* --algorithm foo\n\
                         begin skip;\n\
                         end algorithm; *)\n\
                         \\* BEGIN TRANSLATION\n\
                         x == 1\n\
                         \\* END TRANSLATION\n\
                         ====\n";
    let dir = write_modules(
        "sema-pcal-valid",
        &[("PcalValid".to_owned(), valid_comment.to_owned())],
    );
    let checked = check_file(&dir.join("PcalValid.tla"), &Library::new(Vec::new()));
    assert!(checked.accepted(), "{:?}", checked.errors());
}
