//! The fixtures are the exploded ASTs, symbol tables and parser flags pcal.trans 1.12 builds for
//! small algorithms, dumped as Rust by a harness around the Java classes, and the `.expected`
//! files are the lines pcal.trans writes between `BEGIN TRANSLATION` and `END TRANSLATION`.
//! `cargo xtask pcal-regen` rebuilds them from the `.tla` sources in `fixtures/oracle`

use std::rc::Rc;

use super::text::needs_parentheses;
use super::*;
use crate::ast::*;
use crate::params::FairnessOption;
use crate::symtab::{ProcedureEntry, ProcessEntry};

include!("fixtures/a1.rs");
include!("fixtures/mp1.rs");
include!("fixtures/mp2.rs");
include!("fixtures/mp3.rs");
include!("fixtures/mp4.rs");
include!("fixtures/mp5.rs");
include!("fixtures/u2.rs");
include!("fixtures/u3.rs");

/// A node's position: line, column, macro-call line and column
fn m(line: i32, col: i32, macro_line: i32, macro_col: i32) -> Meta {
    Meta {
        line,
        col,
        macro_line,
        macro_col,
        ..Meta::default()
    }
}

/// An expression from (text, column, `TLAToken` type) lines, with pcal.trans's anchors as
/// (line, index) positions and anchor columns, or none if it was never normalized
type Anchors<'a> = (&'a [Option<(usize, usize)>], &'a [i32]);

fn ex(lines: &[&[(&str, i32, u8)]], anchors: Option<Anchors>) -> TLAExpr {
    let mut expr = TLAExpr::from_lines(
        lines
            .iter()
            .map(|line| {
                line.iter()
                    .map(|&(s, col, ty)| {
                        let ty = match ty {
                            0 => TokenType::None,
                            1 => TokenType::Builtin,
                            2 => TokenType::Number,
                            3 => TokenType::String,
                            4 => TokenType::Ident,
                            5 => TokenType::Added,
                            other => panic!("unknown token type {other}"),
                        };
                        TLAToken::new(s, col, ty)
                    })
                    .collect()
            })
            .collect(),
    );
    if let Some((toks, cols)) = anchors {
        expr.anchor_tokens = toks
            .iter()
            .map(|a| a.map(|(i, j)| Rc::clone(&expr.tokens[i][j])))
            .collect();
        expr.anchor_tok_col = cols.to_vec();
    }
    expr
}

fn expected(text: &str) -> Vec<String> {
    text.lines().map(str::to_string).collect()
}

fn translate(
    xast: &Algorithm,
    st: &PcalSymTab,
    params: &Params,
    flags: &ParseFlags,
) -> Vec<String> {
    generate(xast, st, Vec::new(), params, flags).expect("generation succeeds")
}

fn wf_termination() -> Params {
    let mut params = Params {
        check_termination: true,
        ..Params::default()
    };
    params.finish_fairness();
    params
}

#[test]
fn uniprocess_translation_matches_pcal_trans() {
    let lines = translate(&xast_a1(), &st_a1(), &Params::default(), &flags_a1());
    assert_eq!(lines, expected(include_str!("fixtures/a1.expected")));
}

#[test]
fn uniprocess_weak_fairness_and_termination_match_pcal_trans() {
    let params = wf_termination();
    assert_eq!(params.fairness_option, FairnessOption::Wf);
    let lines = translate(&xast_a1(), &st_a1(), &params, &flags_a1());
    assert_eq!(
        lines,
        expected(include_str!("fixtures/a1_wf_termination.expected"))
    );
}

#[test]
fn multiprocess_translation_matches_pcal_trans() {
    let lines = translate(&xast_mp1(), &st_mp1(), &Params::default(), &flags_mp1());
    assert_eq!(lines, expected(include_str!("fixtures/mp1.expected")));
}

#[test]
fn multiprocess_fairness_matches_pcal_trans() {
    let lines = translate(&xast_mp2(), &st_mp2(), &wf_termination(), &flags_mp2());
    assert_eq!(
        lines,
        expected(include_str!("fixtures/mp2_wf_termination.expected"))
    );
}

fn with_fairness(fairness_option: FairnessOption) -> Params {
    Params {
        fairness_option,
        ..Params::default()
    }
}

#[test]
fn wrapping_define_and_uniprocess_procedure_match_pcal_trans() {
    // the algorithm declares `theta` with no initial value, a procedure, a `define` block and
    // more variables than fit on a line
    let lines = translate(
        &xast_u2(),
        &st_u2(),
        &with_fairness(FairnessOption::Sf),
        &flags_u2(),
    );
    assert_eq!(lines, expected(include_str!("fixtures/u2_sf.expected")));
}

#[test]
fn uniprocess_without_pc_matches_pcal_trans() {
    let flags = flags_u3();
    assert!(flags.omit_pc);
    let lines = translate(
        &xast_u3(),
        &st_u3(),
        &with_fairness(FairnessOption::Wf),
        &flags,
    );
    assert_eq!(lines, expected(include_str!("fixtures/u3_wf.expected")));
}

#[test]
fn multiprocess_without_pc_matches_pcal_trans() {
    let lines = translate(
        &xast_mp4(),
        &st_mp4(),
        &with_fairness(FairnessOption::Wf),
        &flags_mp4(),
    );
    assert_eq!(lines, expected(include_str!("fixtures/mp4_wf.expected")));
}

#[test]
fn wf_next_without_done_disjunct_matches_pcal_trans() {
    let params = Params {
        no_done_disjunct: true,
        ..with_fairness(FairnessOption::WfNext)
    };
    let lines = translate(&xast_mp3(), &st_mp3(), &params, &flags_mp3());
    assert_eq!(
        lines,
        expected(include_str!("fixtures/mp3_wfnext_nodone.expected"))
    );
}

#[test]
fn long_and_multiline_process_fairness_match_pcal_trans() {
    // `fair` processes with `+` and `-` labels, one whose fairness does not fit on a line and
    // one whose identifier spans two lines
    let lines = translate(&xast_mp5(), &st_mp5(), &Params::default(), &flags_mp5());
    assert_eq!(lines, expected(include_str!("fixtures/mp5.expected")));
}

#[test]
fn report_lines_come_first() {
    let report = vec!["\\* x renamed".to_string(), String::new()];
    let lines = generate(
        &xast_a1(),
        &st_a1(),
        report,
        &Params::default(),
        &flags_a1(),
    )
    .expect("generation succeeds");
    assert_eq!(lines[..3], ["\\* x renamed", "", "VARIABLES pc, x, f"]);
}

#[test]
fn assignment_to_undeclared_variable_names_its_position() {
    let Algorithm::Uniprocess(mut u) = xast_a1() else {
        panic!("a1 is uniprocess");
    };
    u.decls.retain(|d| d.var != "f");
    let err = generate(
        &Algorithm::Uniprocess(u),
        &st_a1(),
        Vec::new(),
        &Params::default(),
        &flags_a1(),
    )
    .expect_err("f is undeclared");
    assert_eq!(
        err.message,
        "Assignment to undeclared variable f\n    at line 6, column 4"
    );
    assert_eq!(err.span, Some(crate::error::Span { line: 6, column: 4 }));
}

#[test]
fn needs_parentheses_reads_only_the_first_line() {
    assert!(!needs_parentheses(&["x + 1".to_string()]));
    assert!(needs_parentheses(&["x = 1".to_string()]));
    assert!(!needs_parentheses(&[
        "<<1, 2>>".to_string(),
        "= 3".to_string()
    ]));
    assert!(needs_parentheses(&["a /\\ b".to_string()]));
    assert!(!needs_parentheses(&["\"a = b\"".to_string()]));
}

#[test]
fn unchanged_wrapping_keeps_trailing_commas() {
    let vars = Rc::new(
        ["alpha", "beta", "gamma", "delta"]
            .map(String::from)
            .to_vec(),
    );
    let c = Changed::new(vars);
    assert_eq!(c.unchanged_wrapped(12), ["alpha, beta, ", "gamma, delta"]);
    assert_eq!(c.unchanged(), "alpha, beta, gamma, delta");
}
