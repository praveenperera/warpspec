//! Tests against pcal.trans's own `ParseAlgorithm`: the expected values are what the oracle
//! jar printed for the same inputs (`_scratch/a2-parse/Harness.java`)

use super::*;
use crate::ast::AstPrinter;
use crate::token::TLAToken;

fn lines(ls: &[&str]) -> Vec<String> {
    ls.iter().map(|s| s.to_string()).collect()
}

#[test]
fn uncomment_blanks_comments_and_drops_text_after_closing_comment() {
    let mut u = lines(&[
        "(* --algorithm A { (* c *) x := \"a(*b\\\"\" ; \\* eol (*",
        "  y := 1 (* multi",
        "  line *) z := \"q\" } *) trailing",
        "after",
    ]);
    uncomment(&mut u, 0, 14).unwrap();
    assert_eq!(
        u,
        lines(&[
            "(* --algorithm A {         x := \"a(*b\\\"\" ;  ",
            "  y := 1         ",
            "          z := \"q\" } *)",
            "after",
        ])
    );
    let err = uncomment(&mut lines(&["x := \"abc", "y"]), 0, 0).unwrap_err();
    assert_eq!(err.message, "Unterminated string in line 1");
}

#[test]
fn find_token_and_goto_next_non_space_match_java() {
    let f = lines(&[
        "  (* PlusCalx PlusCal  options (-sf)",
        "",
        "   PlusCal_ PlusCal-x y",
    ]);
    let mut p = IntPair::new(0, 0);
    find_token(&f, &mut p, "PlusCal", "nf").unwrap();
    assert_eq!(p, IntPair::new(0, 21));
    let line = goto_next_non_space(&f, &mut p);
    assert_eq!(p, IntPair::new(0, 23));
    assert_eq!(line, f[0]);
    find_token(&f, &mut p, "PlusCal", "nf").unwrap();
    assert_eq!(p, IntPair::new(2, 21));
    let err = find_token(&f, &mut p, "PlusCal", "not found").unwrap_err();
    assert_eq!(err.message, "not found");
    assert_eq!(p, IntPair::new(3, 0));
    assert_eq!(goto_next_non_space(&f, &mut p), "");
    assert_eq!(p, IntPair::new(3, 0));
    assert_eq!(next_non_id_char("options (", 0), 7);
    assert_eq!(next_non_id_char("opt_1x+y", 0), 6);
    assert_eq!(next_non_id_char("ab", 1), 2);
}

#[test]
fn process_options_applies_the_options_statement() {
    let o = lines(&[
        "\\* PlusCal options (-wf, termination",
        "   -labelRoot Foo_ version 1.9 ,label)  rest",
    ]);
    let mut params = Params::default();
    let mut p = IntPair::new(0, 10);
    process_options(&o, &mut p, &mut params).unwrap();
    assert_eq!(p, IntPair::new(1, 40));
    assert_eq!(params.fairness_option, FairnessOption::Wf);
    assert!(params.check_termination);
    assert_eq!(params.label_root, "Foo_");
    assert_eq!(params.input_version_number, 1900);
    assert!(params.label_flag);

    let mut p = IntPair::new(0, 0);
    let err =
        process_options(&lines(&["options -wf"]), &mut p, &mut Params::default()).unwrap_err();
    assert_eq!(err.message, "`PlusCal options' not followed by '('");
    assert_eq!(p, IntPair::new(1, 8));

    let mut p = IntPair::new(0, 0);
    let err = process_options(
        &lines(&["options (wf", "sf"]),
        &mut p,
        &mut Params::default(),
    )
    .unwrap_err();
    assert_eq!(err.message, "No closing ')' found in options statement");
    assert_eq!(p, IntPair::new(2, 0));
}

/// The one-line expression of `toks`, each token one space after the last, as the harness
/// builds them
fn ex(line: i32, toks: &[&str]) -> TLAExpr {
    let mut col = 0;
    let mut row = Vec::new();
    for t in toks {
        let c = t.chars().next().unwrap();
        let ty = if c.is_alphabetic() {
            TokenType::Ident
        } else if c.is_ascii_digit() {
            TokenType::Number
        } else {
            TokenType::Builtin
        };
        row.push(TLAToken::on_line(*t, col, ty, line));
        col += jlen(t) + 1;
    }
    let mut e = TLAExpr::from_lines(vec![row]);
    e.normalize();
    e
}

fn at(line: i32, col: i32, width: i32) -> Meta {
    Meta {
        line,
        col,
        origin: Some(Region::on_line(line - 1, col - 1, width)),
        ..Meta::default()
    }
}

fn asg(var: &str, rhs: TLAExpr, line: i32, col: i32) -> Stmt {
    Stmt::Assign(Assign {
        meta: at(line, col, 6),
        ass: vec![SingleAssign {
            meta: at(line, col, 6),
            lhs: Lhs {
                meta: at(line, col, 1),
                var: var.to_string(),
                sub: TLAExpr::new(),
            },
            rhs,
        }],
    })
}

fn skip(line: i32, col: i32) -> Stmt {
    Stmt::Skip(Skip {
        meta: at(line, col, 4),
    })
}

fn debug_params() -> Params {
    Params {
        debug: true,
        label_flag: true,
        ..Params::default()
    }
}

fn empty_reader() -> PcalCharReader {
    PcalCharReader::new(&[], 0, 0, 0, 0)
}

#[test]
fn labels_macros_and_classification_match_java() {
    let mut params = debug_params();
    let mut parser = Parser::new(empty_reader(), &mut params);
    let macros = vec![Macro {
        meta: at(2, 1, 5),
        name: "M".to_string(),
        params: vec!["v".to_string()],
        body: vec![
            asg("v", ex(2, &["v", "+", "1"]), 2, 20),
            asg("v", ex(2, &["2"]), 2, 30),
        ],
    }];
    let mut body = vec![
        asg("x", ex(3, &["1"]), 3, 3),
        asg("y", ex(3, &["2"]), 3, 11),
        asg("x", ex(4, &["3"]), 4, 3),
        Stmt::While(While {
            meta: at(5, 3, 10),
            test: ex(5, &["TRUE"]),
            unlab_do: vec![asg("x", ex(5, &["x", "+", "1"]), 5, 20)],
            lab_do: Vec::new(),
        }),
        Stmt::With(With {
            meta: at(6, 3, 10),
            var: "z".to_string(),
            is_eq: false,
            exp: ex(6, &["S"]),
            do_: vec![asg("y", ex(6, &["z"]), 6, 20)],
        }),
        Stmt::LabelIf(LabelIf {
            meta: at(7, 3, 20),
            test: ex(7, &["x", "=", "1"]),
            unlab_then: vec![asg("x", ex(7, &["2"]), 7, 15)],
            unlab_else: vec![skip(7, 30)],
            ..LabelIf::default()
        }),
        Stmt::Goto(Goto {
            meta: at(8, 3, 9),
            to: "Done".to_string(),
        }),
        skip(9, 3),
        Stmt::MacroCall(MacroCall {
            meta: at(10, 3, 9),
            name: "M".to_string(),
            args: vec![ex(10, &["a", "[", "1", "]"])],
        }),
        Stmt::Call(Call {
            meta: at(11, 3, 9),
            to: "P".to_string(),
            ..Call::default()
        }),
        asg("y", ex(12, &["5"]), 12, 3),
    ];
    expand_macros_in_stmt_seq(&mut body, &macros).unwrap();
    parser.add_labels_to_stmt_seq(&mut body).unwrap();
    let body = parser.make_labeled_stmt_seq(body).unwrap();
    let added: Vec<String> = parser
        .added_labels
        .iter()
        .zip(&parser.added_labels_locs)
        .map(|(l, loc)| format!("{l} at {loc}"))
        .collect();
    assert_eq!(
        added,
        [
            "Lbl_1 at line 3, column 3",
            "Lbl_2 at line 4, column 3",
            "Lbl_3 at line 5, column 3",
            "Lbl_4 at line 9, column 3",
            "Lbl_5 at line 2, column 30 of macro called at line 10, column 3",
            "Lbl_6 at line 12, column 3",
        ]
    );
    // the expanded statements carry the call's position and origin
    let Stmt::LabeledStmt(lbl4) = &body[3] else {
        panic!("not a labeled statement")
    };
    let expanded = lbl4.stmts[1].meta();
    assert_eq!((expanded.macro_line, expanded.macro_col), (10, 3));
    assert_eq!(expanded.macro_origin_begin, Some(PCalLocation::new(9, 2)));
    assert_eq!(expanded.macro_origin_end, None);
    let Stmt::LabeledStmt(lbl5) = &body[4] else {
        panic!("not a labeled statement")
    };
    assert_eq!(
        lbl5.stmts[0].meta().macro_origin_end,
        Some(PCalLocation::new(9, 11))
    );
    let ast = Algorithm::Uniprocess(Uniprocess {
        name: "A".to_string(),
        macros,
        body,
        ..Uniprocess::default()
    });
    drop(parser);
    assert_eq!(AstPrinter::print_algorithm(&params, &ast), AST1);
}

#[test]
fn recursive_call_and_return_get_labels_like_java() {
    let mut params = debug_params();
    let mut parser = Parser::new(empty_reader(), &mut params);
    let mut first = asg("l1", ex(3, &["1"]), 3, 7);
    first.meta_mut().lbl = "p1".to_string();
    parser.procedures.push(Procedure {
        meta: at(2, 1, 9),
        name: "P".to_string(),
        params: vec![PVarDecl {
            var: "a1".to_string(),
            ..PVarDecl::default()
        }],
        decls: vec![PVarDecl {
            var: "l1".to_string(),
            ..PVarDecl::default()
        }],
        body: vec![
            first,
            Stmt::Call(Call {
                meta: at(4, 3, 9),
                to: "P".to_string(),
                args: vec![ex(4, &["a1"])],
                ..Call::default()
            }),
            Stmt::Return(Return {
                meta: at(5, 3, 6),
                from: "P".to_string(),
            }),
        ],
        ..Procedure::default()
    });
    parser.all_labels.insert("p1".to_string());
    parser.all_labels.insert("Lbl_1".to_string());
    parser.current_procedure = Some("P".to_string());
    let mut body = std::mem::take(&mut parser.procedures[0].body);
    parser.add_labels_to_stmt_seq(&mut body).unwrap();
    parser.procedures[0].body = parser.make_labeled_stmt_seq(body).unwrap();
    assert_eq!(
        parser.added_labels_locs,
        ["line 4, column 3", "line 5, column 3"]
    );
    assert_eq!(parser.added_labels, ["Lbl_2", "Lbl_3"]);
    let ast = Algorithm::Uniprocess(Uniprocess {
        name: "B".to_string(),
        prcds: std::mem::take(&mut parser.procedures),
        ..Uniprocess::default()
    });
    drop(parser);
    assert_eq!(AstPrinter::print_algorithm(&params, &ast), AST2);
}

#[test]
fn label_errors_name_the_statement() {
    let mut params = Params::default();
    let mut parser = Parser::new(empty_reader(), &mut params);
    // a second assignment to the same variable inside a `with`
    let mut body = vec![Stmt::With(With {
        meta: at(4, 5, 10),
        var: "z".to_string(),
        is_eq: true,
        exp: ex(4, &["1"]),
        do_: vec![
            asg("x", ex(4, &["1"]), 4, 20),
            asg("x", ex(4, &["2"]), 4, 30),
        ],
    })];
    let Err(PErr::Pcal(err)) = parser.add_labels_to_stmt_seq(&mut body) else {
        panic!("expected an error")
    };
    assert_eq!(
        err.message,
        "Second assignment to same variable inside a `with' statement\n    at line 4, column 30"
    );
    assert_eq!(
        err.span,
        Some(crate::error::Span {
            line: 4,
            column: 30
        })
    );

    // a return outside a procedure
    let mut body = vec![Stmt::Return(Return {
        meta: at(6, 3, 6),
        from: "null".to_string(),
    })];
    parser.add_labels_to_stmt_seq(&mut body).unwrap();
    let Err(PErr::Pcal(err)) = parser.make_labeled_stmt_seq(body) else {
        panic!("expected an error")
    };
    assert_eq!(
        err.message,
        "return statement not in a procedure at line 6, column 3"
    );
    // both statements got labels on the way: the `with` as the first, the `return` as the
    // statement after the failed sequence
    let PErr::Pcal(err) = parser.added_messages_error() else {
        panic!("expected an error")
    };
    assert_eq!(
        err.message,
        "Missing labels at the following locations:\n     line 4, column 5\n     line 6, column 3"
    );
    assert_eq!(err.span, Some(crate::error::Span { line: 4, column: 5 }));
}

const AST1: &str = r#"(*0, 0*)[type     |-> "uniprocess", 
         name  |-> "A", 
         decls  |-> <<>>,
         defs   |-> <<  >>,
         prcds  |-> <<>>,
         body  |-> <<(*3, 3*)[label |-> "Lbl_1",
                              stmts |-> <<(*3, 3*)[type |-> "assignment",
                                                   ass  |-> <<(*3, 3*)[lhs |-> (*3, 3*)[var |-> "x", sub |-> <<  >>],
                                                                       rhs |-> << "1" >>]>>], 
                                          (*3, 11*)[type |-> "assignment",
                                                    ass  |-> <<(*3, 11*)[lhs |-> (*3, 11*)[var |-> "y", sub |-> <<  >>],
                                                                         rhs |-> << "2" >>]>>]>>], 
                     (*4, 3*)[label |-> "Lbl_2",
                              stmts |-> <<(*4, 3*)[type |-> "assignment",
                                                   ass  |-> <<(*4, 3*)[lhs |-> (*4, 3*)[var |-> "x", sub |-> <<  >>],
                                                                       rhs |-> << "3" >>]>>]>>], 
                     (*5, 3*)[label |-> "Lbl_3",
                              stmts |-> <<(*5, 3*)[type    |-> "while", 
                                                   test    |-> << "TRUE" >>,
                                                   labDo   |-> <<>>,
                                                   unlabDo |-> <<(*5, 20*)[type |-> "assignment",
                                                                           ass  |-> <<(*5, 20*)[lhs |-> (*5, 20*)[var |-> "x", sub |-> <<  >>],
                                                                                                rhs |-> << "x", "+", "1" >>]>>]>>], 
                                          (*6, 3*)[type   |-> "with", 
                                                   var    |-> "z",
                                                   eqOrIn |-> "\\in",
                                                   exp    |-> << "S" >>,
                                                   do     |-> <<(*6, 20*)[type |-> "assignment",
                                                                          ass  |-> <<(*6, 20*)[lhs |-> (*6, 20*)[var |-> "y", sub |-> <<  >>],
                                                                                               rhs |-> << "z" >>]>>]>>], 
                                          (*0, 0*)[type    |-> "if", 
                                                   test    |-> << "x", "=", "1" >>,
                                                   then |-> <<(*7, 15*)[type |-> "assignment",
                                                                        ass  |-> <<(*7, 15*)[lhs |-> (*7, 15*)[var |-> "x", sub |-> <<  >>],
                                                                                             rhs |-> << "2" >>]>>]>>,
                                                   else |-> <<(*7, 30*)[type |-> "skip"]>>], 
                                          (*8, 3*)[type |-> "goto",  to |-> "Done"]>>], 
                     (*9, 3*)[label |-> "Lbl_4",
                              stmts |-> <<(*9, 3*)[type |-> "skip"], 
                                          (*2, 20*)[type |-> "assignment",
                                                    ass  |-> <<(*2, 20*)[lhs |-> (*0, 0*)[var |-> "a", sub |-> << "[", "1", "]" >>],
                                                                         rhs |-> << "(", "a", "[", "1", "]", ")", "+", "1" >>]>>]>>], 
                     (*2, 30*)[label |-> "Lbl_5",
                               stmts |-> <<(*2, 30*)[type |-> "assignment",
                                                     ass  |-> <<(*2, 30*)[lhs |-> (*0, 0*)[var |-> "a", sub |-> << "[", "1", "]" >>],
                                                                          rhs |-> << "2" >>]>>], 
                                           (*11, 3*)[type     |-> "call",
                                                     returnTo |-> "",
                                                     to       |-> "P",
                                                     args     |-> <<>>]>>], 
                     (*12, 3*)[label |-> "Lbl_6",
                               stmts |-> <<(*12, 3*)[type |-> "assignment",
                                                     ass  |-> <<(*12, 3*)[lhs |-> (*12, 3*)[var |-> "y", sub |-> <<  >>],
                                                                          rhs |-> << "5" >>]>>]>>]>>]"#;

const AST2: &str = r#"(*0, 0*)[type     |-> "uniprocess", 
         name  |-> "B", 
         decls  |-> <<>>,
         defs   |-> <<  >>,
         prcds  |-> <<(*2, 1*)[name   |-> "P", 
                              minusLabels |-> <<>>, plusLabels |-><<>>, proceduresCalled |-><<>>,
                               params |-> <<(*0, 0*)[var |-> "a1", eqOrIn |-> "=", val |-> << "defaultInitValue" >>]>>,
                               decls  |-> <<(*0, 0*)[var |-> "l1", eqOrIn |-> "=", val |-> << "defaultInitValue" >>]>>,
                               body   |-> <<(*3, 7*)[label |-> "p1",
                                                     stmts |-> <<(*3, 7*)[type |-> "assignment",
                                                                          ass  |-> <<(*3, 7*)[lhs |-> (*3, 7*)[var |-> "l1", sub |-> <<  >>],
                                                                                              rhs |-> << "1" >>]>>]>>], 
                                            (*4, 3*)[label |-> "Lbl_2",
                                                     stmts |-> <<(*4, 3*)[type     |-> "call",
                                                                          returnTo |-> "",
                                                                          to       |-> "P",
                                                                          args     |-> <<<< "a1" >>>>]>>], 
                                            (*5, 3*)[label |-> "Lbl_3",
                                                     stmts |-> <<(*5, 3*)[type |-> "return", from |-> "P"]>>]>>]>>,
         body  |-> <<>>]"#;
