fn xast_u3() -> Algorithm {
Algorithm::Uniprocess(Uniprocess { meta: m(0, 0, -1, 0), name: "U3".to_string(), decls: vec![VarDecl { meta: m(4, 11, -1, 0), var: "x".to_string(), is_eq: true, val: ex(&[&[("0", 0, 2), ], ], Some((&[None, ], &[0, ]))) }, ], defs: ex(&[], None), macros: vec![], prcds: vec![], body: vec![Stmt::LabeledStmt(LabeledStmt { meta: m(6, 6, -1, 0), label: "a".to_string(), stmts: vec![Stmt::Assign(Assign { meta: m(6, 20, -1, 0), ass: vec![SingleAssign { meta: m(6, 20, -1, 0), lhs: Lhs { meta: m(6, 20, -1, 0), var: "x".to_string(), sub: ex(&[], Some((&[], &[]))) }, rhs: ex(&[&[("x", 0, 4), ("+", 2, 1), ("1", 4, 2), ], ], Some((&[None, ], &[0, ]))) }, ] }), ] }), ] })
}

fn st_u3() -> PcalSymTab {
PcalSymTab { symtab: vec![], procs: vec![], processes: vec![], disambiguate_report: vec![], error_report: String::new(), error_at: None, i_pc: Some("a".to_string()) }
}

fn flags_u3() -> ParseFlags {
ParseFlags { omit_pc: true, omit_stuttering_when_done: true, has_default_initialization: false }
}
