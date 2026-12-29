//! Oracle tests of the symbol table, `fix` and `explode`: each fixture is pcal.trans's own
//! parsed AST, serialized by a harness around the Java translator, followed by what Java's
//! `PcalSymTab`, `PcalFixIDs`, `PcalTranslate` and `PcalTLAGen` made of it. The port runs the
//! same stages on the deserialized AST and must print the same text at every stage. The
//! harness and how to regenerate the fixtures are in `testdata/explode/harness`
//!
//! Sections of a fixture, each starting with a `=== NAME` line: `AST` (the s-expression),
//! `FLAGS` (`omitPC hasDefaultInitialization inputVersionNumber`), then either `ERROR` or
//! `DISAMBIG` (the report lines), `SYMTAB`, `FIXED` (the AST after `Fix`), then `EXPLODED`
//! (the exploded AST) or `ERROR`, `ORIG_AFTER_EXPLODE` and `ORIG_AFTER_GEN` (the original
//! AST once `PcalTLAGen` ran, which the PlusCal checksum covers)

use std::collections::BTreeMap;
use std::path::Path;

use crate::ast::{
    Algorithm, Assert, Assign, AstPrinter, Call, CallGoto, CallReturn, Clause, Either, Goto, If,
    LabelEither, LabelIf, LabeledStmt, Lhs, MacroCall, Meta, Multiprocess, PVarDecl, PrintS,
    ProcFairness, Procedure, Process, Return, SingleAssign, Skip, Stmt, Uniprocess, VarDecl, When,
    While, With,
};
use crate::error::PcalError;
use crate::expr::TLAExpr;
use crate::fix_ids;
use crate::params::{Params, ParseFlags};
use crate::symtab::PcalSymTab;
use crate::token::{PCalLocation, Region, TLAToken, TokRef, TokenType, tok_ref};
use crate::translate::explode;

/// A parsed s-expression
#[derive(Debug)]
enum Sx {
    Nil,
    Int(i32),
    Str(String),
    List(String, Vec<Sx>),
}

fn parse_sx(text: &str) -> Sx {
    let chars: Vec<char> = text.chars().collect();
    let mut pos = 0;
    let sx = parse_item(&chars, &mut pos);
    skip_ws(&chars, &mut pos);
    assert_eq!(pos, chars.len(), "trailing text in the AST dump");
    sx
}

fn skip_ws(chars: &[char], pos: &mut usize) {
    while *pos < chars.len() && chars[*pos].is_whitespace() {
        *pos += 1;
    }
}

fn parse_item(chars: &[char], pos: &mut usize) -> Sx {
    skip_ws(chars, pos);
    match chars[*pos] {
        '(' => {
            *pos += 1;
            let start = *pos;
            while !chars[*pos].is_whitespace() && chars[*pos] != ')' {
                *pos += 1;
            }
            let tag: String = chars[start..*pos].iter().collect();
            let mut items = Vec::new();
            loop {
                skip_ws(chars, pos);
                if chars[*pos] == ')' {
                    *pos += 1;
                    return Sx::List(tag, items);
                }
                items.push(parse_item(chars, pos));
            }
        }
        '"' => {
            *pos += 1;
            let mut s = String::new();
            loop {
                match chars[*pos] {
                    '"' => break,
                    '\\' => {
                        *pos += 1;
                        s.push(if chars[*pos] == 'n' {
                            '\n'
                        } else {
                            chars[*pos]
                        });
                    }
                    c => s.push(c),
                }
                *pos += 1;
            }
            *pos += 1;
            Sx::Str(s)
        }
        _ => {
            let start = *pos;
            while *pos < chars.len() && !chars[*pos].is_whitespace() && chars[*pos] != ')' {
                *pos += 1;
            }
            let word: String = chars[start..*pos].iter().collect();
            if word == "nil" {
                Sx::Nil
            } else {
                Sx::Int(word.parse().expect("an integer"))
            }
        }
    }
}

impl Sx {
    fn list(&self, want: &str) -> &[Sx] {
        match self {
            Sx::List(tag, items) if tag == want => items,
            other => panic!("expected ({want} ...), got {other:?}"),
        }
    }

    fn tag(&self) -> &str {
        match self {
            Sx::List(tag, _) => tag,
            other => panic!("expected a list, got {other:?}"),
        }
    }

    fn int(&self) -> i32 {
        match self {
            Sx::Int(n) => *n,
            other => panic!("expected an integer, got {other:?}"),
        }
    }

    fn bool(&self) -> bool {
        self.int() != 0
    }

    /// A string; pcal.trans's null becomes the empty string the port uses for it
    fn string(&self) -> String {
        match self {
            Sx::Str(s) => s.clone(),
            Sx::Nil => String::new(),
            other => panic!("expected a string, got {other:?}"),
        }
    }

    /// An optional string; pcal.trans's `nil` and empty strings become `None`
    fn opt_string(&self) -> Option<String> {
        match self {
            Sx::Str(s) if s.is_empty() => None,
            Sx::Str(s) => Some(s.clone()),
            Sx::Nil => None,
            other => panic!("expected an optional string, got {other:?}"),
        }
    }

    fn strings(&self, tag: &str) -> Vec<String> {
        self.list(tag).iter().map(Sx::string).collect()
    }
}

fn loc(sx: &Sx) -> PCalLocation {
    let items = sx.list("C");
    PCalLocation::new(items[0].int(), items[1].int())
}

fn region(sx: &Sx) -> Option<Region> {
    match sx {
        Sx::Nil => None,
        _ => {
            let items = sx.list("R");
            Some(Region::new(loc(&items[0]), loc(&items[1])))
        }
    }
}

fn meta(sx: &Sx) -> Meta {
    let items = sx.list("M");
    Meta {
        line: items[0].int(),
        col: items[1].int(),
        macro_line: items[2].int(),
        macro_col: items[3].int(),
        lbl: items[4].string(),
        origin: region(&items[5]),
        ..Meta::default()
    }
}

fn token(sx: &Sx) -> TLAToken {
    let items = sx.list("T");
    TLAToken {
        string: items[0].string(),
        column: items[1].int(),
        ty: match items[2].int() {
            0 => TokenType::None,
            1 => TokenType::Builtin,
            2 => TokenType::Number,
            3 => TokenType::String,
            4 => TokenType::Ident,
            5 => TokenType::Added,
            n => panic!("token type {n}"),
        },
        source: region(&items[3]),
        is_appended: items[4].bool(),
        begin_subst: items[5].list("bs").iter().map(loc).collect(),
        end_subst: items[6].list("es").iter().map(loc).collect(),
    }
}

fn expr(sx: &Sx) -> TLAExpr {
    if let Sx::Nil = sx {
        return TLAExpr::new();
    }
    let items = sx.list("E");
    let tokens: Vec<Vec<TokRef>> = items[1]
        .list("lines")
        .iter()
        .map(|line| line.list("L").iter().map(|t| tok_ref(token(t))).collect())
        .collect();
    let anchor_tokens = items[2]
        .list("anchors")
        .iter()
        .map(|a| match a {
            Sx::Nil => None,
            Sx::List(tag, p) if tag == "P" => Some(TokRef::clone(
                &tokens[p[0].int() as usize][p[1].int() as usize],
            )),
            Sx::List(tag, x) if tag == "X" => Some(tok_ref(token(&x[0]))),
            other => panic!("anchor {other:?}"),
        })
        .collect();
    TLAExpr {
        tokens,
        anchor_tokens,
        anchor_tok_col: items[3].list("cols").iter().map(Sx::int).collect(),
        origin: region(&items[0]),
    }
}

fn exprs(sx: &Sx) -> Vec<TLAExpr> {
    sx.list("args").iter().map(expr).collect()
}

fn stmts(sx: &Sx, tag: &str) -> Vec<Stmt> {
    sx.list(tag).iter().map(stmt).collect()
}

fn var_decl(sx: &Sx) -> VarDecl {
    let items = sx.list("VD");
    VarDecl {
        meta: meta(&items[0]),
        var: items[1].string(),
        is_eq: items[2].bool(),
        val: expr(&items[3]),
    }
}

fn pvar_decl(sx: &Sx) -> PVarDecl {
    let items = sx.list("PVD");
    PVarDecl {
        meta: meta(&items[0]),
        var: items[1].string(),
        val: expr(&items[2]),
    }
}

fn procedure(sx: &Sx) -> Procedure {
    let items = sx.list("Prcd");
    Procedure {
        meta: meta(&items[0]),
        name: items[1].string(),
        minus_labels: items[2].strings("minus"),
        plus_labels: items[3].strings("plus"),
        procedures_called: items[4].strings("called"),
        params: items[5].list("params").iter().map(pvar_decl).collect(),
        decls: items[6].list("decls").iter().map(pvar_decl).collect(),
        body: stmts(&items[7], "body"),
    }
}

fn process(sx: &Sx) -> Process {
    let items = sx.list("Proc");
    Process {
        meta: meta(&items[0]),
        name: items[1].string(),
        fairness: match items[2].int() {
            0 => ProcFairness::Unfair,
            1 => ProcFairness::Wf,
            2 => ProcFairness::Sf,
            n => panic!("fairness {n}"),
        },
        is_eq: items[3].bool(),
        id: expr(&items[4]),
        minus_labels: items[5].strings("minus"),
        plus_labels: items[6].strings("plus"),
        procedures_called: items[7].strings("called"),
        decls: items[8].list("decls").iter().map(var_decl).collect(),
        body: stmts(&items[9], "body"),
    }
}

fn single_assign(sx: &Sx) -> SingleAssign {
    let items = sx.list("SA");
    let lhs = items[1].list("Lhs");
    SingleAssign {
        meta: meta(&items[0]),
        lhs: Lhs {
            meta: meta(&lhs[0]),
            var: lhs[1].string(),
            sub: expr(&lhs[2]),
        },
        rhs: expr(&items[2]),
    }
}

fn stmt(sx: &Sx) -> Stmt {
    let Sx::List(tag, items) = sx else {
        panic!("expected a statement, got {sx:?}");
    };
    let m = meta(&items[0]);
    match tag.as_str() {
        "LS" => Stmt::LabeledStmt(LabeledStmt {
            meta: m,
            label: items[1].string(),
            stmts: stmts(&items[2], "stmts"),
        }),
        "While" => Stmt::While(While {
            meta: m,
            test: expr(&items[1]),
            unlab_do: stmts(&items[2], "unlab"),
            lab_do: stmts(&items[3], "lab"),
        }),
        "Assign" => Stmt::Assign(Assign {
            meta: m,
            ass: items[1].list("ass").iter().map(single_assign).collect(),
        }),
        "If" => Stmt::If(If {
            meta: m,
            test: expr(&items[1]),
            then: stmts(&items[2], "then"),
            else_: stmts(&items[3], "else"),
            source: items[4].int(),
        }),
        "Either" => Stmt::Either(Either {
            meta: m,
            ors: items[1]
                .list("ors")
                .iter()
                .map(|o| stmts(o, "or"))
                .collect(),
        }),
        "With" => Stmt::With(With {
            meta: m,
            var: items[1].string(),
            is_eq: items[2].bool(),
            exp: expr(&items[3]),
            do_: stmts(&items[4], "do"),
        }),
        "When" => Stmt::When(When {
            meta: m,
            exp: expr(&items[1]),
        }),
        "PrintS" => Stmt::PrintS(PrintS {
            meta: m,
            exp: expr(&items[1]),
        }),
        "Assert" => Stmt::Assert(Assert {
            meta: m,
            exp: expr(&items[1]),
        }),
        "Skip" => Stmt::Skip(Skip { meta: m }),
        "LabelIf" => Stmt::LabelIf(LabelIf {
            meta: m,
            test: expr(&items[1]),
            unlab_then: stmts(&items[2], "ut"),
            lab_then: stmts(&items[3], "lt"),
            unlab_else: stmts(&items[4], "ue"),
            lab_else: stmts(&items[5], "le"),
        }),
        "LabelEither" => Stmt::LabelEither(LabelEither {
            meta: m,
            clauses: items[1]
                .list("clauses")
                .iter()
                .map(|c| {
                    let c = c.list("Clause");
                    Clause {
                        meta: meta(&c[0]),
                        unlab_or: stmts(&c[1], "u"),
                        lab_or: stmts(&c[2], "l"),
                        broken: c[3].bool(),
                    }
                })
                .collect(),
        }),
        "Call" => Stmt::Call(Call {
            meta: m,
            return_to: items[1].string(),
            to: items[2].string(),
            args: exprs(&items[3]),
        }),
        "Return" => Stmt::Return(Return {
            meta: m,
            from: items[1].opt_string(),
        }),
        "CallReturn" => Stmt::CallReturn(CallReturn {
            meta: m,
            from: items[1].opt_string(),
            to: items[2].string(),
            args: exprs(&items[3]),
        }),
        "CallGoto" => Stmt::CallGoto(CallGoto {
            meta: m,
            after: items[1].string(),
            to: items[2].string(),
            args: exprs(&items[3]),
        }),
        "Goto" => Stmt::Goto(Goto {
            meta: m,
            to: items[1].string(),
        }),
        "MacroCall" => Stmt::MacroCall(MacroCall {
            meta: m,
            name: items[1].string(),
            args: exprs(&items[2]),
        }),
        other => panic!("statement tag {other}"),
    }
}

fn algorithm(sx: &Sx) -> Algorithm {
    match sx.tag() {
        "Uni" => {
            let items = sx.list("Uni");
            Algorithm::Uniprocess(Uniprocess {
                meta: meta(&items[0]),
                name: items[1].string(),
                decls: items[2].list("decls").iter().map(var_decl).collect(),
                defs: expr(&items[3]),
                macros: Vec::new(),
                prcds: items[4].list("prcds").iter().map(procedure).collect(),
                body: stmts(&items[5], "body"),
            })
        }
        "Multi" => {
            let items = sx.list("Multi");
            Algorithm::Multiprocess(Multiprocess {
                meta: meta(&items[0]),
                name: items[1].string(),
                decls: items[2].list("decls").iter().map(var_decl).collect(),
                defs: expr(&items[3]),
                macros: Vec::new(),
                prcds: items[4].list("prcds").iter().map(procedure).collect(),
                procs: items[5].list("procs").iter().map(process).collect(),
            })
        }
        other => panic!("algorithm tag {other}"),
    }
}

/// The fixture's sections by name, each without its trailing newline
fn sections(text: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut name: Option<String> = None;
    let mut body = String::new();
    for line in text.split_inclusive('\n') {
        if let Some(rest) = line.strip_prefix("=== ") {
            if let Some(n) = name.take() {
                out.insert(n, std::mem::take(&mut body));
            }
            name = Some(rest.trim_end().to_string());
        } else {
            body.push_str(line);
        }
    }
    if let Some(n) = name {
        out.insert(n, body);
    }
    for v in out.values_mut() {
        if v.ends_with('\n') {
            v.pop();
        }
    }
    out
}

/// What the port made of a fixture, section by section, in the fixture's format
fn run_port(fixture: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut ast = algorithm(&parse_sx(&fixture["AST"]));
    let flags_text = &fixture["FLAGS"];
    let flags: Vec<&str> = flags_text.split(' ').collect();
    let parse_flags = ParseFlags {
        omit_pc: flags[0] == "true",
        has_default_initialization: flags[1] == "true",
        ..ParseFlags::default()
    };
    let params = Params {
        input_version_number: flags[2].parse().expect("a version number"),
        ..Params::default()
    };
    let print = |ast: &Algorithm| AstPrinter::print_algorithm(&params, ast);
    let error = |e: PcalError| e.message;

    let mut st = match PcalSymTab::new(&ast) {
        Ok(st) => st,
        Err(e) => {
            out.insert("ERROR".to_string(), error(e));
            return out;
        }
    };
    st.disambiguate();
    let report: String = st
        .disambiguate_report
        .iter()
        .map(|l| format!("{l}\n"))
        .collect();
    out.insert("DISAMBIG".to_string(), report);
    if let Err(e) = fix_ids::fix(&mut ast, &mut st) {
        out.insert("ERROR".to_string(), error(e));
        return out;
    }
    out.insert("SYMTAB".to_string(), st.to_string());
    out.insert("FIXED".to_string(), print(&ast));
    check_entries_match_ast(&ast, &st);
    match explode(&mut ast, &st, &parse_flags) {
        Ok(xast) => {
            out.insert("EXPLODED".to_string(), print(&xast));
            if fixture.contains_key("ORIG_AFTER_GEN") {
                out.insert("ORIG_AFTER_GEN".to_string(), print(&ast));
            }
        }
        Err(e) => {
            out.insert("ERROR".to_string(), error(e));
        }
    }
    out
}

/// pcal.trans's symbol-table entries share the AST, so after `fix` they must equal it
fn check_entries_match_ast(ast: &Algorithm, st: &PcalSymTab) {
    let params = Params::default();
    let print = |p: &dyn crate::ast::JPrint| AstPrinter::print_node(&params, p);
    let (prcds, procs): (&[Procedure], &[Process]) = match ast {
        Algorithm::Uniprocess(u) => (&u.prcds, &[]),
        Algorithm::Multiprocess(m) => (&m.prcds, &m.procs),
    };
    assert_eq!(prcds.len(), st.procs.len());
    for (p, pe) in prcds.iter().zip(&st.procs) {
        assert_eq!(pe.name, p.name);
        assert_eq!(print(&pe.ast), print(p));
        assert!(same(&pe.params, &p.params, &print));
        assert!(same(&pe.decls, &p.decls, &print));
    }
    assert_eq!(procs.len(), st.processes.len());
    for (p, pe) in procs.iter().zip(&st.processes) {
        assert_eq!(pe.name, p.name);
        assert_eq!(print(&pe.ast), print(p));
        assert!(same(&pe.decls, &p.decls, &print));
    }
}

fn same<T: crate::ast::JPrint>(
    a: &[T],
    b: &[T],
    print: &dyn Fn(&dyn crate::ast::JPrint) -> String,
) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| print(x) == print(y))
}

/// Runs one fixture and lists every section where the port differs from pcal.trans
fn check_fixture(path: &Path) -> Vec<String> {
    let text = std::fs::read_to_string(path).expect("a readable fixture");
    let fixture = sections(&text);
    let port = run_port(&fixture);
    let mut diffs = Vec::new();
    for (name, got) in &port {
        let Some(want) = fixture.get(name) else {
            diffs.push(format!(
                "{}: port has {name}, Java has none",
                path.display()
            ));
            continue;
        };
        if got != want {
            let line = got
                .lines()
                .zip(want.lines())
                .position(|(g, w)| g != w)
                .unwrap_or_else(|| got.lines().count().min(want.lines().count()));
            diffs.push(format!(
                "{}: {name} differs at line {}\n  port: {:?}\n  java: {:?}",
                path.display(),
                line + 1,
                got.lines().nth(line),
                want.lines().nth(line)
            ));
        }
    }
    for name in ["ERROR", "DISAMBIG", "SYMTAB", "FIXED", "EXPLODED"] {
        if fixture.contains_key(name) && !port.contains_key(name) {
            diffs.push(format!(
                "{}: Java has {name}, port has none",
                path.display()
            ));
        }
    }
    diffs
}

fn fixture_dir() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("testdata/explode")
}

fn check_dir(dir: &Path) {
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .expect("a fixture directory")
        .map(|e| e.expect("a directory entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "oracle"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no fixtures in {}", dir.display());
    let diffs: Vec<String> = paths.iter().flat_map(|p| check_fixture(p)).collect();
    assert!(diffs.is_empty(), "{}", diffs.join("\n"));
}

#[test]
fn matches_pcal_trans_on_fixtures() {
    check_dir(&fixture_dir());
}

/// The same check over a directory of fixtures made by the Java harness, e.g. the whole
/// corpus: `PCAL_ORACLE_DIR=<dir> cargo test -p warpspec-pcal oracle_dir -- --ignored`
#[test]
#[ignore = "needs PCAL_ORACLE_DIR"]
fn oracle_dir() {
    let dir = std::env::var("PCAL_ORACLE_DIR").expect("PCAL_ORACLE_DIR");
    check_dir(Path::new(&dir));
}

fn fixture_section(name: &str, section: &str) -> String {
    let text = std::fs::read_to_string(fixture_dir().join(name)).expect("a fixture");
    sections(&text)[section].clone()
}

#[test]
fn disambiguates_clashing_names() {
    let fixture = sections(&std::fs::read_to_string(fixture_dir().join("T5.oracle")).unwrap());
    let ast = algorithm(&parse_sx(&fixture["AST"]));
    let mut st = PcalSymTab::new(&ast).expect("no redefinitions");
    st.disambiguate();
    assert_eq!(
        st.disambiguate_report,
        [
            "\\* Label I1 of procedure Inc at line 9 col 7 changed to I1_",
            "\\* Label t of process p1 at line 24 col 6 changed to t_",
            "\\* Label q of process p1 at line 26 col 6 changed to q_",
            "\\* Process q at line 31 col 1 changed to q_3",
            "\\* Process variable t of process p1 at line 22 col 10 changed to t_p",
            "\\* Process variable n of process q at line 32 col 10 changed to n_",
            "\\* Procedure variable t of procedure Inc at line 7 col 10 changed to t_I",
        ]
    );
}

#[test]
fn fix_renames_uses_and_entries() {
    let fixture = sections(&std::fs::read_to_string(fixture_dir().join("T5.oracle")).unwrap());
    let mut ast = algorithm(&parse_sx(&fixture["AST"]));
    let mut st = PcalSymTab::new(&ast).unwrap();
    st.disambiguate();
    fix_ids::fix(&mut ast, &mut st).unwrap();
    let Algorithm::Multiprocess(m) = &ast else {
        panic!("a multiprocess algorithm");
    };
    // the process named like a global is renamed, and its entry with it
    assert_eq!(m.procs[1].name, "q_3");
    assert_eq!(st.processes[1].name, "q_3");
    // the process's own variable `t` is renamed where it is declared and used
    assert_eq!(m.procs[0].decls[0].var, "t_p");
    assert_eq!(st.processes[0].decls[0].var, "t_p");
    // labels and the initial pc follow their renames
    assert_eq!(st.processes[0].i_pc.as_deref(), Some("t_"));
    assert_eq!(st.procs[0].i_pc.as_deref(), Some("I1_"));
    // a process's calls are closed over the procedures those call
    assert_eq!(m.procs[0].procedures_called, ["Inc", "Dbl"]);
    assert_eq!(st.processes[0].ast.procedures_called, ["Inc", "Dbl"]);
}

#[test]
fn reports_call_of_unknown_procedure_with_position() {
    let fixture =
        sections(&std::fs::read_to_string(fixture_dir().join("bug-05-12-10.oracle")).unwrap());
    let mut ast = algorithm(&parse_sx(&fixture["AST"]));
    let mut st = PcalSymTab::new(&ast).unwrap();
    st.disambiguate();
    fix_ids::fix(&mut ast, &mut st).unwrap();
    let err = explode(&mut ast, &st, &ParseFlags::default()).unwrap_err();
    assert_eq!(
        err.message,
        "Call of non-existent procedure IsVarDecl\n    at line 21, column 31"
    );
    assert_eq!(
        err.span,
        Some(crate::error::Span {
            line: 21,
            column: 31
        })
    );
}

#[test]
fn explode_mutates_shared_branches_and_sorts_shared_assignments() {
    // T1's `A: if x = 0 then call P(3); else y := 2 || x := 1; end if;`: pcal.trans explodes
    // the call inside the branch the original AST shares, and code generation then sorts the
    // shared assignments, so the original's `then` holds `a := 3 || stack := ...` and its
    // `else` holds `x := 1 || y := 2` followed by the goto to `B`
    let after_gen = fixture_section("T1.oracle", "ORIG_AFTER_GEN");
    let fixed = fixture_section("T1.oracle", "FIXED");
    let fixture = sections(&std::fs::read_to_string(fixture_dir().join("T1.oracle")).unwrap());
    let port = run_port(&fixture);
    assert_ne!(after_gen, fixed);
    assert_eq!(port["ORIG_AFTER_GEN"], after_gen);
    assert!(after_gen.contains("rhs |-> << \"\\\"\", \"P1\", \"\\\"\" >>"));
}
