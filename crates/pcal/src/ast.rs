//! The algorithm's syntax tree (pcal.trans's `AST`), and its printed form, which the
//! `chksum(pcal)` in the `BEGIN TRANSLATION` line is the CRC-32 of
//!
//! pcal.trans keeps statement sequences as untyped vectors whose contents change as parsing
//! proceeds: a body starts as plain statements and becomes a sequence of labeled statements.
//! The port keeps that shape, so every statement sequence is a `Vec<Stmt>` and `Stmt` has a
//! `LabeledStmt` case

use crate::expr::TLAExpr;
use crate::params::Params;
use crate::token::{PCalLocation, Region, jlen};

/// The position fields every node has (`AST.line`, `AST.col`, the macro-call position, the
/// label a parser attached and the node's source region)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Meta {
    pub line: i32,
    pub col: i32,
    pub macro_col: i32,
    /// The line of the macro call this node was expanded from, or -1
    pub macro_line: i32,
    pub macro_origin_begin: Option<PCalLocation>,
    pub macro_origin_end: Option<PCalLocation>,
    pub lbl: String,
    pub lbl_location: Option<PCalLocation>,
    pub origin: Option<Region>,
}

impl Default for Meta {
    fn default() -> Self {
        Self {
            line: 0,
            col: 0,
            macro_col: 0,
            macro_line: -1,
            macro_origin_begin: None,
            macro_origin_end: None,
            lbl: String::new(),
            lbl_location: None,
            origin: None,
        }
    }
}

impl Meta {
    /// `AST.location()`: where the node is, for error messages
    pub fn location(&self) -> String {
        if self.macro_line < 0 {
            format!("line {}, column {}", self.line, self.col)
        } else {
            format!(
                "line {}, column {} of macro called at line {}, column {}",
                self.line, self.col, self.macro_line, self.macro_col
            )
        }
    }
}

/// A process's fairness (`AST.UNFAIR_PROC`, `WF_PROC`, `SF_PROC`)
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ProcFairness {
    #[default]
    Unfair,
    Wf,
    Sf,
}

impl ProcFairness {
    /// `AST.FairnessString`
    pub fn java_name(self) -> &'static str {
        match self {
            ProcFairness::Unfair => "unfair",
            ProcFairness::Wf => "wf",
            ProcFairness::Sf => "sf",
        }
    }
}

/// A whole algorithm: one process, or several
#[derive(Clone, Debug)]
pub enum Algorithm {
    Uniprocess(Uniprocess),
    Multiprocess(Multiprocess),
}

impl Algorithm {
    pub fn meta(&self) -> &Meta {
        match self {
            Algorithm::Uniprocess(u) => &u.meta,
            Algorithm::Multiprocess(m) => &m.meta,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Uniprocess {
    pub meta: Meta,
    pub name: String,
    pub decls: Vec<VarDecl>,
    pub defs: TLAExpr,
    pub macros: Vec<Macro>,
    pub prcds: Vec<Procedure>,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug, Default)]
pub struct Multiprocess {
    pub meta: Meta,
    pub name: String,
    pub decls: Vec<VarDecl>,
    pub defs: TLAExpr,
    pub macros: Vec<Macro>,
    pub prcds: Vec<Procedure>,
    pub procs: Vec<Process>,
}

#[derive(Clone, Debug, Default)]
pub struct Procedure {
    pub meta: Meta,
    pub name: String,
    pub minus_labels: Vec<String>,
    pub plus_labels: Vec<String>,
    pub procedures_called: Vec<String>,
    pub params: Vec<PVarDecl>,
    pub decls: Vec<PVarDecl>,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug, Default)]
pub struct Process {
    pub meta: Meta,
    pub name: String,
    pub fairness: ProcFairness,
    pub minus_labels: Vec<String>,
    pub plus_labels: Vec<String>,
    pub procedures_called: Vec<String>,
    /// `true` for `process P = e`, `false` for `process P \in S`
    pub is_eq: bool,
    pub id: TLAExpr,
    pub decls: Vec<VarDecl>,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug)]
pub struct VarDecl {
    pub meta: Meta,
    pub var: String,
    pub is_eq: bool,
    pub val: TLAExpr,
}

impl Default for VarDecl {
    fn default() -> Self {
        Self {
            meta: Meta::default(),
            var: String::new(),
            is_eq: true,
            val: default_var_init(),
        }
    }
}

/// A procedure parameter or local, always `=` (`AST.PVarDecl`)
#[derive(Clone, Debug)]
pub struct PVarDecl {
    pub meta: Meta,
    pub var: String,
    pub val: TLAExpr,
}

impl Default for PVarDecl {
    fn default() -> Self {
        Self {
            meta: Meta::default(),
            var: String::new(),
            val: default_var_init(),
        }
    }
}

impl PVarDecl {
    /// `PVarDecl.toVarDecl`: the same declaration as a `VarDecl` with `=`
    pub fn to_var_decl(&self) -> VarDecl {
        VarDecl {
            meta: Meta {
                origin: self.meta.origin,
                ..Meta::default()
            },
            var: self.var.clone(),
            is_eq: true,
            val: self.val.clone(),
        }
    }
}

/// `PcalParams.DefaultVarInit()`: the expression `defaultInitValue`
pub fn default_var_init() -> TLAExpr {
    use crate::token::{TLAToken, TokenType};
    TLAExpr::single_token(TLAToken::new("defaultInitValue", 0, TokenType::None))
}

#[derive(Clone, Debug, Default)]
pub struct LabeledStmt {
    pub meta: Meta,
    pub label: String,
    pub stmts: Vec<Stmt>,
}

#[derive(Clone, Debug, Default)]
pub struct While {
    pub meta: Meta,
    pub test: TLAExpr,
    pub unlab_do: Vec<Stmt>,
    pub lab_do: Vec<Stmt>,
}

#[derive(Clone, Debug, Default)]
pub struct Assign {
    pub meta: Meta,
    pub ass: Vec<SingleAssign>,
}

#[derive(Clone, Debug, Default)]
pub struct SingleAssign {
    pub meta: Meta,
    pub lhs: Lhs,
    pub rhs: TLAExpr,
}

#[derive(Clone, Debug, Default)]
pub struct Lhs {
    pub meta: Meta,
    pub var: String,
    pub sub: TLAExpr,
}

/// Where an `If` the translator made came from (`AST.If.getSource`)
pub mod if_source {
    pub const UNBROKEN: i32 = 0;
    pub const BROKEN_THEN: i32 = 2;
    pub const BROKEN_ELSE: i32 = 4;
}

#[derive(Clone, Debug, Default)]
pub struct If {
    pub meta: Meta,
    pub test: TLAExpr,
    pub then: Vec<Stmt>,
    pub else_: Vec<Stmt>,
    /// A bit set of `if_source` flags
    pub source: i32,
}

#[derive(Clone, Debug, Default)]
pub struct Either {
    pub meta: Meta,
    pub ors: Vec<Vec<Stmt>>,
}

#[derive(Clone, Debug, Default)]
pub struct With {
    pub meta: Meta,
    pub var: String,
    pub is_eq: bool,
    pub exp: TLAExpr,
    pub do_: Vec<Stmt>,
}

#[derive(Clone, Debug, Default)]
pub struct When {
    pub meta: Meta,
    pub exp: TLAExpr,
}

#[derive(Clone, Debug, Default)]
pub struct PrintS {
    pub meta: Meta,
    pub exp: TLAExpr,
}

#[derive(Clone, Debug, Default)]
pub struct Assert {
    pub meta: Meta,
    pub exp: TLAExpr,
}

#[derive(Clone, Debug, Default)]
pub struct Skip {
    pub meta: Meta,
}

#[derive(Clone, Debug, Default)]
pub struct LabelIf {
    pub meta: Meta,
    pub test: TLAExpr,
    pub unlab_then: Vec<Stmt>,
    pub lab_then: Vec<Stmt>,
    pub unlab_else: Vec<Stmt>,
    pub lab_else: Vec<Stmt>,
}

#[derive(Clone, Debug, Default)]
pub struct LabelEither {
    pub meta: Meta,
    pub clauses: Vec<Clause>,
}

#[derive(Clone, Debug, Default)]
pub struct Clause {
    pub meta: Meta,
    pub unlab_or: Vec<Stmt>,
    pub lab_or: Vec<Stmt>,
    pub broken: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Call {
    pub meta: Meta,
    pub return_to: String,
    pub to: String,
    pub args: Vec<TLAExpr>,
}

#[derive(Clone, Debug, Default)]
pub struct Return {
    pub meta: Meta,
    pub from: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct CallReturn {
    pub meta: Meta,
    pub from: Option<String>,
    pub to: String,
    pub args: Vec<TLAExpr>,
}

#[derive(Clone, Debug, Default)]
pub struct CallGoto {
    pub meta: Meta,
    pub after: String,
    pub to: String,
    pub args: Vec<TLAExpr>,
}

#[derive(Clone, Debug, Default)]
pub struct Goto {
    pub meta: Meta,
    pub to: String,
}

#[derive(Clone, Debug, Default)]
pub struct Macro {
    pub meta: Meta,
    pub name: String,
    pub params: Vec<String>,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug, Default)]
pub struct MacroCall {
    pub meta: Meta,
    pub name: String,
    pub args: Vec<TLAExpr>,
}

/// Any node that can sit in a statement sequence
#[derive(Clone, Debug)]
pub enum Stmt {
    LabeledStmt(LabeledStmt),
    While(While),
    Assign(Assign),
    If(If),
    Either(Either),
    With(With),
    When(When),
    PrintS(PrintS),
    Assert(Assert),
    Skip(Skip),
    LabelIf(LabelIf),
    LabelEither(LabelEither),
    Call(Call),
    Return(Return),
    CallReturn(CallReturn),
    CallGoto(CallGoto),
    Goto(Goto),
    MacroCall(MacroCall),
}

impl Stmt {
    pub fn meta(&self) -> &Meta {
        match self {
            Stmt::LabeledStmt(s) => &s.meta,
            Stmt::While(s) => &s.meta,
            Stmt::Assign(s) => &s.meta,
            Stmt::If(s) => &s.meta,
            Stmt::Either(s) => &s.meta,
            Stmt::With(s) => &s.meta,
            Stmt::When(s) => &s.meta,
            Stmt::PrintS(s) => &s.meta,
            Stmt::Assert(s) => &s.meta,
            Stmt::Skip(s) => &s.meta,
            Stmt::LabelIf(s) => &s.meta,
            Stmt::LabelEither(s) => &s.meta,
            Stmt::Call(s) => &s.meta,
            Stmt::Return(s) => &s.meta,
            Stmt::CallReturn(s) => &s.meta,
            Stmt::CallGoto(s) => &s.meta,
            Stmt::Goto(s) => &s.meta,
            Stmt::MacroCall(s) => &s.meta,
        }
    }

    pub fn meta_mut(&mut self) -> &mut Meta {
        match self {
            Stmt::LabeledStmt(s) => &mut s.meta,
            Stmt::While(s) => &mut s.meta,
            Stmt::Assign(s) => &mut s.meta,
            Stmt::If(s) => &mut s.meta,
            Stmt::Either(s) => &mut s.meta,
            Stmt::With(s) => &mut s.meta,
            Stmt::When(s) => &mut s.meta,
            Stmt::PrintS(s) => &mut s.meta,
            Stmt::Assert(s) => &mut s.meta,
            Stmt::Skip(s) => &mut s.meta,
            Stmt::LabelIf(s) => &mut s.meta,
            Stmt::LabelEither(s) => &mut s.meta,
            Stmt::Call(s) => &mut s.meta,
            Stmt::Return(s) => &mut s.meta,
            Stmt::CallReturn(s) => &mut s.meta,
            Stmt::CallGoto(s) => &mut s.meta,
            Stmt::Goto(s) => &mut s.meta,
            Stmt::MacroCall(s) => &mut s.meta,
        }
    }
}

/// pcal.trans prints the AST with a global indentation stack (`AST.Indent`, `EndIndent`,
/// `NewLine`); the printer keeps that stack, and each node prints in the order Java evaluates
/// its `toString` concatenation
pub struct AstPrinter {
    cur_indent: Vec<i32>,
    depth: usize,
    debug: bool,
    pre_1_5: bool,
    out: String,
}

impl AstPrinter {
    pub fn new(params: &Params) -> Self {
        Self {
            cur_indent: vec![0; 2],
            depth: 0,
            debug: params.debug,
            pre_1_5: params.input_version_number < Params::version_to_number("1.5"),
            out: String::new(),
        }
    }

    /// The algorithm as `AST.toString` prints it
    pub fn print_algorithm(params: &Params, ast: &Algorithm) -> String {
        let mut p = Self::new(params);
        ast.jprint(&mut p);
        p.out
    }

    /// Any node as its `toString` prints it, as pcal.trans's bug reports quote nodes
    pub fn print_node<T: JPrint + ?Sized>(params: &Params, node: &T) -> String {
        let mut p = Self::new(params);
        node.jprint(&mut p);
        p.out
    }

    fn s(&mut self, s: &str) {
        self.out.push_str(s);
    }

    fn indent(&mut self, s: &str) {
        if self.cur_indent.len() <= self.depth + 1 {
            self.cur_indent.resize(self.depth + 2, 0);
        }
        self.cur_indent[self.depth + 1] = self.cur_indent[self.depth] + jlen(s);
        self.depth += 1;
        self.out.push_str(s);
    }

    fn end_indent(&mut self) {
        self.depth -= 1;
    }

    fn new_line(&mut self) {
        self.out.push('\n');
        let n = usize::try_from(self.cur_indent[self.depth]).unwrap_or(0);
        self.out.extend(std::iter::repeat_n(' ', n));
    }

    fn line_col(&self, meta: &Meta) -> String {
        if self.debug {
            format!("(*{}, {}*)", meta.line, meta.col)
        } else {
            String::new()
        }
    }

    fn indent_line_col(&mut self, meta: &Meta) {
        let lc = self.line_col(meta);
        self.indent(&lc);
    }

    fn seq<T: JPrint>(&mut self, items: &[T]) {
        self.indent("<<");
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                self.s(", ");
                self.new_line();
            }
            item.jprint(self);
        }
        self.s(">>");
        self.end_indent();
    }

    fn quoted_seq(&mut self, items: &[String]) {
        self.indent("<<");
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                self.s(", ");
            }
            self.s("\"");
            self.s(item);
            self.s("\"");
        }
        self.s(">>");
        self.end_indent();
    }

    fn seq_of_seqs(&mut self, items: &[Vec<Stmt>]) {
        self.indent("<< ");
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                self.s(", ");
                self.new_line();
            }
            self.seq(item);
        }
        self.s(" >>");
        self.end_indent();
    }

    fn expr(&mut self, e: &TLAExpr) {
        let s = e.to_string();
        self.s(&s);
    }

    fn eq_or_in(&mut self, is_eq: bool) {
        self.s(if is_eq { "\"=\"" } else { "\"\\\\in\"" });
    }
}

/// A value pcal.trans prints with `toString` inside `VectorToSeqString`
pub trait JPrint {
    fn jprint(&self, p: &mut AstPrinter);
}

impl JPrint for String {
    fn jprint(&self, p: &mut AstPrinter) {
        p.s(self);
    }
}

impl JPrint for TLAExpr {
    fn jprint(&self, p: &mut AstPrinter) {
        p.expr(self);
    }
}

impl JPrint for Vec<Stmt> {
    fn jprint(&self, p: &mut AstPrinter) {
        p.seq(self);
    }
}

impl JPrint for Algorithm {
    fn jprint(&self, p: &mut AstPrinter) {
        match self {
            Algorithm::Uniprocess(u) => u.jprint(p),
            Algorithm::Multiprocess(m) => m.jprint(p),
        }
    }
}

impl JPrint for Uniprocess {
    fn jprint(&self, p: &mut AstPrinter) {
        p.indent_line_col(&self.meta);
        p.s("[type     |-> \"uniprocess\", ");
        p.new_line();
        p.s(" name  |-> \"");
        p.s(&self.name);
        p.s("\", ");
        p.new_line();
        p.indent(" decls  |-> ");
        p.seq(&self.decls);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" defs   |-> ");
        p.expr(&self.defs);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" prcds  |-> ");
        p.seq(&self.prcds);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" body  |-> ");
        p.seq(&self.body);
        p.s("]");
        p.end_indent();
        p.end_indent();
    }
}

impl JPrint for Multiprocess {
    fn jprint(&self, p: &mut AstPrinter) {
        p.indent_line_col(&self.meta);
        p.s("[type    |-> \"multiprocess\", ");
        p.new_line();
        p.s(" name  |-> \"");
        p.s(&self.name);
        p.s("\", ");
        p.new_line();
        p.indent(" decls |-> ");
        p.seq(&self.decls);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" defs  |-> ");
        p.expr(&self.defs);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" prcds |-> ");
        p.seq(&self.prcds);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" procs |-> ");
        p.seq(&self.procs);
        p.s("]");
        p.end_indent();
        p.end_indent();
    }
}

impl JPrint for Procedure {
    fn jprint(&self, p: &mut AstPrinter) {
        p.indent_line_col(&self.meta);
        p.s("[name   |-> \"");
        p.s(&self.name);
        p.s("\", ");
        p.new_line();
        if !p.pre_1_5 {
            p.s("minusLabels |-> ");
            p.quoted_seq(&self.minus_labels);
            p.s(", plusLabels |->");
            p.quoted_seq(&self.plus_labels);
            p.s(", proceduresCalled |->");
            p.quoted_seq(&self.procedures_called);
            p.s(",");
            p.new_line();
        }
        p.indent(" params |-> ");
        p.seq(&self.params);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" decls  |-> ");
        p.seq(&self.decls);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" body   |-> ");
        p.seq(&self.body);
        p.s("]");
        p.end_indent();
        p.end_indent();
    }
}

impl JPrint for Process {
    fn jprint(&self, p: &mut AstPrinter) {
        p.indent_line_col(&self.meta);
        p.s("[name   |-> \"");
        p.s(&self.name);
        if p.pre_1_5 {
            p.s("\", ");
            p.new_line();
        } else {
            p.s("\",");
            p.new_line();
            p.s(" fairness |-> \"");
            p.s(self.fairness.java_name());
            p.s("\", minusLabels |-> ");
            p.quoted_seq(&self.minus_labels);
            p.s(", plusLabels |->");
            p.quoted_seq(&self.plus_labels);
            p.s(", proceduresCalled |->");
            p.quoted_seq(&self.procedures_called);
            p.s(",");
            p.new_line();
        }
        p.s(" eqOrIn |-> ");
        p.eq_or_in(self.is_eq);
        p.s(",");
        p.new_line();
        p.s(" id     |-> ");
        p.expr(&self.id);
        p.s(",");
        p.new_line();
        p.indent(" decls  |-> ");
        p.seq(&self.decls);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" body   |-> ");
        p.seq(&self.body);
        p.s("]");
        p.end_indent();
        p.end_indent();
    }
}

impl JPrint for VarDecl {
    fn jprint(&self, p: &mut AstPrinter) {
        p.indent_line_col(&self.meta);
        p.s("[var |-> \"");
        p.s(&self.var);
        p.s("\", eqOrIn |-> ");
        p.eq_or_in(self.is_eq);
        p.s(", val |-> ");
        p.expr(&self.val);
        p.s("]");
        p.end_indent();
    }
}

impl JPrint for PVarDecl {
    fn jprint(&self, p: &mut AstPrinter) {
        p.indent_line_col(&self.meta);
        p.s("[var |-> \"");
        p.s(&self.var);
        p.s("\", eqOrIn |-> \"=\", val |-> ");
        p.expr(&self.val);
        p.s("]");
        p.end_indent();
    }
}

impl JPrint for Macro {
    fn jprint(&self, p: &mut AstPrinter) {
        p.indent_line_col(&self.meta);
        p.s("[name   |-> \"");
        p.s(&self.name);
        p.s("\", ");
        p.new_line();
        p.indent(" params |-> ");
        p.seq(&self.params);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" body   |-> ");
        p.seq(&self.body);
        p.s("]");
        p.end_indent();
        p.end_indent();
    }
}

impl JPrint for SingleAssign {
    fn jprint(&self, p: &mut AstPrinter) {
        p.indent_line_col(&self.meta);
        p.s("[lhs |-> ");
        self.lhs.jprint(p);
        p.s(",");
        p.new_line();
        p.s(" rhs |-> ");
        p.expr(&self.rhs);
        p.s("]");
        p.end_indent();
    }
}

impl JPrint for Lhs {
    fn jprint(&self, p: &mut AstPrinter) {
        let lc = p.line_col(&self.meta);
        p.s(&lc);
        p.s("[var |-> \"");
        p.s(&self.var);
        p.s("\", sub |-> ");
        p.expr(&self.sub);
        p.s("]");
    }
}

impl JPrint for Clause {
    fn jprint(&self, p: &mut AstPrinter) {
        p.indent_line_col(&self.meta);
        p.indent("[unlabOr |-> ");
        p.seq(&self.unlab_or);
        p.s(",");
        p.end_indent();
        p.new_line();
        p.indent(" labOr   |-> ");
        p.seq(&self.lab_or);
        p.s("]");
        p.end_indent();
        p.new_line();
        p.end_indent();
    }
}

impl JPrint for Stmt {
    fn jprint(&self, p: &mut AstPrinter) {
        match self {
            Stmt::LabeledStmt(s) => {
                p.indent_line_col(&s.meta);
                p.s("[label |-> \"");
                p.s(&s.label);
                p.s("\",");
                p.new_line();
                p.indent(" stmts |-> ");
                p.seq(&s.stmts);
                p.s("]");
                p.end_indent();
                p.end_indent();
            }
            Stmt::While(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type    |-> \"while\", ");
                p.new_line();
                p.s(" test    |-> ");
                p.expr(&s.test);
                p.s(",");
                p.new_line();
                p.indent(" labDo   |-> ");
                p.seq(&s.lab_do);
                p.s(",");
                p.end_indent();
                p.new_line();
                p.indent(" unlabDo |-> ");
                p.seq(&s.unlab_do);
                p.s("]");
                p.end_indent();
                p.end_indent();
            }
            Stmt::Assign(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type |-> \"assignment\",");
                p.new_line();
                p.indent(" ass  |-> ");
                p.seq(&s.ass);
                p.s("]");
                p.end_indent();
                p.end_indent();
            }
            Stmt::If(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type    |-> \"if\", ");
                p.new_line();
                p.s(" test    |-> ");
                p.expr(&s.test);
                p.s(",");
                p.new_line();
                p.indent(" then |-> ");
                p.seq(&s.then);
                p.s(",");
                p.end_indent();
                p.new_line();
                p.indent(" else |-> ");
                p.seq(&s.else_);
                p.s("]");
                p.end_indent();
                p.end_indent();
            }
            Stmt::Either(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type |-> \"either\", ");
                p.new_line();
                p.indent(" ors  |-> ");
                p.seq_of_seqs(&s.ors);
                p.s("]");
                p.end_indent();
                p.end_indent();
            }
            Stmt::With(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type   |-> \"with\", ");
                p.new_line();
                p.s(" var    |-> \"");
                p.s(&s.var);
                p.s("\",");
                p.new_line();
                p.s(" eqOrIn |-> ");
                p.eq_or_in(s.is_eq);
                p.s(",");
                p.new_line();
                p.s(" exp    |-> ");
                p.expr(&s.exp);
                p.s(",");
                p.new_line();
                p.indent(" do     |-> ");
                p.seq(&s.do_);
                p.s("]");
                p.end_indent();
                p.end_indent();
            }
            Stmt::When(s) => simple_exp(p, &s.meta, "when", &s.exp),
            Stmt::PrintS(s) => simple_exp(p, &s.meta, "print", &s.exp),
            Stmt::Assert(s) => simple_exp(p, &s.meta, "assert", &s.exp),
            Stmt::Skip(s) => {
                let lc = p.line_col(&s.meta);
                p.s(&lc);
                p.s("[type |-> \"skip\"]");
            }
            Stmt::LabelIf(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type      |-> \"labelIf\",");
                p.new_line();
                p.s(" test      |-> ");
                p.expr(&s.test);
                p.s(",");
                p.new_line();
                p.indent(" unlabThen |-> ");
                p.seq(&s.unlab_then);
                p.s(",");
                p.end_indent();
                p.new_line();
                p.indent(" labThen   |-> ");
                p.seq(&s.lab_then);
                p.s(",");
                p.end_indent();
                p.new_line();
                p.indent(" unlabElse |-> ");
                p.seq(&s.unlab_else);
                p.s(",");
                p.end_indent();
                p.new_line();
                p.indent(" labElse   |-> ");
                p.seq(&s.lab_else);
                p.s("]");
                p.end_indent();
                p.new_line();
                p.end_indent();
            }
            Stmt::LabelEither(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type    |-> \"labelEither\",");
                p.new_line();
                p.indent(" clauses |-> ");
                p.seq(&s.clauses);
                p.s("]");
                p.end_indent();
                p.new_line();
                p.end_indent();
            }
            Stmt::Call(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type     |-> \"call\",");
                p.new_line();
                p.s(" returnTo |-> \"");
                p.s(&s.return_to);
                p.s("\",");
                p.new_line();
                p.s(" to       |-> \"");
                p.s(&s.to);
                p.s("\",");
                p.new_line();
                p.indent(" args     |-> ");
                p.seq(&s.args);
                p.s("]");
                p.end_indent();
                p.end_indent();
            }
            Stmt::Return(s) => {
                let lc = p.line_col(&s.meta);
                p.s(&lc);
                p.s("[type |-> \"return\", from |-> \"");
                p.s(s.from.as_deref().unwrap_or("null"));
                p.s("\"]");
            }
            Stmt::CallReturn(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type     |-> \"callReturn\",");
                p.new_line();
                p.s(" from     |-> \"");
                p.s(s.from.as_deref().unwrap_or("null"));
                p.s("\",");
                p.new_line();
                p.s(" to       |-> \"");
                p.s(&s.to);
                p.s("\",");
                p.new_line();
                p.indent("args     |-> ");
                p.seq(&s.args);
                p.s("]");
                p.new_line();
                p.end_indent();
                p.end_indent();
            }
            Stmt::CallGoto(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type     |-> \"callGoto\",");
                p.new_line();
                p.s(" after    |-> \"");
                p.s(&s.after);
                p.s("\",");
                p.new_line();
                p.s(" to       |-> \"");
                p.s(&s.to);
                p.s("\",");
                p.new_line();
                p.indent("args     |-> ");
                p.seq(&s.args);
                p.s("]");
                p.new_line();
                p.end_indent();
                p.end_indent();
            }
            Stmt::Goto(s) => {
                let lc = p.line_col(&s.meta);
                p.s(&lc);
                p.s("[type |-> \"goto\",  to |-> \"");
                p.s(&s.to);
                p.s("\"]");
            }
            Stmt::MacroCall(s) => {
                p.indent_line_col(&s.meta);
                p.s("[type |-> \"macrocall\",");
                p.new_line();
                p.s(" name |-> \"");
                p.s(&s.name);
                p.s("\",");
                p.new_line();
                p.indent(" args     |-> ");
                p.seq(&s.args);
                p.s("]");
                p.end_indent();
                p.end_indent();
            }
        }
    }
}

fn simple_exp(p: &mut AstPrinter, meta: &Meta, ty: &str, exp: &TLAExpr) {
    p.indent_line_col(meta);
    p.s("[type |-> \"");
    p.s(ty);
    p.s("\", ");
    p.new_line();
    p.s(" exp |-> ");
    p.expr(exp);
    p.s("]");
    p.end_indent();
}
