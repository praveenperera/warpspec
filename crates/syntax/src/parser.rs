//! The parser, a port of SANY's JavaCC grammar (`tla+.jj`) and its operator-precedence stack
//!
//! It keeps SANY's quirks that decide what is accepted: the fictitious DEFBREAK token that
//! `belchDEF` inserts before the next definition's left-hand side (which is how an expression
//! knows where it ends), junction lists delimited by bullet columns, and the precedence-range
//! conflicts SANY reports instead of guessing a grouping

mod cursor;
mod decl;
mod expr;
mod instance;
mod opstack;
mod proof;

use crate::ast::{Ident, Module, Unit};
use crate::diag::{Phase, Range};
use crate::lexer::{Bullet, Kw, Tk, Token, lex};
use crate::ops::Operator;
use opstack::OpStack;
use std::cell::{Cell, RefCell};

/// An error found while parsing
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub range: Option<Range>,
    pub message: String,
    /// [`Phase::Parse`] for a syntax or lexical error, or [`Phase::Semantic`] for the few
    /// constructs SANY's parser accepts but has no tree for, which its semantic pass rejects
    pub phase: Phase,
}

pub type PResult<T> = Result<T, ParseError>;

/// Parses the outermost module in `src`, failing on the first error SANY reports for it,
/// including the semantic errors of constructs SANY's parser accepts
pub fn parse(src: &str) -> PResult<Module> {
    let parsed = parse_tree(src)?;
    match parsed.semantic {
        Some(error) => Err(error),
        None => Ok(parsed.module),
    }
}

/// A module whose syntax SANY's parser accepts
pub struct Parsed {
    /// The outermost module
    pub module: Module,
    /// The first error SANY's semantic pass reports for a construct in the tree that its
    /// parser accepts, such as a bare bracket; the semantic pass reports it again, in order
    /// with its other errors, when it reaches the construct
    pub semantic: Option<ParseError>,
}

/// Parses the outermost module in `src`, keeping the constructs SANY's parser accepts and its
/// semantic pass rejects in the tree
pub fn parse_tree(src: &str) -> PResult<Parsed> {
    let lexed = lex(src);
    let mut parser = Parser::new(src, lexed.tokens, lexed.error.is_some());
    parser.belch_def();
    let result = parser.module();
    let Some(lex_error) = lexed.error else {
        return result.map(|module| Parsed {
            module,
            semantic: parser.deferred.map(|deferred| deferred.error),
        });
    };
    match result {
        // the parser failed without looking at the bad text, so SANY's on-demand lexer never
        // got there and the syntax error is the one SANY reports
        Err(err) if !parser.reached_cut.get() => Err(err),
        _ => Err(ParseError {
            range: Some(Range {
                begin_line: lex_error.line,
                begin_col: lex_error.col,
                end_line: lex_error.line,
                end_col: lex_error.col,
            }),
            message: lex_error.message,
            phase: Phase::Parse,
        }),
    }
}

/// What each column said that the parser read while it accepted `toks`, the tokens of a module of
/// `src`, or none where it rejects them
///
/// The parser reads a column only to compare it with an open junction list's, so tokens of the
/// same kinds and spelling, whose columns say the same, are parsed to the same tree
pub(crate) fn column_answers(src: &str, toks: Vec<Token>) -> Option<Vec<bool>> {
    let mut parser = Parser::new(src, toks, false);
    parser.belch_def();
    parser.module().ok()?;
    Some(parser.column_answers.into_inner())
}

/// One open junction list: its bullet kind and column
#[derive(Clone, Copy)]
struct Junction {
    bullet: Bullet,
    column: u32,
}

/// A semantic error found while parsing, with the node SANY's generator finds it at
struct Deferred {
    node: Range,
    error: ParseError,
}

pub(crate) struct Parser<'a> {
    src: &'a str,
    toks: Vec<Token>,
    /// Whether the last token stands in for a lexical error
    cut: bool,
    /// For each module being parsed, innermost last, the modules its INSTANCEs name
    instantiated: Vec<Vec<Ident>>,
    /// Whether the parser has looked at the last token while `cut`, at which point SANY's
    /// lexer would have reported the error
    reached_cut: Cell<bool>,
    /// The semantic error found while parsing that SANY reports first, see
    /// [`Parser::defer_semantic`]
    deferred: Option<Deferred>,
    pos: usize,
    junctions: Vec<Junction>,
    /// For each open junction item, the leftmost column of the tokens it holds (outside
    /// nested junction lists), which must stay right of the bullet; `None` frames swallow the
    /// tokens of a nested list
    indent_frames: Vec<Option<u32>>,
    /// Each comparison of a token's column with an open junction list's, in the order made
    column_answers: RefCell<Vec<bool>>,
    stack: OpStack,
    /// SANY's `lastOp`: the last operator symbol parsed
    last_op: Option<&'static Operator>,
    proof_depth: i32,
    proof_levels: Vec<i32>,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str, toks: Vec<Token>, cut: bool) -> Self {
        Parser {
            src,
            toks,
            cut,
            instantiated: Vec::new(),
            reached_cut: Cell::new(false),
            deferred: None,
            pos: 0,
            junctions: Vec::new(),
            indent_frames: Vec::new(),
            column_answers: RefCell::default(),
            stack: OpStack::default(),
            last_op: None,
            proof_depth: -1,
            proof_levels: Vec::new(),
        }
    }

    fn module(&mut self) -> PResult<Module> {
        let begin = self.expect(Tk::BeginModule, "---- MODULE")?;
        let name = self.name_or_field_keyword()?;
        self.expect(Tk::Separator, "----")?;
        let mut extends = Vec::new();
        if self.eat(Tk::Kw(Kw::Extends)).is_some() {
            extends = self.comma_list(Self::name_or_field_keyword)?;
        }
        self.instantiated.push(Vec::new());
        let units = self.body()?;
        let end = self.expect(Tk::EndModule, "==== or more module body")?;
        let instantiated = self.instantiated.pop().expect("pushed above");
        Ok(Module {
            name,
            extends,
            units,
            instantiated,
            range: span(begin.range(), end.range()),
        })
    }

    fn body(&mut self) -> PResult<Vec<Unit>> {
        let mut units = Vec::new();
        loop {
            let unit = match self.kind() {
                Tk::Separator => {
                    self.bump();
                    Unit::Separator
                }
                Tk::Kw(Kw::Variable) => {
                    let keyword = self.bump().range();
                    let names = self.comma_list(Self::identifier)?;
                    let range = span(keyword, names[names.len() - 1].range);
                    Unit::Variables { names, range }
                }
                Tk::Kw(Kw::Constant) => {
                    let keyword = self.bump().range();
                    let decls = self.comma_list(Self::constant_decl)?;
                    let range = span(keyword, decls[decls.len() - 1].range);
                    Unit::Constants { decls, range }
                }
                Tk::DefBreak => Unit::Def(self.definition()?),
                Tk::Kw(Kw::Local) if self.kind_at(1) == Tk::DefBreak => {
                    Unit::Def(self.definition()?)
                }
                Tk::Kw(Kw::Recursive) => Unit::Recursive(self.recursive()?),
                Tk::Kw(Kw::Local) if self.kind_at(1) == Tk::Kw(Kw::Instance) => {
                    let local = self.bump().range();
                    let mut instance = self.instantiation()?;
                    // SANY's `Instance` node, whose location the copied definitions and the
                    // substitution errors take, starts at LOCAL
                    instance.range = span(local, instance.range);
                    Unit::Instance {
                        local: true,
                        instance,
                    }
                }
                Tk::Kw(Kw::Instance) => Unit::Instance {
                    local: false,
                    instance: self.instantiation()?,
                },
                Tk::Kw(Kw::Assume | Kw::Assumption) => self.assumption()?,
                Tk::Kw(Kw::Theorem | Kw::Proposition) => Unit::Theorem(Box::new(self.theorem()?)),
                Tk::BeginModule => {
                    let module = self.module()?;
                    self.belch_def();
                    Unit::Module(Box::new(module))
                }
                Tk::Kw(Kw::Use) if self.kind_at(1) != Tk::Kw(Kw::Only) => {
                    Unit::UseOrHide(self.use_or_hide_or_by()?)
                }
                Tk::Kw(Kw::Hide) => Unit::UseOrHide(self.use_or_hide_or_by()?),
                _ => return Ok(units),
            };
            units.push(unit);
        }
    }

    fn assumption(&mut self) -> PResult<Unit> {
        let start = self.bump();
        let is_axiom = start.text(self.src) == "AXIOM";
        let mut name = None;
        // LOOKAHEAD(2): [DEFBREAK] Identifier DEF
        if self.kind() == Tk::DefBreak && self.kind_at(1) == Tk::Ident
            || self.kind() == Tk::Ident && self.kind_at(1) == Tk::Def
        {
            self.eat(Tk::DefBreak);
            name = Some(self.identifier()?);
            self.expect(Tk::Def, "==")?;
        }
        self.belch_def();
        let expr = self.expression()?;
        Ok(Unit::Assume {
            name,
            range: span(start.range(), expr.range),
            expr,
            is_axiom,
        })
    }
}

/// The range from the start of `a` to the end of `b`
pub(crate) fn span(a: Range, b: Range) -> Range {
    Range {
        begin_line: a.begin_line,
        begin_col: a.begin_col,
        end_line: b.end_line,
        end_col: b.end_col,
    }
}

/// A string literal's value, its quotes stripped and escapes resolved as SANY does
pub(crate) fn unescape_str(literal: &str) -> String {
    expr::unescape(literal)
}
