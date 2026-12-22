//! The parser, a port of SANY's JavaCC grammar (`tla+.jj`) and its operator-precedence stack
//!
//! It keeps SANY's quirks that decide what is accepted: the fictitious DEFBREAK token that
//! `belchDEF` inserts before the next definition's left-hand side (which is how an expression
//! knows where it ends), junction lists delimited by bullet columns, and the precedence-range
//! conflicts SANY reports instead of guessing a grouping

mod expr;
mod opstack;
mod proof;

use std::cell::Cell;
use std::rc::Rc;

use crate::ast::{
    Decl, DeclKind, Def, DefKind, Fact, Ident, Instance, Lambda, Module, OpOrExpr, QuantBound,
    Subst, Unit, UseKind, UseOrHide,
};
use crate::diag::{Phase, Range};
use crate::lexer::{Bullet, Kw, OpClass, StepKind, Tk, Token, lex};
use crate::ops::{self, Operator};

use opstack::OpStack;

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
    let mut parser = Parser {
        src,
        cut: lexed.error.is_some(),
        reached_cut: Cell::new(false),
        deferred: None,
        instantiated: Vec::new(),
        toks: lexed.tokens,
        pos: 0,
        junctions: Vec::new(),
        indent_frames: Vec::new(),
        stack: OpStack::default(),
        last_op: None,
        proof_depth: -1,
        proof_levels: Vec::new(),
    };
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
    stack: OpStack,
    /// SANY's `lastOp`: the last operator symbol parsed
    last_op: Option<&'static Operator>,
    proof_depth: i32,
    proof_levels: Vec<i32>,
}

impl<'a> Parser<'a> {
    // ---- token stream ----

    fn peek_at(&self, k: usize) -> Token {
        let index = (self.pos + k).min(self.toks.len() - 1);
        self.tok_at(index)
    }

    /// The token at `index`, noting a look at the lexical error's stand-in
    fn tok_at(&self, index: usize) -> Token {
        // the stand-in stays last when DEFBREAK markers are inserted before it
        if self.cut && index == self.toks.len() - 1 {
            self.reached_cut.set(true);
        }
        self.toks[index]
    }

    fn peek(&self) -> Token {
        self.peek_at(0)
    }

    fn kind(&self) -> Tk {
        self.peek().kind
    }

    fn kind_at(&self, k: usize) -> Tk {
        self.peek_at(k).kind
    }

    fn text(&self, tok: Token) -> &'a str {
        tok.text(self.src)
    }

    /// The source spelling of the token that starts at `range`, such as an operator whose
    /// identifier holds only the canonical name
    fn spelling_at(&self, range: Range) -> &'a str {
        let key = (range.begin_line, range.begin_col);
        match self
            .toks
            .binary_search_by_key(&key, |tok| (tok.begin_line, tok.begin_col))
        {
            Ok(i) => self.text(self.toks[i]),
            Err(_) => "",
        }
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        if tok.kind != Tk::DefBreak
            && let Some(Some(min)) = self.indent_frames.last_mut()
        {
            *min = (*min).min(tok.begin_col);
        }
        tok
    }

    fn error_at<T>(&self, tok: Token, message: impl Into<String>) -> PResult<T> {
        Err(ParseError {
            range: Some(tok.range()),
            message: message.into(),
            phase: Phase::Parse,
        })
    }

    /// Records an error at `at` that SANY reports from its semantic pass for the tree `node`
    /// its parser builds; [`parse`] returns the one SANY reports first if the module parses
    fn defer_semantic(&mut self, node: Range, at: Range, message: &str) {
        // SANY's generator walks top-down and stops at such a node, so an error at a node
        // enclosing the one found so far comes first, while the parser finishes inner nodes
        // first
        let first = self.deferred.as_ref().is_none_or(|found| {
            (node.begin_line, node.begin_col) <= (found.node.begin_line, found.node.begin_col)
                && (node.end_line, node.end_col) >= (found.node.end_line, found.node.end_col)
        });
        if first {
            self.deferred = Some(Deferred {
                node,
                error: ParseError {
                    range: Some(at),
                    message: message.to_owned(),
                    phase: Phase::Semantic,
                },
            });
        }
    }

    fn unexpected<T>(&self, expecting: &str) -> PResult<T> {
        let tok = self.peek();
        let found = match tok.kind {
            Tk::Eof => "end of file".to_owned(),
            Tk::DefBreak => "the beginning of a definition".to_owned(),
            _ => format!("\"{}\"", self.text(tok)),
        };
        self.error_at(
            tok,
            format!("was expecting {expecting}, encountered {found}"),
        )
    }

    fn expect(&mut self, kind: Tk, expecting: &str) -> PResult<Token> {
        if self.kind() == kind {
            Ok(self.bump())
        } else {
            self.unexpected(expecting)
        }
    }

    fn eat(&mut self, kind: Tk) -> Option<Token> {
        (self.kind() == kind).then(|| self.bump())
    }

    fn ident_of(&self, tok: Token) -> Ident {
        Ident {
            name: Rc::from(self.text(tok)),
            range: tok.range(),
        }
    }

    /// SANY's `Identifier()`: an IDENTIFIER other than `@`
    fn identifier(&mut self) -> PResult<Ident> {
        let tok = self.peek();
        if tok.kind != Tk::Ident {
            return self.unexpected("an identifier");
        }
        if self.text(tok) == "@" {
            return self.error_at(
                tok,
                "the @ symbol cannot be used as an ordinary declared identifier",
            );
        }
        self.bump();
        Ok(self.ident_of(tok))
    }

    /// `Identifier()` after SANY's trick of turning a field-name keyword into an identifier
    fn name_or_field_keyword(&mut self) -> PResult<Ident> {
        let tok = self.peek();
        if tok.is_field_name_token() {
            self.bump();
            return Ok(self.ident_of(tok));
        }
        self.identifier()
    }

    // ---- junction lists ----

    /// SANY's `isAboveCurrent`: whether a column is right of the innermost bullet
    fn above(&self, column: u32) -> bool {
        self.junctions
            .last()
            .is_none_or(|junction| junction.column < column)
    }

    fn next_above(&self) -> bool {
        self.above(self.peek().begin_col)
    }

    fn is_new_bullet(&self) -> bool {
        let tok = self.peek();
        match (self.junctions.last(), tok.bullet(self.src)) {
            (Some(junction), Some(bullet)) => {
                junction.column == tok.begin_col && junction.bullet == bullet
            }
            _ => false,
        }
    }

    // ---- DEFBREAK ----

    /// SANY's `belchDEF`: scans ahead to the next `==` and inserts a DEFBREAK token before
    /// the left-hand side it belongs to, unless a theorem or the module end comes first
    fn belch_def(&mut self) {
        let base = self.pos.checked_sub(1);
        let mut cur = self.pos;
        let stop = |kind: Tk| {
            matches!(
                kind,
                Tk::Eof
                    | Tk::Kw(Kw::Theorem)
                    | Tk::Kw(Kw::Proposition)
                    | Tk::Kw(Kw::Assumption)
                    | Tk::EndModule
            )
        };
        loop {
            let current = self.tok_at(cur).kind;
            let next = if cur + 1 < self.toks.len() {
                self.tok_at(cur + 1).kind
            } else {
                Tk::Eof
            };
            if stop(next) || matches!(current, Tk::Kw(Kw::Theorem) | Tk::Kw(Kw::Proposition)) {
                return;
            }
            if current == Tk::Def {
                break;
            }
            cur += 1;
        }
        // walk back from the token before `==`; the walk may not pass the last consumed token
        let Some(mut t) = cur.checked_sub(1) else {
            return;
        };
        if base.is_some_and(|base| t < base) || (base.is_none() && cur == 0) {
            return;
        }
        let has_prev = |t: usize| base.map_or(t > 0, |base| t > base);
        let kind = |t: usize| self.toks[t].kind;
        let is_op = |kind: Tk| matches!(kind, Tk::Op { .. });
        let is_infix = |kind: Tk| {
            matches!(
                kind,
                Tk::Op {
                    class: OpClass::Infix,
                    ..
                }
            )
        };
        let is_postfix = |kind: Tk| {
            matches!(
                kind,
                Tk::Op {
                    class: OpClass::Postfix,
                    ..
                }
            )
        };
        match kind(t) {
            Tk::RParen | Tk::RSb => {
                let mut depth = 1;
                loop {
                    if !has_prev(t) {
                        return;
                    }
                    t -= 1;
                    let k = kind(t);
                    if matches!(k, Tk::LParen | Tk::LSb) && depth == 1 {
                        break;
                    }
                    if matches!(k, Tk::LParen | Tk::LSb) && depth > 1 {
                        depth -= 1;
                    }
                    if matches!(k, Tk::RParen | Tk::RSb) {
                        depth += 1;
                    }
                }
                if !has_prev(t) {
                    return;
                }
                if kind(t - 1) == Tk::Ident {
                    t -= 1;
                }
            }
            Tk::Ident => {
                let identifier = t;
                if has_prev(t) {
                    let prev = kind(t - 1);
                    let prev2_ident = has_prev(t - 1) && kind(t - 2) == Tk::Ident;
                    if is_op(prev) && !is_postfix(prev) && (!is_infix(prev) || prev2_ident) {
                        t -= 1;
                        if has_prev(t) && kind(t - 1) == Tk::Substitute {
                            t = identifier;
                        } else if is_infix(kind(t)) && has_prev(t) {
                            t -= 1;
                        }
                    }
                }
            }
            other => {
                if is_op(other) && has_prev(t) {
                    t -= 1;
                }
            }
        }
        // inserting before the last consumed token has no effect in SANY
        if base.is_some_and(|base| t <= base) {
            return;
        }
        if t > 0 && self.toks[t - 1].kind == Tk::DefBreak {
            return;
        }
        let target = self.toks[t];
        self.toks.insert(
            t,
            Token {
                kind: Tk::DefBreak,
                start: target.start,
                end: target.start,
                begin_line: target.begin_line,
                begin_col: target.begin_col,
                end_line: target.begin_line,
                end_col: target.begin_col,
            },
        );
    }

    // ---- modules ----

    fn module(&mut self) -> PResult<Module> {
        let begin = self.expect(Tk::BeginModule, "---- MODULE")?;
        let name = self.name_or_field_keyword()?;
        self.expect(Tk::Separator, "----")?;
        let mut extends = Vec::new();
        if self.eat(Tk::Kw(Kw::Extends)).is_some() {
            extends.push(self.name_or_field_keyword()?);
            while self.eat(Tk::Comma).is_some() {
                extends.push(self.name_or_field_keyword()?);
            }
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
                    let mut names = vec![self.identifier()?];
                    while self.eat(Tk::Comma).is_some() {
                        names.push(self.identifier()?);
                    }
                    let range = span(keyword, names[names.len() - 1].range);
                    Unit::Variables { names, range }
                }
                Tk::Kw(Kw::Constant) => {
                    let keyword = self.bump().range();
                    let mut decls = vec![self.constant_decl()?];
                    while self.eat(Tk::Comma).is_some() {
                        decls.push(self.constant_decl()?);
                    }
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

    fn recursive(&mut self) -> PResult<Vec<Decl>> {
        self.expect(Tk::Kw(Kw::Recursive), "RECURSIVE")?;
        let mut decls = vec![self.constant_decl()?];
        while self.eat(Tk::Comma).is_some() {
            decls.push(self.constant_decl()?);
        }
        Ok(decls)
    }

    /// `ConstantDeclarationItems`: `x`, `F(_, _)`, `-. _`, `_ + _`, `_ ^+`
    fn constant_decl(&mut self) -> PResult<Decl> {
        let tok = self.peek();
        match tok.kind {
            Tk::Ident => {
                let name = self.identifier()?;
                let mut arity = 0;
                let mut end = name.range;
                if self.kind() == Tk::LParen && self.kind_at(1) == Tk::Us {
                    self.bump();
                    self.bump();
                    arity = 1;
                    while self.eat(Tk::Comma).is_some() {
                        self.expect(Tk::Us, "_")?;
                        arity += 1;
                    }
                    end = self.expect(Tk::RParen, ")")?.range();
                }
                Ok(Decl {
                    range: span(name.range, end),
                    raw_name: name.name.clone(),
                    kind: DeclKind::Ident,
                    name,
                    arity,
                })
            }
            _ => self.some_fix_decl(),
        }
    }

    /// `SomeFixDecl`: `-. _`, `_ + _` or `_ ^+`
    fn some_fix_decl(&mut self) -> PResult<Decl> {
        let tok = self.peek();
        match tok.kind {
            Tk::Op {
                class: OpClass::Prefix | OpClass::PrefixMinus,
                ..
            } => {
                let raw_name = Rc::from(self.text(tok));
                let name = self.op_symbol();
                let end = self.expect(Tk::Us, "_")?;
                Ok(Decl {
                    name,
                    raw_name,
                    kind: DeclKind::Prefix,
                    arity: 1,
                    range: span(tok.range(), end.range()),
                })
            }
            Tk::Us => {
                self.bump();
                let op = self.peek();
                match op.kind {
                    Tk::Op {
                        class: OpClass::Infix,
                        ..
                    } => {
                        let raw_name = Rc::from(self.text(op));
                        let name = self.op_symbol();
                        let end = self.expect(Tk::Us, "_")?;
                        Ok(Decl {
                            name,
                            raw_name,
                            kind: DeclKind::Infix,
                            arity: 2,
                            range: span(tok.range(), end.range()),
                        })
                    }
                    Tk::Op {
                        class: OpClass::Postfix,
                        ..
                    } => {
                        let raw_name = Rc::from(self.text(op));
                        let name = self.op_symbol();
                        Ok(Decl {
                            range: span(tok.range(), op.range()),
                            name,
                            raw_name,
                            kind: DeclKind::Postfix,
                            arity: 1,
                        })
                    }
                    _ => self.unexpected("an infix or postfix operator"),
                }
            }
            _ => self.unexpected("an identifier, `_` or a prefix operator"),
        }
    }

    /// Consumes an operator token and returns it under its canonical name, recording it as
    /// SANY's `lastOp`
    fn op_symbol(&mut self) -> Ident {
        let tok = self.bump();
        let canon = match tok.kind {
            Tk::Op { canon, .. } => canon,
            _ => unreachable!("op_symbol on a non-operator token"),
        };
        self.last_op = ops::get(canon);
        Ident {
            name: Rc::from(canon),
            range: tok.range(),
        }
    }

    /// Consumes a `\\in` that the grammar matches as the `<IN>` token rather than as an infix
    /// operator, which leaves the last operator, used by the label check, unchanged
    fn in_token(&mut self) -> Ident {
        let tok = self.bump();
        Ident {
            name: Rc::from("\\in"),
            range: tok.range(),
        }
    }

    /// `OperatorOrFunctionDefinition`, entered at `LOCAL` or DEFBREAK
    fn definition(&mut self) -> PResult<Def> {
        let local = self.eat(Tk::Kw(Kw::Local));
        self.expect(Tk::DefBreak, "a definition")?;
        let first = self.peek();
        let start = local.map_or(first.range(), |tok| tok.range());
        let next = self.kind_at(1);
        if first.kind == Tk::Ident && next == Tk::LSb {
            let name = self.identifier()?;
            self.bump();
            let mut bounds = vec![self.quant_bound()?];
            while self.eat(Tk::Comma).is_some() {
                bounds.push(self.quant_bound()?);
            }
            let close = self.expect(Tk::RSb, "]")?.range();
            self.expect(Tk::Def, "==")?;
            self.belch_def();
            let body = self.expression()?;
            return Ok(Def {
                local: local.is_some(),
                range: span(start, body.range),
                head: span(name.range, close),
                name,
                kind: DefKind::Fcn { bounds, body },
            });
        }
        if first.kind == Tk::Ident
            && matches!(
                next,
                Tk::Op {
                    class: OpClass::Postfix,
                    ..
                }
            )
        {
            let param = self.identifier()?;
            let name = self.op_symbol();
            let head = span(param.range, name.range);
            return self.finish_op_def(local.is_some(), start, head, name, vec![decl_of(param)]);
        }
        if first.kind == Tk::Ident
            && matches!(
                next,
                Tk::Op {
                    class: OpClass::Infix,
                    ..
                }
            )
        {
            let left = self.identifier()?;
            let name = self.op_symbol();
            let right = self.identifier()?;
            let head = span(left.range, right.range);
            return self.finish_op_def(
                local.is_some(),
                start,
                head,
                name,
                vec![decl_of(left), decl_of(right)],
            );
        }
        if first.kind == Tk::Ident && matches!(next, Tk::LParen | Tk::Def) {
            let name = self.identifier()?;
            let mut params = Vec::new();
            let mut head = name.range;
            if self.eat(Tk::LParen).is_some() {
                params.push(self.param_decl()?);
                while self.eat(Tk::Comma).is_some() {
                    params.push(self.param_decl()?);
                }
                head = span(head, self.expect(Tk::RParen, ")")?.range());
            }
            self.expect(Tk::Def, "==")?;
            self.belch_def();
            if self.kind() == Tk::Kw(Kw::Instance) {
                let instance = self.instantiation()?;
                return Ok(Def {
                    local: local.is_some(),
                    range: span(start, instance.range),
                    head,
                    name,
                    kind: DefKind::Instance { params, instance },
                });
            }
            let body = self.expression()?;
            return Ok(Def {
                local: local.is_some(),
                range: span(start, body.range),
                head,
                name,
                kind: DefKind::Op { params, body },
            });
        }
        // PrefixLHS
        match first.kind {
            Tk::Op {
                class: OpClass::Prefix | OpClass::PrefixMinus,
                ..
            } => {
                let name = self.op_symbol();
                let param = self.identifier()?;
                let head = span(name.range, param.range);
                self.finish_op_def(local.is_some(), start, head, name, vec![decl_of(param)])
            }
            _ => self.unexpected("a definition's left-hand side"),
        }
    }

    fn finish_op_def(
        &mut self,
        local: bool,
        start: Range,
        head: Range,
        name: Ident,
        params: Vec<Decl>,
    ) -> PResult<Def> {
        self.expect(Tk::Def, "==")?;
        self.belch_def();
        let body = self.expression()?;
        Ok(Def {
            local,
            head,
            range: span(start, body.range),
            name,
            kind: DefKind::Op { params, body },
        })
    }

    /// `IdentDecl | SomeFixDecl` in a definition's parameter list
    fn param_decl(&mut self) -> PResult<Decl> {
        if self.kind() == Tk::Ident {
            let name = self.identifier()?;
            let mut arity = 0;
            let mut end = name.range;
            if self.eat(Tk::LParen).is_some() {
                self.expect(Tk::Us, "_")?;
                arity = 1;
                while self.eat(Tk::Comma).is_some() {
                    self.expect(Tk::Us, "_")?;
                    arity += 1;
                }
                end = self.expect(Tk::RParen, ")")?.range();
            }
            Ok(Decl {
                range: span(name.range, end),
                raw_name: name.name.clone(),
                kind: DeclKind::Ident,
                name,
                arity,
            })
        } else {
            self.some_fix_decl()
        }
    }

    /// `QuantBound`: `x \in S`, `x, y \in S`, `<<x, y>> \in S`
    fn quant_bound(&mut self) -> PResult<QuantBound> {
        let start = self.peek().range();
        let (names, tuple) = if self.kind() == Tk::Lab {
            (self.identifier_tuple()?.0, true)
        } else {
            let mut names = vec![self.identifier()?];
            while self.eat(Tk::Comma).is_some() {
                names.push(self.identifier()?);
            }
            (names, false)
        };
        if !self.kind().is_op("\\in") {
            return self.unexpected("\\in");
        }
        self.in_token();
        let set = self.expression()?;
        Ok(QuantBound {
            range: span(start, set.range),
            names,
            tuple,
            set,
        })
    }

    /// `<< x, y >>` of identifiers, with its full range from `<<` to `>>`
    fn identifier_tuple(&mut self) -> PResult<(Vec<Ident>, Range)> {
        let open = self.expect(Tk::Lab, "<<")?;
        let mut names = Vec::new();
        if self.kind() == Tk::Ident {
            names.push(self.identifier()?);
            while self.eat(Tk::Comma).is_some() {
                names.push(self.identifier()?);
            }
        }
        let close = self.expect(Tk::Rab, ">>")?;
        Ok((names, span(open.range(), close.range())))
    }

    /// `Instantiation`: `INSTANCE M WITH a <- e, ...`
    fn instantiation(&mut self) -> PResult<Instance> {
        let start = self.expect(Tk::Kw(Kw::Instance), "INSTANCE")?;
        let module = self.name_or_field_keyword()?;
        let mut end = module.range;
        let mut substs = Vec::new();
        if self.eat(Tk::Kw(Kw::With)).is_some() {
            let subst = self.substitution()?;
            end = subst.range;
            substs.push(subst);
            // LOOKAHEAD(3): a comma followed by `name <-`
            while self.kind() == Tk::Comma && self.kind_at(2) == Tk::Substitute {
                self.bump();
                let subst = self.substitution()?;
                end = subst.range;
                substs.push(subst);
            }
        }
        if let Some(names) = self.instantiated.last_mut() {
            names.push(module.clone());
        }
        Ok(Instance {
            module,
            substs,
            range: span(start.range(), end),
        })
    }

    fn substitution(&mut self) -> PResult<Subst> {
        let tok = self.peek();
        let target = match tok.kind {
            Tk::Ident => self.identifier()?,
            Tk::Op {
                class: OpClass::Postfix | OpClass::Infix | OpClass::Prefix | OpClass::PrefixMinus,
                ..
            } => self.op_symbol(),
            _ => return self.unexpected("an identifier or operator to substitute"),
        };
        self.expect(Tk::Substitute, "<-")?;
        let value = self.op_or_expr()?;
        Ok(Subst {
            range: span(target.range, value.range()),
            target,
            value,
        })
    }

    /// `OpOrExpr`: a bare operator symbol, a LAMBDA, or an expression
    fn op_or_expr(&mut self) -> PResult<OpOrExpr> {
        let tok = self.peek();
        if let Tk::Op { .. } = tok.kind
            && matches!(
                self.kind_at(1),
                Tk::Comma
                    | Tk::RParen
                    | Tk::DefBreak
                    | Tk::Kw(Kw::Local)
                    | Tk::Kw(Kw::Instance)
                    | Tk::Kw(Kw::Theorem)
                    | Tk::Kw(Kw::Assume)
                    | Tk::EndModule
                    | Tk::Separator
                    | Tk::BeginModule
                    | Tk::Kw(Kw::Assumption)
                    | Tk::Kw(Kw::Constant)
                    | Tk::Kw(Kw::Variable)
                    | Tk::Kw(Kw::Recursive)
            )
            && self.next_above()
        {
            let spelling = self.text(tok);
            let symbol = self.op_symbol();
            // SANY tests the spelling, so the unicode `×` is allowed here
            if spelling == "\\X" || spelling == "\\times" {
                return self.error_at(tok, "\\X may not be used as an infix operator");
            }
            return Ok(OpOrExpr::Op(symbol));
        }
        if tok.kind == Tk::Kw(Kw::Lambda) && self.next_above() {
            return Ok(OpOrExpr::Lambda(self.lambda()?));
        }
        Ok(OpOrExpr::Expr(self.expression()?))
    }

    fn lambda(&mut self) -> PResult<Lambda> {
        let start = self.expect(Tk::Kw(Kw::Lambda), "LAMBDA")?;
        let mut params = vec![self.identifier()?];
        while self.eat(Tk::Comma).is_some() {
            params.push(self.identifier()?);
        }
        self.expect(Tk::Colon, ":")?;
        let body = self.expression()?;
        Ok(Lambda {
            range: span(start.range(), body.range),
            params,
            body: Box::new(body),
        })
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

    /// `UseOrHideOrBy`
    fn use_or_hide_or_by(&mut self) -> PResult<UseOrHide> {
        let start = self.peek();
        let mut only = false;
        let kind = match start.kind {
            Tk::Kw(Kw::Proof) | Tk::Kw(Kw::By) => {
                self.eat(Tk::Kw(Kw::Proof));
                self.expect(Tk::Kw(Kw::By), "BY")?;
                only = self.eat(Tk::Kw(Kw::Only)).is_some();
                UseKind::By
            }
            Tk::Kw(Kw::Use) => {
                self.bump();
                only = self.eat(Tk::Kw(Kw::Only)).is_some();
                UseKind::Use
            }
            Tk::Kw(Kw::Hide) => {
                self.bump();
                UseKind::Hide
            }
            _ => return self.unexpected("USE, HIDE or BY"),
        };
        let mut end = self.toks[self.pos - 1].range();
        let mut facts = Vec::new();
        if self.kind() != Tk::Kw(Kw::Df) && self.starts_fact() {
            facts.push(self.fact()?);
            while self.eat(Tk::Comma).is_some() {
                facts.push(self.fact()?);
            }
        }
        let mut defs = Vec::new();
        if self.eat(Tk::Kw(Kw::Df)).is_some() {
            defs.push(self.fact()?);
            while self.eat(Tk::Comma).is_some() {
                defs.push(self.fact()?);
            }
        }
        if self.pos > 0 {
            end = span(end, self.toks[self.pos - 1].range());
        }
        Ok(UseOrHide {
            kind,
            only,
            facts,
            defs,
            range: span(start.range(), end),
        })
    }

    /// Whether the next token can begin a fact: `MODULE` or an expression
    fn starts_fact(&self) -> bool {
        self.kind() == Tk::Kw(Kw::Module) || self.starts_expression()
    }

    fn fact(&mut self) -> PResult<Fact> {
        if self.eat(Tk::Kw(Kw::Module)).is_some() {
            // unlike EXTENDS and INSTANCE, SANY takes a plain identifier here
            Ok(Fact::Module(self.identifier()?))
        } else {
            Ok(Fact::Expr(self.expression()?))
        }
    }

    /// Whether the next token can start an expression, as JavaCC's choice for an optional
    /// expression decides it
    fn starts_expression(&self) -> bool {
        matches!(
            self.kind(),
            Tk::Ident
                | Tk::Number
                | Tk::Str
                | Tk::LParen
                | Tk::LBc
                | Tk::LSb
                | Tk::Lab
                | Tk::Op { .. }
                | Tk::Kw(
                    Kw::Case
                        | Kw::Choose
                        | Kw::Exists
                        | Kw::Forall
                        | Kw::If
                        | Kw::Let
                        | Kw::TExists
                        | Kw::TForall
                        | Kw::Wf
                        | Kw::Sf,
                )
                | Tk::Step(StepKind::Numbered | StepKind::Implicit)
        )
    }
}

fn decl_of(ident: Ident) -> Decl {
    Decl {
        range: ident.range,
        raw_name: ident.name.clone(),
        kind: DeclKind::Ident,
        name: ident,
        arity: 0,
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
