//! The token stream: lookahead past a lexical error, JavaCC's errors, junction columns and the
//! DEFBREAK markers SANY inserts before a definition

use super::{Deferred, PResult, ParseError, Parser};
use crate::ast::Ident;
use crate::diag::{Phase, Range};
use crate::lexer::{Kw, OpClass, Tk, Token};
use std::rc::Rc;

impl<'a> Parser<'a> {
    pub(super) fn peek_at(&self, k: usize) -> Token {
        let index = (self.pos + k).min(self.toks.len() - 1);
        self.tok_at(index)
    }

    /// The token at `index`, noting a look at the lexical error's stand-in
    pub(super) fn tok_at(&self, index: usize) -> Token {
        // the stand-in stays last when DEFBREAK markers are inserted before it
        if self.cut && index == self.toks.len() - 1 {
            self.reached_cut.set(true);
        }
        self.toks[index]
    }

    pub(super) fn peek(&self) -> Token {
        self.peek_at(0)
    }

    pub(super) fn kind(&self) -> Tk {
        self.peek().kind
    }

    pub(super) fn kind_at(&self, k: usize) -> Tk {
        self.peek_at(k).kind
    }

    pub(super) fn text(&self, tok: Token) -> &'a str {
        tok.text(self.src)
    }

    /// The source spelling of the token that starts at `range`, such as an operator whose
    /// identifier holds only the canonical name
    pub(super) fn spelling_at(&self, range: Range) -> &'a str {
        let key = (range.begin_line, range.begin_col);
        match self
            .toks
            .binary_search_by_key(&key, |tok| (tok.begin_line, tok.begin_col))
        {
            Ok(i) => self.text(self.toks[i]),
            Err(_) => "",
        }
    }

    pub(super) fn bump(&mut self) -> Token {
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

    pub(super) fn error_at<T>(&self, tok: Token, message: impl Into<String>) -> PResult<T> {
        Err(ParseError {
            range: Some(tok.range()),
            message: message.into(),
            phase: Phase::Parse,
        })
    }

    /// Records an error at `at` that SANY reports from its semantic pass for the tree `node`
    /// its parser builds; [`parse`] returns the one SANY reports first if the module parses
    pub(super) fn defer_semantic(&mut self, node: Range, at: Range, message: &str) {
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

    pub(super) fn unexpected<T>(&self, expecting: &str) -> PResult<T> {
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

    pub(super) fn expect(&mut self, kind: Tk, expecting: &str) -> PResult<Token> {
        if self.kind() == kind {
            Ok(self.bump())
        } else {
            self.unexpected(expecting)
        }
    }

    /// A nonempty list. A comma commits to another item.
    pub(super) fn comma_list<T>(
        &mut self,
        mut item: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Vec<T>> {
        let mut items = vec![item(self)?];
        while self.eat(Tk::Comma).is_some() {
            items.push(item(self)?);
        }
        Ok(items)
    }

    pub(super) fn eat(&mut self, kind: Tk) -> Option<Token> {
        (self.kind() == kind).then(|| self.bump())
    }

    pub(super) fn ident_of(&self, tok: Token) -> Ident {
        Ident {
            name: Rc::from(self.text(tok)),
            range: tok.range(),
        }
    }

    /// SANY's `Identifier()`: an IDENTIFIER other than `@`
    pub(super) fn identifier(&mut self) -> PResult<Ident> {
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
    pub(super) fn name_or_field_keyword(&mut self) -> PResult<Ident> {
        let tok = self.peek();
        if tok.is_field_name_token() {
            self.bump();
            return Ok(self.ident_of(tok));
        }
        self.identifier()
    }

    /// SANY's `isAboveCurrent`: whether a column is right of the innermost bullet
    pub(super) fn above(&self, column: u32) -> bool {
        self.junctions
            .last()
            .is_none_or(|junction| self.column_answer(junction.column < column))
    }

    pub(super) fn next_above(&self) -> bool {
        self.above(self.peek().begin_col)
    }

    pub(super) fn is_new_bullet(&self) -> bool {
        let tok = self.peek();
        match (self.junctions.last(), tok.bullet(self.src)) {
            (Some(junction), Some(bullet)) => {
                self.column_answer(junction.column == tok.begin_col) && junction.bullet == bullet
            }
            _ => false,
        }
    }

    fn column_answer(&self, answer: bool) -> bool {
        self.column_answers.borrow_mut().push(answer);
        answer
    }

    /// SANY's `belchDEF`: scans ahead to the next `==` and inserts a DEFBREAK token before
    /// the left-hand side it belongs to, unless a theorem or the module end comes first
    pub(super) fn belch_def(&mut self) {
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
}
