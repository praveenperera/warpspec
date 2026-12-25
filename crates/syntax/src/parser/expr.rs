//! Expressions: SANY's `Expression`, `ExtendableExpr`, `PrimitiveExp` and the bracketed and
//! keyword-led forms they push onto the operator stack

use std::rc::Rc;

use crate::ast::{
    ExceptComponent, ExceptSpec, Expr, ExprKind, GeneralId, Ident, LetItem, OpArgs, OpOrExpr,
    PathElem, PathKind, Quant, QuantBound,
};
use crate::diag::{Phase, Range};
use crate::lexer::{Bullet, Kw, OpClass, StepKind, Tk, Token};
use crate::ops;

use super::opstack::{Elem, OpOcc};
use super::{Junction, PResult, ParseError, Parser, span};

impl<'a> Parser<'a> {
    fn is_prefix_op_token(kind: Tk) -> bool {
        matches!(
            kind,
            Tk::Op {
                class: OpClass::Prefix,
                ..
            }
        )
    }

    /// `PrefixOpToken() | <op_77>`: a prefix operator or `-`
    fn starts_prefix(&self) -> bool {
        let kind = self.kind();
        Self::is_prefix_op_token(kind) || kind.is_op("-") && self.text(self.peek()) == "-"
    }

    fn is_open_start(kind: Tk) -> bool {
        matches!(
            kind,
            Tk::Kw(
                Kw::Case
                    | Kw::Choose
                    | Kw::Exists
                    | Kw::Forall
                    | Kw::If
                    | Kw::Let
                    | Kw::TExists
                    | Kw::TForall
            )
        )
    }

    fn push_op(&mut self, symbol: Ident) -> PResult<()> {
        let op = self.last_op.expect("an operator was just parsed");
        self.stack.push(Elem::Op(OpOcc {
            op,
            symbol,
            fcn_args: None,
        }));
        if self.stack.size() != 1 {
            self.stack.reduce()?;
        }
        Ok(())
    }

    /// The prefix operators (and `-`) that may precede an operand
    fn prefix_ops(&mut self) -> PResult<()> {
        while self.starts_prefix() && self.next_above() {
            let symbol = self.op_symbol();
            self.push_op(symbol)?;
        }
        Ok(())
    }

    /// SANY's `Expression`
    pub(crate) fn expression(&mut self) -> PResult<Expr> {
        self.stack.new_stack();
        let result = self.expression_inner();
        self.stack.pop_stack();
        result
    }

    fn expression_inner(&mut self) -> PResult<Expr> {
        self.prefix_ops()?;
        self.operand()?;
        let at = self.toks[self.pos.saturating_sub(1)].range();
        self.stack.final_reduce(at)
    }

    /// `OpenExpression | ExtendableExpr`, after the prefix operators
    fn operand(&mut self) -> PResult<()> {
        if Self::is_open_start(self.kind()) && self.next_above() {
            let expr = self.open_expression()?;
            self.stack.push(Elem::Expr(expr));
            Ok(())
        } else if self.next_above() {
            self.extendable_expr()
        } else {
            self.unexpected("an expression")
        }
    }

    fn extendable_expr(&mut self) -> PResult<()> {
        let tok = self.peek();
        let primary = if tok.bullet(self.src).is_some() && self.stack.pre_in_empty_top() {
            self.junctions()?
        } else if matches!(
            tok.kind,
            Tk::LParen | Tk::LBc | Tk::LSb | Tk::Lab | Tk::Kw(Kw::Wf) | Tk::Kw(Kw::Sf)
        ) {
            self.parentheses_expression()?
        } else {
            self.primitive_exp()?
        };
        self.stack.push(Elem::Expr(primary));

        loop {
            let tok = self.peek();
            match tok.kind {
                Tk::Op {
                    class: OpClass::Postfix,
                    ..
                } if self.next_above() => {
                    let symbol = self.op_symbol();
                    self.push_op(symbol)?;
                }
                Tk::Dot if self.next_above() => {
                    let dot = self.bump();
                    let next = self.peek();
                    if !self.next_above() {
                        return self.unexpected("a field name");
                    }
                    let field = if next.is_field_name_token() || next.kind == Tk::Ident {
                        self.bump();
                        self.ident_of(next)
                    } else {
                        return self.unexpected("a field name");
                    };
                    if &*field.name == "@" {
                        return self.error_at(
                            next,
                            "the @ symbol cannot be used as a record field selector",
                        );
                    }
                    self.stack.reduce_record(dot.range(), field)?;
                }
                Tk::LSb if self.next_above() => {
                    let bracket = self.s_bracket_cases()?;
                    match bracket {
                        Bracket::FcnArgs(args, close) => {
                            self.last_op = Some(ops::fcn_op());
                            self.stack.push(Elem::Op(OpOcc {
                                op: ops::fcn_op(),
                                symbol: Ident {
                                    name: Rc::from("["),
                                    range: tok.range(),
                                },
                                fcn_args: Some((args, close)),
                            }));
                            if self.stack.size() != 1 {
                                self.stack.reduce()?;
                            }
                        }
                        Bracket::Expr(expr) => self.stack.push(Elem::Expr(expr)),
                    }
                }
                _ => break,
            }
        }

        let tok = self.peek();
        if matches!(
            tok.kind,
            Tk::Op {
                class: OpClass::Infix,
                ..
            }
        ) && self.next_above()
        {
            let symbol = self.op_symbol();
            self.push_op(symbol)?;
            self.prefix_ops()?;
            self.operand()?;
        } else if tok.kind == Tk::ColonColon && self.next_above() {
            self.label(tok)?;
        }
        Ok(())
    }

    /// `name :: e` or `name(a, b) :: e`, where the label was already pushed as an expression
    fn label(&mut self, colons: Token) -> PResult<()> {
        self.bump();
        let label = match self.stack.top_elem() {
            Some(Elem::Expr(expr)) => label_shape(expr).map(|shape| (shape, expr.range)),
            _ => None,
        };
        let Some(((name, params), label_range)) = label else {
            return self.error_at(colons, "`::` does not follow a label");
        };
        if &*name.name == "@" || params.iter().any(|param| &*param.name == "@") {
            return self.error_at(colons, "the @ symbol cannot be used in a label");
        }
        self.stack.pop_top();
        let body = self.expression()?;
        if matches!(body.kind, ExprKind::Infix(..) | ExprKind::Postfix(..)) {
            let label_op = self.last_op;
            if let Some(Elem::Op(occ)) = self.stack.top_elem()
                && !label_op.is_some_and(|label_op| ops::Operator::prec(occ.op, label_op))
            {
                return Err(ParseError {
                    range: Some(label_range),
                    message: "removing the label would change expression parsing".to_owned(),
                    phase: Phase::Parse,
                });
            }
        }
        let range = span(label_range, body.range);
        self.stack.push(Elem::Expr(Expr {
            kind: ExprKind::Label {
                name,
                params,
                body: Box::new(body),
            },
            range,
        }));
        Ok(())
    }

    /// `Junctions`: a bulleted conjunction or disjunction list
    fn junctions(&mut self) -> PResult<Expr> {
        let first = self.peek();
        let bullet = first.bullet(self.src).expect("junctions start at a bullet");
        self.junctions.push(Junction {
            bullet,
            column: first.begin_col,
        });
        // the list's own tokens are not checked against an enclosing item's bullet
        self.indent_frames.push(None);
        let result = self.junction_items(bullet);
        self.indent_frames.pop();
        self.junctions.pop();
        let items = result?;
        let range = span(
            first.range(),
            items.last().map_or(first.range(), |e| e.range),
        );
        let kind = match bullet {
            Bullet::And => ExprKind::Conj(items),
            Bullet::Or => ExprKind::Disj(items),
        };
        Ok(Expr { kind, range })
    }

    fn junction_items(&mut self, bullet: Bullet) -> PResult<Vec<Expr>> {
        let mut items = vec![self.junction_item(bullet)?];
        while self.is_new_bullet() {
            items.push(self.junction_item(bullet)?);
        }
        Ok(items)
    }

    fn junction_item(&mut self, _bullet: Bullet) -> PResult<Expr> {
        let bullet_tok = self.bump();
        self.indent_frames.push(Some(u32::MAX));
        let result = self.expression();
        let min = self.indent_frames.pop().flatten().unwrap_or(u32::MAX);
        let expr = result?;
        if min <= bullet_tok.begin_col {
            return self.error_at(
                bullet_tok,
                "item is not properly indented inside conjunction or disjunction list item",
            );
        }
        Ok(expr)
    }

    fn open_expression(&mut self) -> PResult<Expr> {
        let tok = self.peek();
        match tok.kind {
            Tk::Kw(Kw::Exists | Kw::Forall) => self.some_quant(),
            Tk::Kw(Kw::TExists | Kw::TForall) => {
                self.bump();
                let quant = if tok.kind == Tk::Kw(Kw::TExists) {
                    Quant::Exists
                } else {
                    Quant::Forall
                };
                let mut names = vec![self.identifier()?];
                while self.eat(Tk::Comma).is_some() {
                    names.push(self.identifier()?);
                }
                self.expect(Tk::Colon, ":")?;
                let body = self.expression()?;
                Ok(Expr {
                    range: span(tok.range(), body.range),
                    kind: ExprKind::TemporalQuant {
                        quant,
                        names,
                        body: Box::new(body),
                    },
                })
            }
            Tk::Kw(Kw::If) => {
                self.bump();
                let cond = self.expression()?;
                self.expect(Tk::Kw(Kw::Then), "THEN")?;
                let then = self.expression()?;
                self.expect(Tk::Kw(Kw::Else), "ELSE")?;
                let other = self.expression()?;
                Ok(Expr {
                    range: span(tok.range(), other.range),
                    kind: ExprKind::If(Box::new(cond), Box::new(then), Box::new(other)),
                })
            }
            Tk::Kw(Kw::Case) => self.case(),
            Tk::Kw(Kw::Let) => {
                self.bump();
                let mut items = Vec::new();
                loop {
                    match self.kind() {
                        Tk::DefBreak => items.push(LetItem::Def(self.definition()?)),
                        Tk::Kw(Kw::Local) if self.kind_at(1) == Tk::DefBreak => {
                            items.push(LetItem::Def(self.definition()?));
                        }
                        Tk::Kw(Kw::Recursive) => items.push(LetItem::Recursive(self.recursive()?)),
                        _ => break,
                    }
                }
                if items.is_empty() {
                    return self.unexpected("a definition");
                }
                self.expect(Tk::Kw(Kw::In), "IN")?;
                let body = self.expression()?;
                Ok(Expr {
                    range: span(tok.range(), body.range),
                    kind: ExprKind::Let(items, Box::new(body)),
                })
            }
            Tk::Kw(Kw::Choose) => {
                self.bump();
                let (names, tuple) = if self.kind() == Tk::Lab {
                    (self.identifier_tuple()?.0, true)
                } else {
                    (vec![self.identifier()?], false)
                };
                let mut set = None;
                if self.kind().is_op("\\in") {
                    self.in_token();
                    set = Some(Box::new(self.expression()?));
                }
                self.expect(Tk::Colon, ":")?;
                let body = self.expression()?;
                Ok(Expr {
                    range: span(tok.range(), body.range),
                    kind: ExprKind::Choose {
                        names,
                        tuple,
                        set,
                        body: Box::new(body),
                    },
                })
            }
            _ => self.unexpected("an expression"),
        }
    }

    fn some_quant(&mut self) -> PResult<Expr> {
        let tok = self.bump();
        let quant = if tok.kind == Tk::Kw(Kw::Exists) {
            Quant::Exists
        } else {
            Quant::Forall
        };
        // LOOKAHEAD(Identifier (COMMA Identifier)* COLON)
        let mut k = 0;
        let unbound = loop {
            if self.kind_at(k) != Tk::Ident {
                break false;
            }
            match self.kind_at(k + 1) {
                Tk::Comma => k += 2,
                Tk::Colon => break true,
                _ => break false,
            }
        };
        if unbound {
            let mut names = vec![self.identifier()?];
            while self.eat(Tk::Comma).is_some() {
                names.push(self.identifier()?);
            }
            self.expect(Tk::Colon, ":")?;
            let body = self.expression()?;
            return Ok(Expr {
                range: span(tok.range(), body.range),
                kind: ExprKind::UnboundQuant {
                    quant,
                    names,
                    body: Box::new(body),
                },
            });
        }
        let mut bounds = vec![self.quant_bound()?];
        while self.eat(Tk::Comma).is_some() {
            bounds.push(self.quant_bound()?);
        }
        self.expect(Tk::Colon, ":")?;
        let body = self.expression()?;
        Ok(Expr {
            range: span(tok.range(), body.range),
            kind: ExprKind::Quant {
                quant,
                bounds,
                body: Box::new(body),
            },
        })
    }

    /// SANY's `caseSep`: `[]` to the right of the current bullet
    fn case_sep(&self) -> bool {
        let tok = self.peek();
        tok.kind.is_op("[]") && self.above(tok.begin_col)
    }

    fn case(&mut self) -> PResult<Expr> {
        let start = self.bump();
        let mut arms = vec![self.case_arm()?];
        let mut other = None;
        while self.case_sep() && self.kind_at(1) != Tk::Kw(Kw::Other) {
            self.bump();
            arms.push(self.case_arm()?);
        }
        if self.case_sep() {
            self.bump();
            self.expect(Tk::Kw(Kw::Other), "OTHER")?;
            self.expect(Tk::Arrow, "->")?;
            other = Some(Box::new(self.expression()?));
        }
        let end = other
            .as_ref()
            .map_or_else(|| arms.last().expect("an arm").1.range, |e| e.range);
        Ok(Expr {
            range: span(start.range(), end),
            kind: ExprKind::Case { arms, other },
        })
    }

    fn case_arm(&mut self) -> PResult<(Expr, Expr)> {
        let guard = self.expression()?;
        self.expect(Tk::Arrow, "->")?;
        let value = self.expression()?;
        Ok((guard, value))
    }

    /// `[e, ...]` with no function before it: SANY's parser builds a function application
    /// with no function, which its semantic pass rejects at the bracket, so the error is
    /// deferred until the module has parsed and the tree gets a stand-in
    fn bare_bracket(&mut self, open: Token, args: Vec<Expr>, close: Range) -> Expr {
        let range = span(open.range(), close);
        self.defer_semantic(range, open.range(), "unsupported expression type `[`");
        // SANY's `SBracketCases` makes function application the last operator, which a
        // label's precedence check reads
        self.last_op = Some(ops::fcn_op());
        Expr {
            range,
            kind: ExprKind::BareBracket {
                open: open.range(),
                args,
            },
        }
    }

    fn parentheses_expression(&mut self) -> PResult<Expr> {
        let open = self.peek();
        match self.kind() {
            Tk::LParen => self.paren_expr(),
            Tk::LBc => self.brace_cases(),
            Tk::LSb => match self.s_bracket_cases()? {
                Bracket::FcnArgs(args, close) => Ok(self.bare_bracket(open, args, close)),
                Bracket::Expr(expr) => Ok(expr),
            },
            Tk::Lab => self.tuple_or_action(),
            Tk::Kw(Kw::Wf | Kw::Sf) => self.fairness(),
            _ => self.unexpected("an expression"),
        }
    }

    fn paren_expr(&mut self) -> PResult<Expr> {
        let open = self.expect(Tk::LParen, "(")?;
        let inner = self.expression()?;
        let close = self.expect(Tk::RParen, ")")?;
        Ok(Expr {
            range: span(open.range(), close.range()),
            kind: ExprKind::Paren(Box::new(inner)),
        })
    }

    /// Whether `IdentifierTuple | IDENTIFIER` followed by `follow` is next
    fn ids_then(&self, follow: Tk) -> bool {
        match self.kind() {
            Tk::Ident => self.kind_at(1) == follow,
            Tk::Lab => {
                let mut k = 1;
                if self.kind_at(k) == Tk::Ident {
                    k += 1;
                    while self.kind_at(k) == Tk::Comma && self.kind_at(k + 1) == Tk::Ident {
                        k += 2;
                    }
                }
                self.kind_at(k) == Tk::Rab && self.kind_at(k + 1) == follow
            }
            _ => false,
        }
    }

    fn brace_cases(&mut self) -> PResult<Expr> {
        let open = self.bump();
        let mut elems = Vec::new();
        let mut kind = None;
        if self.match_fcn_const_from(self.pos) {
            let start = self.peek().range();
            let (names, tuple, lhs_range) = if self.kind() == Tk::Lab {
                let (names, range) = self.identifier_tuple()?;
                (names, true, range)
            } else {
                let id = self.identifier()?;
                let range = id.range;
                (vec![id], false, range)
            };
            if !self.kind().is_op("\\in") {
                return self.unexpected("\\in");
            }
            let in_symbol = self.in_token();
            let set = self.expression()?;
            if self.eat(Tk::Colon).is_some() {
                let pred = self.expression()?;
                let bound = QuantBound {
                    range: span(start, set.range),
                    names,
                    tuple,
                    set,
                };
                kind = Some(ExprKind::SubsetOf(Box::new(bound), Box::new(pred)));
            } else {
                // SANY's BraceCases wraps tn_0 (Identifier or IdentifierTuple) in an N_GeneralId
                // as the LHS of N_InfixExpr; for IdentifierTuple this passes parsing and fails
                // semantic analysis in Generator.Selector
                let lhs = if tuple {
                    Expr {
                        range: lhs_range,
                        kind: ExprKind::Name(GeneralId {
                            path: vec![PathElem {
                                kind: PathKind::IdentTuple,
                                args: None,
                                range: lhs_range,
                            }],
                            range: lhs_range,
                        }),
                    }
                } else {
                    name_expr(names.into_iter().next().expect("one name"))
                };
                elems.push(Expr {
                    range: span(start, set.range),
                    kind: ExprKind::Infix(in_symbol, Box::new(lhs), Box::new(set)),
                });
                while self.eat(Tk::Comma).is_some() {
                    elems.push(self.expression()?);
                }
            }
        } else if self.ids_then(Tk::Comma) {
            elems.push(self.expression()?);
            while self.eat(Tk::Comma).is_some() {
                elems.push(self.expression()?);
            }
        } else if self.ids_then(Tk::Colon) {
            let elem = self.expression()?;
            self.expect(Tk::Colon, ":")?;
            let bounds = self.quant_bounds()?;
            kind = Some(ExprKind::SetOfAll(Box::new(elem), bounds));
        } else if self.kind() != Tk::RBc {
            let first = self.expression()?;
            if self.kind() == Tk::Colon {
                let colon = self.bump();
                // SANY tests the spelling, so `{a ∈ b : c}` is allowed
                if let ExprKind::Infix(op, ..) = &first.kind
                    && self.spelling_at(op.range) == "\\in"
                {
                    return self.error_at(colon, "form {a \\in b : c \\in d} is not allowed");
                }
                let bounds = self.quant_bounds()?;
                kind = Some(ExprKind::SetOfAll(Box::new(first), bounds));
            } else {
                elems.push(first);
                while self.eat(Tk::Comma).is_some() {
                    elems.push(self.expression()?);
                }
            }
        }
        let close = self.expect(Tk::RBc, "}")?;
        Ok(Expr {
            range: span(open.range(), close.range()),
            kind: kind.unwrap_or(ExprKind::SetEnum(elems)),
        })
    }

    /// SANY's `matchFcnConst`, with the opening bracket already consumed: whether the next
    /// tokens are `<<ids>> \in` or `id, ..., id \in` with no `@`
    fn match_fcn_const_from(&self, first: usize) -> bool {
        let tok = |k: usize| self.tok_at((first + k).min(self.toks.len() - 1));
        let text = |k: usize| self.text(tok(k));
        match tok(0).kind {
            Tk::Lab => {
                let mut count = 1;
                let mut at = false;
                let mut k = 0;
                while count != 0 {
                    k += 1;
                    match tok(k).kind {
                        Tk::Lab => count += 1,
                        Tk::Rab => count -= 1,
                        Tk::Ident if text(k) == "@" => at = true,
                        Tk::Eof => return false,
                        _ => {}
                    }
                }
                !at && tok(k + 1).kind.is_op("\\in")
            }
            Tk::Ident => {
                if text(0) == "@" {
                    return false;
                }
                let mut k = 1;
                while tok(k).kind == Tk::Comma {
                    if tok(k + 1).kind != Tk::Ident || text(k + 1) == "@" {
                        return false;
                    }
                    k += 2;
                }
                tok(k).kind.is_op("\\in")
            }
            _ => false,
        }
    }

    pub(super) fn quant_bounds(&mut self) -> PResult<Vec<QuantBound>> {
        let mut bounds = vec![self.quant_bound()?];
        while self.eat(Tk::Comma).is_some() {
            bounds.push(self.quant_bound()?);
        }
        Ok(bounds)
    }

    fn s_bracket_cases(&mut self) -> PResult<Bracket> {
        let open = self.bump();
        let made = |kind: ExprKind, close: Token| {
            Bracket::Expr(Expr {
                kind,
                range: span(open.range(), close.range()),
            })
        };
        if self.match_fcn_const_from(self.pos) {
            let bounds = self.quant_bounds()?;
            self.expect(Tk::MapTo, "|->")?;
            let body = self.expression()?;
            let close = self.expect(Tk::RSb, "]")?;
            return Ok(made(ExprKind::FcnConst(bounds, Box::new(body)), close));
        }
        let first = self.peek();
        let field_first = first.kind == Tk::Ident || first.is_field_name_token();
        if field_first && self.kind_at(1) == Tk::MapTo {
            let mut fields = vec![self.field(Tk::MapTo, true)?];
            while self.eat(Tk::Comma).is_some() {
                fields.push(self.field(Tk::MapTo, false)?);
            }
            let close = self.expect(Tk::RSb, "]")?;
            return Ok(made(ExprKind::Record(fields), close));
        }
        if first.kind == Tk::Ident && self.kind_at(1) == Tk::Colon {
            let mut fields = vec![self.field(Tk::Colon, false)?];
            while self.eat(Tk::Comma).is_some() {
                fields.push(self.field(Tk::Colon, false)?);
            }
            let close = self.expect(Tk::RSb, "]")?;
            return Ok(made(ExprKind::RecordSet(fields), close));
        }
        let head = self.expression()?;
        match self.kind() {
            Tk::Comma | Tk::RSb => {
                let mut args = vec![head];
                while self.eat(Tk::Comma).is_some() {
                    args.push(self.expression()?);
                }
                let close = self.expect(Tk::RSb, "]")?;
                Ok(Bracket::FcnArgs(args, close.range()))
            }
            Tk::Arrow => {
                self.bump();
                let range = self.expression()?;
                let close = self.expect(Tk::RSb, "]")?;
                Ok(made(
                    ExprKind::SetOfFcns(Box::new(head), Box::new(range)),
                    close,
                ))
            }
            Tk::Kw(Kw::Except) => {
                self.bump();
                let mut specs = vec![self.except_spec()?];
                while self.eat(Tk::Comma).is_some() {
                    specs.push(self.except_spec()?);
                }
                let close = self.expect(Tk::RSb, "]")?;
                Ok(made(ExprKind::Except(Box::new(head), specs), close))
            }
            Tk::ArSb => {
                self.bump();
                let sub = self.reduced_expression()?;
                Ok(Bracket::Expr(Expr {
                    range: span(open.range(), sub.range),
                    kind: ExprKind::Action {
                        square: true,
                        action: Box::new(head),
                        sub: Box::new(sub),
                    },
                }))
            }
            _ => self.unexpected("`]`, `,`, `->`, EXCEPT or `]_`"),
        }
    }

    /// `FieldVal` or `FieldSet`; the first field of a record may be a keyword
    fn field(&mut self, sep: Tk, keyword_ok: bool) -> PResult<(Ident, Expr)> {
        let tok = self.peek();
        let name = if keyword_ok && tok.is_field_name_token() {
            self.bump();
            self.ident_of(tok)
        } else {
            self.identifier()?
        };
        self.expect(sep, if sep == Tk::MapTo { "|->" } else { ":" })?;
        let value = self.expression()?;
        Ok((name, value))
    }

    fn except_spec(&mut self) -> PResult<ExceptSpec> {
        let bang = self.expect(Tk::Bang, "!")?;
        let mut path = Vec::new();
        loop {
            match self.kind() {
                Tk::Dot => {
                    self.bump();
                    let tok = self.peek();
                    if tok.kind != Tk::Ident && !tok.is_field_name_token() {
                        return self.unexpected("a field name");
                    }
                    self.bump();
                    let field = self.ident_of(tok);
                    if &*field.name == "@" {
                        return self.error_at(
                            tok,
                            "the @ symbol cannot be used as a record field selector",
                        );
                    }
                    path.push(ExceptComponent::Field(field));
                }
                Tk::LSb => {
                    self.bump();
                    let mut index = vec![self.expression()?];
                    while self.eat(Tk::Comma).is_some() {
                        index.push(self.expression()?);
                    }
                    self.expect(Tk::RSb, "]")?;
                    path.push(ExceptComponent::Index(index));
                }
                _ => break,
            }
        }
        if path.is_empty() {
            return self.unexpected("`.` or `[`");
        }
        if !(self.kind().is_op("=") && self.text(self.peek()) == "=") {
            return self.unexpected("=");
        }
        self.bump();
        let value = self.expression()?;
        Ok(ExceptSpec {
            range: span(bang.range(), value.range),
            path,
            value,
        })
    }

    fn tuple_or_action(&mut self) -> PResult<Expr> {
        let open = self.bump();
        let mut elems = Vec::new();
        if !matches!(self.kind(), Tk::Rab | Tk::ArAb) {
            elems.push(self.expression()?);
            while self.eat(Tk::Comma).is_some() {
                elems.push(self.expression()?);
            }
        }
        match self.kind() {
            Tk::Rab => {
                let close = self.bump();
                Ok(Expr {
                    range: span(open.range(), close.range()),
                    kind: ExprKind::Tuple(elems),
                })
            }
            Tk::ArAb => {
                self.bump();
                let sub = self.reduced_expression()?;
                // `<<A>>_v` takes exactly the one action SANY's semantic pass expects
                let action = if elems.len() == 1 {
                    elems.pop().expect("one element")
                } else {
                    Expr {
                        range: open.range(),
                        kind: ExprKind::Tuple(elems),
                    }
                };
                Ok(Expr {
                    range: span(open.range(), sub.range),
                    kind: ExprKind::Action {
                        square: false,
                        action: Box::new(action),
                        sub: Box::new(sub),
                    },
                })
            }
            _ => self.unexpected(">> or >>_"),
        }
    }

    /// `ReducedExpression`: what may follow `]_`, `>>_`, `WF_` and `SF_`
    fn reduced_expression(&mut self) -> PResult<Expr> {
        Ok(self.reduced_expression_hooked()?.0)
    }

    /// `ReducedExpression`, also returning what SANY's `FairnessHook` holds
    fn reduced_expression_hooked(&mut self) -> PResult<(Expr, Hook)> {
        match self.kind() {
            Tk::Ident => {
                let start = self.peek().range();
                let mut path = Vec::new();
                loop {
                    let tok = self.bump();
                    let ident = self.ident_of(tok);
                    let mut args = None;
                    let mut end = ident.range;
                    if self.kind() == Tk::LParen {
                        let (parsed, close) = self.op_args()?;
                        args = Some(parsed);
                        end = close;
                    }
                    path.push(PathElem {
                        range: span(ident.range, end),
                        kind: PathKind::Name(ident),
                        args,
                    });
                    if self.kind() == Tk::Bang {
                        self.bump();
                        if self.kind() != Tk::Ident {
                            return self.unexpected("an identifier");
                        }
                    } else {
                        break;
                    }
                }
                let last = path.last_mut().expect("one element");
                let hook = last.args.take().map_or(Hook::Unlinkable, Hook::Args);
                last.range = match &last.kind {
                    PathKind::Name(ident) => ident.range,
                    _ => last.range,
                };
                let range = span(start, path.last().expect("one element").range);
                Ok((
                    Expr {
                        range,
                        kind: ExprKind::Name(GeneralId { path, range }),
                    },
                    hook,
                ))
            }
            Tk::LParen => Ok((self.paren_expr()?, Hook::Linkable)),
            Tk::LBc => Ok((self.brace_cases()?, Hook::Linkable)),
            Tk::LSb => {
                let open = self.peek();
                match self.s_bracket_cases()? {
                    Bracket::Expr(expr) => Ok((expr, Hook::Linkable)),
                    Bracket::FcnArgs(args, close) => {
                        Ok((self.bare_bracket(open, args, close), Hook::Unlinkable))
                    }
                }
            }
            Tk::Lab => Ok((self.tuple_or_action()?, Hook::Linkable)),
            _ => self.unexpected("an identifier or bracketed expression"),
        }
    }

    fn fairness(&mut self) -> PResult<Expr> {
        let tok = self.bump();
        let strong = tok.kind == Tk::Kw(Kw::Sf);
        let (sub, hook) = self.reduced_expression_hooked()?;
        if self.kind() == Tk::LParen {
            self.bump();
            let action = self.expression()?;
            let close = self.expect(Tk::RParen, ")")?;
            let sub = match hook {
                Hook::Args(args) => {
                    // `WF_f(x)(A)`: the hooked arguments belong to the subscript
                    let ExprKind::Name(mut gid) = sub.kind else {
                        unreachable!("a hook only comes from a name")
                    };
                    let last = gid.path.last_mut().expect("one element");
                    last.args = Some(args);
                    Expr {
                        kind: ExprKind::Name(gid),
                        range: sub.range,
                    }
                }
                Hook::Linkable => sub,
                Hook::Unlinkable => {
                    return self.error_at(
                        tok,
                        "error in fairness expression: could not link arguments",
                    );
                }
            };
            return Ok(Expr {
                range: span(tok.range(), close.range()),
                kind: ExprKind::Fairness {
                    strong,
                    sub: Box::new(sub),
                    action: Box::new(OpOrExpr::Expr(action)),
                },
            });
        }
        match hook {
            Hook::Linkable | Hook::Unlinkable => {
                self.error_at(tok, "ill-structured fairness expression")
            }
            Hook::Args(mut args) if args.items.len() == 1 => {
                let action = args.items.pop().expect("one argument");
                // SANY's parser takes any argument here and its semantic pass rejects an
                // operator, so the error waits for the end of the parse
                if !matches!(action, OpOrExpr::Expr(_)) {
                    let range = action.range();
                    self.defer_semantic(
                        range,
                        range,
                        "an operator used where an expression is required",
                    );
                }
                Ok(Expr {
                    range: span(tok.range(), action.range()),
                    kind: ExprKind::Fairness {
                        strong,
                        sub: Box::new(sub),
                        action: Box::new(action),
                    },
                })
            }
            Hook::Args(_) => self.error_at(tok, "error in fairness expression"),
        }
    }

    /// `OpArgs`: `( OpOrExpr, ... )`
    pub(super) fn op_args(&mut self) -> PResult<(OpArgs, Range)> {
        let open = self.expect(Tk::LParen, "(")?;
        let mut items = vec![self.op_or_expr()?];
        while self.eat(Tk::Comma).is_some() {
            items.push(self.op_or_expr()?);
        }
        let close = self.expect(Tk::RParen, ")")?.range();
        let range = span(open.range(), close);
        Ok((OpArgs { items, range }, close))
    }

    /// Whether `OpArgs` starts here under JavaCC's LOOKAHEAD(2): `(` and a token that can
    /// begin an `OpOrExpr`
    fn starts_op_args(&self) -> bool {
        self.kind() == Tk::LParen && {
            let next = self.kind_at(1);
            matches!(
                next,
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
                            | Kw::Sf
                            | Kw::Lambda
                    )
                    | Tk::Step(StepKind::Numbered | StepKind::Implicit)
            )
        }
    }

    fn primitive_exp(&mut self) -> PResult<Expr> {
        let tok = self.peek();
        match tok.kind {
            Tk::Str => {
                self.bump();
                return Ok(Expr {
                    range: tok.range(),
                    kind: ExprKind::Str(Rc::from(unescape(self.text(tok)))),
                });
            }
            Tk::Number => {
                self.bump();
                if self.kind() == Tk::Dot && self.kind_at(1) == Tk::Number {
                    self.bump();
                    let frac = self.bump();
                    return Ok(Expr {
                        range: span(tok.range(), frac.range()),
                        kind: ExprKind::Decimal(
                            Rc::from(self.text(tok)),
                            Rc::from(self.text(frac)),
                        ),
                    });
                }
                return Ok(Expr {
                    range: tok.range(),
                    kind: ExprKind::Number(Rc::from(self.text(tok))),
                });
            }
            _ => {}
        }
        let first = match tok.kind {
            Tk::Ident => {
                self.bump();
                PathKind::Name(self.ident_of(tok))
            }
            Tk::Step(StepKind::Numbered | StepKind::Implicit) => {
                self.bump();
                if self.proof_level() < 0 && self.proof_depth <= 0 {
                    return self.error_at(tok, "step number used outside proof");
                }
                if self.text(tok).as_bytes().get(1) == Some(&b'+') {
                    return self.error_at(tok, "<+> step number used in an expression");
                }
                // SANY rewrites only `<*>a` here, so `<01>a` keeps its spelling
                let name = if tok.kind == Tk::Step(StepKind::Implicit) {
                    self.corrected_step_num(tok)
                } else {
                    Rc::from(self.text(tok))
                };
                PathKind::Name(Ident {
                    name,
                    range: tok.range(),
                })
            }
            Tk::Op {
                class: OpClass::Infix | OpClass::Postfix | OpClass::PrefixMinus,
                ..
            } => PathKind::Name(self.op_symbol()),
            _ => return self.unexpected("an expression"),
        };
        let mut path = Vec::new();
        let mut args = None;
        let mut end = tok.range();
        if self.starts_op_args() {
            let (parsed, close) = self.op_args()?;
            args = Some(parsed);
            end = close;
        }
        path.push(PathElem {
            kind: first,
            args,
            range: span(tok.range(), end),
        });
        while self.kind() == Tk::Bang {
            path.push(self.bang_ext()?);
        }
        let range = span(tok.range(), path.last().expect("one element").range);
        Ok(Expr {
            range,
            kind: ExprKind::Name(GeneralId { path, range }),
        })
    }

    /// `BangExt`: `!name`, `!name(args)`, `!(args)`, or a structural selector
    fn bang_ext(&mut self) -> PResult<PathElem> {
        let bang = self.bump();
        let tok = self.peek();
        let kind = match tok.kind {
            Tk::Ident if self.text(tok) != "@" => {
                self.bump();
                PathKind::Name(self.ident_of(tok))
            }
            Tk::Op { .. } => PathKind::Name(self.op_symbol()),
            Tk::LParen => {
                let (args, close) = self.op_args()?;
                return Ok(PathElem {
                    kind: PathKind::Args,
                    args: Some(args),
                    range: span(bang.range(), close),
                });
            }
            Tk::Lab | Tk::Rab | Tk::Colon => {
                self.bump();
                PathKind::Struct(Rc::from(self.text(tok)))
            }
            Tk::Ident => {
                self.bump();
                PathKind::Struct(Rc::from("@"))
            }
            Tk::Number => {
                self.bump();
                if self.kind() == Tk::Dot && self.kind_at(1) == Tk::Number {
                    return self.error_at(tok, "illegal structural term");
                }
                PathKind::Struct(Rc::from(self.text(tok)))
            }
            _ => return self.unexpected("a name or selector after `!`"),
        };
        let mut args = None;
        let mut end = tok.range();
        if matches!(kind, PathKind::Name(_)) && self.starts_op_args() {
            let (parsed, close) = self.op_args()?;
            args = Some(parsed);
            end = close;
        }
        Ok(PathElem {
            kind,
            args,
            range: span(bang.range(), end),
        })
    }

    fn proof_level(&self) -> i32 {
        if self.proof_depth < 0 {
            self.proof_depth
        } else {
            self.proof_levels[self.proof_depth as usize]
        }
    }
}

/// What SANY's `FairnessHook` holds after a `ReducedExpression`, which decides what may
/// follow `WF_v` or `SF_v`
enum Hook {
    /// The arguments of the last name of a `NoOpExtension`, as `WF_v(A)` lexes `v(A)`
    Args(OpArgs),
    /// Nothing, after a kind of expression SANY attaches a following `(A)` to
    Linkable,
    /// Nothing, after a name or a bare bracket, which a following `(A)` can't attach to
    Unlinkable,
}

/// What `SBracketCases` produced: a full expression, or the argument list of a function
/// application that the operator stack attaches to the expression before it
pub(super) enum Bracket {
    Expr(Expr),
    FcnArgs(Vec<Expr>, Range),
}

fn name_expr(ident: Ident) -> Expr {
    let range = ident.range;
    Expr {
        range,
        kind: ExprKind::Name(GeneralId {
            path: vec![PathElem {
                kind: PathKind::Name(ident),
                args: None,
                range,
            }],
            range,
        }),
    }
}

/// The label name and parameters an expression spells, if it is shaped like a label: a bare
/// identifier, or one applied to bare identifiers
fn label_shape(expr: &Expr) -> Option<(Ident, Vec<Ident>)> {
    let ExprKind::Name(gid) = &expr.kind else {
        return None;
    };
    let last = gid.path.last()?;
    // SANY's isLabel rejects a bare N_GeneralId with a non-empty IdPrefix (`A!lbl :: e`),
    // but accepts any N_OpApplication whose arguments are simple names, ignoring any IdPrefix
    // on the operator (`A!B!lbl(x) :: e` takes `lbl` as the label name)
    if gid.path.len() > 1 && last.args.is_none() {
        return None;
    }
    let PathKind::Name(name) = &last.kind else {
        return None;
    };
    let params = match &last.args {
        None => Vec::new(),
        Some(args) => args
            .items
            .iter()
            .map(|arg| match arg {
                OpOrExpr::Expr(Expr {
                    kind: ExprKind::Name(gid),
                    ..
                }) => gid.simple().cloned(),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?,
    };
    Some((name.clone(), params))
}

/// SANY's `reduceString`: strips the quotes and resolves escapes
pub(crate) fn unescape(literal: &str) -> String {
    let inner = &literal[1..literal.len() - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('f') => out.push('\u{c}'),
                Some('t') => out.push('\t'),
                Some(other) => out.push(other),
                None => {}
            }
        } else {
            out.push(ch);
        }
    }
    out
}
