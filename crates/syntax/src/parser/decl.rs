//! Declarations, definitions and the bounds and parameters they introduce

use super::{PResult, Parser, span};
use crate::ast::{Decl, DeclKind, Def, DefKind, Ident, QuantBound};
use crate::diag::Range;
use crate::lexer::{Kw, OpClass, Tk};
use crate::ops;
use std::rc::Rc;

fn decl_of(ident: Ident) -> Decl {
    Decl {
        range: ident.range,
        raw_name: ident.name.clone(),
        kind: DeclKind::Ident,
        name: ident,
        arity: 0,
    }
}

pub(super) enum DeclSite {
    Declaration,
    Parameter,
}

impl<'a> Parser<'a> {
    pub(super) fn recursive(&mut self) -> PResult<Vec<Decl>> {
        self.expect(Tk::Kw(Kw::Recursive), "RECURSIVE")?;
        self.comma_list(Self::constant_decl)
    }

    /// `ConstantDeclarationItems`: `x`, `F(_, _)`, `-. _`, `_ + _`, `_ ^+`
    pub(super) fn constant_decl(&mut self) -> PResult<Decl> {
        let tok = self.peek();
        match tok.kind {
            Tk::Ident => self.ident_decl(),
            _ => self.some_fix_decl(),
        }
    }

    /// `IdentDecl`: `x` or `F(_, _)`
    pub(super) fn ident_decl(&mut self) -> PResult<Decl> {
        self.declared_name(DeclSite::Declaration)
    }

    fn declared_name(&mut self, site: DeclSite) -> PResult<Decl> {
        let name = self.identifier()?;
        let mut arity = 0;
        let mut end = name.range;
        if self.kind() == Tk::LParen
            && (matches!(site, DeclSite::Parameter) || self.kind_at(1) == Tk::Us)
        {
            self.bump();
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
    }

    /// `SomeFixDecl`: `-. _`, `_ + _` or `_ ^+`
    pub(super) fn some_fix_decl(&mut self) -> PResult<Decl> {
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
    pub(super) fn op_symbol(&mut self) -> Ident {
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
    pub(super) fn in_token(&mut self) -> Ident {
        let tok = self.bump();
        Ident {
            name: Rc::from("\\in"),
            range: tok.range(),
        }
    }

    /// `OperatorOrFunctionDefinition`, entered at `LOCAL` or DEFBREAK
    pub(super) fn definition(&mut self) -> PResult<Def> {
        let local = self.eat(Tk::Kw(Kw::Local));
        self.expect(Tk::DefBreak, "a definition")?;
        let first = self.peek();
        let start = local.map_or(first.range(), |tok| tok.range());
        let next = self.kind_at(1);
        if first.kind == Tk::Ident && next == Tk::LSb {
            let name = self.identifier()?;
            self.bump();
            let bounds = self.comma_list(Self::quant_bound)?;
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
                params = self.comma_list(Self::param_decl)?;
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
            self.declared_name(DeclSite::Parameter)
        } else {
            self.some_fix_decl()
        }
    }

    /// `QuantBound`: `x \in S`, `x, y \in S`, `<<x, y>> \in S`
    pub(super) fn quant_bound(&mut self) -> PResult<QuantBound> {
        let start = self.peek().range();
        let (names, tuple) = if self.kind() == Tk::Lab {
            (self.identifier_tuple()?.0, true)
        } else {
            let names = self.comma_list(Self::identifier)?;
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
    pub(super) fn identifier_tuple(&mut self) -> PResult<(Vec<Ident>, Range)> {
        let open = self.expect(Tk::Lab, "<<")?;
        let mut names = Vec::new();
        if self.kind() == Tk::Ident {
            names = self.comma_list(Self::identifier)?;
        }
        let close = self.expect(Tk::Rab, ">>")?;
        Ok((names, span(open.range(), close.range())))
    }
}
