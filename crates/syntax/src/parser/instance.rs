//! `INSTANCE ... WITH` and the operator arguments a substitution or a call takes

use super::{PResult, Parser, span};
use crate::ast::{Instance, Lambda, OpOrExpr, Subst};
use crate::lexer::{Kw, OpClass, Tk};

impl<'a> Parser<'a> {
    /// `Instantiation`: `INSTANCE M WITH a <- e, ...`
    pub(super) fn instantiation(&mut self) -> PResult<Instance> {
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

    pub(super) fn substitution(&mut self) -> PResult<Subst> {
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
    pub(super) fn op_or_expr(&mut self) -> PResult<OpOrExpr> {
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

    pub(super) fn lambda(&mut self) -> PResult<Lambda> {
        let start = self.expect(Tk::Kw(Kw::Lambda), "LAMBDA")?;
        let params = self.comma_list(Self::identifier)?;
        self.expect(Tk::Colon, ":")?;
        let body = self.expression()?;
        Ok(Lambda {
            range: span(start.range(), body.range),
            params,
            body: Box::new(body),
        })
    }
}
