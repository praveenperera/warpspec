//! Macro definitions, their expansion and the substitution of arguments into their bodies

use super::{PErr, PResult, Parser, meta_at, naming, non_null, plain, rewrap};
use crate::ast::{
    Assert, Assign, Call, CallGoto, CallReturn, Clause, Either, Goto, If, LabelEither, LabelIf,
    LabeledStmt, Lhs, Macro, MacroCall, Meta, PrintS, Return, SingleAssign, Skip, Stmt, When,
    While, With,
};
use crate::error::PcalError;
use crate::expr::TLAExpr;
use crate::token::{IntPair, Region, TokenType};

/// `ParseAlgorithm.ExpandMacrosInStmtSeq`: replaces each macro call in the sequence, and
/// in the unlabeled sequences inside its statements, by the macro's body
pub(super) fn expand_macros_in_stmt_seq(stmtseq: &mut Vec<Stmt>, macros: &[Macro]) -> PResult<()> {
    let mut i = 0;
    while i < stmtseq.len() {
        match &mut stmtseq[i] {
            Stmt::LabelIf(node) => {
                expand_macros_in_stmt_seq(&mut node.unlab_then, macros)?;
                expand_macros_in_stmt_seq(&mut node.unlab_else, macros)?;
            }
            Stmt::LabelEither(node) => {
                for clause in &mut node.clauses {
                    expand_macros_in_stmt_seq(&mut clause.unlab_or, macros)?;
                }
            }
            Stmt::With(node) => expand_macros_in_stmt_seq(&mut node.do_, macros)?,
            Stmt::While(node) => expand_macros_in_stmt_seq(&mut node.unlab_do, macros)?,
            Stmt::MacroCall(call) => {
                let expansion = expand_macro_call(call, macros)?;
                let len = expansion.len();
                stmtseq.splice(i..=i, expansion);
                // the expansion is not searched again
                i += len;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    Ok(())
}

/// `ParseAlgorithm.CheckForDuplicateMacros`
pub(super) fn check_for_duplicate_macros(macros: &[Macro]) -> PResult<()> {
    for (i, m) in macros.iter().enumerate() {
        if macros[i + 1..].iter().any(|other| other.name == m.name) {
            return Err(plain(format!(
                "Multiple definitions of macro name `{}'",
                m.name
            )));
        }
    }
    Ok(())
}

/// `ParseAlgorithm.ExpandMacroCall`: the macro's body with the call's arguments for its
/// parameters, the first statement taking the call's label
fn expand_macro_call(call: &MacroCall, macros: &[Macro]) -> PResult<Vec<Stmt>> {
    // Java keeps the last definition with the name
    let Some(macro_def) = macros.iter().rev().find(|m| m.name == call.name) else {
        return Err(naming(
            format!(
                "Macro {} undefined,\n    at {}",
                call.name,
                call.meta.location()
            ),
            &call.meta,
        ));
    };
    if macro_def.params.len() != call.args.len() {
        return Err(naming(
            format!(
                "Macro {} called with wrong number of arguments at \n    {}",
                call.name,
                call.meta.location()
            ),
            &call.meta,
        ));
    }
    let mut result = substitute_in_stmt_seq(
        &macro_def.body,
        &call.args,
        &macro_def.params,
        call.meta.line,
        call.meta.col,
    )?;
    if !result.is_empty() {
        let first = result[0].meta_mut();
        first.lbl = call.meta.lbl.clone();
        first.lbl_location = call.meta.lbl_location;
        if let Some(call_origin) = call.meta.origin {
            first.macro_origin_begin = Some(call_origin.begin);
            let last = result.len() - 1;
            result[last].meta_mut().macro_origin_end = Some(call_origin.end);
        }
    }
    Ok(result)
}

/// `ParseAlgorithm.SubstituteInLabeledStmtSeq`
fn substitute_in_labeled_stmt_seq(
    stmts: &[Stmt],
    args: &[TLAExpr],
    params: &[String],
) -> PResult<Vec<Stmt>> {
    stmts
        .iter()
        .map(|s| {
            let Stmt::LabeledStmt(s) = s else {
                // a `ClassCastException` in Java
                return Err(PErr::Runtime);
            };
            Ok(Stmt::LabeledStmt(substitute_in_labeled_stmt(
                s, args, params,
            )?))
        })
        .collect()
}

/// `ParseAlgorithm.SubstituteInLabeledStmt`
fn substitute_in_labeled_stmt(
    stmt: &LabeledStmt,
    args: &[TLAExpr],
    params: &[String],
) -> PResult<LabeledStmt> {
    Ok(LabeledStmt {
        meta: Meta {
            origin: stmt.meta.origin,
            ..Meta::default()
        },
        label: stmt.label.clone(),
        stmts: substitute_in_stmt_seq(&stmt.stmts, args, params, -1, 0)?,
    })
}

/// `ParseAlgorithm.SubstituteInStmtSeq`
fn substitute_in_stmt_seq(
    stmts: &[Stmt],
    args: &[TLAExpr],
    params: &[String],
    macro_line: i32,
    macro_col: i32,
) -> PResult<Vec<Stmt>> {
    stmts
        .iter()
        .map(|s| substitute_in_stmt(s, args, params, macro_line, macro_col))
        .collect()
}

/// The position fields a substituted statement takes from `old`: its line, column, macro
/// call and origin, the macro call becoming (`macro_line`, `macro_col`) when `macro_line` is
/// positive. Labels are not copied
fn substituted_meta(old: &Meta, macro_line: i32, macro_col: i32) -> Meta {
    let mut m = Meta {
        line: old.line,
        col: old.col,
        macro_col: old.macro_col,
        macro_line: old.macro_line,
        origin: old.origin,
        ..Meta::default()
    };
    if macro_line > 0 {
        m.macro_line = macro_line;
        m.macro_col = macro_col;
    }
    m
}

/// A normalized copy of `e` with the arguments substituted for the parameters
fn substituted_expr(e: &TLAExpr, args: &[TLAExpr], params: &[String]) -> PResult<TLAExpr> {
    let mut result = e.clone_and_normalize();
    result.substitute_for_all(args, params).map_err(rewrap)?;
    Ok(result)
}

/// `ParseAlgorithm.SubstituteInStmt`: a copy of a macro body's statement with the call's
/// arguments substituted for the macro's parameters
fn substitute_in_stmt(
    stmt: &Stmt,
    args: &[TLAExpr],
    params: &[String],
    macro_line: i32,
    macro_col: i32,
) -> PResult<Stmt> {
    let ml = macro_line;
    let mc = macro_col;
    Ok(match stmt {
        Stmt::Assign(t) => Stmt::Assign(Assign {
            meta: substituted_meta(&t.meta, ml, mc),
            ass: t
                .ass
                .iter()
                .map(|a| substitute_in_single_assign(a, args, params, ml, mc))
                .collect::<PResult<_>>()?,
        }),
        Stmt::If(t) => Stmt::If(If {
            meta: substituted_meta(&t.meta, ml, mc),
            test: substituted_expr(&t.test, args, params)?,
            then: substitute_in_stmt_seq(&t.then, args, params, ml, mc)?,
            else_: substitute_in_stmt_seq(&t.else_, args, params, ml, mc)?,
            source: 0,
        }),
        Stmt::Either(t) => Stmt::Either(Either {
            meta: substituted_meta(&t.meta, ml, mc),
            ors: t
                .ors
                .iter()
                .map(|or| substitute_in_stmt_seq(or, args, params, ml, mc))
                .collect::<PResult<_>>()?,
        }),
        Stmt::With(t) => Stmt::With(With {
            meta: substituted_meta(&t.meta, ml, mc),
            var: t.var.clone(),
            is_eq: t.is_eq,
            exp: substituted_expr(&t.exp, args, params)?,
            do_: substitute_in_stmt_seq(&t.do_, args, params, ml, mc)?,
        }),
        Stmt::When(t) => Stmt::When(When {
            meta: substituted_meta(&t.meta, ml, mc),
            exp: substituted_expr(&t.exp, args, params)?,
        }),
        Stmt::Assert(t) => Stmt::Assert(Assert {
            meta: substituted_meta(&t.meta, ml, mc),
            exp: substituted_expr(&t.exp, args, params)?,
        }),
        Stmt::Skip(t) => {
            // Java copies a skip's macro call only from this expansion
            let mut meta = substituted_meta(&t.meta, ml, mc);
            if ml <= 0 {
                meta.macro_line = -1;
                meta.macro_col = 0;
            }
            Stmt::Skip(Skip { meta })
        }
        Stmt::PrintS(t) => Stmt::PrintS(PrintS {
            meta: substituted_meta(&t.meta, ml, mc),
            exp: substituted_expr(&t.exp, args, params)?,
        }),
        Stmt::While(t) => Stmt::While(While {
            meta: substituted_meta(&t.meta, ml, mc),
            test: substituted_expr(&t.test, args, params)?,
            unlab_do: substitute_in_stmt_seq(&t.unlab_do, args, params, ml, mc)?,
            lab_do: substitute_in_labeled_stmt_seq(&t.lab_do, args, params)?,
        }),
        Stmt::LabelIf(t) => Stmt::LabelIf(LabelIf {
            meta: substituted_meta(&t.meta, ml, mc),
            test: substituted_expr(&t.test, args, params)?,
            unlab_then: substitute_in_stmt_seq(&t.unlab_then, args, params, ml, mc)?,
            lab_then: substitute_in_labeled_stmt_seq(&t.lab_then, args, params)?,
            unlab_else: substitute_in_stmt_seq(&t.unlab_else, args, params, ml, mc)?,
            lab_else: substitute_in_labeled_stmt_seq(&t.lab_else, args, params)?,
        }),
        Stmt::LabelEither(t) => Stmt::LabelEither(LabelEither {
            meta: substituted_meta(&t.meta, ml, mc),
            clauses: t
                .clauses
                .iter()
                .map(|old| {
                    let lab_or = substitute_in_labeled_stmt_seq(&old.lab_or, args, params)?;
                    let unlab_or = substitute_in_stmt_seq(&old.unlab_or, args, params, ml, mc)?;
                    Ok(Clause {
                        meta: Meta {
                            origin: old.meta.origin,
                            ..Meta::default()
                        },
                        unlab_or,
                        lab_or,
                        broken: false,
                    })
                })
                .collect::<PResult<_>>()?,
        }),
        Stmt::Call(t) => Stmt::Call(Call {
            meta: substituted_meta(&t.meta, ml, mc),
            return_to: t.return_to.clone(),
            to: t.to.clone(),
            args: TLAExpr::seq_substitute_for_all(&t.args, args, params).map_err(rewrap)?,
        }),
        Stmt::Return(t) => Stmt::Return(Return {
            meta: substituted_meta(&t.meta, ml, mc),
            from: t.from.clone(),
        }),
        Stmt::CallReturn(t) => Stmt::CallReturn(CallReturn {
            meta: substituted_meta(&t.meta, ml, mc),
            from: t.from.clone(),
            to: t.to.clone(),
            args: TLAExpr::seq_substitute_for_all(&t.args, args, params).map_err(rewrap)?,
        }),
        Stmt::CallGoto(t) => Stmt::CallGoto(CallGoto {
            meta: substituted_meta(&t.meta, ml, mc),
            after: t.after.clone(),
            to: t.to.clone(),
            args: TLAExpr::seq_substitute_for_all(&t.args, args, params).map_err(rewrap)?,
        }),
        Stmt::Goto(t) => Stmt::Goto(Goto {
            meta: substituted_meta(&t.meta, ml, mc),
            to: t.to.clone(),
        }),
        Stmt::LabeledStmt(_) | Stmt::MacroCall(_) => {
            return Err(PcalError::bug(format!(
                "Found unexpected statement type in macro at{}",
                stmt.meta().location()
            ))
            .into());
        }
    })
}

/// `ParseAlgorithm.SubstituteInSingleAssign`: when the assigned variable is a parameter,
/// its argument must start with an identifier, which becomes the variable, and the rest of
/// the argument goes in front of the subscript
fn substitute_in_single_assign(
    assgn: &SingleAssign,
    args: &[TLAExpr],
    params: &[String],
    macro_line: i32,
    macro_col: i32,
) -> PResult<SingleAssign> {
    let mut result = SingleAssign {
        meta: substituted_meta(&assgn.meta, macro_line, macro_col),
        ..SingleAssign::default()
    };
    result.rhs = substituted_expr(&assgn.rhs, args, params)?;
    result.lhs = Lhs {
        meta: Meta {
            origin: assgn.meta.origin,
            ..Meta::default()
        },
        var: assgn.lhs.var.clone(),
        // Java shares an empty subscript with the macro body; nothing mutates it
        sub: assgn.lhs.sub.clone(),
    };
    if !assgn.lhs.sub.tokens.is_empty() {
        result.lhs.sub = substituted_expr(&assgn.lhs.sub, args, params)?;
    }
    if let Some(i) = params.iter().position(|p| *p == result.lhs.var) {
        let sub_for_var = &args[i];
        let var_token = non_null(sub_for_var.tokens.first().and_then(|l| l.first()))?;
        let var_token = var_token.borrow().clone();
        if var_token.ty != TokenType::Ident {
            return Err(naming(
                format!(
                    "Macro expansion substitutes `{}' for assignment variable\n    at {}",
                    var_token.string,
                    result.meta.location()
                ),
                &result.meta,
            ));
        }
        result.lhs.var = var_token.string;
        if sub_for_var.step_coord(IntPair::new(0, 0), 1).is_some() {
            let mut expr_copy = sub_for_var.clone_and_normalize();
            expr_copy.tokens[0].remove(0);
            expr_copy.normalize();
            if result.lhs.sub.tokens.is_empty() {
                result.lhs.sub = expr_copy;
            } else {
                result.lhs.sub.prepend(&expr_copy, 0).map_err(rewrap)?;
            }
        }
    }
    Ok(result)
}

impl<'a> Parser<'a> {
    /// `ParseAlgorithm.GetMacro`: a macro definition, with calls of the macros defined
    /// before it expanded
    pub(super) fn get_macro(&mut self, macros: &[Macro]) -> PResult<Macro> {
        self.in_get_macro = true;
        self.must_gobble_this("macro")?;
        let begin_loc = self.last_location_start();
        let mut result = Macro {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..Macro::default()
        };
        result.name = self.get_alg_token()?;
        self.gobble_this("(")?;
        let mut look_for_comma = false;
        while self.peek_at_alg_token(1)? != ")" {
            if look_for_comma {
                self.gobble_this(",")?;
            }
            let p = self.get_alg_token()?;
            result.params.push(p);
            look_for_comma = true;
        }
        self.must_gobble_this(")")?;
        self.gobble_begin_or_left_brace()?;
        result.body = self.get_stmt_seq()?;
        self.gobble_end_or_right_brace("macro")?;
        result.meta.origin = Some(Region::new(begin_loc, self.last_location_end()));
        if self.peek_at_alg_token(1)? == ";" {
            self.get_alg_token()?;
        }
        expand_macros_in_stmt_seq(&mut result.body, macros)?;
        self.in_get_macro = false;
        Ok(result)
    }

    /// `ParseAlgorithm.GetMacroCall`
    pub(super) fn get_macro_call(&mut self) -> PResult<MacroCall> {
        let name = self.get_alg_token()?;
        let begin_loc = self.last_location_start();
        let mut meta = meta_at(self.last_tok_line, self.last_tok_col);
        self.must_gobble_this("(")?;
        let args = self.call_args()?;
        meta.origin = Some(Region::new(begin_loc, self.last_location_end()));
        self.gobble_this(";")?;
        Ok(MacroCall { meta, name, args })
    }
}
