//! Procedures, processes and the variables they declare

use super::{PResult, Parser, Syntax, expr_end};
use crate::ast::{PVarDecl, Procedure, Process, VarDecl};
use crate::token::Region;

impl<'a> Parser<'a> {
    /// `ParseAlgorithm.GetProcedure`
    pub(super) fn get_procedure(&mut self) -> PResult<Procedure> {
        let mut result = Procedure::default();
        self.gobble_this("procedure")?;
        let begin_loc = self.last_location_start();
        result.meta.col = self.last_tok_col;
        result.meta.line = self.last_tok_line;
        result.name = self.get_alg_token()?;
        self.current_procedure = Some(result.name.clone());
        self.plus_labels = Vec::new();
        self.minus_labels = Vec::new();
        self.procedures_called = Vec::new();
        self.gobble_this("(")?;
        let mut look_for_comma = false;
        while self.peek_at_alg_token(1)? != ")" {
            if look_for_comma {
                self.gobble_this(",")?;
            }
            let pv = self.get_pvar_decl()?;
            result.params.push(pv);
            look_for_comma = true;
        }
        self.must_gobble_this(")")?;
        if self.peek_at_alg_token(1)? == "begin" || self.peek_at_alg_token(1)? == "{" {
            result.decls = Vec::new();
        } else {
            result.decls = self.get_pvar_decls()?;
        }
        self.gobble_begin_or_left_brace()?;
        result.body = self.get_stmt_seq()?;
        self.gobble_end_or_right_brace("procedure")?;
        let end_loc = self.last_location_end();
        if self.peek_at_alg_token(1)? == ";" {
            self.get_alg_token()?;
        }
        self.current_procedure = None;
        // Java's statics keep pointing at these vectors until the next procedure or process
        // replaces them; `sync_last_procedure_labels` copies back what is added meanwhile
        result.plus_labels = self.plus_labels.clone();
        result.minus_labels = self.minus_labels.clone();
        result.procedures_called = self.procedures_called.clone();
        result.meta.origin = Some(Region::new(begin_loc, end_loc));
        Ok(result)
    }

    /// `ParseAlgorithm.GetProcess`; the caller sets the fairness
    pub(super) fn get_process(&mut self) -> PResult<Process> {
        let mut result = Process::default();
        self.gobble_this("process")?;
        let begin_loc = self.last_location_start();
        result.meta.col = self.last_tok_col;
        result.meta.line = self.last_tok_line;
        if self.syntax == Syntax::C {
            self.gobble_this("(")?;
        }
        result.name = self.get_alg_token()?;
        result.is_eq = self.gobble_equal_or_if()?;
        result.id = self.get_expr()?;
        self.plus_labels = Vec::new();
        self.minus_labels = Vec::new();
        self.procedures_called = Vec::new();
        if self.syntax == Syntax::C {
            self.gobble_this(")")?;
        }
        if result.id.tokens.is_empty() {
            return self.parsing_error("Empty process id at ");
        }
        if self.peek_at_alg_token(1)? == "begin" || self.peek_at_alg_token(1)? == "{" {
            result.decls = Vec::new();
        } else {
            result.decls = self.get_var_decls()?;
        }
        self.gobble_begin_or_left_brace()?;
        result.body = self.get_stmt_seq()?;
        self.gobble_end_or_right_brace("process")?;
        let end_loc = self.last_location_end();
        if self.peek_at_alg_token(1)? == ";" {
            self.get_alg_token()?;
        }
        result.plus_labels = std::mem::take(&mut self.plus_labels);
        result.minus_labels = std::mem::take(&mut self.minus_labels);
        result.procedures_called = std::mem::take(&mut self.procedures_called);
        result.meta.origin = Some(Region::new(begin_loc, end_loc));
        Ok(result)
    }

    /// `ParseAlgorithm.GetPVarDecls`
    fn get_pvar_decls(&mut self) -> PResult<Vec<PVarDecl>> {
        let tok = self.peek_at_alg_token(1)?;
        if tok == "variables" {
            self.must_gobble_this("variables")?;
        } else {
            self.gobble_this("variable")?;
        }
        let mut result = Vec::new();
        while !(self.peek_at_alg_token(1)? == "begin" || self.peek_at_alg_token(1)? == "{") {
            let pv = self.get_pvar_decl()?;
            result.push(pv);
            self.gobble_comma_or_semicolon()?;
        }
        Ok(result)
    }

    /// `ParseAlgorithm.GetPVarDecl`
    fn get_pvar_decl(&mut self) -> PResult<PVarDecl> {
        let mut pv = PVarDecl {
            var: self.get_alg_token()?,
            ..PVarDecl::default()
        };
        let begin_loc = self.last_location_start();
        let mut end_loc = self.last_location_end();
        pv.meta.col = self.last_tok_col;
        pv.meta.line = self.last_tok_line;
        if self.peek_at_alg_token(1)? == "=" {
            self.gobble_this("=")?;
            pv.val = self.get_expr()?;
            end_loc = expr_end(&pv.val)?;
            if pv.val.tokens.is_empty() {
                return self.parsing_error("Missing expression at ");
            }
        } else {
            self.flags.has_default_initialization = true;
        }
        pv.meta.origin = Some(Region::new(begin_loc, end_loc));
        Ok(pv)
    }

    /// `ParseAlgorithm.GetVarDecls`
    pub(super) fn get_var_decls(&mut self) -> PResult<Vec<VarDecl>> {
        let tok = self.peek_at_alg_token(1)?;
        if tok == "variables" {
            self.must_gobble_this("variables")?;
        } else {
            self.gobble_this("variable")?;
        }
        let mut result = Vec::new();
        loop {
            let t = self.peek_at_alg_token(1)?;
            if matches!(
                t.as_str(),
                "begin" | "{" | "procedure" | "process" | "fair" | "define" | "macro"
            ) {
                break;
            }
            let v = self.get_var_decl()?;
            result.push(v);
        }
        Ok(result)
    }

    /// `ParseAlgorithm.GetVarDecl`
    fn get_var_decl(&mut self) -> PResult<VarDecl> {
        let mut pv = VarDecl {
            var: self.get_alg_token()?,
            ..VarDecl::default()
        };
        let begin_loc = self.last_location_start();
        let mut end_loc = self.last_location_end();
        pv.meta.col = self.last_tok_col;
        pv.meta.line = self.last_tok_line;
        let next = self.peek_at_alg_token(1)?;
        if next == "=" || next == "\\in" || next == "∈" {
            pv.is_eq = self.gobble_equal_or_if()?;
            pv.val = self.get_expr()?;
            end_loc = expr_end(&pv.val)?;
            if pv.val.tokens.is_empty() {
                return self.parsing_error("Missing expression at ");
            }
        } else {
            self.flags.has_default_initialization = true;
        }
        self.gobble_comma_or_semicolon()?;
        pv.meta.origin = Some(Region::new(begin_loc, end_loc));
        Ok(pv)
    }
}
