//! The translation's declarations: variables, `ProcSet`, `Init` and `Next`

use super::changed::Changed;
use super::text::{needs_parentheses, nspaces};
use super::{Gen, as_gen_error, self_as_expr, sub_expr};
use crate::ast::{PVarDecl, Procedure, Process, VarDecl};
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::token::{TLAToken, TokenType, jlen};
use std::rc::Rc;

impl<'a> Gen<'a> {
    /// `GenVarsAndDefs`: the `VARIABLES` declarations, the `define` block and `vars`
    pub(super) fn gen_vars_and_defs(
        &mut self,
        globals: &[VarDecl],
        procs: &[Procedure],
        processes: Option<&[Process]>,
        defs: &TLAExpr,
    ) -> PcalResult<()> {
        let mut l_vars: Vec<String> = Vec::new();
        let mut g_vars: Vec<String> = Vec::new();
        let mut vars: Vec<String> = Vec::new();
        if !self.flags.omit_pc {
            g_vars.push("pc".to_string());
            vars.push("pc".to_string());
        }
        for decl in globals {
            g_vars.push(decl.var.clone());
            vars.push(decl.var.clone());
        }
        if !procs.is_empty() {
            g_vars.push("stack".to_string());
            vars.push("stack".to_string());
        }
        for proc in procs {
            for decl in proc.params.iter().chain(&proc.decls) {
                l_vars.push(decl.var.clone());
                vars.push(decl.var.clone());
                self.pc_v.push(decl.var.clone());
            }
        }
        for proc in processes.unwrap_or_default() {
            for decl in &proc.decls {
                l_vars.push(decl.var.clone());
                vars.push(decl.var.clone());
                if !proc.is_eq {
                    self.ps_v.push(decl.var.clone());
                }
            }
        }
        self.vars = Rc::new(vars);
        if self.flags.has_default_initialization {
            self.add_one_line("CONSTANT defaultInitValue");
        }
        if defs.is_empty() {
            g_vars.append(&mut l_vars);
            self.gen_var_decl(&g_vars);
        } else {
            self.gen_var_decl(&g_vars);
            self.add_one_line("");
            self.add_one_line("(* define statement *)");
            self.add_expr(defs)?;
            self.add_one_line("");
            self.gen_var_decl(&l_vars);
            g_vars.append(&mut l_vars);
        }
        self.add_one_line("");
        if g_vars.is_empty() {
            return Err(PcalError::new(
                ErrorKind::Translate,
                "The algorithm has no variables.",
            ));
        }
        self.add_token("vars == << ");
        let indent = jlen(&self.next_line);
        for (i, vbl) in g_vars.iter().enumerate() {
            if i > 0 {
                self.add_token(", ");
            }
            if jlen(&self.next_line) + jlen(vbl) + 1 > self.wrap_column {
                self.end_line();
                self.next_line = nspaces(indent);
            }
            self.add_token(vbl);
        }
        if jlen(&self.next_line) + jlen(" >>") + 1 > self.wrap_column {
            self.end_line();
            self.next_line = nspaces(jlen("vars =="));
        }
        self.add_token(" >>");
        self.add_one_line("");
        Ok(())
    }

    /// `GenVarDecl`: one `VARIABLE` or `VARIABLES` declaration
    fn gen_var_decl(&mut self, var_vec: &[String]) {
        if var_vec.is_empty() {
            return;
        }
        let keyword = if var_vec.len() > 1 {
            "VARIABLES "
        } else {
            "VARIABLE "
        };
        self.add_token(keyword);
        for (i, vbl) in var_vec.iter().enumerate() {
            if i > 0 {
                self.add_token(", ");
            }
            if jlen(&self.next_line) + jlen(vbl) + 1 > self.wrap_column {
                self.end_line();
                self.next_line.push_str(&nspaces(jlen(keyword)));
            }
            self.add_token(vbl);
        }
        self.end_line();
    }

    /// `GenProcSet`
    pub(super) fn gen_proc_set(&mut self) -> PcalResult<()> {
        let st = self.st;
        if st.processes.is_empty() {
            return Ok(());
        }
        self.add_token("ProcSet == ");
        for (i, proc) in st.processes.iter().enumerate() {
            if i > 0 {
                self.add_token(" \\cup ");
            }
            self.add_token(if proc.is_eq { "{" } else { "(" });
            self.add_expr(&proc.id)?;
            self.add_token(if proc.is_eq { "}" } else { ")" });
        }
        self.end_line();
        self.add_one_line("");
        Ok(())
    }

    /// `GenInit`
    pub(super) fn gen_init(
        &mut self,
        globals: &[VarDecl],
        procs: &[Procedure],
        processes: Option<&[Process]>,
    ) -> PcalResult<()> {
        let col = jlen("Init == ");
        let mut is = String::from("Init == ");
        if !globals.is_empty() {
            is.push_str("(* Global variables *)");
            self.add_one_line(&is);
            is = nspaces(col);
            for decl in globals {
                self.add_var_decl_to_tla(decl, &mut is)?;
                is = nspaces(col);
            }
        }
        for proc in procs {
            if proc.params.is_empty() && proc.decls.is_empty() {
                continue;
            }
            is.push_str(&format!("(* Procedure {} *)", proc.name));
            self.add_one_line(&is);
            is = nspaces(col);
            for decl in proc.params.iter().chain(&proc.decls) {
                if !self.mp {
                    self.add_var_decl_to_tla(&decl.to_var_decl(), &mut is)?;
                } else {
                    self.add_procedure_var_init(decl, &mut is)?;
                }
                is = nspaces(col);
            }
        }
        for proc in processes.unwrap_or_default() {
            if proc.decls.is_empty() {
                continue;
            }
            is.push_str(&format!("(* Process {} *)", proc.name));
            self.add_one_line(&is);
            is = nspaces(col);
            for decl in &proc.decls {
                is.push_str("/\\ ");
                self.add_token(&is);
                if proc.is_eq {
                    let op = if decl.is_eq { " = " } else { " \\in " };
                    self.add_token(&format!("{}{op}", decl.var));
                    self.add_expr(&decl.val)?;
                } else if decl.is_eq {
                    self.add_token(&format!("{} = [self \\in ", decl.var));
                    self.add_expr(&proc.id)?;
                    self.add_token(" |-> ");
                    let sub = sub_expr(Some(&self_as_expr()));
                    let val = self.add_subscripts_to_expr(
                        &decl.val,
                        sub.as_ref(),
                        &Changed::new(Rc::new(Vec::new())),
                    )?;
                    self.add_expr(&val)?;
                    self.add_token("]");
                } else {
                    let mut subexpr = proc.id.clone_and_normalize();
                    let mut expr = TLAExpr::new();
                    expr.add_line();
                    expr.add_token(TLAToken::new("[", 0, TokenType::Builtin));
                    expr.add_token(TLAToken::new("CHOOSE", 1, TokenType::Builtin));
                    expr.add_token(TLAToken::new("self", 8, TokenType::Ident));
                    expr.add_token(TLAToken::new("\\in ", 13, TokenType::Builtin));
                    expr.normalize();
                    subexpr.prepend(&expr, 1).map_err(as_gen_error)?;
                    let mut expr = TLAExpr::new();
                    expr.add_line();
                    expr.add_token(TLAToken::new(":", 0, TokenType::Builtin));
                    expr.add_token(TLAToken::new("TRUE", 2, TokenType::Builtin));
                    expr.add_token(TLAToken::new("]", 6, TokenType::Builtin));
                    expr.prepend(&subexpr, 1).map_err(as_gen_error)?;
                    self.add_token(&format!("{} \\in [", decl.var));
                    self.add_expr(&proc.id)?;
                    self.add_token(" -> ");
                    let val = self.add_subscripts_to_expr(
                        &decl.val,
                        Some(&expr),
                        &Changed::new(Rc::new(Vec::new())),
                    )?;
                    self.add_expr(&val)?;
                    self.add_token("]");
                }
                self.end_line();
                is = nspaces(col);
            }
        }
        if !procs.is_empty() {
            if self.mp {
                is.push_str("/\\ stack = [self \\in ProcSet |-> << >>]");
            } else {
                is.push_str("/\\ stack = << >>");
            }
            self.add_one_line(&is);
            is = nspaces(col);
        }
        if !self.flags.omit_pc {
            let st = self.st;
            if self.mp {
                let use_case = st.processes.len() != 1;
                if use_case {
                    is.push_str("/\\ pc = [self \\in ProcSet |-> CASE ");
                } else {
                    is.push_str("/\\ pc = [self \\in ProcSet |-> ");
                }
                let col_pc = jlen(&is) - 3;
                let last = st.processes.len().saturating_sub(1);
                for (p, pe) in st.processes.iter().enumerate() {
                    let i_pc = pe.i_pc.as_deref().unwrap_or("null");
                    if use_case {
                        is.push_str("self ");
                        is.push_str(if pe.is_eq { "= " } else { "\\in " });
                        self.add_token(&is);
                        self.add_expr(&pe.id)?;
                        is = format!(" -> \"{i_pc}");
                        if p == last {
                            is.push_str("\"]");
                        } else {
                            is.push('"');
                        }
                    } else {
                        is.push_str(&format!("\"{i_pc}\"]"));
                    }
                    self.add_token(&is);
                    self.end_line();
                    is = nspaces(col_pc);
                    if p < last {
                        is.push_str("[] ");
                    }
                }
            } else {
                let i_pc = st.i_pc.as_deref().unwrap_or("null");
                is.push_str(&format!("/\\ pc = \"{i_pc}\""));
                self.add_one_line(&is);
            }
        }
        self.add_one_line("");
        Ok(())
    }

    /// The initial value of a multiprocess algorithm's procedure parameter or local, a
    /// function of `self`, as `GenInit` writes it
    fn add_procedure_var_init(&mut self, decl: &PVarDecl, is: &mut String) -> PcalResult<()> {
        is.push_str("/\\ ");
        self.add_token(is);
        self.add_token(&format!("{} = [ self \\in ProcSet |-> ", decl.var));
        let sub = sub_expr(Some(&self_as_expr()));
        let val = self.add_subscripts_to_expr(
            &decl.val,
            sub.as_ref(),
            &Changed::new(Rc::new(Vec::new())),
        )?;
        self.add_expr(&val)?;
        self.add_token("]");
        self.end_line();
        Ok(())
    }

    /// `addVarDeclToTLA`: one conjunct of `Init`. Like pcal.trans, it appends `/\ ` to the
    /// caller's buffer, which every caller then resets
    fn add_var_decl_to_tla(&mut self, decl: &VarDecl, is: &mut String) -> PcalResult<()> {
        is.push_str("/\\ ");
        self.add_token(is);
        let op = if decl.is_eq { " = " } else { " \\in " };
        self.add_token(&format!("{}{op}", decl.var));
        let needs_parens = needs_parentheses(&decl.val.to_string_vector());
        if needs_parens {
            self.add_token("(");
        }
        self.add_expr(&decl.val)?;
        if needs_parens {
            self.add_token(")");
        }
        self.end_line();
        Ok(())
    }

    /// `GenNext`: `Terminating` and `Next`
    pub(super) fn gen_next(&mut self) -> PcalResult<()> {
        if self.flags.omit_pc && !self.mp {
            return Ok(());
        }
        let st = self.st;
        let with_terminating =
            !(self.params.no_done_disjunct || self.flags.omit_stuttering_when_done);
        if with_terminating {
            self.add_one_line(
                "(* Allow infinite stuttering to prevent deadlock on termination. *)",
            );
            let mut sb = String::from("Terminating == ");
            if self.mp {
                sb.push_str("/\\ \\A self \\in ProcSet: pc[self] = \"Done\"");
                self.add_one_line(&sb);
                sb = nspaces(jlen("Terminating == "));
                sb.push_str("/\\ UNCHANGED vars");
            } else {
                sb.push_str("pc = \"Done\" /\\ UNCHANGED vars");
            }
            self.add_one_line(&sb);
            self.add_one_line("");
        }

        // the disjuncts without `self`, wrapped
        let mut next_s: Vec<String> = Vec::new();
        let mut sb = String::new();
        let max = self.wrap_column - jlen("Next == \\/ ");
        for a in &self.next_step {
            if jlen(a) + jlen(" \\/ ") + jlen(&sb) > max {
                next_s.push(std::mem::take(&mut sb));
            }
            if !sb.is_empty() {
                sb.push_str(" \\/ ");
            }
            sb.push_str(a);
        }
        if !sb.is_empty() {
            next_s.push(sb);
        }

        // the procedures, under one `\E self \in ProcSet`
        let mut next_ss: Vec<String> = Vec::new();
        let next_ss_start = "(\\E self \\in ProcSet: ";
        let mut sb = String::new();
        let max = self.wrap_column - jlen("Next == \\/ (\\E self \\in ProcSet: \\/ ");
        if self.mp && !st.procs.is_empty() {
            for p in &st.procs {
                if jlen(&p.name) + jlen("(self) \\/ ") + jlen(&sb) > max {
                    next_ss.push(std::mem::take(&mut sb));
                }
                if !sb.is_empty() {
                    sb.push_str(" \\/ ");
                }
                sb.push_str(&p.name);
                sb.push_str("(self)");
            }
            if !sb.is_empty() {
                next_ss.push(format!("{sb})"));
            }
        }

        // the `\in` processes, each under its own `\E self`
        let mut next_ssp: Vec<Vec<String>> = Vec::new();
        if self.mp {
            for p in st.processes.iter().filter(|p| !p.is_eq) {
                let mut vec = Vec::new();
                let mut sb = String::from("(\\E self \\in ");
                let sv = p.id.to_string_vector();
                let col = jlen(&sb);
                let first = sv.first().ok_or_else(|| {
                    PcalError::bug("ArrayIndexOutOfBoundsException: empty process set in GenNext")
                })?;
                sb.push_str(first);
                for line in &sv[1..] {
                    vec.push(sb);
                    sb = format!("{}{line}", nspaces(col));
                }
                sb.push_str(&format!(": {}(self))", p.name));
                vec.push(sb);
                next_ssp.push(vec);
            }
        }

        let mut sb = String::from("Next == ");
        let col = jlen(&sb) + 2;
        for s in &next_s {
            sb.push_str(s);
            self.add_one_line(&sb);
            sb = format!("{} \\/ ", nspaces(col));
        }
        if !next_ss.is_empty() {
            sb.push_str(next_ss_start);
            let col2 = jlen(&sb);
            if next_ss.len() > 1 {
                sb.push_str(" \\/ ");
            }
            for s in &next_ss {
                sb.push_str(s);
                self.add_one_line(&sb);
                sb = format!("{} \\/ ", nspaces(col2));
            }
            sb = format!("{} \\/ ", nspaces(col));
        }
        for (i, v) in next_ssp.iter().enumerate() {
            for line in v {
                sb.push_str(line);
                self.add_one_line(&sb);
                if next_s.is_empty() && next_ss.is_empty() && i == 0 {
                    sb = nspaces(col - 2);
                } else {
                    sb = nspaces(col + 4);
                }
            }
            sb = format!("{} \\/ ", nspaces(col));
        }
        if with_terminating {
            sb.push_str("Terminating");
            self.add_one_line(&sb);
        }
        self.add_one_line("");
        Ok(())
    }
}
