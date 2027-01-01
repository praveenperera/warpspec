//! Generates the TLA+ translation from the exploded AST (pcal.trans's `PcalTLAGen`)
//!
//! pcal.trans also builds a TLA+-to-PlusCal source map here (`mappingVector`, `MappingObject`,
//! `TLAtoPCalMapping`) for the Toolbox. The map never feeds back into the text, so the port
//! keeps only the text half of each helper that builds both

mod changed;
mod declarations;
mod fairness;
mod statements;
mod text;

pub(crate) use statements::sort_sass_in_place;

use crate::ast::{Algorithm, Meta, Multiprocess, Procedure, Process, Stmt, Uniprocess};
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::params::{Params, ParseFlags};
use crate::symtab::{PcalSymTab, as_labeled};
use crate::token::{TLAToken, TokenType, jlen, tok_ref};
use changed::Changed;
use statements::Context;
use std::rc::Rc;
use text::nspaces;

/// `PcalTLAGen.generate`: the translation's lines, after the lines of `report`
pub fn generate(
    xast: &Algorithm,
    st: &PcalSymTab,
    report: Vec<String>,
    params: &Params,
    flags: &ParseFlags,
) -> PcalResult<Vec<String>> {
    let mut g = Gen::new(st, params, flags);
    for line in &report {
        g.add_one_line(line);
    }
    match xast {
        Algorithm::Uniprocess(u) => g.gen_uniprocess(u)?,
        Algorithm::Multiprocess(m) => g.gen_multiprocess(m)?,
    }
    Ok(g.tlacode)
}

/// The generator's state (`PcalTLAGen`'s fields)
struct Gen<'a> {
    st: &'a PcalSymTab,
    params: &'a Params,
    flags: &'a ParseFlags,
    /// `PcalTLAGen.wrapColumn`
    wrap_column: i32,
    /// `PcalTLAGen.ssWrapColumn`
    ss_wrap_column: i32,
    tlacode: Vec<String>,
    /// The line being built (`tlacodeNextLine`)
    next_line: String,
    /// The current process's identifier, or `self` (`PcalTLAGen.self`)
    self_: Option<TLAExpr>,
    /// `self_` is the expression `self` rather than an `=` process's identifier
    self_is_self: bool,
    /// Every variable, in declaration order (`PcalTLAGen.vars`)
    vars: Rc<Vec<String>>,
    /// Procedure parameters and locals (`pcV`)
    pc_v: Vec<String>,
    /// Locals of `\in` processes (`psV`)
    ps_v: Vec<String>,
    /// The algorithm is a multiprocess one (`mp`)
    mp: bool,
    /// The disjuncts of `Next` that take no `self` (`nextStep`)
    next_step: Vec<String>,
    /// The action name every step gets when the translation has no `pc`; pcal.trans's null
    /// until the first process (`currentProcName`)
    current_proc_name: Option<String>,
}

impl<'a> Gen<'a> {
    fn new(st: &'a PcalSymTab, params: &'a Params, flags: &'a ParseFlags) -> Self {
        Self {
            st,
            params,
            flags,
            wrap_column: params.wrap_column,
            ss_wrap_column: params.ss_wrap_column,
            tlacode: Vec::new(),
            next_line: String::new(),
            self_: None,
            self_is_self: false,
            vars: Rc::new(Vec::new()),
            pc_v: Vec::new(),
            ps_v: Vec::new(),
            mp: false,
            next_step: Vec::new(),
            current_proc_name: None,
        }
    }

    fn is_procedure_var(&self, var: &str) -> bool {
        self.pc_v.iter().any(|v| v == var)
    }

    fn is_process_set_var(&self, var: &str) -> bool {
        self.ps_v.iter().any(|v| v == var)
    }

    /// `GenUniprocess`
    fn gen_uniprocess(&mut self, ast: &Uniprocess) -> PcalResult<()> {
        self.mp = false;
        self.current_proc_name = Some("Next".to_string());
        self.gen_vars_and_defs(&ast.decls, &ast.prcds, None, &ast.defs)?;
        self.gen_init(&ast.decls, &ast.prcds, None)?;
        for p in &ast.prcds {
            self.gen_procedure(p)?;
        }
        for stmt in &ast.body {
            let ls = as_labeled(stmt)?;
            self.next_step.push(ls.label.clone());
            self.gen_labeled_stmt(ls, Context::Body)?;
        }
        self.gen_next()?;
        self.gen_spec()?;
        self.gen_termination();
        Ok(())
    }

    /// `GenMultiprocess`
    fn gen_multiprocess(&mut self, ast: &Multiprocess) -> PcalResult<()> {
        self.mp = true;
        self.gen_vars_and_defs(&ast.decls, &ast.prcds, Some(&ast.procs), &ast.defs)?;
        self.gen_proc_set()?;
        self.gen_init(&ast.decls, &ast.prcds, Some(&ast.procs))?;
        for p in &ast.prcds {
            self.gen_procedure(p)?;
        }
        for p in &ast.procs {
            self.gen_process(p)?;
        }
        self.gen_next()?;
        self.gen_spec()?;
        self.gen_termination();
        Ok(())
    }

    /// `GenProcedure`
    fn gen_procedure(&mut self, ast: &Procedure) -> PcalResult<()> {
        if self.mp {
            self.self_ = Some(self_as_expr());
            self.self_is_self = true;
        } else {
            self.next_step.push(ast.name.clone());
        }
        for stmt in &ast.body {
            self.gen_labeled_stmt(as_labeled(stmt)?, Context::Procedure)?;
        }
        let argument = if self.mp { "(self)" } else { "" };
        self.gen_disjunction(&ast.name, argument, &ast.body)
    }

    /// The definition of a procedure or process as the disjunction of its steps, shared by
    /// `GenProcedure` and `GenProcess`
    fn gen_disjunction(&mut self, name: &str, argument: &str, body: &[Stmt]) -> PcalResult<()> {
        let buf = format!("{name}{argument} == ");
        self.add_token(&buf);
        let indent_spaces = nspaces(jlen(&buf) + 2);
        for (i, stmt) in body.iter().enumerate() {
            let disjunct = format!("{}{argument}", as_labeled(stmt)?.label);
            if i != 0 && jlen(&self.next_line) + 7 + jlen(&disjunct) > self.wrap_column {
                self.end_line();
            }
            if i != 0 {
                let lead = if self.next_line.is_empty() {
                    indent_spaces.as_str()
                } else {
                    ""
                };
                self.add_token(&format!("{lead} \\/ "));
            }
            self.add_token(&disjunct);
        }
        self.add_one_line("");
        Ok(())
    }

    /// `GenProcess`
    fn gen_process(&mut self, ast: &Process) -> PcalResult<()> {
        self.current_proc_name = Some(ast.name.clone());
        let is_set = !ast.is_eq;
        if ast.is_eq {
            self.self_ = Some(ast.id.clone());
            self.self_is_self = false;
        } else {
            self.self_ = Some(self_as_expr());
            self.self_is_self = true;
        }
        if !is_set {
            self.next_step.push(ast.name.clone());
        }
        for stmt in &ast.body {
            self.gen_labeled_stmt(as_labeled(stmt)?, Context::Process)?;
        }
        if !self.flags.omit_pc {
            let argument = if is_set { "(self)" } else { "" };
            self.gen_disjunction(&ast.name, argument, &ast.body)?;
        }
        Ok(())
    }

    /// `AddSubscriptsToExpr`: a copy of `exprn` with each variable this step has already
    /// changed primed, and each local of a procedure or `\in` process (or each token the
    /// translator added) followed by the subscript `sub`
    fn add_subscripts_to_expr(
        &self,
        exprn: &TLAExpr,
        sub: Option<&TLAExpr>,
        c: &Changed,
    ) -> PcalResult<TLAExpr> {
        check_subst_depth(
            exprn,
            "argument: begin/end Subst depth negative",
            "argument: Unmatched begin Subst",
        )?;
        let mut expr_vec: Vec<TLAExpr> = Vec::new();
        let mut string_vec: Vec<String> = Vec::new();
        let mut expr = exprn.clone_and_normalize();
        let toks: Vec<TLAToken> = expr
            .tokens
            .iter()
            .flatten()
            .map(|t| t.borrow().clone())
            .collect();
        for tok in toks {
            let prime = tok.ty == TokenType::Ident && c.is_changed(&tok.string);
            let subr = sub.is_some()
                && (tok.ty == TokenType::Added
                    || (self.mp
                        && tok.ty == TokenType::Ident
                        && (self.is_procedure_var(&tok.string)
                            || self.is_process_set_var(&tok.string))));
            if (subr || prime) && !string_vec.contains(&tok.string) {
                string_vec.push(tok.string.clone());
                let mut exp = TLAExpr::new();
                exp.add_line();
                let mut new_tok = tok.clone();
                new_tok.begin_subst = Vec::new();
                new_tok.end_subst = Vec::new();
                new_tok.source = None;
                new_tok.column = 0;
                exp.add_token(new_tok);
                if prime {
                    exp.add_token_offset(TLAToken::appended("'", 0, TokenType::Builtin), 0);
                }
                if let (true, Some(sub)) = (subr, sub) {
                    let mut subexp = sub.clone_and_normalize();
                    exp.normalize();
                    subexp.prepend(&exp, 0).map_err(as_gen_error)?;
                    exp = subexp;
                }
                expr_vec.push(exp);
            }
        }
        if !expr_vec.is_empty() {
            expr.substitute_for_all_with(&expr_vec, &string_vec, false)
                .map_err(as_gen_error)?;
        }
        check_subst_depth(
            &expr,
            "result: begin/end Subst depth negative",
            "result: Unmatched begin/subst",
        )?;
        Ok(expr)
    }

    /// `addOneTokenToTLA`
    fn add_token(&mut self, token: &str) {
        self.next_line.push_str(token);
    }

    /// `addOneLineOfTLA`: ends the current line, then adds `line` as a line of its own
    fn add_one_line(&mut self, line: &str) {
        self.end_line();
        if line.is_empty() {
            self.tlacode.push(String::new());
            return;
        }
        self.add_token(line);
        self.end_line();
    }

    /// `endCurrentLineOfTLA`: adds the current line, unless it is empty
    fn end_line(&mut self) {
        if !self.next_line.is_empty() {
            self.tlacode.push(std::mem::take(&mut self.next_line));
        }
    }

    /// `addExprToTLA`: continues the current line with the expression, indenting its later
    /// lines to where it starts
    fn add_expr(&mut self, expr: &TLAExpr) -> PcalResult<()> {
        let sv = expr.to_string_vector();
        if sv.is_empty() {
            return Err(PcalError::bug(
                "ArrayIndexOutOfBoundsException: addExprToTLA of an empty expression",
            ));
        }
        let indent = jlen(&self.next_line);
        let mut next = 0;
        if indent != 0 {
            self.next_line.push_str(&sv[0]);
            next = 1;
            if sv.len() > 1 {
                self.end_line();
            }
        }
        if sv.len() > 1 {
            let spaces = nspaces(indent);
            while next < sv.len() - 1 {
                self.tlacode.push(format!("{spaces}{}", sv[next]));
                next += 1;
            }
            self.next_line = format!("{spaces}{}", sv[next]);
        } else if indent == 0 {
            self.next_line.push_str(&sv[0]);
        }
        Ok(())
    }
}

fn null_self() -> PcalError {
    PcalError::bug("NullPointerException: self is not set in GenAssign")
}

/// `PcalTLAGenException(msg, ast)` as pcal.trans reports it: the message, then the node's
/// position unless it has none
fn gen_error_at(msg: String, meta: &Meta) -> PcalError {
    if meta.line == 0 {
        PcalError::new(ErrorKind::Translate, msg)
    } else {
        PcalError::at(
            ErrorKind::Translate,
            format!("{msg}\n    at {}", meta.location()),
            meta.line,
            meta.col,
        )
    }
}

/// A `TLAExprException` rewrapped as a `PcalTLAGenException` with the same message
fn as_gen_error(e: PcalError) -> PcalError {
    match e.kind {
        ErrorKind::Bug => e,
        _ => e.with_kind(ErrorKind::Translate),
    }
}

/// The begin/end substitution marks of an expression's tokens must nest; pcal.trans throws a
/// `NullPointerException` with these messages when they do not
fn check_subst_depth(expr: &TLAExpr, negative: &str, unmatched: &str) -> PcalResult<()> {
    let mut depth: usize = 0;
    for tok in expr.tokens.iter().flatten() {
        let tok = tok.borrow();
        depth += tok.begin_subst.len();
        depth = depth
            .checked_sub(tok.end_subst.len())
            .ok_or_else(|| PcalError::bug(format!("NullPointerException: {negative}")))?;
    }
    if depth != 0 {
        return Err(PcalError::bug(format!("NullPointerException: {unmatched}")));
    }
    Ok(())
}

/// `selfAsExpr`: the expression `self`
fn self_as_expr() -> TLAExpr {
    let mut expr = TLAExpr::from_lines(vec![vec![TLAToken::appended("self", 0, TokenType::Ident)]]);
    expr.normalize();
    expr
}

/// `SubExpr`: `[sub]`, the subscript a variable local to `sub` takes
fn sub_expr(sub: Option<&TLAExpr>) -> Option<TLAExpr> {
    let sub = sub?;
    let mut expr = sub.clone_and_normalize();
    for (i, line) in expr.tokens.iter_mut().enumerate() {
        for tok in line.iter() {
            tok.borrow_mut().column += 1;
        }
        if i == 0 {
            // pcal.trans's appended-token constructor marks the token appended whatever the
            // flag it is given says
            line.insert(0, tok_ref(TLAToken::appended("[", 0, TokenType::Builtin)));
        }
    }
    expr.add_token_offset(TLAToken::appended("]", 0, TokenType::Builtin), 0);
    Some(expr)
}

#[cfg(test)]
mod tests;
