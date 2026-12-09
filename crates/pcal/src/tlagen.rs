//! Generates the TLA+ translation from the exploded AST (pcal.trans's `PcalTLAGen`)
//!
//! pcal.trans also builds a TLA+-to-PlusCal source map here (`mappingVector`, `MappingObject`,
//! `TLAtoPCalMapping`) for the Toolbox. The map never feeds back into the text, so the port
//! keeps only the text half of each helper that builds both

use std::cmp::Ordering;
use std::rc::Rc;

use crate::ast::{
    Algorithm, Assert, Assign, AstPrinter, Either, If, LabeledStmt, Meta, Multiprocess, PVarDecl,
    PrintS, ProcFairness, Procedure, Process, SingleAssign, Skip, Stmt, Uniprocess, VarDecl, When,
    With,
};
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::params::{FairnessOption, Params, ParseFlags};
use crate::symtab::{PcalSymTab, SymType};
use crate::token::{TLAToken, TokenType, jlen, tok_ref};

/// `PcalTLAGen.boxUnderCASE`: `pc`'s initial `CASE` puts each `[]` under the `CASE`
const BOX_UNDER_CASE: bool = true;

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

/// `PcalTLAGen.SortSass`: the assignments ordered by variable name, keeping the order of
/// assignments to the same variable. Java's insertion sort picks the first least element each
/// time, which a stable sort reproduces
fn sort_sass(ass: &[SingleAssign]) -> Vec<SingleAssign> {
    let mut sorted = ass.to_vec();
    sorted.sort_by(|a, b| java_compare(&a.lhs.var, &b.lhs.var));
    sorted
}

/// `String.compareTo`, which orders by UTF-16 code units
fn java_compare(a: &str, b: &str) -> Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

/// Where a statement sits, which decides what `self` is (`PcalTLAGen`'s `context` strings)
#[derive(Clone, Copy, PartialEq, Eq)]
enum Context {
    /// The body of a uniprocess algorithm (`""`)
    Body,
    Procedure,
    Process,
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
            let ls = expect_labeled(stmt)?;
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
            self.gen_labeled_stmt(expect_labeled(stmt)?, Context::Procedure)?;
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
            let disjunct = format!("{}{argument}", expect_labeled(stmt)?.label);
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
            self.gen_labeled_stmt(expect_labeled(stmt)?, Context::Process)?;
        }
        if !self.flags.omit_pc {
            let argument = if is_set { "(self)" } else { "" };
            self.gen_disjunction(&ast.name, argument, &ast.body)?;
        }
        Ok(())
    }

    /// `GenLabeledStmt`
    fn gen_labeled_stmt(&mut self, ast: &LabeledStmt, context: Context) -> PcalResult<()> {
        let mut sb = if self.flags.omit_pc {
            self.current_proc_name.clone().ok_or_else(|| {
                PcalError::bug("NullPointerException: no current process name in GenLabeledStmt")
            })?
        } else {
            ast.label.clone()
        };
        let mut c = Changed::new(Rc::clone(&self.vars));
        if self.mp && (context == Context::Procedure || self.self_is_self) {
            sb.push_str("(self)");
        }
        sb.push_str(" == ");
        let col = jlen(&sb);
        sb.push_str("/\\ ");
        let def_start_line = self.tlacode.len();
        let col_after_and = jlen(&sb);
        for stmt in &ast.stmts {
            let sb_col = jlen(&sb);
            self.gen_stmt(stmt, &mut c, context, &sb, sb_col)?;
            sb = format!("{}/\\ ", nspaces(col));
        }
        let unc = c.unchanged_wrapped(self.wrap_column - col - jlen("/\\ UNCHANGED << "));
        let num_unchanged = c.num_unchanged();
        if num_unchanged > 1 {
            sb = format!("{}/\\ UNCHANGED << ", nspaces(col));
            let here = jlen(&sb);
            sb.push_str(&unc[0]);
            for u in &unc[1..] {
                self.add_one_line(&sb);
                sb = format!("{}{u}", nspaces(here));
            }
            sb.push_str(" >>");
            self.add_token(&sb);
        } else if num_unchanged == 1 {
            let u = c.unchanged();
            if jlen(&u) > 5 {
                self.add_token(&format!("{}/\\ UNCHANGED {u}", nspaces(col)));
            } else {
                self.add_token(&format!("{}/\\ {u}' = {u}", nspaces(col)));
            }
        } else if ast.stmts.len() == 1 {
            // a single conjunct needs no `/\`, so drop it and move the lines under it left
            for i in def_start_line..self.tlacode.len() {
                let line = &self.tlacode[i];
                if i == def_start_line {
                    self.tlacode[i] = format!(
                        "{}{}",
                        jsubstring(line, 0, col_after_and - 3),
                        jsubstring(line, col_after_and, jlen(line))
                    );
                } else if jlen(line) > 3 {
                    self.tlacode[i] = jsubstring(line, 3, jlen(line));
                }
            }
        }
        self.add_one_line("");
        Ok(())
    }

    /// `GenStmt`
    fn gen_stmt(
        &mut self,
        ast: &Stmt,
        c: &mut Changed,
        context: Context,
        prefix: &str,
        col: i32,
    ) -> PcalResult<()> {
        match ast {
            Stmt::Assign(s) => self.gen_assign(s, c, context, prefix),
            Stmt::If(s) => self.gen_if(s, c, context, prefix),
            Stmt::Either(s) => self.gen_either(s, c, context, prefix),
            Stmt::With(s) => self.gen_with(s, c, context, prefix, col),
            Stmt::When(s) => self.gen_when(s, c, context, prefix),
            Stmt::PrintS(s) => self.gen_print_s(s, c, context, prefix),
            Stmt::Assert(s) => self.gen_assert(s, c, context, prefix),
            Stmt::Skip(s) => {
                self.gen_skip(s, prefix);
                Ok(())
            }
            other => Err(PcalError::bug(format!(
                "Unexpected AST type {}",
                AstPrinter::print_node(self.params, other)
            ))),
        }
    }

    /// The subscript `[self]`, or `[id]` for an `=` process, that variables local to a
    /// process or procedure take in this context (`SubExpr(Self(context))`)
    fn self_sub(&self, context: Context) -> Option<TLAExpr> {
        sub_expr(self.self_in(context).as_ref())
    }

    /// `Self(context)`: what `self` is in this context, if the algorithm is multiprocess
    fn self_in(&self, context: Context) -> Option<TLAExpr> {
        if !self.mp {
            return None;
        }
        if context == Context::Procedure {
            Some(self_as_expr())
        } else {
            self.self_.clone()
        }
    }

    /// `GenAssign`
    fn gen_assign(
        &mut self,
        ast: &Assign,
        c: &mut Changed,
        context: Context,
        prefix: &str,
    ) -> PcalResult<()> {
        let mut c_this = c.clone();
        let mut sb = String::new();
        let ass = sort_sass(&ast.ass);
        self.add_token(prefix);
        let mut i = 0;
        let mut has_multiple_vars = false;
        while i < ass.len() {
            let s_f = &ass[i];
            if !self.vars.contains(&s_f.lhs.var) {
                return Err(gen_error_at(
                    format!("Assignment to undeclared variable {}", s_f.lhs.var),
                    &s_f.meta,
                ));
            }
            let mut i_first = i;
            let mut i_last = i;
            let mut has_assignment_with_no_subscript = false;
            let mut last_assignment_has_no_subscript = s_f.lhs.sub.is_empty();
            let mut s_l = &ass[i];
            while i_last < ass.len() && s_f.lhs.var == s_l.lhs.var {
                if last_assignment_has_no_subscript {
                    has_assignment_with_no_subscript = true;
                }
                i_last += 1;
                if i_last < ass.len() {
                    s_l = &ass[i_last];
                    if s_l.lhs.sub.is_empty() {
                        last_assignment_has_no_subscript = true;
                    }
                }
            }
            if i_last != ass.len() {
                has_multiple_vars = true;
            }
            i_last -= 1;
            if c_this.set(&s_f.lhs.var) > 1
                || (i_last > i_first && has_assignment_with_no_subscript)
            {
                return Err(gen_error_at(
                    format!("Multiple assignment to {}", s_f.lhs.var),
                    &ast.meta,
                ));
            }
            if has_multiple_vars {
                sb.push_str("/\\ ");
            }
            let self_sub = self.self_sub(context);
            if i_first == i_last {
                let sass = s_f;
                let var = &sass.lhs.var;
                let sub = self.add_subscripts_to_expr(&sass.lhs.sub, self_sub.as_ref(), c)?;
                let rhs = self.add_subscripts_to_expr(&sass.rhs, self_sub.as_ref(), c)?;
                if self.mp
                    && (var == "pc"
                        || self.is_procedure_var(var)
                        || self.is_process_set_var(var)
                        || var == "stack")
                {
                    sb.push_str(var);
                    sb.push_str("' = [");
                    let wrap_col = jlen(&sb) + 2;
                    sb.push_str(var);
                    sb.push_str(" EXCEPT ");
                    let self_expr = self.self_.clone().ok_or_else(null_self)?;
                    if jlen(&sb) + jlen(prefix) > self.ss_wrap_column
                        && self_expr.to_string_vector().is_empty()
                    {
                        self.add_one_line(&sb);
                        sb = nspaces(wrap_col);
                    }
                    sb.push_str("![");
                    self.add_token(&sb);
                    self.add_expr(&self_expr)?;
                    self.add_token("]");
                    if !sub.to_string_vector().is_empty() {
                        self.add_expr(&sub)?;
                    }
                    self.add_token(" = ");
                    self.add_expr(&rhs)?;
                    self.add_token("]");
                    sb.clear();
                } else if !sass.lhs.sub.is_empty() {
                    sb.push_str(&format!("{var}' = [{var} EXCEPT !"));
                    self.add_token(&sb);
                    self.add_expr(&sub)?;
                    self.add_token(" = ");
                    self.add_expr(&rhs)?;
                    self.add_token("]");
                    sb.clear();
                } else {
                    sb.push_str(var);
                    sb.push_str("' = ");
                    let needs_parens = needs_parentheses(&rhs.to_string_vector());
                    if needs_parens {
                        sb.push('(');
                    }
                    self.add_token(&sb);
                    self.add_expr(&rhs)?;
                    if needs_parens {
                        self.add_token(")");
                    }
                    sb.clear();
                }
            } else {
                let var = &s_f.lhs.var;
                sb.push_str(&format!("{var}' = [{var} EXCEPT "));
                let mut cc = jlen(&sb);
                if i == 0 {
                    cc += jlen(prefix);
                }
                let subscript =
                    self.mp && (self.is_procedure_var(var) || self.is_process_set_var(var));
                while i_first <= i_last {
                    let sass = &ass[i_first];
                    let sub = self.add_subscripts_to_expr(&sass.lhs.sub, self_sub.as_ref(), c)?;
                    let rhs = self.add_subscripts_to_expr(&sass.rhs, self_sub.as_ref(), c)?;
                    sb.push('!');
                    if subscript {
                        sb.push('[');
                        self.add_token(&sb);
                        let self_expr = self.self_in(context).ok_or_else(null_self)?;
                        self.add_expr(&self_expr)?;
                        self.add_token("]");
                    } else {
                        self.add_token(&sb);
                    }
                    self.add_expr(&sub)?;
                    self.add_token(" = ");
                    self.add_expr(&rhs)?;
                    self.add_token(if i_first == i_last { "]" } else { "," });
                    sb.clear();
                    if i_first < i_last {
                        self.end_line();
                        sb.push_str(&nspaces(cc));
                    }
                    i_first += 1;
                }
            }
            i = i_last + 1;
            if i < ass.len() {
                self.end_line();
                sb.push_str(&nspaces(jlen(prefix)));
            }
        }
        self.end_line();
        c.merge(&c_this);
        Ok(())
    }

    /// `GenIf`
    fn gen_if(
        &mut self,
        ast: &If,
        c: &mut Changed,
        context: Context,
        prefix: &str,
    ) -> PcalResult<()> {
        let mut c_then = c.clone();
        let mut c_else = c.clone();
        let mut sb = prefix.to_string();
        let test = self.add_subscripts_to_expr(&ast.test, self.self_sub(context).as_ref(), c)?;
        sb.push_str("IF ");
        let mut here = jlen(&sb);
        self.add_token(&sb);
        self.add_expr(&test)?;
        self.end_line();
        sb = format!("{}THEN ", nspaces(here));
        here = jlen(&sb);
        sb.push_str("/\\ ");
        for stmt in &ast.then {
            self.gen_stmt(stmt, &mut c_then, context, &sb, here + 3)?;
            sb = format!("{}/\\ ", nspaces(here));
        }
        let mut line_unc_then = self.tlacode.len();
        self.add_one_line(&sb);
        sb = format!("{}ELSE ", nspaces(here - jlen("THEN ")));
        here = jlen(&sb);
        if ast.else_.is_empty() {
            sb.push_str("/\\ TRUE");
            self.add_one_line(&sb);
            sb = format!("{}/\\ ", nspaces(here));
        } else {
            sb.push_str("/\\ ");
            for stmt in &ast.else_ {
                self.gen_stmt(stmt, &mut c_else, context, &sb, here + 3)?;
                sb = format!("{}/\\ ", nspaces(here));
            }
        }
        let num_else = c_else.num_unchanged_rel(&c_then);
        if num_else > 1 {
            let unc_else = c_else.unchanged_rel_wrapped(
                &c_then,
                self.wrap_column - jlen(&sb) - jlen("UNCHANGED << "),
            );
            sb.push_str("UNCHANGED << ");
            let cc = jlen(&sb);
            sb.push_str(&unc_else[0]);
            for u in &unc_else[1..] {
                self.add_one_line(&sb);
                sb = format!("{}{u}", nspaces(cc));
            }
            sb.push_str(" >>");
            self.add_token(&sb);
            self.end_line();
        } else if num_else == 1 {
            sb.push_str(&single_unchanged(&c_else.unchanged_rel(&c_then)));
            self.add_token(&sb);
            self.end_line();
        }
        // the THEN clause's UNCHANGED replaces the line left for it
        if line_unc_then >= self.tlacode.len() {
            return Err(PcalError::bug(
                "ArrayIndexOutOfBoundsException: GenIf lost the THEN clause's UNCHANGED line",
            ));
        }
        sb = self.tlacode.remove(line_unc_then);
        let num_then = c_then.num_unchanged_rel(&c_else);
        if num_then > 1 {
            let unc_then = c_then.unchanged_rel_wrapped(
                &c_else,
                self.wrap_column - jlen(&sb) - jlen("UNCHANGED << "),
            );
            sb.push_str("UNCHANGED << ");
            let cc = jlen(&sb);
            sb.push_str(&unc_then[0]);
            for u in &unc_then[1..] {
                self.tlacode.insert(line_unc_then, sb);
                line_unc_then += 1;
                sb = format!("{}{u}", nspaces(cc));
            }
            sb.push_str(" >>");
            self.tlacode.insert(line_unc_then, sb);
        } else if num_then == 1 {
            sb.push_str(&single_unchanged(&c_then.unchanged_rel(&c_else)));
            self.tlacode.insert(line_unc_then, sb);
        }
        c.merge(&c_then);
        c.merge(&c_else);
        Ok(())
    }

    /// `GenEither`
    fn gen_either(
        &mut self,
        ast: &Either,
        c: &mut Changed,
        context: Context,
        prefix: &str,
    ) -> PcalResult<()> {
        let mut all_c = c.clone();
        let mut c_ors = Vec::with_capacity(ast.ors.len());
        let mut uc_locs = Vec::with_capacity(ast.ors.len());
        let mut sb = prefix.to_string();
        let prefix_indent = jlen(&sb);
        sb.push_str("\\/ ");
        let here = jlen(&sb);
        for (i, or_clause) in ast.ors.iter().enumerate() {
            if i != 0 {
                sb = format!("{}\\/ ", nspaces(prefix_indent));
            }
            sb.push_str("/\\ ");
            let mut c_c = c.clone();
            for stmt in or_clause {
                self.gen_stmt(stmt, &mut c_c, context, &sb, here + 3)?;
                sb = format!("{}/\\ ", nspaces(here));
            }
            all_c.merge(&c_c);
            c_ors.push(c_c);
            uc_locs.push(self.tlacode.len());
            self.add_one_line("Replace by UNCHANGED");
        }
        for i in (0..ast.ors.len()).rev() {
            self.tlacode.remove(uc_locs[i]);
            let num_unchanged = c_ors[i].num_unchanged_rel(&all_c);
            let not_changed = c_ors[i].unchanged_rel(&all_c);
            if num_unchanged > 1 {
                self.tlacode.insert(
                    uc_locs[i],
                    format!("{}/\\ UNCHANGED <<{not_changed}>>", nspaces(here)),
                );
            } else if num_unchanged == 1 {
                self.tlacode.insert(
                    uc_locs[i],
                    format!("{}/\\ {}", nspaces(here), single_unchanged(&not_changed)),
                );
            }
        }
        c.merge(&all_c);
        Ok(())
    }

    /// `GenWith`
    fn gen_with(
        &mut self,
        ast: &With,
        c: &mut Changed,
        context: Context,
        prefix: &str,
        col: i32,
    ) -> PcalResult<()> {
        let mut sb = prefix.to_string();
        let exp = self.add_subscripts_to_expr(&ast.exp, self.self_sub(context).as_ref(), c)?;
        if ast.is_eq {
            sb.push_str(&format!("LET {} == ", ast.var));
            self.add_token(&sb);
            self.add_expr(&exp)?;
            self.add_token(" IN");
        } else {
            sb.push_str(&format!("\\E {} \\in ", ast.var));
            self.add_token(&sb);
            self.add_expr(&exp)?;
            self.add_token(":");
        }
        self.end_line();
        sb = nspaces(col + 2);
        if ast.do_.len() > 1 {
            sb.push_str("/\\ ");
        }
        for stmt in &ast.do_ {
            let sb_col = jlen(&sb);
            self.gen_stmt(stmt, c, context, &sb, sb_col)?;
            sb = format!("{}/\\ ", nspaces(col + 2));
        }
        Ok(())
    }

    /// `GenWhen`
    fn gen_when(
        &mut self,
        ast: &When,
        c: &Changed,
        context: Context,
        prefix: &str,
    ) -> PcalResult<()> {
        self.add_token(prefix);
        let exp = self.add_subscripts_to_expr(&ast.exp, self.self_sub(context).as_ref(), c)?;
        self.add_expr(&exp)?;
        self.end_line();
        Ok(())
    }

    /// `GenPrintS`
    fn gen_print_s(
        &mut self,
        ast: &PrintS,
        c: &Changed,
        context: Context,
        prefix: &str,
    ) -> PcalResult<()> {
        let exp = self.add_subscripts_to_expr(&ast.exp, self.self_sub(context).as_ref(), c)?;
        self.add_token(&format!("{prefix}PrintT("));
        self.add_expr(&exp)?;
        self.add_token(")");
        self.end_line();
        Ok(())
    }

    /// `GenAssert`
    fn gen_assert(
        &mut self,
        ast: &Assert,
        c: &Changed,
        context: Context,
        prefix: &str,
    ) -> PcalResult<()> {
        let exp = self.add_subscripts_to_expr(&ast.exp, self.self_sub(context).as_ref(), c)?;
        let sb = format!("{prefix}Assert(");
        self.add_token(&sb);
        self.add_expr(&exp)?;
        let here = jlen(&sb);
        let sb = ", ";
        let sc = format!("\"Failure of assertion at {}.\")", ast.meta.location());
        if jlen(&self.next_line) + jlen(sb) + jlen(&sc) < self.wrap_column {
            self.add_token(&format!("{sb}{sc}"));
        } else {
            self.add_token(sb);
            self.end_line();
            self.add_token(&format!("{}{sc}", nspaces(here)));
        }
        self.end_line();
        Ok(())
    }

    /// `GenSkip`
    fn gen_skip(&mut self, _ast: &Skip, prefix: &str) {
        self.add_token(prefix);
        self.add_token("TRUE");
        self.end_line();
    }

    /// `GenVarsAndDefs`: the `VARIABLES` declarations, the `define` block and `vars`
    fn gen_vars_and_defs(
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
    fn gen_proc_set(&mut self) -> PcalResult<()> {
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
    fn gen_init(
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
                let mut col_pc = jlen(&is);
                if BOX_UNDER_CASE {
                    col_pc -= 3;
                }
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
                        } else if !BOX_UNDER_CASE {
                            is.push_str("\" []");
                        } else {
                            is.push('"');
                        }
                    } else {
                        is.push_str(&format!("\"{i_pc}\"]"));
                    }
                    self.add_token(&is);
                    self.end_line();
                    is = nspaces(col_pc);
                    if BOX_UNDER_CASE && p < last {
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
    fn gen_next(&mut self) -> PcalResult<()> {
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

    /// `GenSpec`: `Spec` with its fairness conjuncts
    fn gen_spec(&mut self) -> PcalResult<()> {
        let safety_formula = "Init /\\ [][Next]_vars";
        let fairness = self.params.fairness_option;
        if fairness == FairnessOption::Nof || (!self.mp && fairness == FairnessOption::None) {
            self.add_one_line(&format!("Spec == {safety_formula}"));
            self.add_one_line("");
            return Ok(());
        }
        let wf_next = fairness == FairnessOption::WfNext
            || self.params.fair_algorithm
            || (!self.mp && (fairness == FairnessOption::Wf || fairness == FairnessOption::Sf));
        let mut proc_fairness_formulas: Vec<ProcessFairness> = Vec::new();
        if self.mp {
            for p in &self.st.processes {
                if let Some(pf) = self.process_fairness(p)? {
                    proc_fairness_formulas.push(pf);
                }
            }
        }
        if !wf_next && proc_fairness_formulas.is_empty() {
            self.add_one_line(&format!("Spec == {safety_formula}"));
            self.add_one_line("");
            return Ok(());
        }
        self.add_one_line(&format!("Spec == /\\ {safety_formula}"));
        let indent = jlen("Spec == /\\ ");
        if wf_next {
            self.add_one_line("        /\\ WF_vars(Next)");
        }
        for pf in &proc_fairness_formulas {
            let s = format!("        /\\ {}", pf.format(indent, self.wrap_column));
            for line in java_split_lines(&s) {
                self.add_one_line(line);
            }
        }
        self.add_one_line("");
        Ok(())
    }

    /// The fairness conjunct `GenSpec` builds for one process, if it is fair
    fn process_fairness(
        &self,
        p: &crate::symtab::ProcessEntry,
    ) -> PcalResult<Option<ProcessFairness>> {
        let p_ast = &p.ast;
        let xf = match p_ast.fairness {
            ProcFairness::Unfair => return Ok(None),
            ProcFairness::Wf => "WF",
            ProcFairness::Sf => "SF",
        };
        let p_self = p.id.to_string_vector();
        let mut make_let_in = false;
        let mut q_self = "self".to_string();
        if p.is_eq {
            if p_self.len() > 1 {
                make_let_in = true;
            } else {
                q_self = p_self.first().cloned().ok_or_else(|| {
                    PcalError::bug("ArrayIndexOutOfBoundsException: empty process id in GenSpec")
                })?;
            }
        }
        let mut prefix: Vec<String> = Vec::new();
        if make_let_in || !p.is_eq {
            let (prefix_begin, prefix_end) = if p.is_eq {
                ("LET self == ", "")
            } else {
                ("\\A self \\in ", " : ")
            };
            let padding = nspaces(jlen(prefix_begin));
            let n = p_self.len();
            for (j, line) in p_self.iter().enumerate() {
                let mut line = if j == 0 {
                    format!("{prefix_begin}{line}")
                } else {
                    format!("{padding}{line}")
                };
                if j + 1 == n {
                    line.push_str(prefix_end);
                }
                prefix.push(line);
            }
            if make_let_in {
                prefix.push("IN ".to_string());
            }
        }
        let p_name = if p.is_eq {
            p.name.clone()
        } else {
            format!("{}(self)", p.name)
        };
        let wf = fairness_formula(xf, &q_self, &p_ast.minus_labels, &p_name);
        let sf = (xf == "WF" && !p_ast.plus_labels.is_empty()).then(|| {
            let arg = if p.is_eq { "" } else { "(self)" };
            strong_fairness_conjuncts(&p_ast.plus_labels, arg)
        });
        let mut prcd_formulas = Vec::new();
        for original_name in &p_ast.procedures_called {
            let name = self.st.use_this(SymType::Procedure, original_name, "");
            let procedure_index = self.st.find_proc(&name);
            let pe = self.st.procs.get(procedure_index).ok_or_else(|| {
                PcalError::bug(format!(
                    "ArrayIndexOutOfBoundsException: no procedure {name} in GenSpec"
                ))
            })?;
            let prc_ast = &pe.ast;
            let prc_name = format!("{}({q_self})", pe.name);
            let wf = fairness_formula(xf, &q_self, &prc_ast.minus_labels, &prc_name);
            let sf = (xf == "WF" && !prc_ast.plus_labels.is_empty())
                .then(|| strong_fairness_conjuncts(&prc_ast.plus_labels, &format!("({q_self})")));
            prcd_formulas.push(FormulaPair { wf, sf });
        }
        Ok(Some(ProcessFairness {
            prefix,
            body_formulas: FormulaPair { wf, sf },
            prcd_formulas,
        }))
    }

    /// `GenTermination`
    fn gen_termination(&mut self) {
        if self.flags.omit_pc || self.flags.omit_stuttering_when_done {
            return;
        }
        let pc = if self.mp {
            "\\A self \\in ProcSet: pc[self]"
        } else {
            "pc"
        };
        self.add_one_line(&format!("Termination == <>({pc} = \"Done\")"));
        self.add_one_line("");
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

/// A body statement must be labeled by now; pcal.trans casts it and would fail
fn expect_labeled(stmt: &Stmt) -> PcalResult<&LabeledStmt> {
    match stmt {
        Stmt::LabeledStmt(ls) => Ok(ls),
        _ => Err(PcalError::bug(
            "ClassCastException: a body statement is not a LabeledStmt",
        )),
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

/// `x' = x` for a short name, else `UNCHANGED x`, as `GenIf` and `GenEither` write a single
/// unchanged variable
fn single_unchanged(uc: &str) -> String {
    if jlen(uc) > 5 {
        format!("UNCHANGED {uc}")
    } else {
        format!("{uc}' = {uc}")
    }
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

/// `WF_vars(...)` or `SF_vars(...)` of a process or procedure, excluding its `-` labels
fn fairness_formula(xf: &str, q_self: &str, minus_labels: &[String], name: &str) -> String {
    let mut sb = format!("{xf}_vars(");
    if !minus_labels.is_empty() {
        sb.push_str("(pc[");
        sb.push_str(q_self);
        if minus_labels.len() == 1 {
            sb.push_str(&format!("] # \"{}\"", minus_labels[0]));
        } else {
            sb.push_str("] \\notin {\"");
            sb.push_str(&minus_labels.join("\", \""));
            sb.push_str("\"}");
        }
        sb.push_str(") /\\ ");
    }
    sb.push_str(name);
    sb.push(')');
    sb
}

/// The `SF_vars(...)` conjuncts of a weakly fair process's or procedure's `+` labels
fn strong_fairness_conjuncts(plus_labels: &[String], arg: &str) -> String {
    plus_labels
        .iter()
        .map(|l| format!("SF_vars({l}{arg})"))
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

/// `String.split("\n")`: Java drops the trailing empty strings
fn java_split_lines(s: &str) -> Vec<&str> {
    let mut parts: Vec<&str> = s.split('\n').collect();
    while parts.len() > 1 && parts.last().is_some_and(|p| p.is_empty()) {
        parts.pop();
    }
    if parts.len() == 1 && parts[0].is_empty() && !s.is_empty() {
        parts.clear();
    }
    parts
}

/// `n` spaces, or none if `n` is not positive (`NSpaces`)
fn nspaces(n: i32) -> String {
    " ".repeat(usize::try_from(n).unwrap_or(0))
}

/// `String.substring(from, to)` in UTF-16 units, clamped to the string
fn jsubstring(s: &str, from: i32, to: i32) -> String {
    let units: Vec<u16> = s.encode_utf16().collect();
    let len = units.len();
    let from = usize::try_from(from).unwrap_or(0).min(len);
    let to = usize::try_from(to).unwrap_or(0).clamp(from, len);
    String::from_utf16_lossy(&units[from..to])
}

/// `NeedsParentheses`: whether an expression's text, put after `x' = `, could parse
/// differently without parentheses. Like pcal.trans, it looks only at the first line, once
/// per line
fn needs_parentheses(vec: &[String]) -> bool {
    if vec.is_empty() {
        return false;
    }
    let mut cur_char_num: usize = 0;
    let mut cur_line_num = 0;
    let mut paren_depth: i32 = 0;
    let mut in_string = false;
    let mut need_paren = false;
    let ch = |c: char| c as u16;
    while cur_line_num < vec.len() && !need_paren {
        let cur_line: Vec<u16> = vec[0].encode_utf16().collect();
        while cur_char_num < cur_line.len() && !need_paren {
            let cur_char = cur_line[cur_char_num];
            if in_string {
                if cur_char == ch('"') {
                    in_string = false;
                } else if cur_char == ch('\\') {
                    cur_char_num += 1;
                }
            } else {
                let mut left_paren = false;
                let mut right_paren = false;
                let mut may_need_paren = false;
                let next_char = if cur_char_num + 1 < cur_line.len() {
                    cur_line[cur_char_num + 1]
                } else {
                    ch(' ')
                };
                match char::from_u32(u32::from(cur_char)).unwrap_or('\0') {
                    '"' => in_string = true,
                    '=' | '#' => may_need_paren = true,
                    '<' => {
                        if next_char == ch('<') {
                            cur_char_num += 1;
                            left_paren = true;
                        } else {
                            may_need_paren = true;
                        }
                    }
                    '>' => {
                        if next_char == ch('>') {
                            cur_char_num += 1;
                            right_paren = true;
                        } else {
                            may_need_paren = true;
                        }
                    }
                    '|' => {
                        if next_char == ch('-')
                            || (cur_char_num > 0 && cur_line[cur_char_num - 1] == ch('-'))
                        {
                            may_need_paren = true;
                        }
                    }
                    '\\' => {
                        if !(next_char == ch(' ') || next_char == ch('o') || next_char == ch('X')) {
                            may_need_paren = true;
                        }
                    }
                    '/' => {
                        if next_char == ch('\\') {
                            may_need_paren = true;
                        }
                    }
                    '(' | '[' | '{' => left_paren = true,
                    ')' | ']' | '}' => right_paren = true,
                    _ => {}
                }
                if may_need_paren && paren_depth == 0 {
                    need_paren = true;
                }
                if left_paren {
                    paren_depth += 1;
                }
                if right_paren {
                    if paren_depth == 0 {
                        need_paren = true;
                    }
                    paren_depth -= 1;
                }
            }
            cur_char_num += 1;
        }
        if in_string {
            need_paren = true;
        }
        cur_line_num += 1;
        cur_char_num = 0;
    }
    need_paren
}

/// pcal.trans's `Changed`: how many times each variable has been assigned so far in a step
#[derive(Clone, Debug)]
struct Changed {
    count: Vec<i32>,
    vars: Rc<Vec<String>>,
}

impl Changed {
    /// `new Changed(vars)`: nothing assigned yet
    fn new(vars: Rc<Vec<String>>) -> Self {
        Self {
            count: vec![0; vars.len()],
            vars,
        }
    }

    /// `IsChanged`
    fn is_changed(&self, s: &str) -> bool {
        self.vars
            .iter()
            .position(|v| v == s)
            .is_some_and(|i| self.count[i] > 0)
    }

    /// `Merge`: the most assignments either saw
    fn merge(&mut self, c: &Changed) {
        for (mine, theirs) in self.count.iter_mut().zip(&c.count) {
            *mine = (*mine).max(*theirs);
        }
    }

    /// `Set`: records an assignment to `v` and returns how many it has had, or 0 if `v` is
    /// not a variable
    fn set(&mut self, v: &str) -> i32 {
        match self.vars.iter().position(|x| x == v) {
            Some(i) => {
                self.count[i] += 1;
                self.count[i]
            }
            None => 0,
        }
    }

    /// The variables this step leaves unchanged and, if `other` is given, that `other`
    /// changes
    fn unchanged_vars<'s>(&'s self, other: Option<&'s Changed>) -> impl Iterator<Item = &'s str> {
        self.vars
            .iter()
            .enumerate()
            .filter(move |(i, _)| self.count[*i] == 0 && other.is_none_or(|c| c.count[*i] > 0))
            .map(|(_, v)| v.as_str())
    }

    /// `Unchanged()`: the unchanged variables, comma-separated
    fn unchanged(&self) -> String {
        self.unchanged_vars(None).collect::<Vec<_>>().join(", ")
    }

    /// `Unchanged(c)`: the variables unchanged here that `c` changes, comma-separated
    fn unchanged_rel(&self, c: &Changed) -> String {
        self.unchanged_vars(Some(c)).collect::<Vec<_>>().join(", ")
    }

    /// `Unchanged(ch)`: the unchanged variables in lines of about `ch` characters. Like
    /// pcal.trans, every line but the last keeps its trailing `, `
    fn unchanged_wrapped(&self, ch: i32) -> Vec<String> {
        wrap_unchanged(self.unchanged_vars(None), ch)
    }

    /// `Unchanged(c, ch)`
    fn unchanged_rel_wrapped(&self, c: &Changed, ch: i32) -> Vec<String> {
        wrap_unchanged(self.unchanged_vars(Some(c)), ch)
    }

    /// `NumUnchanged()`
    fn num_unchanged(&self) -> usize {
        self.unchanged_vars(None).count()
    }

    /// `NumUnchanged(c)`
    fn num_unchanged_rel(&self, c: &Changed) -> usize {
        self.unchanged_vars(Some(c)).count()
    }
}

fn wrap_unchanged<'s>(vars: impl Iterator<Item = &'s str>, ch: i32) -> Vec<String> {
    let mut sv = Vec::new();
    let mut s = String::new();
    let mut have_one = false;
    for one in vars {
        if have_one {
            s.push_str(", ");
        } else {
            have_one = true;
        }
        if jlen(&s) + jlen(one) > ch {
            if !s.is_empty() {
                sv.push(std::mem::take(&mut s));
            }
            s = one.to_string();
        } else {
            s.push_str(one);
        }
    }
    if !s.is_empty() {
        sv.push(s);
    }
    sv
}

/// `PcalTLAGen.FormulaPair`: a weak fairness formula and the strong fairness conjuncts that
/// go with it
struct FormulaPair {
    wf: String,
    sf: Option<String>,
}

impl FormulaPair {
    /// `singleLine`
    fn single_line(&self) -> String {
        match &self.sf {
            None => self.wf.clone(),
            Some(sf) => format!("{} /\\ {sf}", self.wf),
        }
    }

    /// `singleLineWidth`
    fn single_line_width(&self) -> i32 {
        match &self.sf {
            None => jlen(&self.wf),
            Some(sf) => jlen(&self.wf) + jlen(" /\\ ") + jlen(sf),
        }
    }

    /// `multiLine`
    fn multi_line(&self, col: i32) -> String {
        let val = format!("/\\ {}", self.wf);
        match &self.sf {
            None => val,
            Some(sf) => format!("{val}\n{}/\\ {sf}", nspaces(col)),
        }
    }
}

/// `PcalTLAGen.ProcessFairness`: one process's fairness conjunct
struct ProcessFairness {
    /// The lines of the `\A self \in S :` or `LET self == e IN` that bind `self`
    prefix: Vec<String>,
    /// The fairness of the process's own steps
    body_formulas: FormulaPair,
    /// The fairness of the procedures it calls
    prcd_formulas: Vec<FormulaPair>,
}

impl ProcessFairness {
    /// `singleLineWidth`. Like pcal.trans, a one-line prefix counts for nothing and the
    /// conjunctions' ` /\ ` separators are not counted
    fn single_line_width(&self) -> i32 {
        let mut max_prefix_width = 0;
        let mut width = 0;
        if !self.prefix.is_empty() {
            for line in &self.prefix[..self.prefix.len() - 1] {
                max_prefix_width = max_prefix_width.max(jlen(line));
                width = jlen(&self.prefix[self.prefix.len() - 1]);
            }
        }
        width += jlen(&self.body_formulas.wf);
        if let Some(sf) = &self.body_formulas.sf {
            width += jlen(sf);
        }
        for f in &self.prcd_formulas {
            width += f.single_line_width();
        }
        max_prefix_width.max(width)
    }

    /// `prefixAsStringBuffer`
    fn prefix_as_string(&self, col: i32) -> String {
        let mut val = String::new();
        for (i, line) in self.prefix.iter().enumerate() {
            if i != 0 {
                val.push_str(&nspaces(col));
            }
            val.push_str(line);
            if i + 1 != self.prefix.len() {
                val.push('\n');
            }
        }
        val
    }

    /// `singleLine`
    fn single_line(&self, col: i32) -> String {
        let mut val = self.prefix_as_string(col);
        val.push_str(&self.body_formulas.wf);
        if let Some(sf) = &self.body_formulas.sf {
            val.push_str(" /\\ ");
            val.push_str(sf);
        }
        for f in &self.prcd_formulas {
            val.push_str(" /\\ ");
            val.push_str(&f.single_line());
        }
        val
    }

    /// `fitsAsSingleLine`
    fn fits_as_single_line(&self, col: i32, wrap_column: i32) -> bool {
        col + self.single_line_width() <= wrap_column
            || (self.body_formulas.sf.is_none() && self.prcd_formulas.is_empty())
    }

    /// `format`: the conjunct, on one line if it fits, its lines separated by `\n`
    fn format(&self, col: i32, wrap_column: i32) -> String {
        if self.fits_as_single_line(col, wrap_column) {
            return self.single_line(col);
        }
        let mut val = self.prefix_as_string(col);
        let prefix_width = self.prefix.last().map_or(0, |l| jlen(l));
        let cur_col = col + prefix_width;
        let line = self.body_formulas.single_line();
        if cur_col + jlen(&line) + 3 <= wrap_column {
            val.push_str(&format!("/\\ {line}"));
        } else {
            val.push_str(&self.body_formulas.multi_line(cur_col));
        }
        for (i, form) in self.prcd_formulas.iter().enumerate() {
            let line = form.single_line();
            if i == 0 {
                val.push('\n');
            }
            val.push_str(&nspaces(cur_col));
            if cur_col + jlen(&line) + 3 <= wrap_column {
                val.push_str(&format!("/\\ {line}\n"));
            } else {
                val.push_str(&form.multi_line(cur_col));
            }
        }
        val
    }
}

#[cfg(test)]
mod tests;
