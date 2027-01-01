//! The actions of a labeled statement and of each statement in it

use super::changed::{Changed, single_unchanged};
use super::text::{jsubstring, needs_parentheses, nspaces};
use super::{Gen, gen_error_at, null_self, self_as_expr, sub_expr};
use crate::ast::{
    Assert, Assign, AstPrinter, Either, If, LabeledStmt, PrintS, SingleAssign, Skip, Stmt, When,
    With,
};
use crate::error::{PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::token::jlen;
use std::cmp::Ordering;
use std::rc::Rc;

/// `PcalTLAGen.SortSass`: sorts assignments in place by variable name, keeping the order of
/// assignments to the same variable. Java's insertion sort picks the first least element each
/// time, which a stable sort reproduces
pub(crate) fn sort_sass_in_place(ass: &mut [SingleAssign]) {
    ass.sort_by(|a, b| java_compare(&a.lhs.var, &b.lhs.var));
}

fn sort_sass(ass: &[SingleAssign]) -> Vec<SingleAssign> {
    let mut sorted = ass.to_vec();
    sort_sass_in_place(&mut sorted);
    sorted
}

/// `String.compareTo`, which orders by UTF-16 code units
fn java_compare(a: &str, b: &str) -> Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

/// Where a statement sits, which decides what `self` is (`PcalTLAGen`'s `context` strings)
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Context {
    /// The body of a uniprocess algorithm (`""`)
    Body,
    Procedure,
    Process,
}

impl<'a> Gen<'a> {
    /// `GenLabeledStmt`
    pub(super) fn gen_labeled_stmt(
        &mut self,
        ast: &LabeledStmt,
        context: Context,
    ) -> PcalResult<()> {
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
            self.add_token(&format!("{}/\\ {}", nspaces(col), single_unchanged(&u)));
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
        let then_prefix = sb;
        self.end_line();
        let then_end = self.tlacode.len();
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
        let otherwise = c_else.branch_lines(&c_then, sb, self.wrap_column);
        self.tlacode.extend(otherwise);
        let then = c_then.branch_lines(&c_else, then_prefix, self.wrap_column);
        self.tlacode.splice(then_end..then_end, then);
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
        let mut branches = Vec::with_capacity(ast.ors.len());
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
            self.end_line();
            branches.push((self.tlacode.len(), c_c));
        }
        // Insert from the end so earlier positions stay valid.
        for (at, branch) in branches.into_iter().rev() {
            let vars = branch.unchanged_vars(Some(&all_c)).collect::<Vec<_>>();
            let clause = match vars.as_slice() {
                [] => continue,
                [one] => single_unchanged(one),
                many => format!("UNCHANGED <<{}>>", many.join(", ")),
            };
            self.tlacode
                .insert(at, format!("{}/\\ {clause}", nspaces(here)));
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
}
