//! Renames every use of a symbol to the name the symbol table chose for it (pcal.trans's
//! `PcalFixIDs`)

use crate::ast::{
    Algorithm, AstPrinter, LabeledStmt, Lhs, Multiprocess, PVarDecl, Procedure, Process, Stmt,
    Uniprocess, VarDecl,
};
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::params::Params;
use crate::symtab::{PcalSymTab, SymType, as_labeled_mut};
use crate::token::{TLAToken, TokenType};

/// `PcalFixIDs.Fix`: rewrites `ast` in place, then re-syncs the symbol table's procedure and
/// process entries with the rewritten AST, which pcal.trans's entries share by reference
///
/// pcal.trans's entries hold the procedure's or process's AST node and its `params` and
/// `decls` vectors, all of which `Fix` mutates in place (renamed variables, renamed labels in
/// `plusLabels` and `minusLabels`, the renamed name, the transitively closed
/// `proceduresCalled`); the entry's `id` is the process's own expression, which `Fix` never
/// touches. The entry's `name` and `iPC` are the only fields `Fix` sets on the entry itself
pub fn fix(ast: &mut Algorithm, st: &mut PcalSymTab) -> PcalResult<()> {
    let mut fixer = Fixer {
        st,
        proc_links: Vec::new(),
        process_links: Vec::new(),
    };
    match ast {
        Algorithm::Uniprocess(u) => fixer.fix_uniprocess(u)?,
        Algorithm::Multiprocess(m) => fixer.fix_multiprocess(m)?,
    }
    let Fixer {
        st,
        proc_links,
        process_links,
    } = fixer;
    let (prcds, procs): (&[Procedure], &[Process]) = match ast {
        Algorithm::Uniprocess(u) => (&u.prcds, &[]),
        Algorithm::Multiprocess(m) => (&m.prcds, &m.procs),
    };
    for (prcd_idx, entry_idx) in proc_links {
        let prcd = &prcds[prcd_idx];
        let entry = &mut st.procs[entry_idx];
        entry.params.clone_from(&prcd.params);
        entry.decls.clone_from(&prcd.decls);
        entry.ast = prcd.clone();
    }
    for (proc_idx, entry_idx) in process_links {
        let proc = &procs[proc_idx];
        let entry = &mut st.processes[entry_idx];
        entry.decls.clone_from(&proc.decls);
        entry.ast = proc.clone();
    }
    if let Some(i_pc) = &st.i_pc {
        st.i_pc = Some(st.use_this(SymType::Label, i_pc, ""));
    }
    Ok(())
}

/// pcal.trans's static `PcalFixIDs.st`, plus which symbol-table entry each fixed procedure
/// and process shares its AST with
struct Fixer<'a> {
    st: &'a mut PcalSymTab,
    /// (index in the algorithm's `prcds`, index in `st.procs`) of each fixed procedure
    proc_links: Vec<(usize, usize)>,
    /// (index in `procs`, index in `st.processes`) of each fixed process
    process_links: Vec<(usize, usize)>,
}

impl Fixer<'_> {
    fn fix_stmt(&mut self, ast: &mut Stmt, context: &str) -> PcalResult<()> {
        match ast {
            Stmt::LabeledStmt(s) => self.fix_labeled_stmt(s, context)?,
            Stmt::While(s) => {
                for stmt in &mut s.unlab_do {
                    self.fix_stmt(stmt, context)?;
                }
                for stmt in &mut s.lab_do {
                    self.fix_labeled_stmt(as_labeled_mut(stmt)?, context)?;
                }
                self.fix_expr(&mut s.test, context)?;
            }
            Stmt::Assign(s) => {
                for sass in &mut s.ass {
                    self.fix_lhs(&mut sass.lhs, context)?;
                    self.fix_expr(&mut sass.rhs, context)?;
                }
            }
            Stmt::If(s) => {
                for stmt in &mut s.then {
                    self.fix_stmt(stmt, context)?;
                }
                for stmt in &mut s.else_ {
                    self.fix_stmt(stmt, context)?;
                }
                self.fix_expr(&mut s.test, context)?;
            }
            Stmt::With(s) => {
                self.fix_expr(&mut s.exp, context)?;
                for stmt in &mut s.do_ {
                    self.fix_stmt(stmt, context)?;
                }
            }
            Stmt::When(s) => self.fix_expr(&mut s.exp, context)?,
            Stmt::PrintS(s) => self.fix_expr(&mut s.exp, context)?,
            Stmt::Assert(s) => self.fix_expr(&mut s.exp, context)?,
            Stmt::Skip(_) => {}
            Stmt::LabelIf(s) => {
                self.fix_expr(&mut s.test, context)?;
                for stmt in &mut s.unlab_then {
                    self.fix_stmt(stmt, context)?;
                }
                for stmt in &mut s.lab_then {
                    self.fix_labeled_stmt(as_labeled_mut(stmt)?, context)?;
                }
                for stmt in &mut s.unlab_else {
                    self.fix_stmt(stmt, context)?;
                }
                for stmt in &mut s.lab_else {
                    self.fix_labeled_stmt(as_labeled_mut(stmt)?, context)?;
                }
            }
            Stmt::Call(s) => {
                s.return_to = self.st.use_this(SymType::Procedure, &s.return_to, context);
                s.to = self.st.use_this(SymType::Procedure, &s.to, context);
                for arg in &mut s.args {
                    self.fix_expr(arg, context)?;
                }
            }
            Stmt::Return(s) => {
                if let Some(from) = &mut s.from {
                    *from = self.st.use_this(SymType::Procedure, from, context);
                }
            }
            Stmt::CallReturn(s) => {
                if let Some(from) = &mut s.from {
                    *from = self.st.use_this(SymType::Procedure, from, context);
                }
                s.to = self.st.use_this(SymType::Procedure, &s.to, context);
                for arg in &mut s.args {
                    self.fix_expr(arg, context)?;
                }
            }
            Stmt::CallGoto(s) => {
                self.check_goto_target(&s.after, context, s.meta.line, s.meta.col)?;
                s.after = self.st.use_this(SymType::Label, &s.after, context);
                s.to = self.st.use_this(SymType::Procedure, &s.to, context);
                for arg in &mut s.args {
                    self.fix_expr(arg, context)?;
                }
            }
            Stmt::Goto(s) => {
                self.check_goto_target(&s.to, context, s.meta.line, s.meta.col)?;
                s.to = self.st.use_this(SymType::Label, &s.to, context);
            }
            Stmt::Either(s) => {
                for or_clause in &mut s.ors {
                    for stmt in or_clause {
                        self.fix_stmt(stmt, context)?;
                    }
                }
            }
            Stmt::LabelEither(s) => {
                for clause in &mut s.clauses {
                    for stmt in &mut clause.unlab_or {
                        self.fix_stmt(stmt, context)?;
                    }
                    for stmt in &mut clause.lab_or {
                        self.fix_labeled_stmt(as_labeled_mut(stmt)?, context)?;
                    }
                }
            }
            Stmt::MacroCall(_) => {
                let shown = AstPrinter::print_node(&Params::default(), &*ast);
                return Err(PcalError::bug(format!("Unexpected AST type{shown}")));
            }
        }
        Ok(())
    }

    /// The existence test of `FixGoto` and `FixCallGoto`
    fn check_goto_target(&self, label: &str, context: &str, line: i32, col: i32) -> PcalResult<()> {
        if self.st.find_sym_typed(SymType::Label, label, context) == self.st.symtab.len()
            && label != "Done"
        {
            return Err(PcalError::at(
                ErrorKind::Translate,
                format!("goto to non-existent label `{label}' at line {line}, column {col}"),
                line,
                col,
            ));
        }
        Ok(())
    }

    fn fix_uniprocess(&mut self, ast: &mut Uniprocess) -> PcalResult<()> {
        for decl in &mut ast.decls {
            self.fix_var_decl(decl, "")?;
        }
        for (i, prcd) in ast.prcds.iter_mut().enumerate() {
            self.fix_procedure(prcd, i)?;
        }
        for s in &mut ast.body {
            self.fix_labeled_stmt(as_labeled_mut(s)?, "")?;
        }
        Ok(())
    }

    fn fix_multiprocess(&mut self, ast: &mut Multiprocess) -> PcalResult<()> {
        for decl in &mut ast.decls {
            self.fix_var_decl(decl, "")?;
        }
        let mut procedure_names: Vec<String> = Vec::new();
        let mut procedures_called: Vec<Vec<String>> = Vec::new();
        for (i, prcd) in ast.prcds.iter_mut().enumerate() {
            self.fix_procedure(prcd, i)?;
            procedure_names.push(prcd.name.clone());
            procedures_called.push(prcd.procedures_called.clone());
        }
        // the transitive closure of the calls graph, over the renamed procedure names but
        // each procedure's calls as the parser recorded them
        let n = procedure_names.len();
        let mut path = vec![vec![false; n]; n];
        for i in 0..n {
            for j in 0..n {
                path[i][j] = name_to_num(&procedure_names[j], &procedures_called[i]).is_some();
            }
        }
        for k in 0..n {
            for i in 0..n {
                for j in 0..n {
                    path[i][j] = path[i][j] || (path[i][k] && path[k][j]);
                }
            }
        }
        for (i, prcd) in ast.prcds.iter_mut().enumerate() {
            prcd.procedures_called = (0..n)
                .filter(|&j| path[i][j])
                .map(|j| procedure_names[j].clone())
                .collect();
        }
        for (i, proc) in ast.procs.iter_mut().enumerate() {
            self.fix_process(proc, i)?;
            // the loop also visits the callees it appends
            let mut j = 0;
            while j < proc.procedures_called.len() {
                let p_name = &proc.procedures_called[j];
                let Some(p_num) = name_to_num(p_name, &procedure_names) else {
                    // pcal.trans prints "Could not find procedure name `<name>'" as an
                    // error but goes on translating, leaving the remaining processes unfixed
                    return Ok(());
                };
                for k in 0..n {
                    if path[p_num][k] {
                        let callee = &procedure_names[k];
                        if !proc.procedures_called.contains(callee) {
                            proc.procedures_called.push(callee.clone());
                        }
                    }
                }
                j += 1;
            }
        }
        Ok(())
    }

    fn fix_procedure(&mut self, ast: &mut Procedure, prcd_idx: usize) -> PcalResult<()> {
        let name = ast.name.clone();
        for decl in &mut ast.decls {
            self.fix_pvar_decl(decl, &name)?;
        }
        for param in &mut ast.params {
            self.fix_pvar_decl(param, &name)?;
        }
        for s in &mut ast.body {
            self.fix_labeled_stmt(as_labeled_mut(s)?, &name)?;
        }
        let entry_idx = self.st.find_proc(&name);
        if entry_idx == self.st.procs.len() {
            return Err(PcalError::bug(format!(
                "no symbol table entry for procedure {name}"
            )));
        }
        self.rename_labels(&mut ast.plus_labels, &name);
        self.rename_labels(&mut ast.minus_labels, &name);
        let i_pc = self.st.procs[entry_idx]
            .i_pc
            .as_ref()
            .map(|l| self.st.use_this(SymType::Label, l, &name));
        ast.name = self.st.use_this(SymType::Procedure, &name, "");
        let entry = &mut self.st.procs[entry_idx];
        entry.i_pc = i_pc;
        entry.name.clone_from(&ast.name);
        self.proc_links.push((prcd_idx, entry_idx));
        Ok(())
    }

    fn fix_process(&mut self, ast: &mut Process, proc_idx: usize) -> PcalResult<()> {
        let name = ast.name.clone();
        for decl in &mut ast.decls {
            self.fix_var_decl(decl, &name)?;
        }
        for s in &mut ast.body {
            self.fix_labeled_stmt(as_labeled_mut(s)?, &name)?;
        }
        let entry_idx = self.st.find_process(&name);
        if entry_idx == self.st.processes.len() {
            return Err(PcalError::bug(format!(
                "no symbol table entry for process {name}"
            )));
        }
        self.rename_labels(&mut ast.plus_labels, &name);
        self.rename_labels(&mut ast.minus_labels, &name);
        let i_pc = self.st.processes[entry_idx]
            .i_pc
            .as_ref()
            .map(|l| self.st.use_this(SymType::Label, l, &name));
        ast.name = self.st.use_this(SymType::Process, &name, "");
        let entry = &mut self.st.processes[entry_idx];
        entry.i_pc = i_pc;
        entry.name.clone_from(&ast.name);
        self.process_links.push((proc_idx, entry_idx));
        Ok(())
    }

    fn rename_labels(&self, labels: &mut [String], context: &str) {
        for lbl in labels {
            *lbl = self.st.use_this(SymType::Label, lbl, context);
        }
    }

    fn fix_var_decl(&mut self, ast: &mut VarDecl, context: &str) -> PcalResult<()> {
        ast.var = self.st.use_this_var(&ast.var, context);
        self.fix_expr(&mut ast.val, context)
    }

    fn fix_pvar_decl(&mut self, ast: &mut PVarDecl, context: &str) -> PcalResult<()> {
        ast.var = self.st.use_this_var(&ast.var, context);
        self.fix_expr(&mut ast.val, context)
    }

    fn fix_labeled_stmt(&mut self, ast: &mut LabeledStmt, context: &str) -> PcalResult<()> {
        ast.label = self.st.use_this(SymType::Label, &ast.label, context);
        for s in &mut ast.stmts {
            self.fix_stmt(s, context)?;
        }
        Ok(())
    }

    fn fix_lhs(&mut self, ast: &mut Lhs, context: &str) -> PcalResult<()> {
        ast.var = self.st.use_this_var(&ast.var, context);
        self.fix_expr(&mut ast.sub, context)
    }

    /// `FixExpr`: substitutes each renamed identifier, all in one pass and unparenthesized
    fn fix_expr(&mut self, expr: &mut TLAExpr, context: &str) -> PcalResult<()> {
        let mut expr_vec: Vec<TLAExpr> = Vec::new();
        let mut string_vec: Vec<String> = Vec::new();
        for line in &expr.tokens {
            for tok in line {
                let tok = tok.borrow();
                if tok.ty != TokenType::Ident {
                    continue;
                }
                let use_me = self.st.use_this_var(&tok.string, context);
                if string_vec.contains(&tok.string) || use_me == tok.string {
                    continue;
                }
                string_vec.push(tok.string.clone());
                let mut exp = TLAExpr::new();
                exp.add_line();
                exp.add_token(TLAToken::new(use_me, 0, TokenType::Ident));
                exp.normalize();
                expr_vec.push(exp);
            }
        }
        if !expr_vec.is_empty() {
            expr.substitute_for_all_with(&expr_vec, &string_vec, false)?;
        }
        Ok(())
    }
}

/// `nameToNum`: the index of `nm` in `names`
fn name_to_num(nm: &str, names: &[String]) -> Option<usize> {
    names.iter().position(|n| n == nm)
}
