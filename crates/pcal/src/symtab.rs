//! The symbol table: every variable, label, procedure and process, and the renaming that keeps
//! their translated names apart (pcal.trans's `PcalSymTab`)

use std::fmt;

use crate::ast::{
    Algorithm, AstPrinter, Clause, LabelEither, LabelIf, LabeledStmt, Multiprocess, PVarDecl,
    Procedure, Process, Stmt, Uniprocess, VarDecl,
};
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::params::Params;
use crate::token::jlen;

/// What a symbol names (`PcalSymTab.GLOBAL` .. `PARAMETER`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymType {
    Global = 0,
    Label = 1,
    Procedure = 2,
    Process = 3,
    ProcessVar = 4,
    ProcedureVar = 5,
    Parameter = 6,
}

impl SymType {
    /// `PcalSymTab.vtypeName`
    pub fn vtype_name(self) -> &'static str {
        match self {
            SymType::Global => "Global variable",
            SymType::Label => "Label",
            SymType::Procedure => "Procedure",
            SymType::Process => "Process",
            SymType::ProcessVar => "Process variable",
            SymType::ProcedureVar => "Procedure variable",
            SymType::Parameter => "Parameter",
        }
    }

    /// Whether a symbol of this type is a variable (what `UseThisVar` renames)
    fn is_var(self) -> bool {
        matches!(
            self,
            SymType::Global | SymType::ProcessVar | SymType::ProcedureVar | SymType::Parameter
        )
    }
}

/// `PcalSymTab.num_vtypes`: `Disambiguate` runs over type numbers `0..=NUM_VTYPES`
const NUM_VTYPES: i32 = 7;

/// `PcalSymTab.SymTabEntry`
#[derive(Clone, Debug)]
pub struct SymTabEntry {
    pub ty: SymType,
    /// The name as written
    pub id: String,
    /// The procedure or process it is declared in, or empty
    pub context: String,
    /// `"procedure"`, `"process"` or empty
    pub c_type: String,
    pub line: i32,
    pub col: i32,
    /// The name the translation uses
    pub use_this: String,
}

impl SymTabEntry {
    fn new(ty: SymType, id: &str, context: &str, c_type: &str, line: i32, col: i32) -> Self {
        Self {
            ty,
            id: id.to_string(),
            context: context.to_string(),
            c_type: c_type.to_string(),
            line,
            col,
            use_this: id.to_string(),
        }
    }
}

/// `PcalSymTab.ProcedureEntry`. pcal.trans's entry shares the procedure's AST, so the port
/// re-syncs these fields after the AST is rewritten in place (`PcalFixIDs`)
#[derive(Clone, Debug)]
pub struct ProcedureEntry {
    pub name: String,
    pub params: Vec<PVarDecl>,
    pub decls: Vec<PVarDecl>,
    /// The procedure's first label, if its body is not empty
    pub i_pc: Option<String>,
    pub ast: Procedure,
}

impl ProcedureEntry {
    /// `new ProcedureEntry(p)`
    fn new(p: &Procedure) -> PcalResult<Self> {
        Ok(Self {
            name: p.name.clone(),
            params: p.params.clone(),
            decls: p.decls.clone(),
            i_pc: first_label(&p.body)?,
            ast: p.clone(),
        })
    }
}

/// `PcalSymTab.ProcessEntry`, kept in sync with the AST as `ProcedureEntry` is
#[derive(Clone, Debug)]
pub struct ProcessEntry {
    pub name: String,
    pub is_eq: bool,
    pub id: TLAExpr,
    pub decls: Vec<VarDecl>,
    pub i_pc: Option<String>,
    pub ast: Process,
}

impl ProcessEntry {
    /// `new ProcessEntry(p)`
    fn new(p: &Process) -> PcalResult<Self> {
        Ok(Self {
            name: p.name.clone(),
            is_eq: p.is_eq,
            id: p.id.clone(),
            decls: p.decls.clone(),
            i_pc: first_label(&p.body)?,
            ast: p.clone(),
        })
    }
}

/// The label of a body's first labeled statement, as the entry constructors cast it
fn first_label(body: &[Stmt]) -> PcalResult<Option<String>> {
    match body.first() {
        None => Ok(None),
        Some(Stmt::LabeledStmt(ls)) => Ok(Some(ls.label.clone())),
        Some(_) => Err(PcalError::bug(
            "body does not start with a labeled statement",
        )),
    }
}

/// `PcalSymTab`
#[derive(Clone, Debug, Default)]
pub struct PcalSymTab {
    pub symtab: Vec<SymTabEntry>,
    pub procs: Vec<ProcedureEntry>,
    pub processes: Vec<ProcessEntry>,
    /// Comments listing the renamed symbols, which head the translation
    pub disambiguate_report: Vec<String>,
    pub error_report: String,
    /// Where the first redefinition in `error_report` is
    pub error_at: Option<(i32, i32)>,
    /// The initial `pc` of a uniprocess algorithm
    pub i_pc: Option<String>,
}

impl PcalSymTab {
    /// `new PcalSymTab(ast)`: fails with the accumulated redefinition errors
    /// (`PcalSymTabException(errorReport)`)
    pub fn new(ast: &Algorithm) -> PcalResult<Self> {
        let mut st = Self::default();
        st.insert_sym(SymType::Global, "pc", "", "", 0, 0);
        st.extract_sym(ast)?;
        if !st.error_report.is_empty() {
            let message = st.error_report.clone();
            return Err(match st.error_at {
                Some((line, col)) => PcalError::at(ErrorKind::SymbolTable, message, line, col),
                None => PcalError::new(ErrorKind::SymbolTable, message),
            });
        }
        Ok(st)
    }

    /// Adds a redefinition to the error report pcal.trans prints
    fn redefined(&mut self, what: String, line: i32, col: i32) {
        self.error_report
            .push_str(&format!("\n{what} redefined at line {line}, column {col}"));
        self.error_at.get_or_insert((line, col));
    }

    /// `InsertSym`: adds a symbol unless it clashes with one already there. A variable
    /// clashes with a global of the same name or any symbol of its name in its context
    pub fn insert_sym(
        &mut self,
        ty: SymType,
        id: &str,
        context: &str,
        c_type: &str,
        line: i32,
        col: i32,
    ) -> bool {
        if matches!(
            ty,
            SymType::ProcedureVar | SymType::ProcessVar | SymType::Parameter
        ) {
            if self.find_sym_typed(SymType::Global, id, "") < self.symtab.len() {
                return false;
            }
            if self.find_sym(id, context) < self.symtab.len() {
                return false;
            }
        } else if self.find_sym_typed(ty, id, context) < self.symtab.len() {
            return false;
        }
        self.symtab
            .push(SymTabEntry::new(ty, id, context, c_type, line, col));
        true
    }

    /// `InsertProc`
    fn insert_proc(&mut self, proc: &Procedure) -> PcalResult<bool> {
        if self.find_proc(&proc.name) < self.procs.len() {
            return Ok(false);
        }
        self.procs.push(ProcedureEntry::new(proc)?);
        Ok(true)
    }

    /// `InsertProcess`
    fn insert_process(&mut self, p: &Process) -> PcalResult<bool> {
        if self.find_process(&p.name) < self.processes.len() {
            return Ok(false);
        }
        self.processes.push(ProcessEntry::new(p)?);
        Ok(true)
    }

    /// `FindSym(type, id, context)`: the index of the symbol, or `symtab.len()` if none
    pub fn find_sym_typed(&self, ty: SymType, id: &str, context: &str) -> usize {
        self.symtab
            .iter()
            .position(|se| se.id == id && se.context == context && se.ty == ty)
            .unwrap_or(self.symtab.len())
    }

    /// `FindSym(id, context)`: the index of the first symbol of any type with this name in
    /// this context, or `symtab.len()` if none
    pub fn find_sym(&self, id: &str, context: &str) -> usize {
        self.symtab
            .iter()
            .position(|se| se.id == id && se.context == context)
            .unwrap_or(self.symtab.len())
    }

    /// `FindProc`: the index of procedure `name` in `procs`, or `procs.len()` if none
    pub fn find_proc(&self, name: &str) -> usize {
        self.procs
            .iter()
            .position(|pe| pe.name == name)
            .unwrap_or(self.procs.len())
    }

    /// `FindProcess`: the index of process `name` in `processes`, or `processes.len()` if none
    pub fn find_process(&self, name: &str) -> usize {
        self.processes
            .iter()
            .position(|pe| pe.name == name)
            .unwrap_or(self.processes.len())
    }

    /// `UseThis(type, id, context)`: the name the translation uses for a symbol
    pub fn use_this(&self, ty: SymType, id: &str, context: &str) -> String {
        let i = self.find_sym_typed(ty, id, context);
        match self.symtab.get(i) {
            None => id.to_string(),
            Some(se) => se.use_this.clone(),
        }
    }

    /// `UseThisVar`: the name the translation uses for `id` if the first symbol named `id`
    /// in `context` is a variable; otherwise `id`. Globals are found only in context `""`
    pub fn use_this_var(&self, id: &str, context: &str) -> String {
        let i = self.find_sym(id, context);
        match self.symtab.get(i) {
            Some(se) if se.ty.is_var() => se.use_this.clone(),
            // pcal.trans then looks `id` up in context "" but tests the first entry's type
            // again, so it always returns `id` here
            _ => id.to_string(),
        }
    }

    /// `Ambiguous`: whether two or more symbols translate to `id`
    fn ambiguous(&self, id: &str) -> bool {
        self.symtab
            .iter()
            .filter(|se| se.use_this == id)
            .nth(1)
            .is_some()
    }

    /// `Disambiguate`: renames symbols whose translated names would clash, type by type in
    /// table order, by appending `_`, then the characters of the context, then the type
    /// number; reports each rename in `disambiguate_report`
    pub fn disambiguate(&mut self) {
        for vtype in 0..=NUM_VTYPES {
            for i in 0..self.symtab.len() {
                if self.symtab[i].ty as i32 != vtype {
                    continue;
                }
                // `PcalSymTab.typePrefix` is empty for every type
                let mut use_this = self.symtab[i].id.clone();
                self.symtab[i].use_this.clone_from(&use_this);
                let context: Vec<u16> = self.symtab[i].context.encode_utf16().collect();
                let mut suffix_length: i32 = 0;
                while vtype > 0 && self.ambiguous(&use_this) {
                    suffix_length += 1;
                    if suffix_length == 1 {
                        use_this.push('_');
                    } else if suffix_length > jlen(&self.symtab[i].context) + 1 {
                        use_this.push_str(&vtype.to_string());
                    } else {
                        let unit = context[(suffix_length - 2) as usize];
                        use_this.push_str(&String::from_utf16_lossy(&[unit]));
                    }
                    self.symtab[i].use_this.clone_from(&use_this);
                }
                let se = &self.symtab[i];
                if se.id != se.use_this {
                    let of = if se.context.is_empty() {
                        String::new()
                    } else {
                        format!(" of {} {}", se.c_type, se.context)
                    };
                    let report = format!(
                        "\\* {} {}{of} at line {} col {} changed to {}",
                        se.ty.vtype_name(),
                        se.id,
                        se.line,
                        se.col,
                        se.use_this
                    );
                    self.disambiguate_report.push(report);
                }
            }
        }
    }

    /// `CheckForDefaultInitValue`: fails if the algorithm itself uses the name
    /// `defaultInitValue`
    pub fn check_for_default_init_value(&self) -> PcalResult<()> {
        let mut errors = String::new();
        for se in &self.symtab {
            if se.id == "defaultInitValue" {
                if errors.is_empty() {
                    errors.push_str("Cannot use `defaultInitValue' as ");
                } else {
                    errors.push_str(" or ");
                }
                errors.push_str(se.ty.vtype_name());
                errors.push_str(" name");
            }
        }
        if errors.is_empty() {
            Ok(())
        } else {
            Err(PcalError::new(ErrorKind::SymbolTable, errors))
        }
    }

    fn extract_sym(&mut self, ast: &Algorithm) -> PcalResult<()> {
        match ast {
            Algorithm::Uniprocess(u) => self.extract_uniprocess(u),
            Algorithm::Multiprocess(m) => self.extract_multiprocess(m),
        }
    }

    fn extract_stmt(&mut self, ast: &Stmt, context: &str, c_type: &str) -> PcalResult<()> {
        match ast {
            Stmt::While(w) => {
                for s in &w.unlab_do {
                    self.extract_stmt(s, context, c_type)?;
                }
                for s in &w.lab_do {
                    self.extract_labeled_stmt(as_labeled(s)?, context, c_type)?;
                }
            }
            Stmt::If(s) => {
                for s in s.then.iter().chain(&s.else_) {
                    self.extract_stmt(s, context, c_type)?;
                }
            }
            Stmt::With(s) => {
                for s in &s.do_ {
                    self.extract_stmt(s, context, c_type)?;
                }
            }
            Stmt::LabelIf(s) => self.extract_label_if(s, context, c_type)?,
            Stmt::Either(s) => {
                for or_clause in &s.ors {
                    for s in or_clause {
                        self.extract_stmt(s, context, c_type)?;
                    }
                }
            }
            Stmt::LabelEither(s) => self.extract_label_either(s, context, c_type)?,
            Stmt::Assign(_)
            | Stmt::When(_)
            | Stmt::PrintS(_)
            | Stmt::Assert(_)
            | Stmt::Skip(_)
            | Stmt::Call(_)
            | Stmt::Return(_)
            | Stmt::CallReturn(_)
            | Stmt::CallGoto(_)
            | Stmt::Goto(_) => {}
            Stmt::LabeledStmt(_) | Stmt::MacroCall(_) => {
                let shown = AstPrinter::print_node(&Params::default(), ast);
                return Err(PcalError::bug(format!("Unexpected AST type {shown}")));
            }
        }
        Ok(())
    }

    fn extract_uniprocess(&mut self, ast: &Uniprocess) -> PcalResult<()> {
        if !ast.prcds.is_empty() {
            self.insert_sym(SymType::Global, "stack", "", "", 0, 0);
        }
        for decl in &ast.decls {
            self.extract_var_decl(decl, "");
        }
        for prcd in &ast.prcds {
            self.extract_procedure(prcd, "")?;
        }
        if let Some(first) = ast.body.first() {
            self.i_pc = Some(as_labeled(first)?.label.clone());
        }
        for s in &ast.body {
            self.extract_labeled_stmt(as_labeled(s)?, "", "")?;
        }
        Ok(())
    }

    fn extract_multiprocess(&mut self, ast: &Multiprocess) -> PcalResult<()> {
        if !ast.prcds.is_empty() {
            self.insert_sym(SymType::Global, "stack", "", "", 0, 0);
        }
        for decl in &ast.decls {
            self.extract_var_decl(decl, "");
        }
        for prcd in &ast.prcds {
            self.extract_procedure(prcd, "")?;
        }
        for proc in &ast.procs {
            self.extract_process(proc, "")?;
        }
        Ok(())
    }

    fn extract_procedure(&mut self, ast: &Procedure, context: &str) -> PcalResult<()> {
        if !self.insert_proc(ast)? {
            self.redefined(
                format!("Procedure {}", ast.name),
                ast.meta.line,
                ast.meta.col,
            );
        }
        self.insert_sym(
            SymType::Procedure,
            &ast.name,
            context,
            "procedure",
            ast.meta.line,
            ast.meta.col,
        );
        for decl in &ast.decls {
            self.extract_pvar_decl(decl, &ast.name, SymType::ProcedureVar);
        }
        for param in &ast.params {
            self.extract_pvar_decl(param, &ast.name, SymType::Parameter);
        }
        for s in &ast.body {
            self.extract_labeled_stmt(as_labeled(s)?, &ast.name, "procedure")?;
        }
        Ok(())
    }

    fn extract_process(&mut self, ast: &Process, context: &str) -> PcalResult<()> {
        if !self.insert_process(ast)? {
            self.redefined(format!("Process {}", ast.name), ast.meta.line, ast.meta.col);
        }
        self.insert_sym(
            SymType::Process,
            &ast.name,
            context,
            "process",
            ast.meta.line,
            ast.meta.col,
        );
        for decl in &ast.decls {
            self.extract_var_decl(decl, &ast.name);
        }
        for s in &ast.body {
            self.extract_labeled_stmt(as_labeled(s)?, &ast.name, "process")?;
        }
        Ok(())
    }

    /// `ExtractVarDecl`: a global, or a process variable when `context` names the process
    fn extract_var_decl(&mut self, ast: &VarDecl, context: &str) {
        let vtype = if context.is_empty() {
            SymType::Global
        } else {
            SymType::ProcessVar
        };
        if !self.insert_sym(
            vtype,
            &ast.var,
            context,
            "process",
            ast.meta.line,
            ast.meta.col,
        ) {
            self.redefined(
                format!("{} {}", vtype.vtype_name(), ast.var),
                ast.meta.line,
                ast.meta.col,
            );
        }
    }

    /// `ExtractPVarDecl` (a procedure variable) and `ExtractParamDecl` (a parameter)
    fn extract_pvar_decl(&mut self, ast: &PVarDecl, context: &str, ty: SymType) {
        if !self.insert_sym(
            ty,
            &ast.var,
            context,
            "procedure",
            ast.meta.line,
            ast.meta.col,
        ) {
            let what = if ty == SymType::Parameter {
                "Parameter"
            } else {
                "Procedure variable"
            };
            self.redefined(format!("{what} {}", ast.var), ast.meta.line, ast.meta.col);
        }
    }

    fn extract_labeled_stmt(
        &mut self,
        ast: &LabeledStmt,
        context: &str,
        c_type: &str,
    ) -> PcalResult<()> {
        if !self.insert_sym(
            SymType::Label,
            &ast.label,
            context,
            c_type,
            ast.meta.line,
            ast.meta.col,
        ) {
            self.redefined(format!("Label {}", ast.label), ast.meta.line, ast.meta.col);
        }
        for s in &ast.stmts {
            self.extract_stmt(s, context, c_type)?;
        }
        Ok(())
    }

    fn extract_label_if(&mut self, ast: &LabelIf, context: &str, c_type: &str) -> PcalResult<()> {
        for s in &ast.unlab_then {
            self.extract_stmt(s, context, c_type)?;
        }
        for s in &ast.lab_then {
            self.extract_labeled_stmt(as_labeled(s)?, context, c_type)?;
        }
        for s in &ast.unlab_else {
            self.extract_stmt(s, context, c_type)?;
        }
        for s in &ast.lab_else {
            self.extract_labeled_stmt(as_labeled(s)?, context, c_type)?;
        }
        Ok(())
    }

    fn extract_label_either(
        &mut self,
        ast: &LabelEither,
        context: &str,
        c_type: &str,
    ) -> PcalResult<()> {
        for Clause {
            unlab_or, lab_or, ..
        } in &ast.clauses
        {
            for s in unlab_or {
                self.extract_stmt(s, context, c_type)?;
            }
            for s in lab_or {
                self.extract_labeled_stmt(as_labeled(s)?, context, c_type)?;
            }
        }
        Ok(())
    }
}

/// pcal.trans's cast of a sequence element to `AST.LabeledStmt`
pub(crate) fn as_labeled(s: &Stmt) -> PcalResult<&LabeledStmt> {
    match s {
        Stmt::LabeledStmt(ls) => Ok(ls),
        _ => Err(PcalError::bug("expected a labeled statement")),
    }
}

/// pcal.trans's cast of a sequence element to `AST.LabeledStmt`, for mutation
pub(crate) fn as_labeled_mut(s: &mut Stmt) -> PcalResult<&mut LabeledStmt> {
    match s {
        Stmt::LabeledStmt(ls) => Ok(ls),
        _ => Err(PcalError::bug("expected a labeled statement")),
    }
}

impl fmt::Display for PcalSymTab {
    /// `PcalSymTab.toString`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("[")?;
        for (i, se) in self.symtab.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(
                f,
                "{} {}:{} line {} col {} ({})",
                se.ty.vtype_name(),
                se.context,
                se.id,
                se.line,
                se.col,
                se.use_this
            )?;
        }
        f.write_str("]")
    }
}
