//! Parses an algorithm into its AST, adding labels, expanding macros and checking the label
//! rules (pcal.trans's `ParseAlgorithm`)
//!
//! pcal.trans keeps the parser's state in `ParseAlgorithm`'s statics; the port keeps it in a
//! private `Parser` made fresh for each translation. Java's `RuntimeException`s that
//! `getAlgorithm` turns into "Unknown error at or before" (a null origin, an empty vector
//! indexed) are `PErr::Runtime` here, so they surface with the same message at the same place

use std::collections::HashSet;

use crate::ast::{
    Algorithm, Assert, Assign, Call, CallGoto, CallReturn, Clause, Either, Goto, If, LabelEither,
    LabelIf, LabeledStmt, Lhs, Macro, MacroCall, Meta, Multiprocess, PVarDecl, PrintS,
    ProcFairness, Procedure, Process, Return, SingleAssign, Skip, Stmt, Uniprocess, VarDecl, When,
    While, With,
};
use crate::char_reader::PcalCharReader;
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::params::{FairnessOption, Params, ParseFlags};
use crate::token::{IntPair, PCalLocation, Region, TokenType, jlen};
use crate::tokenize::Tokenizer;

/// What parsing an algorithm gives
#[derive(Debug)]
pub struct ParseOutput {
    pub ast: Algorithm,
    pub flags: ParseFlags,
    /// Lines pcal.trans prints with `PcalDebug.reportInfo` or `reportWarning` while parsing,
    /// such as the labels `-reportLabels` added, in order and as printed (a warning keeps its
    /// `Warning: ` prefix)
    pub messages: Vec<String>,
}

/// `ParseAlgorithm.getAlgorithm`: parses the algorithm the reader starts in, just after
/// `--algorithm` or `--fair`
pub fn get_algorithm(
    reader: PcalCharReader,
    fair_algorithm: bool,
    params: &mut Params,
) -> PcalResult<ParseOutput> {
    let mut parser = Parser::new(reader, params);
    let ast = match parser.get_algorithm(fair_algorithm) {
        Ok(ast) => ast,
        Err(PErr::Pcal(e)) => return Err(e),
        // Java catches every `RuntimeException` here
        Err(PErr::Runtime) => return Err(parser.error_at_last_token("Unknown error at or before")),
    };
    Ok(ParseOutput {
        ast,
        flags: parser.flags,
        messages: parser.messages,
    })
}

/// A parse failure: a `ParseAlgorithmException` (or a bug report), or one of the Java runtime
/// exceptions `getAlgorithm` catches as an unknown error
#[derive(Debug)]
enum PErr {
    Pcal(PcalError),
    Runtime,
}

impl From<PcalError> for PErr {
    fn from(e: PcalError) -> Self {
        PErr::Pcal(e)
    }
}

type PResult<T> = Result<T, PErr>;

/// pcal.trans rewraps tokenizer and `TLAExpr` exceptions as `ParseAlgorithmException`s with
/// the same message; bug reports are `Error`s and pass through untouched
fn rewrap(e: PcalError) -> PErr {
    if e.kind == ErrorKind::Bug {
        PErr::Pcal(e)
    } else {
        PErr::Pcal(e.with_kind(ErrorKind::Parse))
    }
}

/// `new ParseAlgorithmException(msg)`: no position
fn plain(msg: impl Into<String>) -> PErr {
    PErr::Pcal(PcalError::new(ErrorKind::Parse, msg))
}

/// A message-only `ParseAlgorithmException` whose text names the node's position
fn naming(msg: impl Into<String>, meta: &Meta) -> PErr {
    PErr::Pcal(PcalError::at(ErrorKind::Parse, msg, meta.line, meta.col))
}

/// `new ParseAlgorithmException(msg, ast)`, which `PcalDebug.reportError` prints with
/// `\n    at <ast.location()>` unless the node has no line
fn positioned(msg: &str, meta: &Meta) -> PErr {
    if meta.line == 0 {
        plain(msg)
    } else {
        PErr::Pcal(PcalError::at(
            ErrorKind::Parse,
            format!("{msg}\n    at {}", meta.location()),
            meta.line,
            meta.col,
        ))
    }
}

/// A `null` Java dereferences: a `NullPointerException` in Java
fn non_null<T>(v: Option<T>) -> PResult<T> {
    v.ok_or(PErr::Runtime)
}

fn origin_begin(meta: &Meta) -> PResult<PCalLocation> {
    Ok(non_null(meta.origin)?.begin)
}

fn origin_end(meta: &Meta) -> PResult<PCalLocation> {
    Ok(non_null(meta.origin)?.end)
}

fn expr_end(e: &TLAExpr) -> PResult<PCalLocation> {
    Ok(non_null(e.origin)?.end)
}

/// The class name Java's `getClass().toString()` prints for a statement
fn java_class(stmt: &Stmt) -> &'static str {
    match stmt {
        Stmt::LabeledStmt(_) => "class pcal.AST$LabeledStmt",
        Stmt::While(_) => "class pcal.AST$While",
        Stmt::Assign(_) => "class pcal.AST$Assign",
        Stmt::If(_) => "class pcal.AST$If",
        Stmt::Either(_) => "class pcal.AST$Either",
        Stmt::With(_) => "class pcal.AST$With",
        Stmt::When(_) => "class pcal.AST$When",
        Stmt::PrintS(_) => "class pcal.AST$PrintS",
        Stmt::Assert(_) => "class pcal.AST$Assert",
        Stmt::Skip(_) => "class pcal.AST$Skip",
        Stmt::LabelIf(_) => "class pcal.AST$LabelIf",
        Stmt::LabelEither(_) => "class pcal.AST$LabelEither",
        Stmt::Call(_) => "class pcal.AST$Call",
        Stmt::Return(_) => "class pcal.AST$Return",
        Stmt::CallReturn(_) => "class pcal.AST$CallReturn",
        Stmt::CallGoto(_) => "class pcal.AST$CallGoto",
        Stmt::Goto(_) => "class pcal.AST$Goto",
        Stmt::MacroCall(_) => "class pcal.AST$MacroCall",
    }
}

/// `PcalParams.FairnessOption` as the string pcal.trans keeps it in
fn fairness_name(f: FairnessOption) -> &'static str {
    match f {
        FairnessOption::None => "",
        FairnessOption::Wf => "wf",
        FairnessOption::Sf => "sf",
        FairnessOption::WfNext => "wfNext",
        FairnessOption::Nof => "nof",
    }
}

/// A node's position fields as the parser sets them: line and column only
fn meta_at(line: i32, col: i32) -> Meta {
    Meta {
        line,
        col,
        ..Meta::default()
    }
}

/// How many token slots `ParseAlgorithm.LAT` has
const LAT_LEN: usize = 10;

/// `ParseAlgorithm`'s statics for one translation
struct Parser<'a> {
    reader: PcalCharReader,
    tokenizer: Tokenizer,
    params: &'a mut Params,
    flags: ParseFlags,
    messages: Vec<String>,
    /// `currentProcedure`; Java leaves it stale after the procedures are labeled
    current_procedure: Option<String>,
    plus_labels: Vec<String>,
    minus_labels: Vec<String>,
    procedures_called: Vec<String>,
    goto_used: bool,
    goto_done_used: bool,
    has_label: bool,
    all_labels: HashSet<String>,
    next_label_num: i32,
    added_labels: Vec<String>,
    added_labels_locs: Vec<String>,
    /// The line and column of each added label's statement, for the error's span
    added_labels_pos: Vec<(i32, i32)>,
    /// `procedures`, which is also the algorithm's `prcds`
    procedures: Vec<Procedure>,
    p_syntax: bool,
    c_syntax: bool,
    in_get_macro: bool,
    /// `getLabelLocation`, which Java never clears, so a statement with no label reads the
    /// last label's location
    get_label_location: Option<PCalLocation>,
    /// The lookahead tokens (`LAT`) and their 0-based positions, which keep stale values past
    /// `lat_size` as Java's arrays do
    lat: [String; LAT_LEN],
    lat_size: usize,
    cur_tok_col: [i32; LAT_LEN],
    cur_tok_line: [i32; LAT_LEN],
    /// The 1-based position and text of the last token taken
    last_tok_col: i32,
    last_tok_line: i32,
    last_tok_string: String,
}

impl<'a> Parser<'a> {
    /// `ParseAlgorithm.Init`
    fn new(reader: PcalCharReader, params: &'a mut Params) -> Self {
        let pre_1_5 = params.input_version_number < Params::version_to_number("1.5");
        Self {
            reader,
            tokenizer: Tokenizer::new(),
            params,
            flags: ParseFlags {
                omit_pc: !pre_1_5,
                omit_stuttering_when_done: !pre_1_5,
                has_default_initialization: false,
            },
            messages: Vec::new(),
            current_procedure: None,
            plus_labels: Vec::new(),
            minus_labels: Vec::new(),
            procedures_called: Vec::new(),
            goto_used: false,
            goto_done_used: false,
            has_label: false,
            all_labels: HashSet::new(),
            next_label_num: 1,
            added_labels: Vec::new(),
            added_labels_locs: Vec::new(),
            added_labels_pos: Vec::new(),
            procedures: Vec::new(),
            p_syntax: false,
            c_syntax: false,
            in_get_macro: false,
            get_label_location: None,
            lat: Default::default(),
            lat_size: 0,
            cur_tok_col: [0; LAT_LEN],
            cur_tok_line: [0; LAT_LEN],
            last_tok_col: 0,
            last_tok_line: 0,
            last_tok_string: String::new(),
        }
    }

    fn get_algorithm(&mut self, fair_algorithm: bool) -> PResult<Algorithm> {
        // `map.algLine`/`algColumn` is where trans starts the reader
        let alg_begin = PCalLocation::new(
            self.reader.line_number() as i32,
            self.reader.column_number() as i32,
        );
        if fair_algorithm {
            let next_token = self.get_alg_token()?;
            if next_token != "algorithm" {
                return self.parsing_error("`--fair' not followed by `algorithm'");
            }
            self.params.fair_algorithm = true;
        }
        let name = self.get_alg_token()?;
        if self.peek_at_alg_token(1)? == "{" {
            self.c_syntax = true;
            self.must_gobble_this("{")?;
        } else {
            self.p_syntax = true;
        }
        let mut vdecls = Vec::new();
        if self.peek_at_alg_token(1)? == "variable" || self.peek_at_alg_token(1)? == "variables" {
            vdecls = self.get_var_decls()?;
        }
        let mut defs = TLAExpr::new();
        if self.peek_at_alg_token(1)? == "define" {
            self.must_gobble_this("define")?;
            if self.c_syntax {
                self.gobble_this("{")?;
            }
            defs = self.get_define_expr()?;
            if self.p_syntax {
                self.gobble_this("end")?;
                self.gobble_this("define")?;
            } else {
                self.gobble_this("}")?;
            }
            self.gobble_this(";")?;
        }
        let mut macros: Vec<Macro> = Vec::new();
        while self.peek_at_alg_token(1)? == "macro" {
            let m = self.get_macro(&macros)?;
            macros.push(m);
        }
        while self.peek_at_alg_token(1)? == "procedure" {
            let p = self.get_procedure()?;
            self.procedures.push(p);
            self.flags.omit_pc = false;
        }
        let is_multiprocess = (self.peek_at_alg_token(1)? == "fair"
            && (self.peek_at_alg_token(2)? == "process"
                || (self.peek_at_alg_token(2)? == "+" && self.peek_at_alg_token(3)? == "process")))
            || self.peek_at_alg_token(1)? == "process";
        if is_multiprocess {
            self.get_multiprocess(alg_begin, name, vdecls, defs, macros)
        } else {
            self.get_uniprocess(alg_begin, name, vdecls, defs, macros, fair_algorithm)
        }
    }

    fn get_multiprocess(
        &mut self,
        alg_begin: PCalLocation,
        name: String,
        decls: Vec<VarDecl>,
        defs: TLAExpr,
        macros: Vec<Macro>,
    ) -> PResult<Algorithm> {
        let mut procs: Vec<Process> = Vec::new();
        while self.peek_at_alg_token(1)? == "fair" || self.peek_at_alg_token(1)? == "process" {
            let mut fairness = ProcFairness::Unfair;
            if self.peek_at_alg_token(1)? == "fair" {
                self.must_gobble_this("fair")?;
                if self.peek_at_alg_token(1)? == "+" {
                    self.must_gobble_this("+")?;
                    fairness = ProcFairness::Sf;
                } else {
                    fairness = ProcFairness::Wf;
                }
            } else if self.params.fairness_option == FairnessOption::Wf {
                fairness = ProcFairness::Wf;
            } else if self.params.fairness_option == FairnessOption::Sf {
                fairness = ProcFairness::Sf;
            }
            let mut proc = self.get_process()?;
            proc.fairness = fairness;
            procs.push(proc);
        }
        if self.p_syntax {
            self.gobble_this("end")?;
            self.gobble_this("algorithm")?;
        } else {
            self.gobble_this("}")?;
        }
        check_for_duplicate_macros(&macros)?;
        let mut omit_stuttering_when_done_value = false;
        for proc in &mut procs {
            expand_macros_in_stmt_seq(&mut proc.body, &macros)?;
            self.add_labels_to_stmt_seq(&mut proc.body)?;
            proc.body = self.make_labeled_stmt_seq(std::mem::take(&mut proc.body))?;
            self.flags.omit_stuttering_when_done = true;
            self.check_body(&proc.body);
            omit_stuttering_when_done_value =
                omit_stuttering_when_done_value || self.flags.omit_stuttering_when_done;
        }
        self.flags.omit_stuttering_when_done = omit_stuttering_when_done_value;
        self.label_procedures(&macros)?;
        if !self.added_labels.is_empty() {
            if !self.params.label_flag {
                return Err(self.added_messages_error());
            }
            self.report_added_labels();
        }
        if self.goto_done_used {
            self.flags.omit_pc = false;
            self.flags.omit_stuttering_when_done = false;
        }
        if self.goto_used {
            self.flags.omit_pc = false;
        }
        let origin = Region::new(alg_begin, self.last_location_end());
        Ok(Algorithm::Multiprocess(Multiprocess {
            meta: Meta {
                origin: Some(origin),
                ..Meta::default()
            },
            name,
            decls,
            defs,
            macros,
            prcds: std::mem::take(&mut self.procedures),
            procs,
        }))
    }

    fn get_uniprocess(
        &mut self,
        alg_begin: PCalLocation,
        name: String,
        decls: Vec<VarDecl>,
        defs: TLAExpr,
        macros: Vec<Macro>,
        fair_algorithm: bool,
    ) -> PResult<Algorithm> {
        if self.params.input_version_number == Params::version_to_number("1.5")
            && self.peek_at_alg_token(1)? == "fair"
        {
            self.gobble_this("fair")?;
            if self.peek_at_alg_token(1)? == "+" {
                self.gobble_this("+")?;
            }
            self.params.fairness_option = FairnessOption::Wf;
        }
        if fair_algorithm {
            let f = self.params.fairness_option;
            if !matches!(
                f,
                FairnessOption::None | FairnessOption::Wf | FairnessOption::WfNext
            ) {
                self.messages.push(format!(
                    "Warning: Option `{}' specified for --fair algorithm.",
                    fairness_name(f)
                ));
            }
            self.params.fairness_option = FairnessOption::Wf;
        }
        self.gobble_begin_or_left_brace()?;
        let mut body = self.get_stmt_seq()?;
        self.sync_last_procedure_labels();
        check_for_duplicate_macros(&macros)?;
        expand_macros_in_stmt_seq(&mut body, &macros)?;
        self.label_procedures(&macros)?;
        if self.c_syntax {
            self.gobble_this("}")?;
            self.gobble_this("}")?;
        } else {
            self.gobble_this("end")?;
            self.gobble_this("algorithm")?;
        }
        self.add_labels_to_stmt_seq(&mut body)?;
        let body = self.make_labeled_stmt_seq(body)?;
        if !self.added_labels.is_empty() {
            if self.has_label && !self.params.label_flag {
                return Err(self.added_messages_error());
            }
            self.report_added_labels();
        }
        if self.goto_used {
            self.flags.omit_pc = false;
        }
        if self.goto_done_used {
            self.flags.omit_pc = false;
            self.flags.omit_stuttering_when_done = false;
        } else {
            self.check_body(&body);
        }
        let origin = Region::new(alg_begin, self.last_location_end());
        Ok(Algorithm::Uniprocess(Uniprocess {
            meta: Meta {
                origin: Some(origin),
                ..Meta::default()
            },
            name,
            decls,
            defs,
            macros,
            prcds: std::mem::take(&mut self.procedures),
            body,
        }))
    }

    /// Expands macros in, labels, and groups into labeled statements each procedure's body,
    /// leaving `current_procedure` at the last procedure as Java does
    fn label_procedures(&mut self, macros: &[Macro]) -> PResult<()> {
        for i in 0..self.procedures.len() {
            self.current_procedure = Some(self.procedures[i].name.clone());
            // the label pass reads every procedure's parameters, never a body
            let mut body = std::mem::take(&mut self.procedures[i].body);
            expand_macros_in_stmt_seq(&mut body, macros)?;
            self.add_labels_to_stmt_seq(&mut body)?;
            self.procedures[i].body = self.make_labeled_stmt_seq(body)?;
        }
        Ok(())
    }

    /// In Java the last procedure's `plusLabels`, `minusLabels` and `proceduresCalled` are
    /// the statics themselves, so the `+`/`-` labels and calls of a uniprocess body after the
    /// procedures land in the last procedure
    fn sync_last_procedure_labels(&mut self) {
        if let Some(last) = self.procedures.last_mut() {
            last.plus_labels = self.plus_labels.clone();
            last.minus_labels = self.minus_labels.clone();
            last.procedures_called = self.procedures_called.clone();
        }
    }

    /// The `-reportLabels` listing, or just "Labels added."
    fn report_added_labels(&mut self) {
        if self.params.report_labels_flag {
            self.report_labels();
        } else {
            self.messages.push("Labels added.".to_string());
        }
    }

    /// `ParseAlgorithm.checkBody`: whether the body is a single `while TRUE` loop that lets
    /// the translation omit `pc` and the stuttering-when-done disjunct
    fn check_body(&mut self, body: &[Stmt]) {
        if body.is_empty() {
            return;
        }
        let Stmt::LabeledStmt(lbl_stmt) = &body[0] else {
            self.clear_omit_flags();
            return;
        };
        if body.len() > 1 {
            self.clear_omit_flags();
            return;
        }
        if lbl_stmt.stmts.is_empty() {
            return;
        }
        let Stmt::While(while_stmt) = &lbl_stmt.stmts[0] else {
            self.clear_omit_flags();
            return;
        };
        if lbl_stmt.stmts.len() > 1 {
            self.clear_omit_flags();
            return;
        }
        let tokens = &while_stmt.test.tokens;
        if tokens.len() != 1 || tokens[0].len() != 1 || tokens[0][0].borrow().string != "TRUE" {
            self.clear_omit_flags();
            return;
        }
        if !while_stmt.lab_do.is_empty() {
            self.flags.omit_pc = false;
        }
        for obj in &while_stmt.unlab_do {
            if matches!(
                obj,
                Stmt::LabelIf(_) | Stmt::LabelEither(_) | Stmt::LabeledStmt(_)
            ) {
                self.flags.omit_pc = false;
                return;
            }
        }
    }

    fn clear_omit_flags(&mut self) {
        self.flags.omit_pc = false;
        self.flags.omit_stuttering_when_done = false;
    }

    /// `ParseAlgorithm.AddedMessagesError`
    fn added_messages_error(&self) -> PErr {
        let mut msg = if self.added_labels.len() > 1 {
            "Missing labels at the following locations:".to_string()
        } else {
            "Missing label at the following location:".to_string()
        };
        for loc in &self.added_labels_locs {
            msg.push_str("\n     ");
            msg.push_str(loc);
        }
        match self.added_labels_pos.first() {
            Some(&(line, col)) => PErr::Pcal(PcalError::at(ErrorKind::Parse, msg, line, col)),
            None => plain(msg),
        }
    }

    /// `ParseAlgorithm.ReportLabels`
    fn report_labels(&mut self) {
        if self.added_labels.len() > 1 {
            self.messages
                .push("The following labels were added:".to_string());
        } else {
            self.messages
                .push("The following label was added:".to_string());
        }
        for (lbl, loc) in self.added_labels.iter().zip(&self.added_labels_locs) {
            self.messages.push(format!("  {lbl} at {loc}"));
        }
    }

    /// `ParseAlgorithm.GetProcedure`
    fn get_procedure(&mut self) -> PResult<Procedure> {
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
    fn get_process(&mut self) -> PResult<Process> {
        let mut result = Process::default();
        self.gobble_this("process")?;
        let begin_loc = self.last_location_start();
        result.meta.col = self.last_tok_col;
        result.meta.line = self.last_tok_line;
        if self.c_syntax {
            self.gobble_this("(")?;
        }
        result.name = self.get_alg_token()?;
        result.is_eq = self.gobble_equal_or_if()?;
        result.id = self.get_expr()?;
        self.plus_labels = Vec::new();
        self.minus_labels = Vec::new();
        self.procedures_called = Vec::new();
        if self.c_syntax {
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
    fn get_var_decls(&mut self) -> PResult<Vec<VarDecl>> {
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

    /// `ParseAlgorithm.GetExpr`
    fn get_expr(&mut self) -> PResult<TLAExpr> {
        self.get_expr_internal(false)
    }

    /// `ParseAlgorithm.GetDefineExpr`
    fn get_define_expr(&mut self) -> PResult<TLAExpr> {
        self.get_expr_internal(true)
    }

    /// `ParseAlgorithm.getExprInternal`: the expression up to its delimiter, which becomes
    /// the next lookahead token
    fn get_expr_internal(&mut self, define_block: bool) -> PResult<TLAExpr> {
        if self.lat_size != 0 {
            return Err(PcalError::bug("ParseAlgorithm: GetExpr called after lookahead").into());
        }
        let mut result = if define_block {
            self.tokenizer.tokenize_define_block(&mut self.reader)
        } else {
            self.tokenizer.tokenize_expr(&mut self.reader)
        }
        .map_err(rewrap)?;
        self.lat[self.lat_size] = self.tokenizer.delimiter.clone();
        self.cur_tok_col[self.lat_size] = self.tokenizer.delimiter_col;
        self.cur_tok_line[self.lat_size] = self.tokenizer.delimiter_line;
        self.lat_size += 1;
        if !result.tokens.is_empty() {
            let first = result.tokens[0].first().ok_or(PErr::Runtime)?;
            let begin = non_null(first.borrow().source)?.begin;
            let last_line = &result.tokens[result.tokens.len() - 1];
            let Some(last) = last_line.last() else {
                return Err(PcalError::bug("Unexpected Event in ParseAlgorithm.GetExpr").into());
            };
            let end = non_null(last.borrow().source)?.end;
            result.origin = Some(Region::new(begin, end));
        } else {
            result.origin = None;
        }
        Ok(result)
    }

    /// `ParseAlgorithm.GetWhile`
    fn get_while(&mut self) -> PResult<While> {
        self.must_gobble_this("while")?;
        let begin_loc = self.last_location_start();
        let mut result = While {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..While::default()
        };
        if self.c_syntax {
            self.gobble_this("(")?;
        }
        result.test = self.get_expr()?;
        if self.c_syntax {
            self.gobble_this(")")?;
        }
        if result.test.tokens.is_empty() {
            return self.parsing_error("Empty while test at ");
        }
        if self.p_syntax {
            self.gobble_this("do")?;
            result.unlab_do = self.get_stmt_seq()?;
            self.gobble_this("end")?;
            self.gobble_this("while")?;
            self.gobble_this(";")?;
        } else {
            result.unlab_do = self.get_c_stmt()?;
        }
        let Some(last) = result.unlab_do.last() else {
            return self.parsing_error("Missing body of while statement at");
        };
        let end = origin_end(last.meta())?;
        result.lab_do = Vec::new();
        result.meta.origin = Some(Region::new(begin_loc, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetLabel`: the label at the reader followed by its `:` (and `+` or
    /// `-`), or "" if there is none
    fn get_label(&mut self) -> PResult<String> {
        let mut next_label = String::new();
        if self.is_label_next()? {
            next_label = self.get_alg_token()?;
            self.get_label_location = Some(PCalLocation::new(
                self.last_tok_line - 1,
                self.last_tok_col - 1,
            ));
            if self.in_get_macro {
                return self.parsing_error("A label may not appear in a macro.");
            }
            if next_label == "Done" {
                return self.parsing_error("Cannot use `Done' as a label.");
            }
            if next_label == "Error" {
                return self.parsing_error("Cannot use `Error' as a label.");
            }
            self.gobble_this(":")?;
            self.has_label = true;
            self.all_labels.insert(next_label.clone());
            if self.peek_at_alg_token(1)? == "+" {
                self.gobble_this("+")?;
                self.plus_labels.push(next_label.clone());
                self.flags.omit_pc = false;
            } else if self.peek_at_alg_token(1)? == "-" {
                self.gobble_this("-")?;
                self.minus_labels.push(next_label.clone());
                self.flags.omit_pc = false;
            }
        }
        Ok(next_label)
    }

    /// `ParseAlgorithm.GetStmtSeq`
    fn get_stmt_seq(&mut self) -> PResult<Vec<Stmt>> {
        let mut result = Vec::new();
        let mut tok = self.peek_at_alg_token(1)?;
        while !((self.p_syntax && matches!(tok.as_str(), "end" | "else" | "elsif" | "or"))
            || (self.c_syntax && tok == "}"))
        {
            let next_label = self.get_label()?;
            let label_loc = self.get_label_location;
            if self.c_syntax && self.peek_at_alg_token(1)? == "{" {
                let seq = self.get_c_stmt_seq(&next_label)?;
                result.extend(seq);
            } else {
                let mut stmt = self.get_stmt()?;
                let meta = stmt.meta_mut();
                meta.lbl = next_label;
                meta.lbl_location = label_loc;
                result.push(stmt);
            }
            tok = self.peek_at_alg_token(1)?;
        }
        if self.c_syntax && result.is_empty() {
            return self.parsing_error("Empty statement list");
        }
        Ok(result)
    }

    /// `ParseAlgorithm.GetStmt`
    fn get_stmt(&mut self) -> PResult<Stmt> {
        let next_tok = self.peek_at_alg_token(1)?;
        match next_tok.as_str() {
            "if" => return Ok(Stmt::LabelIf(self.get_if(0)?)),
            "either" => return Ok(Stmt::LabelEither(self.get_either()?)),
            "with" => return Ok(Stmt::With(self.get_with(0)?)),
            "when" => return Ok(Stmt::When(self.get_when(true)?)),
            "await" => return Ok(Stmt::When(self.get_when(false)?)),
            "print" => return Ok(Stmt::PrintS(self.get_print_s()?)),
            "assert" => return Ok(Stmt::Assert(self.get_assert()?)),
            "skip" => return Ok(Stmt::Skip(self.get_skip()?)),
            "call" => return self.get_call_or_call_return_or_call_goto(),
            "return" => return Ok(Stmt::Return(self.get_return()?)),
            "goto" => return Ok(Stmt::Goto(self.get_goto()?)),
            "while" => return Ok(Stmt::While(self.get_while()?)),
            _ => {}
        }
        if self.peek_past_alg_token(1)?.starts_with('(') {
            return Ok(Stmt::MacroCall(self.get_macro_call()?));
        }
        Ok(Stmt::Assign(self.get_assign()?))
    }

    /// `ParseAlgorithm.GetCStmtSeq`: a braced statement sequence, its first statement given
    /// the label `lbl` that preceded the brace
    fn get_c_stmt_seq(&mut self, lbl: &str) -> PResult<Vec<Stmt>> {
        let lbl_location = self.get_label_location;
        self.must_gobble_this("{")?;
        let mut sseq = self.get_stmt_seq()?;
        self.gobble_this("}")?;
        self.gobble_this(";")?;
        if !lbl.is_empty() {
            let first = non_null(sseq.first_mut())?.meta_mut();
            if !first.lbl.is_empty() {
                return Err(positioned("Duplicate labeling of statement", first));
            }
            first.lbl = lbl.to_string();
            first.lbl_location = lbl_location;
        }
        Ok(sseq)
    }

    /// `ParseAlgorithm.GetCStmt`: one statement or a braced sequence
    fn get_c_stmt(&mut self) -> PResult<Vec<Stmt>> {
        let label = self.get_label()?;
        let label_location = self.get_label_location;
        if self.peek_at_alg_token(1)? == "{" {
            return self.get_c_stmt_seq(&label);
        }
        let mut stmt = self.get_stmt()?;
        let meta = stmt.meta_mut();
        meta.lbl = label;
        meta.lbl_location = label_location;
        Ok(vec![stmt])
    }

    /// `ParseAlgorithm.IsLabelNext`: whether the next token is an identifier followed by `:`
    /// (not `:=`)
    fn is_label_next(&mut self) -> PResult<bool> {
        let tok = self.peek_at_alg_token(1)?;
        if matches!(
            tok.as_str(),
            "while"
                | "if"
                | "assert"
                | "print"
                | "else"
                | "elsif"
                | "either"
                | "or"
                | "end"
                | "with"
                | "when"
                | "await"
                | "skip"
                | "call"
                | "return"
                | "goto"
        ) {
            return Ok(false);
        }
        let rest: Vec<char> = self.reader.peek().chars().take(2).collect();
        let is_label = !rest.is_empty() && rest[0] == ':' && !(rest.len() > 1 && rest[1] == '=');
        Ok(is_label)
    }

    /// `ParseAlgorithm.GetIf`: an `if`, or at `depth` > 0 an `elsif` and what follows it
    fn get_if(&mut self, depth: i32) -> PResult<LabelIf> {
        if depth == 0 {
            self.must_gobble_this("if")?;
        } else {
            self.must_gobble_this("elsif")?;
        }
        let begin_loc = self.last_location_start();
        let mut result = LabelIf {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..LabelIf::default()
        };
        if self.c_syntax {
            self.gobble_this("(")?;
        }
        result.test = self.get_expr()?;
        if self.c_syntax {
            self.gobble_this(")")?;
        }
        if result.test.tokens.is_empty() {
            return self.parsing_error("Empty if test at ");
        }
        if self.p_syntax {
            self.gobble_this("then")?;
            result.unlab_then = self.get_stmt_seq()?;
        } else {
            result.unlab_then = self.get_c_stmt()?;
        }
        let next_tok = self.peek_at_alg_token(1)?;
        if self.p_syntax {
            if next_tok == "else" {
                self.must_gobble_this("else")?;
                result.unlab_else = self.get_stmt_seq()?;
            } else if next_tok == "elsif" {
                let inner_if = self.get_if(depth + 1)?;
                result.unlab_else = vec![Stmt::LabelIf(inner_if)];
            } else if next_tok == "end" {
                result.unlab_else = Vec::new();
            } else {
                return self.parsing_error("Expecting \"else\", \"elsif\", or \"end\"");
            }
            if depth == 0 {
                self.gobble_this("end")?;
                self.gobble_this("if")?;
                self.gobble_this(";")?;
            }
        } else if next_tok == "else" {
            self.must_gobble_this("else")?;
            result.unlab_else = self.get_c_stmt()?;
        } else {
            result.unlab_else = Vec::new();
        }
        result.lab_then = Vec::new();
        result.lab_else = Vec::new();
        // an empty `then` with an empty `else` is an index out of bounds in Java
        let last_stmt = if let Some(last) = result.unlab_else.last() {
            last
        } else {
            non_null(result.unlab_then.last())?
        };
        let end = origin_end(last_stmt.meta())?;
        result.meta.origin = Some(Region::new(begin_loc, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetEither`
    fn get_either(&mut self) -> PResult<LabelEither> {
        self.must_gobble_this("either")?;
        let begin_loc = self.last_location_start();
        let mut result = LabelEither {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            clauses: Vec::new(),
        };
        let mut done = false;
        let mut has_or = false;
        while !done {
            let mut next_clause = Clause {
                lab_or: Vec::new(),
                ..Clause::default()
            };
            if self.p_syntax {
                next_clause.unlab_or = self.get_stmt_seq()?;
            } else {
                next_clause.unlab_or = self.get_c_stmt()?;
            }
            let (Some(first), Some(last)) =
                (next_clause.unlab_or.first(), next_clause.unlab_or.last())
            else {
                return Err(positioned(
                    "`either' statement with empty `or' clause",
                    &result.meta,
                ));
            };
            next_clause.meta.origin = Some(Region::new(
                origin_begin(first.meta())?,
                origin_end(last.meta())?,
            ));
            result.clauses.push(next_clause);
            let next_tok = self.peek_at_alg_token(1)?;
            if next_tok == "or" {
                self.must_gobble_this("or")?;
                has_or = true;
            } else {
                done = true;
            }
        }
        if self.p_syntax {
            self.must_gobble_this("end")?;
            self.gobble_this("either")?;
            self.gobble_this(";")?;
        }
        if !has_or {
            return Err(positioned("`either' statement has no `or'", &result.meta));
        }
        let last = result.clauses.last().expect("either has a clause");
        let end = origin_end(&last.meta)?;
        result.meta.origin = Some(Region::new(begin_loc, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetWith`
    fn get_with(&mut self, depth: i32) -> PResult<With> {
        self.inner_get_with(depth, None)
    }

    /// `ParseAlgorithm.InnerGetWith`: `with x \in S, y = e` becomes nested `With`s
    fn inner_get_with(&mut self, depth: i32, begin_loc: Option<PCalLocation>) -> PResult<With> {
        let mut beg_loc = begin_loc;
        if depth == 0 {
            self.gobble_this("with")?;
            beg_loc = Some(self.last_location_start());
            if self.c_syntax {
                self.gobble_this("(")?;
            }
        }
        let mut result = With {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..With::default()
        };
        result.var = self.get_alg_token()?;
        result.is_eq = self.gobble_equal_or_if()?;
        result.exp = self.get_expr()?;
        if self.p_syntax || self.peek_at_alg_token(1)? != ")" {
            self.gobble_comma_or_semicolon()?;
        }
        if result.exp.tokens.is_empty() {
            return self.parsing_error("Empty with expression at ");
        }
        if self.p_syntax && self.peek_at_alg_token(1)? == "do" {
            self.gobble_this("do")?;
            result.do_ = self.get_stmt_seq()?;
            self.gobble_this("end")?;
            self.gobble_this("with")?;
            self.gobble_this(";")?;
        } else if self.c_syntax && self.peek_at_alg_token(1)? == ")" {
            self.must_gobble_this(")")?;
            result.do_ = self.get_c_stmt()?;
        } else {
            let inner = self.inner_get_with(depth + 1, beg_loc)?;
            result.do_ = vec![Stmt::With(inner)];
        }
        let Some(last) = result.do_.last() else {
            return Err(positioned("Missing body of with statement", &result.meta));
        };
        let end = origin_end(last.meta())?;
        // `beg_loc` is set at depth 0 and passed down
        result.meta.origin = Some(Region::new(beg_loc.unwrap_or_default(), end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetAssign`: one or more single assignments joined by `||`
    fn get_assign(&mut self) -> PResult<Assign> {
        let mut result = Assign {
            meta: meta_at(self.cur_tok_line[0] + 1, self.cur_tok_col[0] + 1),
            ass: Vec::new(),
        };
        let first = self.get_single_assign()?;
        result.ass.push(first);
        while self.peek_at_alg_token(1)? == "||" || self.peek_at_alg_token(1)? == "‖" {
            self.get_alg_token()?;
            match self.get_single_assign() {
                Ok(a) => result.ass.push(a),
                // Java catches only `ParseAlgorithmException`
                Err(PErr::Pcal(e)) if e.kind != ErrorKind::Bug => {
                    return self.parsing_error("Bad assignment statement at ");
                }
                Err(e) => return Err(e),
            }
        }
        self.gobble_this(";")?;
        let begin = origin_begin(&result.ass[0].meta)?;
        let end = origin_end(&result.ass[result.ass.len() - 1].meta)?;
        result.meta.origin = Some(Region::new(begin, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetSingleAssign`
    fn get_single_assign(&mut self) -> PResult<SingleAssign> {
        let mut result = SingleAssign {
            meta: meta_at(self.cur_tok_line[0] + 1, self.cur_tok_col[0] + 1),
            ..SingleAssign::default()
        };
        result.lhs = self.get_lhs()?;
        self.gobble_this_alt(":=", &["≔"])?;
        result.rhs = self.get_expr()?;
        if result.rhs.tokens.is_empty() {
            return self.parsing_error("Empty right-hand side of assignment at ");
        }
        let begin = origin_begin(&result.lhs.meta)?;
        let end = expr_end(&result.rhs)?;
        result.meta.origin = Some(Region::new(begin, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetLhs`
    fn get_lhs(&mut self) -> PResult<Lhs> {
        let mut result = Lhs {
            meta: meta_at(self.cur_tok_line[0] + 1, self.cur_tok_col[0] + 1),
            ..Lhs::default()
        };
        result.var = self.get_alg_token()?;
        let begin_loc = self.last_location_start();
        let mut end_loc = self.last_location_end();
        result.sub = self.get_expr()?;
        if let Some(o) = result.sub.origin {
            end_loc = o.end;
        }
        result.meta.origin = Some(Region::new(begin_loc, end_loc));
        Ok(result)
    }

    /// `ParseAlgorithm.GetPrintS`
    fn get_print_s(&mut self) -> PResult<PrintS> {
        self.must_gobble_this("print")?;
        let begin_loc = self.last_location_start();
        let mut result = PrintS {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..PrintS::default()
        };
        result.exp = self.get_expr()?;
        if result.exp.tokens.is_empty() {
            return self.parsing_error("Empty expression in print statement at ");
        }
        result.meta.origin = Some(Region::new(begin_loc, expr_end(&result.exp)?));
        self.gobble_this(";")?;
        Ok(result)
    }

    /// `ParseAlgorithm.GetAssert`
    fn get_assert(&mut self) -> PResult<Assert> {
        self.must_gobble_this("assert")?;
        let mut result = Assert {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..Assert::default()
        };
        result.exp = self.get_expr()?;
        if result.exp.tokens.is_empty() {
            return self.parsing_error("Empty expression in assert statement at ");
        }
        self.gobble_this(";")?;
        let begin = PCalLocation::new(result.meta.line - 1, result.meta.col - 1);
        result.meta.origin = Some(Region::new(begin, expr_end(&result.exp)?));
        Ok(result)
    }

    /// `ParseAlgorithm.GetSkip`
    fn get_skip(&mut self) -> PResult<Skip> {
        self.must_gobble_this("skip")?;
        let mut result = Skip {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
        };
        result.meta.origin = Some(Region::on_line(
            self.last_tok_line - 1,
            self.last_tok_col - 1,
            4,
        ));
        self.gobble_this(";")?;
        Ok(result)
    }

    /// `ParseAlgorithm.GetWhen`: `when` or `await`
    fn get_when(&mut self, is_when: bool) -> PResult<When> {
        if is_when {
            self.must_gobble_this("when")?;
        } else {
            self.must_gobble_this("await")?;
        }
        let mut result = When {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..When::default()
        };
        result.exp = self.get_expr()?;
        // Java reads the origin before checking for an empty expression, so an empty one is
        // a null pointer
        let begin = PCalLocation::new(result.meta.line - 1, result.meta.col - 1);
        result.meta.origin = Some(Region::new(begin, expr_end(&result.exp)?));
        if result.exp.tokens.is_empty() {
            return self.parsing_error("Empty expression in when statement at ");
        }
        self.gobble_this(";")?;
        Ok(result)
    }

    /// `ParseAlgorithm.GetCall`
    fn get_call(&mut self) -> PResult<Call> {
        self.must_gobble_this("call")?;
        let mut result = Call {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..Call::default()
        };
        result.to = self.get_alg_token()?;
        self.gobble_this("(")?;
        result.args = Vec::new();
        let mut more_args = !self.peek_past_alg_token(0)?.starts_with(')');
        while more_args {
            let arg = self.get_expr()?;
            let empty = arg.tokens.is_empty();
            result.args.push(arg);
            if empty {
                return self.parsing_error("Empty argument in call statement at ");
            }
            if self.peek_at_alg_token(1)? != ")" {
                self.gobble_this(",")?;
            } else {
                more_args = false;
            }
        }
        self.gobble_this(")")?;
        result.meta.origin = Some(Region::new(
            PCalLocation::new(result.meta.line - 1, result.meta.col - 1),
            PCalLocation::new(self.last_tok_line - 1, self.last_tok_col),
        ));
        self.gobble_this(";")?;
        if !self.procedures_called.contains(&result.to) {
            self.procedures_called.push(result.to.clone());
        }
        Ok(result)
    }

    /// The procedure a `return` returns from: Java's `currentProcedure`, which is null (and
    /// concatenates as "null") outside a procedure
    fn current_procedure_name(&self) -> String {
        self.current_procedure
            .clone()
            .unwrap_or_else(|| "null".to_string())
    }

    /// `ParseAlgorithm.GetReturn`
    fn get_return(&mut self) -> PResult<Return> {
        self.must_gobble_this("return")?;
        let mut result = Return {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            from: self.current_procedure_name(),
        };
        result.meta.origin = Some(Region::on_line(
            self.last_tok_line - 1,
            self.last_tok_col - 1,
            6,
        ));
        self.gobble_this(";")?;
        Ok(result)
    }

    /// `ParseAlgorithm.GetCallOrCallReturnOrCallGoto`
    fn get_call_or_call_return_or_call_goto(&mut self) -> PResult<Stmt> {
        let the_call = self.get_call()?;
        if self.peek_at_alg_token(1)? == "return" {
            self.must_gobble_this("return")?;
            let end = PCalLocation::new(self.last_tok_line - 1, self.last_tok_col + 5);
            self.gobble_this(";")?;
            let origin = Region::new(origin_begin(&the_call.meta)?, end);
            return Ok(Stmt::CallReturn(CallReturn {
                meta: Meta {
                    origin: Some(origin),
                    ..meta_at(the_call.meta.line, the_call.meta.col)
                },
                from: self.current_procedure_name(),
                to: the_call.to,
                args: the_call.args,
            }));
        }
        if self.peek_at_alg_token(1)? == "goto" {
            self.must_gobble_this("goto")?;
            let after = self.get_alg_token()?;
            // Java measures the procedure name here, not the label
            let end = PCalLocation::new(
                self.last_tok_line - 1,
                self.last_tok_col - 1 + jlen(&the_call.to),
            );
            let origin = Region::new(origin_begin(&the_call.meta)?, end);
            self.goto_used = true;
            if the_call.to == "Done" || the_call.to == "\"Done\"" {
                self.goto_done_used = true;
            }
            self.gobble_this(";")?;
            return Ok(Stmt::CallGoto(CallGoto {
                meta: Meta {
                    origin: Some(origin),
                    ..meta_at(the_call.meta.line, the_call.meta.col)
                },
                after,
                to: the_call.to,
                args: the_call.args,
            }));
        }
        Ok(Stmt::Call(the_call))
    }

    /// `ParseAlgorithm.GetGoto`
    fn get_goto(&mut self) -> PResult<Goto> {
        self.must_gobble_this("goto")?;
        let mut result = Goto {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..Goto::default()
        };
        result.to = self.get_alg_token()?;
        result.meta.origin = Some(Region::new(
            PCalLocation::new(result.meta.line - 1, result.meta.col - 1),
            PCalLocation::new(
                self.last_tok_line - 1,
                self.last_tok_col - 1 + jlen(&result.to),
            ),
        ));
        self.goto_used = true;
        if result.to == "Done" || result.to == "\"Done\"" {
            self.goto_done_used = true;
        }
        self.gobble_this(";")?;
        Ok(result)
    }

    /// `ParseAlgorithm.GetMacro`: a macro definition, with calls of the macros defined
    /// before it expanded
    fn get_macro(&mut self, macros: &[Macro]) -> PResult<Macro> {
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
    fn get_macro_call(&mut self) -> PResult<MacroCall> {
        let name = self.get_alg_token()?;
        let begin_loc = self.last_location_start();
        let mut result = MacroCall {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            name,
            args: Vec::new(),
        };
        self.must_gobble_this("(")?;
        let mut more_args = !self.peek_past_alg_token(0)?.starts_with(')');
        while more_args {
            let arg = self.get_expr()?;
            let empty = arg.tokens.is_empty();
            result.args.push(arg);
            if empty {
                return self.parsing_error("Empty argument in call statement at ");
            }
            if self.peek_at_alg_token(1)? != ")" {
                self.gobble_this(",")?;
            } else {
                more_args = false;
            }
        }
        self.gobble_this(")")?;
        result.meta.origin = Some(Region::new(begin_loc, self.last_location_end()));
        self.gobble_this(";")?;
        Ok(result)
    }

    /// `ParseAlgorithm.AddLabelsToStmtSeq`: labels every statement that must be labeled
    fn add_labels_to_stmt_seq(&mut self, stmtseq: &mut [Stmt]) -> PResult<()> {
        let mut out_assigned = Vec::new();
        self.inner_add_labels(stmtseq, true, false, &[], &mut out_assigned)?;
        Ok(())
    }

    /// `ParseAlgorithm.InnerAddLabels`: labels the statements of `stmtseq` that need one,
    /// given the variables `in_assigned` assigned since the last label, and sets
    /// `out_assigned` to those assigned at its end. Returns whether the sequence had or got a
    /// label or the statement after it needs one. `in_assigned` is never mutated in Java, so
    /// passing the caller's current set by value matches its sharing
    fn inner_add_labels(
        &mut self,
        stmtseq: &mut [Stmt],
        first_labeled: bool,
        in_with: bool,
        in_assigned: &[String],
        out_assigned: &mut Vec<String>,
    ) -> PResult<bool> {
        copy(in_assigned, out_assigned);
        let mut next_step_needs_label = first_labeled;
        let mut had_or_added_label = false;
        for stmt in stmtseq.iter_mut() {
            if !stmt.meta().lbl.is_empty() {
                had_or_added_label = true;
                out_assigned.clear();
                if in_with {
                    return Err(positioned("Label in `with' statement", stmt.meta()));
                }
            }
            if next_step_needs_label {
                if in_with {
                    return Err(positioned(
                        "Statement follows `call' or `return' inside a `with' statement.",
                        stmt.meta(),
                    ));
                }
                self.needs_label(stmt.meta_mut());
                next_step_needs_label = false;
                had_or_added_label = true;
                out_assigned.clear();
            }
            match stmt {
                Stmt::LabelIf(obj) => {
                    let cur = out_assigned.clone();
                    let mut then_assigned = Vec::new();
                    let mut else_assigned = Vec::new();
                    next_step_needs_label = self.inner_add_labels(
                        &mut obj.unlab_then,
                        false,
                        in_with,
                        &cur,
                        &mut then_assigned,
                    )?;
                    next_step_needs_label = self.inner_add_labels(
                        &mut obj.unlab_else,
                        false,
                        in_with,
                        &cur,
                        &mut else_assigned,
                    )? || next_step_needs_label;
                    copy(&union(&then_assigned, &else_assigned), out_assigned);
                }
                Stmt::LabelEither(obj) => {
                    let cur = out_assigned.clone();
                    let mut new_out_assigned = Vec::new();
                    for clause in &mut obj.clauses {
                        let mut or_assigned = Vec::new();
                        next_step_needs_label = self.inner_add_labels(
                            &mut clause.unlab_or,
                            false,
                            in_with,
                            &cur,
                            &mut or_assigned,
                        )? || next_step_needs_label;
                        new_out_assigned = union(&or_assigned, &new_out_assigned);
                    }
                    copy(&new_out_assigned, out_assigned);
                }
                Stmt::While(obj) => {
                    if in_with {
                        return Err(positioned("`while' inside a `with' statement", &obj.meta));
                    }
                    self.needs_label(&mut obj.meta);
                    had_or_added_label = true;
                    out_assigned.clear();
                    let mut new_out_assigned = Vec::new();
                    self.inner_add_labels(
                        &mut obj.unlab_do,
                        false,
                        false,
                        &[],
                        &mut new_out_assigned,
                    )?;
                    next_step_needs_label = false;
                }
                Stmt::With(obj) => {
                    let new_in_assigned = if in_with {
                        in_assigned.to_vec()
                    } else {
                        Vec::new()
                    };
                    let mut new_out_assigned = Vec::new();
                    next_step_needs_label = self.inner_add_labels(
                        &mut obj.do_,
                        false,
                        true,
                        &new_in_assigned,
                        &mut new_out_assigned,
                    )?;
                    copy(&new_out_assigned, out_assigned);
                    if !in_with && !has_empty_intersection(in_assigned, out_assigned) {
                        self.needs_label(&mut obj.meta);
                        had_or_added_label = true;
                        out_assigned.clear();
                    }
                }
                Stmt::Assign(obj) => {
                    let mut assigned_vbls: Vec<String> = Vec::new();
                    for assgn in &obj.ass {
                        if !assigned_vbls.contains(&assgn.lhs.var) {
                            assigned_vbls.push(assgn.lhs.var.clone());
                        }
                    }
                    if has_empty_intersection(out_assigned, &assigned_vbls) {
                        let u = union(out_assigned, &assigned_vbls);
                        copy(&u, out_assigned);
                    } else {
                        if in_with {
                            return Err(positioned(
                                "Second assignment to same variable inside a `with' statement",
                                &obj.meta,
                            ));
                        }
                        self.needs_label(&mut obj.meta);
                        had_or_added_label = true;
                        copy(&assigned_vbls, out_assigned);
                    }
                    next_step_needs_label = false;
                }
                _ => {
                    next_step_needs_label = false;
                    let mut assigned_vbls: Vec<String> = Vec::new();
                    let mut is_call_or_return = false;
                    let mut sets_prcd_vbls = false;
                    match &*stmt {
                        Stmt::Call(obj) => {
                            is_call_or_return = true;
                            if Some(&obj.to) == self.current_procedure.as_ref() {
                                sets_prcd_vbls = true;
                            }
                        }
                        Stmt::CallGoto(obj) => {
                            is_call_or_return = true;
                            if Some(&obj.to) == self.current_procedure.as_ref() {
                                sets_prcd_vbls = true;
                            }
                        }
                        Stmt::Return(_) | Stmt::CallReturn(_) => {
                            is_call_or_return = true;
                            sets_prcd_vbls = true;
                        }
                        Stmt::Goto(_) => next_step_needs_label = true,
                        _ => {}
                    }
                    if is_call_or_return {
                        next_step_needs_label = true;
                        assigned_vbls.push("stack".to_string());
                        if sets_prcd_vbls {
                            for prcd in &self.procedures {
                                for decl in &prcd.params {
                                    assigned_vbls.push(decl.var.clone());
                                }
                                for decl in &prcd.decls {
                                    assigned_vbls.push(decl.var.clone());
                                }
                            }
                        }
                    }
                    if has_empty_intersection(out_assigned, &assigned_vbls) {
                        let u = union(out_assigned, &assigned_vbls);
                        copy(&u, out_assigned);
                    } else {
                        if in_with {
                            return Err(positioned(
                                "Call or return makes second assignment to a variable inside a `with' statement",
                                stmt.meta(),
                            ));
                        }
                        self.needs_label(stmt.meta_mut());
                        had_or_added_label = true;
                        copy(&assigned_vbls, out_assigned);
                    }
                }
            }
        }
        Ok(had_or_added_label || next_step_needs_label)
    }

    /// `ParseAlgorithm.NeedsLabel`: gives an unlabeled statement the next free label
    fn needs_label(&mut self, meta: &mut Meta) {
        if !meta.lbl.is_empty() {
            return;
        }
        let mut lbl = format!("{}{}", self.params.label_root, self.next_label_num);
        self.next_label_num += 1;
        while self.all_labels.contains(&lbl) {
            lbl = format!("{}{}", self.params.label_root, self.next_label_num);
            self.next_label_num += 1;
        }
        meta.lbl = lbl.clone();
        self.added_labels.push(lbl);
        self.added_labels_locs.push(meta.location());
        self.added_labels_pos.push((meta.line, meta.col));
    }

    /// `ParseAlgorithm.MakeLabeledStmtSeq`: groups a labeled body into labeled statements
    /// and checks where labels may not be
    fn make_labeled_stmt_seq(&mut self, stmtseq: Vec<Stmt>) -> PResult<Vec<Stmt>> {
        let mut result = inner_make_labeled_stmt_seq(stmtseq)?;
        self.check_labeled_stmt_seq(&mut result)?;
        Ok(result)
    }

    /// `ParseAlgorithm.CheckLabeledStmtSeq`
    fn check_labeled_stmt_seq(&mut self, stmtseq: &mut [Stmt]) -> PResult<()> {
        for stmt in stmtseq {
            let Stmt::LabeledStmt(stmt) = stmt else {
                // a `ClassCastException` in Java
                return Err(PErr::Runtime);
            };
            self.classify_stmt_seq(&mut stmt.stmts)?;
        }
        Ok(())
    }

    /// `ParseAlgorithm.ClassifyStmtSeq`: 0 if the sequence has no call, return or goto and
    /// no labeled statement, 1 if it ends in a call, return or goto, 2 if it contains a
    /// labeled statement. A `LabelIf` or `LabelEither` with no label inside becomes an `If`
    /// or `Either`
    fn classify_stmt_seq(&mut self, stmtseq: &mut [Stmt]) -> PResult<i32> {
        let mut result = 0;
        let n = stmtseq.len();
        for i in 0..n {
            let mut replacement = None;
            let next_is_return = i + 1 < n && matches!(stmtseq[i + 1], Stmt::Return(_));
            match &mut stmtseq[i] {
                Stmt::LabelIf(if_node) => {
                    result = self.classify_if(if_node)?;
                    if result < 2 {
                        replacement = Some(Stmt::If(If {
                            meta: Meta {
                                origin: if_node.meta.origin,
                                ..Meta::default()
                            },
                            test: std::mem::take(&mut if_node.test),
                            then: std::mem::take(&mut if_node.unlab_then),
                            else_: std::mem::take(&mut if_node.unlab_else),
                            source: 0,
                        }));
                    }
                }
                Stmt::LabelEither(either_node) => {
                    result = self.classify_either(either_node)?;
                    if result < 2 {
                        replacement = Some(Stmt::Either(Either {
                            meta: Meta {
                                origin: either_node.meta.origin,
                                ..Meta::default()
                            },
                            ors: either_node
                                .clauses
                                .iter_mut()
                                .map(|c| std::mem::take(&mut c.unlab_or))
                                .collect(),
                        }));
                    }
                }
                Stmt::With(node) => {
                    result = self.classify_stmt_seq(&mut node.do_)?;
                    if result == 2 {
                        return Err(naming(
                            format!(
                                "with statement at {} contains a labeled statement",
                                node.meta.location()
                            ),
                            &node.meta,
                        ));
                    }
                }
                Stmt::While(node) => {
                    if i != 0 {
                        return Err(PcalError::bug(
                            "ParseAlgorithm.ClassifyStmtSeq encountered `while' not at beginning of StmtSeq.",
                        )
                        .into());
                    }
                    self.classify_stmt_seq(&mut node.unlab_do)?;
                    self.check_labeled_stmt_seq(&mut node.lab_do)?;
                }
                Stmt::Call(_) => {
                    if !next_is_return {
                        result = 1;
                    }
                }
                Stmt::Return(node) => {
                    self.check_return_in_procedure(&node.meta)?;
                    result = 1;
                }
                Stmt::CallReturn(node) => {
                    self.check_return_in_procedure(&node.meta)?;
                    result = 1;
                }
                Stmt::Goto(_) | Stmt::CallGoto(_) => result = 1,
                Stmt::Assign(_)
                | Stmt::When(_)
                | Stmt::PrintS(_)
                | Stmt::Assert(_)
                | Stmt::Skip(_)
                | Stmt::MacroCall(_) => {}
                other => {
                    return Err(PcalError::bug(format!(
                        "ParseAlgorithm.ClassifyStmtSeq encountered the unexpected statement type {}",
                        java_class(other)
                    ))
                    .into());
                }
            }
            if let Some(r) = replacement {
                stmtseq[i] = r;
            }
            if result > 0 {
                if i == n - 1 {
                    return Ok(result);
                }
                return Err(PcalError::bug(format!(
                    "Translator discovered later than it should have  that\n  Statement at {} must have a label",
                    stmtseq[i + 1].meta().location()
                ))
                .into());
            }
        }
        Ok(result)
    }

    fn check_return_in_procedure(&self, meta: &Meta) -> PResult<()> {
        if self.current_procedure.is_none() {
            return Err(naming(
                format!("return statement not in a procedure at {}", meta.location()),
                meta,
            ));
        }
        Ok(())
    }

    /// `ParseAlgorithm.ClassifyIf`
    fn classify_if(&mut self, node: &mut LabelIf) -> PResult<i32> {
        let then_class = self.classify_stmt_seq(&mut node.unlab_then)?;
        let mut is_labeled = false;
        if !node.lab_then.is_empty() {
            is_labeled = true;
            self.check_labeled_stmt_seq(&mut node.lab_then)?;
        }
        let else_class = self.classify_stmt_seq(&mut node.unlab_else)?;
        if !node.lab_else.is_empty() {
            is_labeled = true;
            self.check_labeled_stmt_seq(&mut node.lab_else)?;
        }
        if is_labeled || then_class == 2 || else_class == 2 {
            return Ok(2);
        }
        if then_class + else_class > 0 {
            return Ok(1);
        }
        Ok(0)
    }

    /// `ParseAlgorithm.ClassifyEither`
    fn classify_either(&mut self, node: &mut LabelEither) -> PResult<i32> {
        let mut the_class = 0;
        for clause in &mut node.clauses {
            let unlab_class = self.classify_stmt_seq(&mut clause.unlab_or)?;
            if unlab_class > the_class {
                the_class = unlab_class;
            }
            if !clause.lab_or.is_empty() {
                the_class = 2;
                self.check_labeled_stmt_seq(&mut clause.lab_or)?;
            }
        }
        Ok(the_class)
    }

    /// `ParseAlgorithm.ParsingError`: an error at the last token taken
    fn parsing_error<T>(&self, msg: &str) -> PResult<T> {
        Err(PErr::Pcal(self.error_at_last_token(msg)))
    }

    fn error_at_last_token(&self, msg: &str) -> PcalError {
        PcalError::at(
            ErrorKind::Parse,
            format!(
                "{msg}\n    line {}, column {}",
                self.last_tok_line, self.last_tok_col
            ),
            self.last_tok_line,
            self.last_tok_col,
        )
    }

    /// `ParseAlgorithm.GobbleCommaOrSemicolon`
    fn gobble_comma_or_semicolon(&mut self) -> PResult<()> {
        if self.peek_at_alg_token(1)? == "," {
            self.gobble_this(",")
        } else {
            self.gobble_this(";")
        }
    }

    /// `ParseAlgorithm.GobbleBeginOrLeftBrace`
    fn gobble_begin_or_left_brace(&mut self) -> PResult<()> {
        if self.p_syntax {
            self.gobble_this("begin")
        } else if self.c_syntax {
            self.gobble_this("{")
        } else {
            Err(PcalError::bug("Syntax not initialized.").into())
        }
    }

    /// `ParseAlgorithm.GobbleEndOrRightBrace`
    fn gobble_end_or_right_brace(&mut self, s: &str) -> PResult<()> {
        if self.p_syntax {
            self.gobble_this("end")?;
            self.gobble_this(s)
        } else if self.c_syntax {
            self.gobble_this("}")
        } else {
            Err(PcalError::bug("Bad call of GobbleEndRightBrace").into())
        }
    }

    /// `ParseAlgorithm.GobbleThis(str)`
    fn gobble_this(&mut self, s: &str) -> PResult<()> {
        self.gobble_this_alt(s, &[])
    }

    /// `ParseAlgorithm.GobbleThis(str, alternate...)`: takes `s` or one of `alternate`. A
    /// missing `;` is allowed before a token that cannot follow one
    fn gobble_this_alt(&mut self, s: &str, alternate: &[&str]) -> PResult<()> {
        if s == ";" {
            let nxt = self.peek_at_alg_token(1)?;
            if matches!(
                nxt.as_str(),
                "end"
                    | "begin"
                    | "else"
                    | "elsif"
                    | "or"
                    | "do"
                    | "macro"
                    | "procedure"
                    | "process"
                    | "fair"
                    | "define"
                    | "}"
                    | "{"
            ) {
                return Ok(());
            }
            if matches!(
                nxt.as_str(),
                "if" | "either"
                    | "while"
                    | "with"
                    | "call"
                    | "return"
                    | "goto"
                    | "print"
                    | "assert"
                    | "skip"
            ) {
                let line = self.cur_tok_line[0] + 1;
                let col = self.cur_tok_col[0] + 1;
                return Err(PErr::Pcal(PcalError::at(
                    ErrorKind::Parse,
                    format!("Missing `;' before line {line}, column {col}"),
                    line,
                    col,
                )));
            }
        }
        let tok = self.get_alg_token()?;
        if tok != s && !alternate.contains(&tok.as_str()) {
            return self.parsing_error(&format!("Expected \"{s}\" but found \"{tok}\""));
        }
        Ok(())
    }

    /// `ParseAlgorithm.MustGobbleThis`
    fn must_gobble_this(&mut self, s: &str) -> PResult<()> {
        let tok = self.get_alg_token()?;
        if tok != s {
            return self.parsing_error(&format!("Expected \"{s}\" but found \"{tok}\""));
        }
        Ok(())
    }

    /// `ParseAlgorithm.GobbleEqualOrIf`: true for `=`, false for `\in`
    fn gobble_equal_or_if(&mut self) -> PResult<bool> {
        let tok = self.get_alg_token()?;
        if tok == "=" {
            return Ok(true);
        }
        if tok == "\\in" || tok == "∈" {
            return Ok(false);
        }
        self.parsing_error(&format!("Expected \"=\" or \"\\in\"  but found \"{tok}\""))
    }

    /// `ParseAlgorithm.GetLastLocationStart`
    fn last_location_start(&self) -> PCalLocation {
        PCalLocation::new(self.last_tok_line - 1, self.last_tok_col - 1)
    }

    /// `ParseAlgorithm.GetLastLocationEnd`
    fn last_location_end(&self) -> PCalLocation {
        PCalLocation::new(
            self.last_tok_line - 1,
            self.last_tok_col - 1 + jlen(&self.last_tok_string),
        )
    }

    /// `ParseAlgorithm.GetAlgToken`: takes the next token, from the lookahead if there is one
    fn get_alg_token(&mut self) -> PResult<String> {
        if self.lat_size == 0 {
            self.reader.peek();
            self.last_tok_col = self.reader.column_number() as i32 + 1;
            self.last_tok_line = self.reader.line_number() as i32 + 1;
            let tok = self
                .tokenizer
                .get_algorithm_token(&mut self.reader)
                .map_err(rewrap)?;
            self.last_tok_string = tok.clone();
            return Ok(tok);
        }
        self.last_tok_col = self.cur_tok_col[0] + 1;
        self.last_tok_line = self.cur_tok_line[0] + 1;
        let result = std::mem::take(&mut self.lat[0]);
        for i in 1..self.lat_size {
            self.lat[i - 1] = self.lat[i].clone();
            self.cur_tok_col[i - 1] = self.cur_tok_col[i];
            self.cur_tok_line[i - 1] = self.cur_tok_line[i];
        }
        self.lat_size -= 1;
        self.last_tok_string = result.clone();
        Ok(result)
    }

    /// `ParseAlgorithm.PeekAtAlgToken`: the `tok_num`th token ahead, without taking it
    fn peek_at_alg_token(&mut self, tok_num: usize) -> PResult<String> {
        while self.lat_size < tok_num {
            if self.reader.peek() == "\t" {
                return Err(plain(format!(
                    "Premature end of file, perhaps because of unclosed comment, near\n    line {}, column {}",
                    self.cur_tok_line[self.lat_size] + 1,
                    self.cur_tok_col[self.lat_size] + 1
                )));
            }
            self.cur_tok_col[self.lat_size] = self.reader.column_number() as i32;
            self.cur_tok_line[self.lat_size] = self.reader.line_number() as i32;
            self.lat[self.lat_size] = self
                .tokenizer
                .get_algorithm_token(&mut self.reader)
                .map_err(rewrap)?;
            self.lat_size += 1;
        }
        Ok(self.lat[tok_num - 1].clone())
    }

    /// `ParseAlgorithm.PeekPastAlgToken`: reads tokens up to the `tok_num`th into the
    /// lookahead and returns the rest of the line after them
    fn peek_past_alg_token(&mut self, tok_num: usize) -> PResult<String> {
        if tok_num < self.lat_size {
            return Err(PcalError::bug(
                "ParseAlgorithm.PeekPastAlgToken called to peek after a token\n    it has already peeked at",
            )
            .into());
        }
        while tok_num > self.lat_size {
            // Java leaves these tokens' positions stale
            self.lat[self.lat_size] = self
                .tokenizer
                .get_algorithm_token(&mut self.reader)
                .map_err(rewrap)?;
            self.lat_size += 1;
        }
        Ok(self.reader.peek())
    }
}

/// `ParseAlgorithm.ExpandMacrosInStmtSeq`: replaces each macro call in the sequence, and
/// in the unlabeled sequences inside its statements, by the macro's body
fn expand_macros_in_stmt_seq(stmtseq: &mut Vec<Stmt>, macros: &[Macro]) -> PResult<()> {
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

/// `ParseAlgorithm.InnerMakeLabeledStmtSeq`: splits a sequence whose first statement is
/// labeled into labeled statements, one per label
fn inner_make_labeled_stmt_seq(stmtseq: Vec<Stmt>) -> PResult<Vec<Stmt>> {
    let mut result = Vec::new();
    let mut iter = stmtseq.into_iter().peekable();
    while let Some(stmt) = iter.next() {
        let m = stmt.meta();
        if m.lbl.is_empty() {
            return Err(PcalError::bug(
                "Failure of assertion: Missing Label in MakeLabeledStmtSeq",
            )
            .into());
        }
        let mut lstmt = LabeledStmt {
            meta: Meta {
                col: m.col,
                line: m.line,
                macro_col: m.macro_col,
                macro_line: m.macro_line,
                ..Meta::default()
            },
            label: m.lbl.clone(),
            stmts: Vec::new(),
        };
        let mut lstmt_begin = m.lbl_location;
        lstmt.stmts.push(stmt);
        while let Some(next) = iter.next_if(|s| s.meta().lbl.is_empty()) {
            lstmt.stmts.push(next);
        }
        fix_stmt_seq(&mut lstmt.stmts)?;
        if lstmt_begin.is_none() {
            lstmt_begin = Some(origin_begin(lstmt.stmts[0].meta())?);
        }
        let lstmt_end = origin_end(lstmt.stmts[lstmt.stmts.len() - 1].meta())?;
        lstmt.meta.origin = Some(Region::new(lstmt_begin.unwrap_or_default(), lstmt_end));
        result.push(Stmt::LabeledStmt(lstmt));
    }
    Ok(result)
}

/// Moves the unlabeled statements that start `curr` into a new vector, leaving the rest
fn split_unlabeled_prefix(curr: &mut Vec<Stmt>) -> Vec<Stmt> {
    let n = curr.iter().take_while(|s| s.meta().lbl.is_empty()).count();
    curr.drain(..n).collect()
}

/// `ParseAlgorithm.FixStmtSeq`: splits the bodies of the `LabelIf`, `LabelEither` and `While`
/// statements in the sequence into an unlabeled prefix and labeled statements
fn fix_stmt_seq(stmtseq: &mut [Stmt]) -> PResult<()> {
    for stmt in stmtseq {
        match stmt {
            Stmt::LabelIf(obj) => {
                let mut curr = std::mem::take(&mut obj.unlab_then);
                obj.unlab_then = split_unlabeled_prefix(&mut curr);
                fix_stmt_seq(&mut obj.unlab_then)?;
                obj.lab_then = inner_make_labeled_stmt_seq(curr)?;
                let mut curr = std::mem::take(&mut obj.unlab_else);
                obj.unlab_else = split_unlabeled_prefix(&mut curr);
                fix_stmt_seq(&mut obj.unlab_else)?;
                obj.lab_else = inner_make_labeled_stmt_seq(curr)?;
            }
            Stmt::LabelEither(obj) => {
                for clause in &mut obj.clauses {
                    let mut curr = std::mem::take(&mut clause.unlab_or);
                    clause.unlab_or = split_unlabeled_prefix(&mut curr);
                    fix_stmt_seq(&mut clause.unlab_or)?;
                    clause.lab_or = inner_make_labeled_stmt_seq(curr)?;
                }
            }
            Stmt::While(obj) => {
                let mut curr = std::mem::take(&mut obj.unlab_do);
                obj.unlab_do = split_unlabeled_prefix(&mut curr);
                fix_stmt_seq(&mut obj.unlab_do)?;
                obj.lab_do = inner_make_labeled_stmt_seq(curr)?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// `ParseAlgorithm.CheckForDuplicateMacros`
fn check_for_duplicate_macros(macros: &[Macro]) -> PResult<()> {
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

fn copy(input: &[String], out: &mut Vec<String>) {
    out.clear();
    out.extend_from_slice(input);
}

/// `ParseAlgorithm.HasEmptyIntersection`
fn has_empty_intersection(s: &[String], t: &[String]) -> bool {
    !t.iter().any(|x| s.contains(x))
}

/// `ParseAlgorithm.Union`: `s` followed by the elements of `t` not already present
fn union(s: &[String], t: &[String]) -> Vec<String> {
    let mut result = s.to_vec();
    for x in t {
        if !result.contains(x) {
            result.push(x.clone());
        }
    }
    result
}

// ---------------------------------------------------------------------------------------
// Layout helpers that trans.java runs on the module's lines before parsing. Positions are
// character indices, as the reader counts them

fn chars_of(s: &str) -> Vec<char> {
    s.chars().collect()
}

/// Whether `line` from character `col` on starts with `prefix`
fn starts_with_at(line: &[char], col: usize, prefix: &str) -> bool {
    let n = prefix.chars().count();
    col + n <= line.len() && line[col..col + n].iter().copied().eq(prefix.chars())
}

fn layout_error(msg: impl Into<String>) -> PcalError {
    PcalError::new(ErrorKind::Layout, msg)
}

/// `ParseAlgorithm.uncomment`: blanks out the comments inside the algorithm, from
/// (`alg_line`, `alg_col`) to the `*)` that closes the comment the algorithm is in. Like
/// Java, it drops the rest of the line after that `*)`
pub fn uncomment(lines: &mut [String], alg_line: usize, alg_col: usize) -> PcalResult<()> {
    let mut line = alg_line;
    let mut col = alg_col;
    let mut not_done = true;
    let mut comment_depth = 0;
    let Some(first) = lines.get(line) else {
        return Err(PcalError::bug(
            "ParseAlgorithm.uncomment past the last line",
        ));
    };
    let mut new_line: String = first.chars().take(col).collect();
    while not_done && line < lines.len() {
        let old_line = chars_of(&lines[line]);
        let len = old_line.len();
        let mut in_string = false;
        while not_done && col < len {
            let in_char = old_line[col];
            let mut out_char = in_char;
            if in_char == '(' && !in_string && col + 1 < len && old_line[col + 1] == '*' {
                comment_depth += 1;
                out_char = ' ';
                col += 1;
                new_line.push(out_char);
            } else if in_char == '*' && !in_string && col + 1 < len && old_line[col + 1] == ')' {
                if comment_depth == 0 {
                    // the `*)` that ends the comment holding the algorithm
                    new_line.push(in_char);
                    out_char = ')';
                    col += 1;
                    not_done = false;
                } else {
                    comment_depth -= 1;
                    out_char = ' ';
                    col += 1;
                    new_line.push(out_char);
                }
            } else if comment_depth == 0 {
                if in_string {
                    if in_char == '"' {
                        in_string = false;
                    } else if in_char == '\\' && col + 1 < len {
                        new_line.push(in_char);
                        out_char = old_line[col + 1];
                        col += 1;
                    }
                } else if in_char == '\\' && col + 1 < len && old_line[col + 1] == '*' {
                    // an end-of-line comment
                    out_char = ' ';
                    col = len;
                } else if in_char == '"' {
                    in_string = true;
                }
            } else {
                // Java blanks a comment one UTF-16 unit at a time, so a character outside
                // the BMP, such as an emoji, leaves two spaces and the columns after it
                // stay where pcal.trans puts them
                for _ in 1..in_char.len_utf16() {
                    new_line.push(' ');
                }
                out_char = ' ';
            }
            new_line.push(out_char);
            col += 1;
        }
        if in_string {
            return Err(PcalError::new(
                ErrorKind::Layout,
                format!("Unterminated string in line {}", line + 1),
            ));
        }
        lines[line] = std::mem::take(&mut new_line);
        col = 0;
        line += 1;
    }
    Ok(())
}

/// `ParseAlgorithm.FindToken`: moves `cur_loc` past the next occurrence of `tok` that starts
/// a space-separated word and is not followed by a letter or `_`, then to the next space, or
/// fails with `msg`
pub fn find_token(lines: &[String], cur_loc: &mut IntPair, tok: &str, msg: &str) -> PcalResult<()> {
    let mut found = false;
    while !found && cur_loc.one < lines.len() {
        let cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
        if starts_with_at(&cur_line, cur_loc.two, tok) {
            let end_loc = cur_loc.two + tok.chars().count();
            if end_loc >= cur_line.len()
                || !(cur_line[end_loc].is_alphabetic() || cur_line[end_loc] == '_')
            {
                found = true;
                cur_loc.two = end_loc;
            }
        }
        cur_loc.two = next_space_col(&cur_line, cur_loc.two);
    }
    if !found {
        return Err(layout_error(msg));
    }
    Ok(())
}

/// `ParseAlgorithm.NextDelimiterCol`: the first space, `,` or `)` at or after `col`
fn next_delimiter_col(s: &[char], col: usize) -> usize {
    s[col..]
        .iter()
        .position(|&c| c == ' ' || c == ',' || c == ')')
        .map_or(s.len(), |p| col + p)
}

/// `ParseAlgorithm.NextSpaceCol`: the first space at or after `col`
fn next_space_col(s: &[char], col: usize) -> usize {
    s[col..]
        .iter()
        .position(|&c| c == ' ')
        .map_or(s.len(), |p| col + p)
}

/// `ParseAlgorithm.NextNonIdChar`: the index of the first character at or after `col` that
/// cannot be in an identifier (Java throws when `col` is past the end; this returns `col`)
pub fn next_non_id_char(s: &str, col: usize) -> usize {
    let chars = chars_of(s);
    let mut cur_col = col;
    let Some(&first) = chars.get(col) else {
        return col;
    };
    let mut c = first;
    while cur_col < chars.len() && (c.is_alphabetic() || c.is_numeric() || c == '_') {
        cur_col += 1;
        if cur_col < chars.len() {
            c = chars[cur_col];
        }
    }
    cur_col
}

/// `ParseAlgorithm.GotoNextNonSpace`: moves `cur_loc` to the next non-space character and
/// returns its line, or an empty string past the end
pub fn goto_next_non_space(lines: &[String], cur_loc: &mut IntPair) -> String {
    let mut found = false;
    while !found && cur_loc.one < lines.len() {
        let line = chars_of(&lines[cur_loc.one]);
        while !found && cur_loc.two < line.len() {
            if line[cur_loc.two] == ' ' {
                cur_loc.two += 1;
            } else {
                found = true;
            }
        }
        if !found {
            cur_loc.one += 1;
            cur_loc.two = 0;
        }
    }
    lines.get(cur_loc.one).cloned().unwrap_or_default()
}

/// `ParseAlgorithm.ProcessOptions`: reads a `PlusCal options (...)` statement at `cur_loc`
/// and applies it with `Params::apply_file_options`
pub fn process_options(
    lines: &[String],
    cur_loc: &mut IntPair,
    params: &mut Params,
) -> PcalResult<()> {
    let mut cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
    if !starts_with_at(&cur_line, cur_loc.two, "options") {
        return Ok(());
    }
    cur_loc.two += 7;
    cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
    if !starts_with_at(&cur_line, cur_loc.two, "(") {
        cur_loc.one = lines.len();
        return Err(PcalError::new(
            ErrorKind::Options,
            "`PlusCal options' not followed by '('",
        ));
    }
    cur_loc.two += 1;
    cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
    let mut args: Vec<String> = Vec::new();
    while cur_loc.one < lines.len() && cur_line[cur_loc.two] != ')' {
        if cur_line[cur_loc.two] == ',' {
            cur_loc.two += 1;
        } else {
            let end_of_arg = next_delimiter_col(&cur_line, cur_loc.two);
            args.push(cur_line[cur_loc.two..end_of_arg].iter().collect());
            cur_loc.two = end_of_arg;
        }
        cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
    }
    if cur_loc.one >= lines.len() {
        return Err(PcalError::new(
            ErrorKind::Options,
            "No closing ')' found in options statement",
        ));
    }
    cur_loc.two += 1;
    goto_next_non_space(lines, cur_loc);
    params.apply_file_options(&args)
}

#[cfg(test)]
mod tests;
