//! Parses an algorithm into its AST, adding labels, expanding macros and checking the label
//! rules (pcal.trans's `ParseAlgorithm`)
//!
//! pcal.trans keeps the parser's state in `ParseAlgorithm`'s statics; the port keeps it in a
//! private `Parser` made fresh for each translation. Java's `RuntimeException`s that
//! `getAlgorithm` turns into "Unknown error at or before" (a null origin, an empty vector
//! indexed) are `PErr::Runtime` here, so they surface with the same message at the same place

mod declarations;
mod labels;
mod macros;
mod source;
mod statements;
mod tokens;

pub use source::{find_token, goto_next_non_space, next_non_id_char, process_options, uncomment};

use crate::ast::{
    Algorithm, Macro, Meta, Multiprocess, ProcFairness, Procedure, Process, Uniprocess, VarDecl,
};
use crate::char_reader::PcalCharReader;
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::params::{FairnessOption, Params, ParseFlags};
use crate::token::{PCalLocation, Region};
use crate::tokenize::Tokenizer;
use macros::{check_for_duplicate_macros, expand_macros_in_stmt_seq};
use std::collections::HashSet;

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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Syntax {
    Pascal,
    C,
}

impl Syntax {
    fn ends_sequence(self, token: &str) -> bool {
        match self {
            Self::Pascal => matches!(token, "end" | "else" | "elsif" | "or"),
            Self::C => token == "}",
        }
    }
}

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
    syntax: Syntax,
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
            syntax: Syntax::Pascal,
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
            self.syntax = Syntax::C;
            self.must_gobble_this("{")?;
        }
        let mut vdecls = Vec::new();
        if self.peek_at_alg_token(1)? == "variable" || self.peek_at_alg_token(1)? == "variables" {
            vdecls = self.get_var_decls()?;
        }
        let mut defs = TLAExpr::new();
        if self.peek_at_alg_token(1)? == "define" {
            self.must_gobble_this("define")?;
            if self.syntax == Syntax::C {
                self.gobble_this("{")?;
            }
            defs = self.read_expr(Tokenizer::tokenize_define_block)?;
            self.gobble_end_or_right_brace("define")?;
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
        if self.syntax == Syntax::Pascal {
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
        if self.syntax == Syntax::C {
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
}

#[cfg(test)]
mod tests;
