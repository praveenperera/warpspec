//! Errors with the module and source range they belong to

use std::fmt;
use std::path::PathBuf;

/// The checking phase that found an error, matching SANY's split between parse errors (its
/// exit code 2) and semantic or level errors (its exit code 4)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Phase {
    /// A module file could not be found or read
    Load,
    /// Lexical or syntax error
    Parse,
    /// Name resolution, arity or other semantic error
    Semantic,
    /// Level-checking error
    Level,
    /// A construct [`lower`](crate::lower) has no form for
    Lower,
    /// A TLC model config ([`cfg`](crate::cfg)) that does not parse
    Config,
}

impl fmt::Display for Phase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Phase::Load => "load",
            Phase::Parse => "parse",
            Phase::Semantic => "semantic",
            Phase::Level => "level",
            Phase::Lower => "lowering",
            Phase::Config => "config",
        })
    }
}

/// A 1-based line and column range, columns counted the way SANY counts them (tabs advance to
/// the next multiple of 8)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Range {
    /// First line
    pub begin_line: u32,
    /// First column
    pub begin_col: u32,
    /// Last line
    pub end_line: u32,
    /// Last column (inclusive)
    pub end_col: u32,
}

impl fmt::Display for Range {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "line {}, col {} to line {}, col {}",
            self.begin_line, self.begin_col, self.end_line, self.end_col
        )
    }
}

/// One error
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// The phase that found it
    pub phase: Phase,
    /// The module (or file, for load errors) it is in
    pub module: String,
    /// The file holding that module, when it was read from disk (a standard or in-memory
    /// module has none); [`check_file`](crate::check_file) fills it in, and the text it
    /// renders to leaves it out, as SANY's messages do
    pub file: Option<PathBuf>,
    /// Where in that module, when known
    pub range: Option<Range>,
    /// What is wrong
    pub message: String,
}

impl Diagnostic {
    /// An error in `module`
    pub fn new(phase: Phase, module: String, range: Option<Range>, message: String) -> Self {
        Self {
            phase,
            module,
            file: None,
            range,
            message,
        }
    }

    /// This error, in `file`
    pub fn in_file(mut self, file: Option<PathBuf>) -> Self {
        self.file = file;
        self
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.range {
            Some(range) => write!(
                f,
                "{} error in module {} at {range}: {}",
                self.phase, self.module, self.message
            ),
            None => write!(
                f,
                "{} error in module {}: {}",
                self.phase, self.module, self.message
            ),
        }
    }
}

impl std::error::Error for Diagnostic {}
