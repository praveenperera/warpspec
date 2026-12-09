//! Translation errors, which carry pcal.trans's message text and, when it has one, the position
//! the message names

use std::fmt;

/// Which stage of the translator gave up, as pcal.trans's exception classes tell them apart
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// The command line or a `PlusCal options` statement was malformed
    Options,
    /// The file has no algorithm, or its comment or translation markers are malformed
    Layout,
    /// The tokenizer rejected the algorithm's text
    Tokenize,
    /// The parser rejected the algorithm
    Parse,
    /// Two declarations clash, or a name is used where it cannot be
    SymbolTable,
    /// Identifier fixing, explosion or generation failed
    Translate,
    /// An internal invariant failed: pcal.trans reports these as bugs in itself
    Bug,
    /// The module asks for something pcal.trans does that the port does not, such as the
    /// TLC-driven `spec` option
    Unsupported,
}

impl ErrorKind {
    /// The kind's name in `--json` output
    pub fn as_str(self) -> &'static str {
        match self {
            ErrorKind::Options => "options",
            ErrorKind::Layout => "layout",
            ErrorKind::Tokenize => "tokenize",
            ErrorKind::Parse => "parse",
            ErrorKind::SymbolTable => "symbol_table",
            ErrorKind::Translate => "translate",
            ErrorKind::Bug => "bug",
            ErrorKind::Unsupported => "unsupported",
        }
    }
}

/// A 1-based position in the `.tla` file, as pcal.trans prints positions in its messages
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub line: u32,
    pub column: u32,
}

/// One unrecoverable translation error: pcal.trans's message and the position it names
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PcalError {
    pub kind: ErrorKind,
    /// The message as pcal.trans words it, including any position it prints
    pub message: String,
    /// Where the error is, when the message names a position
    pub span: Option<Span>,
}

impl PcalError {
    /// An error with no position
    pub fn new(kind: ErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            span: None,
        }
    }

    /// An error at a 1-based line and column
    pub fn at(kind: ErrorKind, message: impl Into<String>, line: i32, column: i32) -> Self {
        Self {
            kind,
            message: message.into(),
            span: span_of(line, column),
        }
    }

    /// pcal.trans's `PcalDebug.ReportBug`: an internal invariant that failed
    pub fn bug(message: impl Into<String>) -> Self {
        Self::new(ErrorKind::Bug, message)
    }

    /// The same error under another stage, as pcal.trans rewraps an exception's message
    pub fn with_kind(mut self, kind: ErrorKind) -> Self {
        self.kind = kind;
        self
    }
}

fn span_of(line: i32, column: i32) -> Option<Span> {
    let line = u32::try_from(line).ok().filter(|l| *l > 0)?;
    let column = u32::try_from(column).ok().filter(|c| *c > 0)?;
    Some(Span { line, column })
}

impl fmt::Display for PcalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for PcalError {}

/// The result type of every translation stage
pub type PcalResult<T> = Result<T, PcalError>;
