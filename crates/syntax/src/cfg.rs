//! TLC's model configuration files (`.cfg`)
//!
//! A config is a sequence of sections, each a keyword followed by its entries:
//!
//! | Keyword | Entries |
//! |---|---|
//! | `CONSTANT`, `CONSTANTS` | `X = v`, `X = [M] v`, `X <- Y`, `X <- [M] Y`, `F(a, b) = v`, `F(a, b) = [M] v` |
//! | `INIT`, `NEXT`, `SPECIFICATION`, `SYMMETRY`, `VIEW`, `ALIAS`, `_PERIODIC`, `_RL_REWARD` | one name |
//! | `INVARIANT(S)`, `PROPERTY`/`PROPERTIES`, `CONSTRAINT(S)`, `ACTION_CONSTRAINT(S)`, `POSTCONDITION(S)`, `_POSSIBLE` | names |
//! | `CHECK_DEADLOCK` | `TRUE` or `FALSE` |
//!
//! A value `v` is an integer in the selected range, a string without escape
//! sequences, `TRUE`, `FALSE`, a model value (any other name), a set `{...}` or a tuple
//! `<<...>>` of values separated by commas. Negative numbers and tuples go beyond TLC, whose
//! config parser rejects both (it reads one token too many after `-n`).
//! `F(a, b) = v` gives the operator constant `F` the value `v` at the arguments `a, b`, as in
//! TLC, which looks each call up in the table of every such entry for `F`. A name may be an operator
//! symbol, such as `++` or `\\oplus`, and the constant or definition an entry names may be
//! qualified, `I!D`. Comments are TLA+'s `\*` and nested `(* *)`. A
//! section keyword starts a section only where an entry could start, so `S = {NEXT}` is the set
//! of the model value `NEXT`. A list section given twice adds to the first; a single-name
//! section may be given once, as TLC requires. `TYPE` and `TYPE_CONSTRAINT`, which TLC still
//! reads but no longer uses, are refused
//!
//! An [`Error`] says where the config goes wrong and, as an [`ErrorKind`], which of the
//! mistakes TLC gives a message code of its own it is

use std::fmt;
use std::path::Path;

use crate::diag::{Diagnostic, Phase, Range};

/// A parsed config
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Config {
    /// `SPECIFICATION`: the temporal formula to check
    pub specification: Option<Name>,
    /// `INIT`: the initial predicate
    pub init: Option<Name>,
    /// `NEXT`: the next-state action
    pub next: Option<Name>,
    /// The `CONSTANT` entries, in order
    pub constants: Vec<Constant>,
    /// `INVARIANT(S)`, in order
    pub invariants: Vec<Name>,
    /// `PROPERTY`/`PROPERTIES`, in order
    pub properties: Vec<Name>,
    /// `CONSTRAINT(S)`: state constraints, in order
    pub constraints: Vec<Name>,
    /// `ACTION_CONSTRAINT(S)`, in order
    pub action_constraints: Vec<Name>,
    /// `SYMMETRY`: the symmetry set
    pub symmetry: Option<Name>,
    /// `VIEW`: the state view
    pub view: Option<Name>,
    /// `ALIAS`: the operator TLC writes a trace's states through
    pub alias: Option<Name>,
    /// `POSTCONDITION(S)`: properties of the finished search, in order
    pub postconditions: Vec<Name>,
    /// `_PERIODIC`: the operator TLC evaluates periodically during the search
    pub periodic: Option<Name>,
    /// `_RL_REWARD`: the reward operator TLC validates at startup and evaluates in RL simulation
    pub rl_reward: Option<Name>,
    /// `_POSSIBLE`: state and action predicates the search must witness at least once, in
    /// order
    pub possible: Vec<Name>,
    /// `CHECK_DEADLOCK`, when given; see [`Config::check_deadlock`]
    pub deadlock: Option<bool>,
}

impl Config {
    /// Whether TLC checks for deadlock: `CHECK_DEADLOCK`'s value, `true` when not given
    pub fn check_deadlock(&self) -> bool {
        self.deadlock.unwrap_or(true)
    }

    /// The values `X = v` with no module scope, in order
    pub fn values(&self) -> impl Iterator<Item = (&Name, &Value)> {
        self.constants.iter().filter_map(|c| match c {
            Constant::Value {
                name,
                module: None,
                value,
            } => Some((name, value)),
            _ => None,
        })
    }

    /// The replacements `X <- Y` with no module scope, as (X, Y), in order
    pub fn replacements(&self) -> impl Iterator<Item = (&Name, &Name)> {
        self.constants.iter().filter_map(|c| match c {
            Constant::Replace {
                name,
                module: None,
                by,
            } => Some((name, by)),
            _ => None,
        })
    }

    /// The values `X = [M] v`, as (M, X, v), in order
    pub fn scoped_values(&self) -> impl Iterator<Item = (&Name, &Name, &Value)> {
        self.constants.iter().filter_map(|c| match c {
            Constant::Value {
                name,
                module: Some(module),
                value,
            } => Some((module, name, value)),
            _ => None,
        })
    }

    /// The replacements `X <- [M] Y`, as (M, X, Y), in order
    pub fn scoped_replacements(&self) -> impl Iterator<Item = (&Name, &Name, &Name)> {
        self.constants.iter().filter_map(|c| match c {
            Constant::Replace {
                name,
                module: Some(module),
                by,
            } => Some((module, name, by)),
            _ => None,
        })
    }
}

/// A name in a config, with where it is
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Name {
    /// The name as written; a qualified name `I!D` has its parts joined by `!`, without the
    /// spaces the config may have around them
    pub name: String,
    /// Where it is
    pub range: Range,
}

impl Name {
    /// The name as written
    pub fn as_str(&self) -> &str {
        &self.name
    }

    /// Whether the name is an operator symbol, such as `++` or `\oplus`, which names the
    /// definition of that infix, prefix or postfix operator. TLC looks it up as written, so
    /// a synonym such as `(+)` names no definition, as SANY names it `\oplus`
    pub fn is_operator_symbol(&self) -> bool {
        !self
            .name
            .starts_with(|c: char| c.is_alphanumeric() || c == '_')
            && crate::ops::get(&self.name).is_some()
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.name)
    }
}

impl PartialEq<str> for Name {
    fn eq(&self, other: &str) -> bool {
        self.name == other
    }
}

impl PartialEq<&str> for Name {
    fn eq(&self, other: &&str) -> bool {
        self.name == *other
    }
}

/// One entry of a `CONSTANT` section
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Constant {
    /// `X = v`, or `X = [M] v`: the value v for the constant X, or with a module scope, for
    /// module M's definition X wherever M is extended or instantiated
    Value {
        /// X
        name: Name,
        /// M, when scoped
        module: Option<Name>,
        /// v
        value: Value,
    },
    /// `X <- Y`, or `X <- [M] Y`: the constant or definition X replaced by the definition Y,
    /// with a module scope, only module M's X
    Replace {
        /// X
        name: Name,
        /// M, when scoped
        module: Option<Name>,
        /// Y
        by: Name,
    },
    /// `F(a, b) = v`, or `F(a, b) = [M] v`: the value v of the operator constant F at the
    /// arguments a, b, which TLC looks up in a table of every such entry for F, or with a
    /// module scope, of module M's definition F
    Point {
        /// F
        name: Name,
        /// The arguments, at least one
        args: Vec<Value>,
        /// M, when scoped
        module: Option<Name>,
        /// v
        value: Value,
    },
}

impl Constant {
    /// The constant or definition the entry gives a value or replacement for
    pub fn name(&self) -> &Name {
        match self {
            Constant::Value { name, .. }
            | Constant::Replace { name, .. }
            | Constant::Point { name, .. } => name,
        }
    }
}

/// A value in a config
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    /// An integer within the selected range
    Int(i64),
    /// A string
    Str(String),
    /// `TRUE` or `FALSE`
    Bool(bool),
    /// A model value: a name that equals only itself
    Model(String),
    /// `{a, b}`, members in the order written
    Set(Vec<Value>),
    /// `<<a, b>>`, a sequence
    Tuple(Vec<Value>),
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Int(n) => write!(f, "{n}"),
            Value::Str(s) => write!(f, "{s:?}"),
            Value::Bool(b) => f.write_str(if *b { "TRUE" } else { "FALSE" }),
            Value::Model(m) => f.write_str(m),
            Value::Set(items) => write_list(f, "{", items, "}"),
            Value::Tuple(items) => write_list(f, "<<", items, ">>"),
        }
    }
}

fn write_list(f: &mut fmt::Formatter<'_>, open: &str, items: &[Value], close: &str) -> fmt::Result {
    f.write_str(open)?;
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            f.write_str(", ")?;
        }
        write!(f, "{item}")?;
    }
    f.write_str(close)
}

/// What kind of mistake makes a config unreadable, as TLC tells them apart by message code
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// The file cannot be read
    Unreadable,
    /// A section keyword with no name after it, such as `INIT` at the end of the file
    MissingName,
    /// A single-name section given twice
    Twice,
    /// A token other than the one the grammar needs there, such as `CONSTANT N 3`
    Expected,
    /// Text that starts no token, such as an unterminated string
    Lexical,
    /// A set with more entries than [`Limits::set`] admits, which TLC fails on as an exception
    /// rather than a config error
    OversizedSet,
    /// Anything else, such as a number outside TLC's 32-bit integers
    General,
}

impl ErrorKind {
    /// TLC's message code for the kind: `EC.CFG_ERROR_READING_FILE` (5001),
    /// `CFG_MISSING_ID` (5003), `CFG_TWICE_KEYWORD` (5004), `CFG_EXPECTED_SYMBOL` (5006),
    /// `CFG_LEXICAL_ERROR` (5007), `EC.GENERAL` (1000) for an oversized set and otherwise
    /// `CFG_GENERAL` (5002)
    pub fn tlc_code(self) -> u16 {
        match self {
            ErrorKind::Unreadable => 5001,
            ErrorKind::General => 5002,
            ErrorKind::MissingName => 5003,
            ErrorKind::Twice => 5004,
            ErrorKind::Expected => 5006,
            ErrorKind::Lexical => 5007,
            ErrorKind::OversizedSet => 1000,
        }
    }
}

/// Why a config cannot be read: where and what, and which kind of mistake it is
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub kind: ErrorKind,
    pub diagnostic: Diagnostic,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.diagnostic.fmt(f)
    }
}

impl std::error::Error for Error {}

impl From<Error> for Diagnostic {
    fn from(e: Error) -> Self {
        e.diagnostic
    }
}

/// What TLC reports, after `Parsing or semantic analysis failed.`, when SANY rejects the module
/// it generates for the `_POSSIBLE` predicates, as it does for a name given twice
pub const POSSIBLE_ANALYSIS_FAILED: &str =
    "_POSSIBLE: semantic analysis of generated module failed";

/// Parses the config text `src`; `file` names it in errors
pub fn parse(file: &str, src: &str) -> Result<Config, Error> {
    parse_with_range(file, src, i64::from(i32::MIN)..=i64::from(i32::MAX))
}

/// Parse signed numerals within the checker's integer range
pub fn parse_with_range(
    file: &str,
    src: &str,
    integers: std::ops::RangeInclusive<i64>,
) -> Result<Config, Error> {
    let limits = Limits {
        integers,
        set: &|_| Ok(()),
    };
    parse_within(file, src, limits)
}

/// The bounds TLC enforces on the values of a config as it reads them
#[derive(Clone)]
pub struct Limits<'a> {
    pub integers: std::ops::RangeInclusive<i64>,
    /// Whether a set may hold this many entries, repeats included, or what TLC says of it. Asked
    /// as each entry is read, so an error earlier in the text stands and one later is not reached
    pub set: &'a dyn Fn(u64) -> Result<(), String>,
}

/// Parses the config text `src` within `limits`
pub fn parse_within(file: &str, src: &str, limits: Limits<'_>) -> Result<Config, Error> {
    let at = |e: Fault| Error {
        kind: e.kind,
        diagnostic: Diagnostic::new(Phase::Config, file.to_owned(), Some(e.range), e.message),
    };
    let (tokens, lexical) = lex(src);
    let parsed = Parser {
        limits,
        tokens,
        pos: 0,
        config: Config::default(),
    }
    .config();
    // TLC lexes as it parses, so an error before the one the lexer meets is the one it
    // reports, and the parser's reaching the lexical error is the lexical error
    match (parsed, lexical) {
        (Ok(config), None) => Ok(config),
        (Err(e), Some(l)) if e.range != l.range => Err(at(e)),
        (Ok(_) | Err(_), Some(l)) => Err(at(l)),
        (Err(e), None) => Err(at(e)),
    }
}

/// Reads and parses the config in `path`, named in errors by its file name
pub fn parse_file(path: &Path) -> Result<Config, Error> {
    parse_file_with_range(path, i64::from(i32::MIN)..=i64::from(i32::MAX))
}

/// Read a configuration with the checker's signed numeral range
pub fn parse_file_with_range(
    path: &Path,
    integers: std::ops::RangeInclusive<i64>,
) -> Result<Config, Error> {
    let file = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let src = std::fs::read_to_string(path).map_err(|err| Error {
        kind: ErrorKind::Unreadable,
        diagnostic: Diagnostic::new(
            Phase::Config,
            file.clone(),
            None,
            format!("cannot read {}: {err}", path.display()),
        ),
    })?;
    parse_with_range(&file, &src, integers)
}

/// A token's kind
#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Num(String),
    Str(String),
    /// `=`, `<-`, `[`, `]`, `{`, `}`, `(`, `)`, `,`, `!`, `<<`, `>>` and `-`
    Sym(&'static str),
    Eof,
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Ident(s) | Tok::Num(s) => f.write_str(s),
            Tok::Str(s) => write!(f, "{s:?}"),
            Tok::Sym(s) => f.write_str(s),
            Tok::Eof => f.write_str("the end of the file"),
        }
    }
}

struct Token {
    tok: Tok,
    range: Range,
}

const SYMBOLS: &[&str] = &[
    "<<", ">>", "<-", "=", "[", "]", "{", "}", "(", ")", ",", "!", "-",
];

/// A mistake the lexer or parser found
struct Fault {
    range: Range,
    message: String,
    kind: ErrorKind,
}

fn fault(range: Range, message: impl Into<String>, kind: ErrorKind) -> Fault {
    Fault {
        range,
        message: message.into(),
        kind,
    }
}

/// The tokens of `src`, ending at the end of the file or where a lexical error, also given,
/// stops it
fn lex(src: &str) -> (Vec<Token>, Option<Fault>) {
    let mut out = Vec::new();
    let (end, fault) = match lex_into(src, &mut out) {
        Ok(end) => (end, None),
        Err(f) => (f.range, Some(f)),
    };
    out.push(Token {
        tok: Tok::Eof,
        range: end,
    });
    (out, fault)
}

/// Pushes the tokens of `src` onto `out` up to its end, whose place it gives, or up to a
/// lexical error
fn lex_into(src: &str, out: &mut Vec<Token>) -> Result<Range, Fault> {
    let chars: Vec<char> = src.chars().collect();
    let (mut i, mut line, mut col) = (0usize, 1u32, 1u32);
    let at = |line: u32, col: u32, end: u32| Range {
        begin_line: line,
        begin_col: col,
        end_line: line,
        end_col: end,
    };
    // advances over chars[i..j], tracking the line and column
    let advance = |i: &mut usize, j: usize, line: &mut u32, col: &mut u32| {
        while *i < j {
            if chars[*i] == '\n' {
                *line += 1;
                *col = 1;
            } else {
                *col += 1;
            }
            *i += 1;
        }
    };
    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        // TLC's lexer skips ASCII whitespace only, so a nonbreaking space is an error there
        if c.is_ascii_whitespace() {
            let j = i + 1;
            advance(&mut i, j, &mut line, &mut col);
        } else if c == '\\' && next == Some('*') {
            let end = chars[i..]
                .iter()
                .position(|&c| c == '\n')
                .map_or(chars.len(), |n| i + n);
            advance(&mut i, end, &mut line, &mut col);
        } else if c == '(' && next == Some('*') {
            let (start_line, start_col) = (line, col);
            let mut depth = 0usize;
            let mut j = i;
            loop {
                match (chars.get(j), chars.get(j + 1)) {
                    (Some('('), Some('*')) => {
                        depth += 1;
                        j += 2;
                    }
                    (Some('*'), Some(')')) => {
                        depth -= 1;
                        j += 2;
                        if depth == 0 {
                            break;
                        }
                    }
                    (Some(_), _) => j += 1,
                    (None, _) => {
                        return Err(fault(
                            at(start_line, start_col, start_col + 1),
                            "unterminated comment",
                            ErrorKind::Lexical,
                        ));
                    }
                }
            }
            advance(&mut i, j, &mut line, &mut col);
        } else if c.is_ascii_alphanumeric() || c == '_' {
            let mut j = i;
            while j < chars.len() && (chars[j].is_ascii_alphanumeric() || chars[j] == '_') {
                j += 1;
            }
            let text: String = chars[i..j].iter().collect();
            let tok = if text.bytes().all(|b| b.is_ascii_digit()) {
                Tok::Num(text)
            } else {
                Tok::Ident(text)
            };
            let width = (j - i) as u32;
            out.push(Token {
                tok,
                range: at(line, col, col + width - 1),
            });
            advance(&mut i, j, &mut line, &mut col);
        } else if c == '"' {
            let (start_line, start_col) = (line, col);
            let mut j = i + 1;
            let mut s = String::new();
            loop {
                match chars.get(j) {
                    Some('"') => break,
                    Some('\\') => {
                        // the string is on one line, so its characters are columns
                        let at_col = start_col + (j - i) as u32;
                        return Err(fault(
                            at(start_line, at_col, at_col),
                            "escape sequences are not supported in strings",
                            ErrorKind::Lexical,
                        ));
                    }
                    Some('\n') | None => {
                        return Err(fault(
                            at(start_line, start_col, start_col),
                            "unterminated string",
                            ErrorKind::Lexical,
                        ));
                    }
                    Some(&other) => {
                        s.push(other);
                        j += 1;
                    }
                }
            }
            let width = (j + 1 - i) as u32;
            out.push(Token {
                tok: Tok::Str(s),
                range: at(line, col, col + width - 1),
            });
            let end = j + 1;
            advance(&mut i, end, &mut line, &mut col);
        } else if let Some(op) = operator_at(&chars, i) {
            let width = op.chars().count() as u32;
            out.push(Token {
                tok: Tok::Ident(op.to_owned()),
                range: at(line, col, col + width - 1),
            });
            let j = i + op.chars().count();
            advance(&mut i, j, &mut line, &mut col);
        } else if let Some(sym) = SYMBOLS.iter().find(|s| starts_with(&chars, i, s)) {
            let width = sym.len() as u32;
            out.push(Token {
                tok: Tok::Sym(sym),
                range: at(line, col, col + width - 1),
            });
            let j = i + sym.len();
            advance(&mut i, j, &mut line, &mut col);
        } else {
            return Err(fault(
                at(line, col, col),
                format!("unexpected character {c:?}"),
                ErrorKind::Lexical,
            ));
        }
    }
    Ok(at(line, col, col))
}

fn starts_with(chars: &[char], i: usize, s: &str) -> bool {
    s.chars()
        .enumerate()
        .all(|(k, ch)| chars.get(i + k) == Some(&ch))
}

/// The operator symbol at `i`, such as `++` or `\oplus`, which TLC reads as a name: the
/// longest spelling of an operator there, when it is longer than any of the config's own
/// symbols there
fn operator_at(chars: &[char], i: usize) -> Option<&'static str> {
    let symbol = SYMBOLS
        .iter()
        .filter(|s| starts_with(chars, i, s))
        .map(|s| s.len())
        .max()
        .unwrap_or(0);
    crate::ops::spellings()
        .filter(|op| !op.starts_with(|c: char| c.is_alphanumeric() || c == '$'))
        .filter(|op| starts_with(chars, i, op))
        // a backslash operator ends where its word does, so `\opluss` is not `\oplus`
        .filter(|op| {
            !(op.starts_with('\\') && op[1..].starts_with(char::is_alphabetic))
                || !chars
                    .get(i + op.chars().count())
                    .is_some_and(|c| c.is_ascii_alphanumeric())
        })
        .max_by_key(|op| op.chars().count())
        .filter(|op| op.chars().count() > symbol)
}

/// The sections a keyword opens
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Section {
    Constants,
    Init,
    Next,
    Specification,
    Invariants,
    Properties,
    Constraints,
    ActionConstraints,
    Symmetry,
    View,
    Alias,
    Postcondition,
    Periodic,
    RlReward,
    Possible,
    CheckDeadlock,
}

impl Section {
    /// Whether the section holds one name and may be given once
    fn takes_one(self) -> bool {
        matches!(
            self,
            Section::Init
                | Section::Next
                | Section::Specification
                | Section::Symmetry
                | Section::View
                | Section::Alias
                | Section::Periodic
                | Section::RlReward
                | Section::CheckDeadlock
        )
    }
}

fn section(keyword: &str) -> Option<Section> {
    Some(match keyword {
        "CONSTANT" | "CONSTANTS" => Section::Constants,
        "INIT" => Section::Init,
        "NEXT" => Section::Next,
        "SPECIFICATION" => Section::Specification,
        "INVARIANT" | "INVARIANTS" => Section::Invariants,
        "PROPERTY" | "PROPERTIES" => Section::Properties,
        "CONSTRAINT" | "CONSTRAINTS" => Section::Constraints,
        "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => Section::ActionConstraints,
        "SYMMETRY" => Section::Symmetry,
        "VIEW" => Section::View,
        "ALIAS" => Section::Alias,
        "POSTCONDITION" | "POSTCONDITIONS" => Section::Postcondition,
        "_PERIODIC" => Section::Periodic,
        "_RL_REWARD" => Section::RlReward,
        "_POSSIBLE" => Section::Possible,
        "CHECK_DEADLOCK" => Section::CheckDeadlock,
        _ => return None,
    })
}

struct Parser<'a> {
    limits: Limits<'a>,
    tokens: Vec<Token>,
    pos: usize,
    config: Config,
}

impl Parser<'_> {
    fn peek(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn peek_at(&self, k: usize) -> &Tok {
        &self.tokens[(self.pos + k).min(self.tokens.len() - 1)].tok
    }

    fn bump(&mut self) -> &Token {
        let t = &self.tokens[self.pos];
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        t
    }

    fn unexpected<T>(&self, wanted: &str) -> Result<T, Fault> {
        self.unexpected_as(wanted, ErrorKind::Expected)
    }

    fn unexpected_as<T>(&self, wanted: &str, kind: ErrorKind) -> Result<T, Fault> {
        let t = self.peek();
        Err(fault(
            t.range,
            format!("expected {wanted}, found {}", t.tok),
            kind,
        ))
    }

    fn is(&self, sym: &str) -> bool {
        matches!(self.peek().tok, Tok::Sym(s) if s == sym)
    }

    fn expect(&mut self, sym: &str) -> Result<(), Fault> {
        if self.is(sym) {
            self.bump();
            Ok(())
        } else {
            self.unexpected(&format!("`{sym}`"))
        }
    }

    fn name(&mut self) -> Result<Name, Fault> {
        match &self.peek().tok {
            Tok::Ident(s) => {
                let name = Name {
                    name: s.clone(),
                    range: self.peek().range,
                };
                self.bump();
                Ok(name)
            }
            _ => self.unexpected("a name"),
        }
    }

    fn config(mut self) -> Result<Config, Fault> {
        let mut current: Option<Section> = None;
        let mut given: Vec<Section> = Vec::new();
        // the single-name section just read, after which only a keyword may follow
        let mut closed: Option<String> = None;
        loop {
            let token = self.peek();
            let range = token.range;
            match &token.tok {
                Tok::Eof => return Ok(self.config),
                Tok::Ident(word) if section(word).is_some() => {
                    let opened = section(word).expect("checked above");
                    let keyword = word.clone();
                    self.bump();
                    if opened.takes_one() {
                        // TLC reads the section's value before it finds the section repeated,
                        // so a bad value is the error it reports
                        self.single(opened, &keyword)?;
                        if given.contains(&opened) {
                            return Err(fault(
                                range,
                                format!("the section {keyword} is given twice"),
                                ErrorKind::Twice,
                            ));
                        }
                        given.push(opened);
                        current = None;
                        closed = Some(keyword);
                    } else {
                        current = Some(opened);
                        closed = None;
                    }
                }
                Tok::Ident(word) if word == "TYPE" || word == "TYPE_CONSTRAINT" => {
                    // TLC no longer reads it as a keyword
                    return Err(fault(
                        range,
                        format!("the {word} section is not supported"),
                        ErrorKind::Expected,
                    ));
                }
                Tok::Ident(_) => match current {
                    None => {
                        return match &closed {
                            Some(k) if k == "CHECK_DEADLOCK" => {
                                self.unexpected("a section keyword after CHECK_DEADLOCK's value")
                            }
                            Some(k) => {
                                self.unexpected(&format!("a section keyword after {k}'s name"))
                            }
                            None => self.unexpected("a section keyword such as INIT or CONSTANTS"),
                        };
                    }
                    Some(Section::Constants) => {
                        let entry = self.constant()?;
                        self.config.constants.push(entry);
                    }
                    Some(s) => {
                        let name = self.name()?;
                        let config = &mut self.config;
                        match s {
                            Section::Invariants => config.invariants.push(name),
                            Section::Properties => config.properties.push(name),
                            Section::Constraints => config.constraints.push(name),
                            Section::ActionConstraints => config.action_constraints.push(name),
                            Section::Postcondition => config.postconditions.push(name),
                            Section::Possible => config.possible.push(name),
                            _ => unreachable!("a single-name section is read whole"),
                        }
                    }
                },
                _ => return self.unexpected("a name or a section keyword"),
            }
        }
    }

    /// The one entry of a single-name section, after its keyword
    fn single(&mut self, section: Section, keyword: &str) -> Result<(), Fault> {
        // TLC takes the next name even when it is a keyword, as in `INIT NEXT`
        let name = match &self.peek().tok {
            Tok::Ident(_) => self.name()?,
            // TLC wants TRUE or FALSE after CHECK_DEADLOCK, and a name after the rest
            Tok::Eof => {
                return self
                    .unexpected_as(&format!("a name after {keyword}"), ErrorKind::MissingName);
            }
            _ if section == Section::CheckDeadlock => {
                return self.unexpected(&format!("a name after {keyword}"));
            }
            _ => {
                return self
                    .unexpected_as(&format!("a name after {keyword}"), ErrorKind::MissingName);
            }
        };
        let config = &mut self.config;
        match section {
            Section::Init => config.init = Some(name),
            Section::Next => config.next = Some(name),
            Section::Specification => config.specification = Some(name),
            Section::Symmetry => config.symmetry = Some(name),
            Section::View => config.view = Some(name),
            Section::Alias => config.alias = Some(name),
            Section::Periodic => config.periodic = Some(name),
            Section::RlReward => config.rl_reward = Some(name),
            Section::CheckDeadlock => {
                config.deadlock = Some(match name.as_str() {
                    "TRUE" => true,
                    "FALSE" => false,
                    _ => {
                        return Err(fault(
                            name.range,
                            format!("CHECK_DEADLOCK takes TRUE or FALSE, not {}", name.name),
                            ErrorKind::Expected,
                        ));
                    }
                });
            }
            _ => unreachable!("only single-name sections are read here"),
        }
        Ok(())
    }

    /// `[M]` before a value or a replacement's name
    fn scope(&mut self) -> Result<Option<Name>, Fault> {
        let scoped = self.is("[")
            && matches!(self.peek_at(1), Tok::Ident(_))
            && matches!(self.peek_at(2), Tok::Sym("]"));
        if !scoped {
            return Ok(None);
        }
        self.bump();
        let module = self.name()?;
        self.bump();
        Ok(Some(module))
    }

    /// A name that may be qualified, `I!D`, as an entry's left side
    fn qualified(&mut self) -> Result<Name, Fault> {
        let mut name = self.name()?;
        while self.is("!") {
            self.bump();
            let part = self.name()?;
            name.name.push('!');
            name.name.push_str(&part.name);
            name.range.end_line = part.range.end_line;
            name.range.end_col = part.range.end_col;
        }
        Ok(name)
    }

    fn constant(&mut self) -> Result<Constant, Fault> {
        let name = self.qualified()?;
        if self.is("(") {
            self.bump();
            let mut args = vec![self.value()?];
            while self.is(",") {
                self.bump();
                args.push(self.value()?);
            }
            self.expect(")")?;
            self.expect("=")?;
            let module = self.scope()?;
            let value = self.value()?;
            return Ok(Constant::Point {
                name,
                args,
                module,
                value,
            });
        }
        if self.is("<-") {
            self.bump();
            let module = self.scope()?;
            // TLC reads a number here as a name, which then names no definition
            let by = match &self.peek().tok {
                Tok::Num(digits) => {
                    let by = Name {
                        name: digits.clone(),
                        range: self.peek().range,
                    };
                    self.bump();
                    by
                }
                _ => self.name()?,
            };
            return Ok(Constant::Replace { name, module, by });
        }
        self.expect("=")?;
        let module = self.scope()?;
        let value = self.value()?;
        Ok(Constant::Value {
            name,
            module,
            value,
        })
    }

    fn value(&mut self) -> Result<Value, Fault> {
        let range = self.peek().range;
        match self.peek().tok.clone() {
            Tok::Num(digits) => {
                self.bump();
                int(&self.limits.integers, &digits, false, range)
            }
            Tok::Sym("-") => {
                self.bump();
                match self.peek().tok.clone() {
                    Tok::Num(digits) => {
                        let end = self.peek().range;
                        self.bump();
                        let span = Range {
                            end_line: end.end_line,
                            end_col: end.end_col,
                            ..range
                        };
                        int(&self.limits.integers, &digits, true, span)
                    }
                    _ => self.unexpected("a number after `-`"),
                }
            }
            Tok::Str(s) => {
                self.bump();
                Ok(Value::Str(s))
            }
            Tok::Ident(s) => {
                self.bump();
                Ok(match s.as_str() {
                    "TRUE" => Value::Bool(true),
                    "FALSE" => Value::Bool(false),
                    _ => Value::Model(s),
                })
            }
            Tok::Sym("{") => {
                let admits = self.limits.set;
                self.values("}", admits).map(Value::Set)
            }
            Tok::Sym("<<") => self.values(">>", &|_| Ok(())).map(Value::Tuple),
            _ => self.unexpected("a value"),
        }
    }

    /// The values of a set or tuple after its opening symbol, up to and with `close`, as long
    /// as it `admits` their number
    fn values(
        &mut self,
        close: &str,
        admits: &dyn Fn(u64) -> Result<(), String>,
    ) -> Result<Vec<Value>, Fault> {
        self.bump();
        let mut items = Vec::new();
        if !self.is(close) {
            loop {
                let range = self.peek().range;
                items.push(self.value()?);
                admits(items.len() as u64)
                    .map_err(|why| fault(range, why, ErrorKind::OversizedSet))?;
                if self.is(",") {
                    self.bump();
                } else if self.is(close) {
                    break;
                } else {
                    return self.unexpected(&format!("`,` or `{close}` in a value"));
                }
            }
        }
        self.bump();
        Ok(items)
    }
}

/// The numeral a cfg error rejects for lying outside the selected integer range, which TLC fails on
/// as it reads the cfg
pub fn out_of_range_numeral(d: &Diagnostic) -> Option<&str> {
    let (numeral, why) = d.message.strip_prefix("the number ")?.split_once(' ')?;
    (why.starts_with("is larger than TLC's largest")
        || why.starts_with("is smaller than TLC's smallest"))
    .then_some(numeral)
}

/// The integer `digits`, negated when `negative`, if it is within the selected range
fn int(
    integers: &std::ops::RangeInclusive<i64>,
    digits: &str,
    negative: bool,
    range: Range,
) -> Result<Value, Fault> {
    let sign = if negative { "-" } else { "" };
    format!("{sign}{digits}")
        .parse::<i64>()
        .ok()
        .filter(|n| integers.contains(n))
        .map(Value::Int)
        .ok_or_else(|| {
            let bound = if negative {
                integers.start()
            } else {
                integers.end()
            };
            let side = if negative {
                "smaller than TLC's smallest"
            } else {
                "larger than TLC's largest"
            };
            fault(
                range,
                format!("the number {sign}{digits} is {side} integer, {bound}"),
                ErrorKind::General,
            )
        })
}
