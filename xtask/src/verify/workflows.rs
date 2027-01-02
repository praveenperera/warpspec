//! `cargo xtask verify workflows`: structural rules for `.github/workflows/` that actionlint
//! cannot check, such as a job running `cargo` before any step installs a Rust toolchain
//!
//! Each workflow is parsed once into [`Workflow`], whose steps are either a [`StepAction::Uses`]
//! with a parsed [`ActionRef`] or a [`StepAction::Run`] whose script is split into shell commands
//! (quotes, comments, separators and command substitutions understood), so the rules never look
//! at raw YAML or match words inside arguments

use std::fmt;
use std::path::Path;

use color_eyre::eyre::{Context, Result, bail, eyre};
use yaml_rust2::{Yaml, YamlLoader};

/// Actions that install a Rust toolchain when a step uses them
const TOOLCHAIN_ACTIONS: &[&str] = &[
    "dtolnay/rust-toolchain",
    "actions-rust-lang/setup-rust-toolchain",
];

/// A parsed workflow file
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Workflow {
    /// The file, as reported in diagnostics (such as `.github/workflows/ci.yml`)
    pub file: String,
    /// Its jobs, in file order
    pub jobs: Vec<Job>,
}

/// One job of a workflow
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Job {
    /// The job's key under `jobs:`
    pub id: String,
    /// What the job runs
    pub body: JobBody,
}

/// What a job runs: its own steps, or another workflow
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JobBody {
    /// A job with `steps:`, in order
    Steps(Vec<Step>),
    /// A job that calls a reusable workflow with a job-level `uses:`
    Calls(ActionRef),
}

/// One step of a job
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// Its 1-based position in the job
    pub number: usize,
    /// Its `name:`, when it has one
    pub name: Option<String>,
    /// Its `if:` condition, when conditional
    pub condition: Option<Condition>,
    /// What it does
    pub action: StepAction,
}

/// What a step does: GitHub requires exactly one of `uses:` and `run:`
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepAction {
    /// A `uses:` step
    Uses(ActionRef),
    /// A `run:` step
    Run(Script),
}

/// The target of a `uses:`
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActionRef {
    /// An action or workflow in this repository (`./...`)
    Local(String),
    /// A Docker image (`docker://...`)
    Docker(String),
    /// An action or reusable workflow in another repository, `owner/repo[/path]@git_ref`
    Remote {
        /// `owner/repo[/path]`
        path: String,
        /// What follows `@`
        git_ref: String,
    },
}

impl ActionRef {
    fn parse(text: &str) -> Result<Self> {
        if let Some(local) = text.strip_prefix("./") {
            return Ok(Self::Local(local.to_string()));
        }
        if let Some(image) = text.strip_prefix("docker://") {
            return Ok(Self::Docker(image.to_string()));
        }
        match text.rsplit_once('@') {
            Some((path, git_ref)) if !path.is_empty() && !git_ref.is_empty() => Ok(Self::Remote {
                path: path.to_string(),
                git_ref: git_ref.to_string(),
            }),
            _ => bail!("`uses: {text}` names no ref after `@`"),
        }
    }

    /// Whether this action installs a Rust toolchain
    pub fn installs_toolchain(&self) -> bool {
        matches!(self, Self::Remote { path, .. } if TOOLCHAIN_ACTIONS.contains(&path.as_str()))
    }

    /// Whether a remote ref is a full commit SHA; local and Docker targets have none
    fn pinned(&self) -> bool {
        match self {
            Self::Remote { git_ref, .. } => is_commit_sha(git_ref),
            Self::Local(_) | Self::Docker(_) => true,
        }
    }
}

impl fmt::Display for ActionRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Local(p) => write!(f, "./{p}"),
            Self::Docker(i) => write!(f, "docker://{i}"),
            Self::Remote { path, git_ref } => write!(f, "{path}@{git_ref}"),
        }
    }
}

fn is_commit_sha(text: &str) -> bool {
    text.len() == 40 && text.bytes().all(|b| b.is_ascii_hexdigit())
}

/// What a simple shell command does, as far as the toolchain rule cares
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RustCommand {
    /// Runs `cargo`, bare or by path
    Cargo,
    /// Runs `rustup toolchain install` or its alias `rustup install`
    InstallToolchain,
}

/// A `run:` script reduced to the commands that matter to the rules, in execution order
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Script {
    /// The first non-blank line, for naming an unnamed step
    pub first_line: String,
    /// The commands that run cargo or install a toolchain, in order; a command substitution
    /// comes before the command whose word holds it, since it runs first
    commands: Vec<RustCommand>,
}

impl Script {
    /// Parses the text of a `run:`
    pub fn parse(text: &str) -> Self {
        let first_line = text
            .lines()
            .map(str::trim)
            .find(|l| !l.is_empty())
            .unwrap_or_default()
            .to_string();
        let mut commands = Vec::new();
        for words in simple_commands(text) {
            classify(&words, &mut commands);
        }
        Self {
            first_line,
            commands,
        }
    }

    /// Whether any command installs a Rust toolchain
    pub fn installs_toolchain(&self) -> bool {
        self.commands.contains(&RustCommand::InstallToolchain)
    }
}

/// Splits shell text into simple commands, each a list of words with quotes removed
///
/// Quoted text stays inside one word, so `echo "cargo build"` is one command whose argument is
/// `cargo build`. A command substitution (`$(...)` or backticks) outside single quotes, including
/// one inside a parameter expansion such as `${V:-$(cargo -V)}`, is split into commands of its
/// own, placed before the command that holds it. Redirections such as `2>/dev/null` or `&>log`
/// are dropped with their targets, so they never pose as the command word. A heredoc's body
/// (`<<` or `<<-`) is never split as commands: a quoted delimiter's body is skipped whole, and
/// an unquoted one's yields only its command substitutions, which run before the command it
/// feeds
fn simple_commands(text: &str) -> Vec<Vec<String>> {
    let chars: Vec<char> = text.chars().collect();
    let mut s = Splitter::default();
    s.split(&chars);
    s.end_command();
    s.out
}

#[derive(Default)]
struct Splitter {
    out: Vec<Vec<String>>,
    command: Vec<String>,
    word: Option<String>,
    /// Whether the current word has quoted or escaped text, so `"2">x` passes `2` as an argument
    /// instead of naming a file descriptor
    word_quoted: bool,
    /// Whether the next word is a redirection's target, which is dropped from the command
    redirect_target: bool,
    /// Heredocs opened on the current line, whose bodies start after it
    pending_heredocs: Vec<Heredoc>,
    /// Active `case` statements, so their patterns are not treated as commands
    cases: Vec<CaseState>,
}

/// A heredoc whose body has not been read yet
struct Heredoc {
    /// The word that ends the body, with quotes removed
    delimiter: String,
    /// Whether the delimiter had quotes or escapes, so the body is not expanded
    quoted: bool,
    /// Whether it was opened with `<<-`, so leading tabs are stripped before matching
    strip_tabs: bool,
    /// Where in `out` the command it feeds sits, once that command has ended
    owner: Option<usize>,
}

impl Splitter {
    fn push(&mut self, c: char) {
        self.word.get_or_insert_with(String::new).push(c);
    }

    fn push_str(&mut self, text: &str) {
        self.word.get_or_insert_with(String::new).push_str(text);
    }

    fn in_command_position(&self) -> bool {
        self.command.iter().all(|w| {
            matches!(
                w.as_str(),
                "if" | "then" | "elif" | "else" | "do" | "while" | "until" | "!" | "time"
            )
        })
    }

    fn end_word(&mut self) {
        let quoted = std::mem::take(&mut self.word_quoted);
        let Some(w) = self.word.take() else {
            return;
        };
        if std::mem::take(&mut self.redirect_target) {
            return;
        }
        let cmd_pos = self.in_command_position();
        match self.cases.last_mut() {
            Some(s @ CaseState::Subject) => {
                *s = CaseState::In;
                return;
            }
            Some(s @ CaseState::In) => {
                if !quoted && w == "in" {
                    *s = CaseState::Pattern;
                }
                return;
            }
            Some(CaseState::Pattern) => {
                if !quoted && w == "esac" {
                    self.cases.pop();
                }
                return;
            }
            Some(CaseState::Body) if !quoted && w == "esac" && cmd_pos => {
                self.cases.pop();
                return;
            }
            _ => {}
        }
        if !quoted && w == "case" && cmd_pos {
            self.cases.push(CaseState::Subject);
            return;
        }
        self.command.push(w);
    }

    fn end_command(&mut self) {
        self.end_word();
        // an operator with no target before the command ends names nothing to drop
        self.redirect_target = false;
        let at = self.out.len();
        for h in &mut self.pending_heredocs {
            h.owner.get_or_insert(at);
        }
        if !self.command.is_empty() {
            self.out.push(std::mem::take(&mut self.command));
        }
    }

    /// Splits `inner`, the text of a command substitution, into commands that run before the
    /// current one
    fn substitution(&mut self, inner: &[char]) {
        let mut nested = Self::default();
        nested.split(inner);
        nested.end_command();
        self.out.extend(nested.out);
        // the word holds the substitution's output, which is never a literal command name
        self.push_str("$(...)");
    }

    /// Starts a redirection whose operator begins at `i`, returning the index after the
    /// operator; `fd_prefix` is whether the current word may name its file descriptor, as `2`
    /// does in `2>/dev/null`
    fn redirection(&mut self, chars: &[char], i: usize, fd_prefix: bool) -> usize {
        let fd = fd_prefix
            && !self.redirect_target
            && !self.word_quoted
            && self.word.as_deref().is_some_and(names_fd);
        if fd {
            self.word = None;
            self.word_quoted = false;
        } else {
            // also drops a target directly followed by another operator, as in `>a>b`
            self.end_word();
        }
        let at = |k: usize| chars.get(i + k).copied();
        let heredoc = match (chars[i], at(1), at(2)) {
            ('<', Some('<'), Some('<')) => None,
            ('<', Some('<'), Some('-')) => Some(true),
            ('<', Some('<'), _) => Some(false),
            _ => None,
        };
        if let Some(strip_tabs) = heredoc {
            let (delimiter, quoted, end) = heredoc_word(chars, i + 2 + usize::from(strip_tabs));
            if !delimiter.is_empty() || quoted {
                self.pending_heredocs.push(Heredoc {
                    delimiter,
                    quoted,
                    strip_tabs,
                    owner: None,
                });
            }
            return end;
        }
        let len = match (chars[i], at(1), at(2)) {
            ('<', Some('<'), Some('<' | '-')) | ('&', Some('>'), Some('>')) => 3,
            ('>', Some('>' | '|' | '&'), _) | ('<', Some('<' | '>' | '&'), _) | ('&', _, _) => 2,
            _ => 1,
        };
        self.redirect_target = true;
        i + len
    }

    /// Reads a parameter expansion whose text after `${` starts at `start`, keeping it in the
    /// current word and splitting out the command substitutions inside it; `in_double` is
    /// whether the expansion is inside double quotes, where single quotes are literal. Returns
    /// the index after its closing `}`
    fn parameter_expansion(&mut self, chars: &[char], start: usize, in_double: bool) -> usize {
        self.push_str("${");
        let mut quoted = false;
        let mut i = start;
        while i < chars.len() {
            let c = chars[i];
            let next = chars.get(i + 1).copied();
            match c {
                '\\' => {
                    self.push(c);
                    if let Some(n) = next {
                        self.push(n);
                    }
                    i += 2;
                    continue;
                }
                '\'' if !in_double && !quoted => {
                    let end = find(chars, i + 1, '\'');
                    let literal: String = chars[i..(end + 1).min(chars.len())].iter().collect();
                    self.push_str(&literal);
                    i = end + 1;
                    continue;
                }
                '`' => {
                    let end = backtick_end(chars, i + 1);
                    self.substitution(&unescape_backticks(&chars[i + 1..end]));
                    i = end + 1;
                    continue;
                }
                '$' if next == Some('(') => {
                    let end = paren_end(chars, i + 2);
                    self.substitution(&chars[i + 2..end]);
                    i = end + 1;
                    continue;
                }
                '$' if next == Some('{') => {
                    i = self.parameter_expansion(chars, i + 2, in_double || quoted);
                    continue;
                }
                '"' => quoted = !quoted,
                '}' if !quoted => {
                    self.push(c);
                    return i + 1;
                }
                _ => {}
            }
            self.push(c);
            i += 1;
        }
        i.min(chars.len())
    }

    /// Reads the bodies of the pending heredocs, the lines from `start` on, and returns the
    /// index after the last one's delimiter line
    fn heredoc_bodies(&mut self, chars: &[char], start: usize) -> usize {
        let mut i = start;
        // each body's commands go before the command it feeds, which shifts the later ones
        let mut shift = 0;
        for h in std::mem::take(&mut self.pending_heredocs) {
            let body_start = i;
            let body_end = loop {
                if i >= chars.len() {
                    break chars.len();
                }
                let line_end = find(chars, i, '\n');
                let mut line = &chars[i..line_end];
                if h.strip_tabs {
                    let tabs = line.iter().take_while(|&&c| c == '\t').count();
                    line = &line[tabs..];
                }
                let line_start = i;
                i = line_end + 1;
                if line.iter().copied().eq(h.delimiter.chars()) {
                    break line_start;
                }
            };
            if h.quoted {
                continue;
            }
            let mut nested = Self::default();
            nested.expand_heredoc(&chars[body_start..body_end.min(chars.len())]);
            let at = (h.owner.unwrap_or(self.out.len()) + shift).min(self.out.len());
            shift += nested.out.len();
            self.out.splice(at..at, nested.out);
        }
        i.min(chars.len())
    }

    /// Splits out the command substitutions of an unquoted heredoc's body, whose other text
    /// is data: quotes in it are literal and its lines are never commands
    fn expand_heredoc(&mut self, body: &[char]) {
        let mut i = 0;
        while i < body.len() {
            let next = body.get(i + 1).copied();
            match body[i] {
                '\\' => i += 2,
                '`' => {
                    let end = backtick_end(body, i + 1);
                    self.substitution(&unescape_backticks(&body[i + 1..end]));
                    i = end + 1;
                }
                '$' if next == Some('(') => {
                    let end = paren_end(body, i + 2);
                    self.substitution(&body[i + 2..end]);
                    i = end + 1;
                }
                '$' if next == Some('{') => i = self.parameter_expansion(body, i + 2, true),
                _ => i += 1,
            }
        }
        // the words built from the body are data, not a command
        self.word = None;
    }

    fn split(&mut self, chars: &[char]) {
        let mut i = 0;
        while i < chars.len() {
            let c = chars[i];
            let next = chars.get(i + 1).copied();
            match c {
                '\\' => {
                    match next {
                        // a line continuation joins the lines
                        Some('\n') => {}
                        Some(n) => {
                            self.word_quoted = true;
                            self.push(n);
                        }
                        None => self.push('\\'),
                    }
                    i += 2;
                    continue;
                }
                '\'' => {
                    let end = find(chars, i + 1, '\'');
                    let quoted: String = chars[i + 1..end].iter().collect();
                    self.word_quoted = true;
                    self.push_str(&quoted);
                    i = end + 1;
                    continue;
                }
                '"' => {
                    i = self.double_quoted(chars, i + 1);
                    continue;
                }
                '`' => {
                    let end = backtick_end(chars, i + 1);
                    self.substitution(&unescape_backticks(&chars[i + 1..end]));
                    i = end + 1;
                    continue;
                }
                '$' if next == Some('(') => {
                    let end = paren_end(chars, i + 2);
                    self.substitution(&chars[i + 2..end]);
                    i = end + 1;
                    continue;
                }
                '$' if next == Some('{') => {
                    // a parameter expansion such as `${#ARR}` is part of the word
                    i = self.parameter_expansion(chars, i + 2, false);
                    continue;
                }
                '#' if self.word.is_none() => {
                    i = find(chars, i, '\n');
                    continue;
                }
                '>' | '<' => {
                    i = self.redirection(chars, i, true);
                    continue;
                }
                // `&>` and `&>>` redirect both streams; a lone `&` or `&&` ends the command
                '&' if next == Some('>') => {
                    i = self.redirection(chars, i, false);
                    continue;
                }
                '\n' => {
                    self.end_command();
                    if !self.pending_heredocs.is_empty() {
                        i = self.heredoc_bodies(chars, i + 1);
                        continue;
                    }
                }
                '(' | '|' if self.cases.last() == Some(&CaseState::Pattern) => self.end_word(),
                ')' if self.cases.last() == Some(&CaseState::Pattern) => {
                    self.end_word();
                    if let Some(last) = self.cases.last_mut() {
                        *last = CaseState::Body;
                    }
                }
                ';' if matches!(next, Some(';' | '&'))
                    && self.cases.last() == Some(&CaseState::Body) =>
                {
                    self.end_command();
                    if let Some(last) = self.cases.last_mut() {
                        *last = CaseState::Pattern;
                    }
                    i += 2;
                    if chars.get(i) == Some(&'&') {
                        i += 1;
                    }
                    continue;
                }
                ';' | '&' | '|' | '(' | ')' => self.end_command(),
                // braces group commands only as words of their own; `{a,b}` is a word
                '{' if self.word.is_none() && next.is_none_or(char::is_whitespace) => {
                    self.end_command();
                }
                '}' if self.word.is_none() => self.end_command(),
                c if c.is_whitespace() => self.end_word(),
                c => self.push(c),
            }
            i += 1;
        }
    }

    /// Reads a double-quoted string that starts at `start`, returning the index after its
    /// closing quote
    fn double_quoted(&mut self, chars: &[char], start: usize) -> usize {
        // an empty `""` is still a word
        self.push_str("");
        self.word_quoted = true;
        let mut i = start;
        while i < chars.len() {
            let c = chars[i];
            let next = chars.get(i + 1).copied();
            match c {
                '"' => return i + 1,
                '\\' => {
                    match next {
                        Some('\n') => {}
                        Some(n @ ('"' | '\\' | '$' | '`')) => self.push(n),
                        Some(n) => {
                            self.push('\\');
                            self.push(n);
                        }
                        None => self.push('\\'),
                    }
                    i += 2;
                    continue;
                }
                '`' => {
                    let end = backtick_end(chars, i + 1);
                    self.substitution(&unescape_backticks(&chars[i + 1..end]));
                    i = end + 1;
                    continue;
                }
                '$' if next == Some('(') => {
                    let end = paren_end(chars, i + 2);
                    self.substitution(&chars[i + 2..end]);
                    i = end + 1;
                    continue;
                }
                '$' if next == Some('{') => {
                    i = self.parameter_expansion(chars, i + 2, true);
                    continue;
                }
                c => self.push(c),
            }
            i += 1;
        }
        i
    }
}

/// Whether `word`, written right before a redirection operator, names the file descriptor it
/// redirects: a number, as in `2>`, or a `{name}` variable, as in `{fd}>`
fn names_fd(word: &str) -> bool {
    let digits = !word.is_empty() && word.bytes().all(|b| b.is_ascii_digit());
    let var = word
        .strip_prefix('{')
        .and_then(|w| w.strip_suffix('}'))
        .is_some_and(is_name);
    digits || var
}

/// The index of the first `target` at or after `start`, or the end of the text
fn find(chars: &[char], start: usize, target: char) -> usize {
    chars[start.min(chars.len())..]
        .iter()
        .position(|&c| c == target)
        .map_or(chars.len(), |p| start + p)
}

/// The index of the backtick that closes one opened before `start`, or the end of the text
fn backtick_end(chars: &[char], start: usize) -> usize {
    let mut i = start;
    while i < chars.len() {
        match chars[i] {
            '\\' => i += 2,
            '`' => return i,
            _ => i += 1,
        }
    }
    chars.len()
}

/// Backtick text with its `` \` ``, `\\` and `\$` escapes resolved
fn unescape_backticks(chars: &[char]) -> Vec<char> {
    let mut out = Vec::with_capacity(chars.len());
    let mut i = 0;
    while i < chars.len() {
        match (chars[i], chars.get(i + 1)) {
            ('\\', Some(&n @ ('`' | '\\' | '$'))) => {
                out.push(n);
                i += 2;
            }
            (c, _) => {
                out.push(c);
                i += 1;
            }
        }
    }
    out
}

/// A heredoc's delimiter word starting at or after `start` (past blanks): its text with quotes
/// and escapes removed, whether it had any, and the index after it
fn heredoc_word(chars: &[char], start: usize) -> (String, bool, usize) {
    let mut i = start;
    while matches!(chars.get(i), Some(' ' | '\t')) {
        i += 1;
    }
    let mut word = String::new();
    let mut quoted = false;
    while let Some(&c) = chars.get(i) {
        match c {
            '\\' => {
                quoted = true;
                if let Some(&n) = chars.get(i + 1) {
                    word.push(n);
                }
                i += 2;
            }
            '\'' => {
                quoted = true;
                let end = find(chars, i + 1, '\'');
                word.extend(&chars[i + 1..end]);
                i = end + 1;
            }
            '"' => {
                quoted = true;
                i += 1;
                while let Some(&c) = chars.get(i) {
                    match c {
                        '"' => break,
                        '\\' if matches!(chars.get(i + 1), Some('"' | '\\' | '$' | '`')) => {
                            word.push(chars[i + 1]);
                            i += 2;
                            continue;
                        }
                        c => word.push(c),
                    }
                    i += 1;
                }
                i += 1;
            }
            c if c.is_whitespace() || ";&|<>()".contains(c) => break,
            c => {
                word.push(c);
                i += 1;
            }
        }
    }
    (word, quoted, i.min(chars.len()))
}

/// Where a `case` is, so its patterns are neither treated as commands nor allowed to close a
/// command substitution early
#[derive(Clone, Copy, PartialEq, Eq)]
enum CaseState {
    /// Right after `case`, reading the subject word
    Subject,
    /// Past `case WORD`, expecting `in`
    In,
    /// Reading a pattern, which a `)` ends
    Pattern,
    /// Reading a pattern's commands, which `;;`, `;&` or `;;&` ends
    Body,
}

/// The index of the `)` that closes a `$(` opened before `start`, or the end of the text.
/// Quoted text, comments, parameter expansions, nested substitutions inside double quotes and
/// backticks, and the patterns of a `case` are skipped
fn paren_end(chars: &[char], start: usize) -> usize {
    let mut depth = 1usize;
    let mut cases: Vec<CaseState> = Vec::new();
    // whether the next word is in command position, where `case` and `esac` are keywords
    let mut command_start = true;
    let mut word: Option<String> = None;
    let mut word_quoted = false;
    let finish_word = |word: &mut Option<String>,
                       word_quoted: &mut bool,
                       cases: &mut Vec<CaseState>,
                       command_start: &mut bool| {
        let quoted = std::mem::take(word_quoted);
        let Some(w) = word.take() else {
            return;
        };
        match cases.last_mut() {
            Some(s @ CaseState::Subject) => {
                *s = CaseState::In;
                return;
            }
            Some(s @ CaseState::In) => {
                if !quoted && w == "in" {
                    *s = CaseState::Pattern;
                }
                return;
            }
            Some(CaseState::Pattern) => {
                if !quoted && w == "esac" {
                    cases.pop();
                }
                return;
            }
            Some(CaseState::Body) if !quoted && w == "esac" && *command_start => {
                cases.pop();
                return;
            }
            _ => {}
        }
        if !quoted && w == "case" && *command_start {
            cases.push(CaseState::Subject);
            return;
        }
        *command_start = !quoted
            && matches!(
                w.as_str(),
                "then" | "do" | "else" | "elif" | "if" | "while" | "until" | "!" | "time" | "{"
            );
    };

    let mut i = start;
    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        match c {
            '\\' => {
                if next != Some('\n') {
                    word_quoted = true;
                    word.get_or_insert_with(String::new);
                }
                i += 2;
                continue;
            }
            '\'' => {
                word_quoted = true;
                word.get_or_insert_with(String::new);
                i = find(chars, i + 1, '\'') + 1;
                continue;
            }
            '"' => {
                word_quoted = true;
                word.get_or_insert_with(String::new);
                i = double_quote_end(chars, i + 1);
                continue;
            }
            '`' => {
                word_quoted = true;
                word.get_or_insert_with(String::new);
                i = backtick_end(chars, i + 1) + 1;
                continue;
            }
            '$' if next == Some('(') => {
                word_quoted = true;
                word.get_or_insert_with(String::new);
                i = paren_end(chars, i + 2) + 1;
                continue;
            }
            '$' if next == Some('{') => {
                word_quoted = true;
                word.get_or_insert_with(String::new);
                i = parameter_expansion_end(chars, i + 2, false);
                continue;
            }
            '#' if word.is_none() => {
                i = find(chars, i, '\n');
                continue;
            }
            '(' => {
                finish_word(&mut word, &mut word_quoted, &mut cases, &mut command_start);
                if cases.last() != Some(&CaseState::Pattern) {
                    depth += 1;
                    command_start = true;
                }
            }
            ')' => {
                finish_word(&mut word, &mut word_quoted, &mut cases, &mut command_start);
                if let Some(last @ CaseState::Pattern) = cases.last_mut() {
                    *last = CaseState::Body;
                    command_start = true;
                } else {
                    depth -= 1;
                    if depth == 0 {
                        return i;
                    }
                    command_start = false;
                }
            }
            ';' => {
                finish_word(&mut word, &mut word_quoted, &mut cases, &mut command_start);
                if matches!(next, Some(';' | '&'))
                    && let Some(last @ CaseState::Body) = cases.last_mut()
                {
                    *last = CaseState::Pattern;
                    i += 2;
                    if chars.get(i) == Some(&'&') {
                        i += 1;
                    }
                    continue;
                }
                if cases.last() != Some(&CaseState::Pattern) {
                    command_start = true;
                }
            }
            '&' | '|' | '\n' => {
                finish_word(&mut word, &mut word_quoted, &mut cases, &mut command_start);
                if cases.last() != Some(&CaseState::Pattern) {
                    command_start = true;
                }
            }
            c if c.is_whitespace() => {
                finish_word(&mut word, &mut word_quoted, &mut cases, &mut command_start);
            }
            c => {
                word.get_or_insert_with(String::new).push(c);
            }
        }
        i += 1;
    }
    chars.len()
}

/// The index after the `}` that closes a `${...}` parameter expansion starting at `start`,
/// skipping nested expansions, quotes and command substitutions, or the end of the text
fn parameter_expansion_end(chars: &[char], start: usize, in_double: bool) -> usize {
    let mut quoted = false;
    let mut i = start;
    while i < chars.len() {
        let next = chars.get(i + 1).copied();
        match chars[i] {
            '\\' => {
                i += 2;
                continue;
            }
            '\'' if !in_double && !quoted => {
                i = find(chars, i + 1, '\'') + 1;
                continue;
            }
            '`' => {
                i = backtick_end(chars, i + 1) + 1;
                continue;
            }
            '$' if next == Some('(') => {
                i = paren_end(chars, i + 2) + 1;
                continue;
            }
            '$' if next == Some('{') => {
                i = parameter_expansion_end(chars, i + 2, in_double || quoted);
                continue;
            }
            '"' => quoted = !quoted,
            '}' if !quoted => return i + 1,
            _ => {}
        }
        i += 1;
    }
    chars.len()
}

/// The index after the `"` that closes a double-quoted string starting at `start`, skipping
/// command substitutions and parameter expansions inside it, or the end of the text
fn double_quote_end(chars: &[char], start: usize) -> usize {
    let mut i = start;
    while i < chars.len() {
        match chars[i] {
            '"' => return i + 1,
            '\\' => i += 2,
            '`' => i = backtick_end(chars, i + 1) + 1,
            '$' if chars.get(i + 1) == Some(&'(') => i = paren_end(chars, i + 2) + 1,
            '$' if chars.get(i + 1) == Some(&'{') => {
                i = parameter_expansion_end(chars, i + 2, true);
            }
            _ => i += 1,
        }
    }
    chars.len()
}

/// Whether `word` is a `NAME=VALUE` assignment
fn is_assignment(word: &str) -> bool {
    word.split_once('=').is_some_and(|(name, _)| is_name(name))
}

/// Whether `name` is a shell variable name
fn is_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// The flags a wrapper command takes, for [`skip_flags`]
#[derive(Clone, Copy, Default)]
struct Flags<'a> {
    /// Long flags that take the next word as their argument, such as `--user`
    long_with_arg: &'a [&'a str],
    /// Short flag letters that take an argument, attached (`-uroot`) or as the next word
    short_with_arg: &'a str,
    /// Whether `+` also starts a flag, as in `bash +o errexit`
    plus: bool,
}

/// `words` past its leading flags. Short flags may be bundled (`-euo pipefail`): a letter that
/// takes an argument takes the rest of its word, or the next word when it ends the bundle
fn skip_flags<'w>(mut words: &'w [String], flags: Flags) -> &'w [String] {
    while let Some((first, tail)) = words.split_first() {
        if first == "--" {
            return tail;
        }
        let Some(bundle) = first
            .strip_prefix('-')
            .or_else(|| first.strip_prefix('+').filter(|_| flags.plus))
            .filter(|b| !b.is_empty())
        else {
            break;
        };
        let takes_next = if first.starts_with("--") {
            flags.long_with_arg.contains(&first.as_str())
        } else {
            bundle
                .char_indices()
                .find(|(_, c)| flags.short_with_arg.contains(*c))
                .is_some_and(|(k, c)| k + c.len_utf8() == bundle.len())
        };
        words = if takes_next {
            tail.get(1..).unwrap_or_default()
        } else {
            tail
        };
    }
    words
}

/// Whether `flag` is a short-flag bundle holding any of `letters`
fn short_flag_has(flag: &str, letters: &[char]) -> bool {
    !flag.starts_with("--") && flag.strip_prefix('-').is_some_and(|b| b.contains(letters))
}

/// The last `/`-separated part of a command, so `/usr/bin/env` is `env`
fn basename(command: &str) -> &str {
    command.rsplit('/').next().unwrap_or(command)
}

/// The command a simple command runs and its arguments, past shell keywords, assignments and
/// wrappers such as `env` or `timeout`, bare or by path; `None` when it runs nothing, such as
/// `command -v cargo`
fn command_word(mut words: &[String]) -> Option<(&str, &[String])> {
    loop {
        let (first, tail) = words.split_first()?;
        if matches!(
            first.as_str(),
            "if" | "then" | "elif" | "else" | "do" | "while" | "until" | "!"
        ) || is_assignment(first)
        {
            words = tail;
            continue;
        }
        words = match basename(first) {
            "nohup" => tail,
            "env" => skip_flags(
                tail,
                Flags {
                    long_with_arg: &["--unset", "--chdir"],
                    short_with_arg: "uC",
                    ..Flags::default()
                },
            ),
            "command" => {
                let rest = skip_flags(tail, Flags::default());
                // `command -v` and `-V`, bundled or not, describe a command instead of running it
                let flags = &tail[..tail.len() - rest.len()];
                if flags.iter().any(|f| short_flag_has(f, &['v', 'V'])) {
                    return None;
                }
                rest
            }
            "exec" => skip_flags(
                tail,
                Flags {
                    short_with_arg: "a",
                    ..Flags::default()
                },
            ),
            "time" => skip_flags(
                tail,
                Flags {
                    long_with_arg: &["--output", "--format"],
                    short_with_arg: "of",
                    ..Flags::default()
                },
            ),
            "nice" => skip_flags(
                tail,
                Flags {
                    long_with_arg: &["--adjustment"],
                    short_with_arg: "n",
                    ..Flags::default()
                },
            ),
            // the first word past the flags is the duration
            "timeout" => skip_flags(
                tail,
                Flags {
                    long_with_arg: &["--kill-after", "--signal"],
                    short_with_arg: "ks",
                    ..Flags::default()
                },
            )
            .get(1..)
            .unwrap_or_default(),
            "sudo" => skip_flags(
                tail,
                Flags {
                    long_with_arg: &[
                        "--user",
                        "--group",
                        "--close-from",
                        "--prompt",
                        "--role",
                        "--type",
                        "--host",
                        "--chdir",
                        "--other-user",
                        "--command-timeout",
                    ],
                    short_with_arg: "ugCprthDUT",
                    ..Flags::default()
                },
            ),
            _ => return Some((first, tail)),
        };
    }
}

/// Appends what `words`, one simple command, does to `out`
fn classify(words: &[String], out: &mut Vec<RustCommand>) {
    let Some((command, args)) = command_word(words) else {
        return;
    };
    match basename(command) {
        "cargo" => out.push(RustCommand::Cargo),
        "rustup" => {
            let mut rest = args
                .iter()
                .map(String::as_str)
                .skip_while(|w| w.starts_with('-') || w.starts_with('+'));
            if matches!(
                (rest.next(), rest.next()),
                (Some("install"), _) | (Some("toolchain"), Some("install"))
            ) {
                out.push(RustCommand::InstallToolchain);
            }
        }
        // `bash -c 'script'` runs the script's commands
        "sh" | "bash" | "dash" | "zsh" => {
            let rest = skip_flags(
                args,
                Flags {
                    long_with_arg: &["--rcfile", "--init-file"],
                    short_with_arg: "oO",
                    plus: true,
                },
            );
            let flags = &args[..args.len() - rest.len()];
            let has_c = flags.iter().any(|f| short_flag_has(f, &['c']));
            if let (true, Some(script)) = (has_c, rest.first()) {
                for words in simple_commands(script) {
                    classify(&words, out);
                }
            }
        }
        _ => {}
    }
}

impl Step {
    /// How diagnostics name the step: its `name:`, else what it uses or runs
    pub fn label(&self) -> String {
        let what = match (&self.name, &self.action) {
            (Some(n), _) => n.clone(),
            (None, StepAction::Uses(a)) => format!("uses {a}"),
            (None, StepAction::Run(s)) => format!("run {}", s.first_line),
        };
        format!("{what} (step {})", self.number)
    }
}

fn string_field(node: &Yaml, key: &str, at: &str) -> Result<Option<String>> {
    match &node[key] {
        Yaml::BadValue | Yaml::Null => Ok(None),
        Yaml::String(s) => Ok(Some(s.clone())),
        // a name such as `name: 1` loads as a number
        Yaml::Integer(i) => Ok(Some(i.to_string())),
        Yaml::Real(r) => Ok(Some(r.clone())),
        Yaml::Boolean(b) => Ok(Some(b.to_string())),
        other => bail!("{at}: `{key}` is not a string: {other:?}"),
    }
}

/// An `if:` expression, as the terms that must all hold for the step to run
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Condition {
    terms: Vec<String>,
}

impl Condition {
    /// None for a condition that always holds
    fn parse(raw: &str) -> Option<Self> {
        let trimmed = raw.trim();
        let inner = trimmed
            .strip_prefix("${{")
            .and_then(|rest| rest.strip_suffix("}}"))
            .map_or(trimmed, str::trim);
        let text = inner.split_whitespace().collect::<Vec<_>>().join(" ");
        if text.is_empty() || matches!(text.as_str(), "true" | "always()" | "success()") {
            return None;
        }
        Some(Self {
            terms: conjuncts(&text).unwrap_or_else(|| vec![text]),
        })
    }

    /// Whether `other` holds whenever this does, because each of its terms is one of these
    fn implies(&self, other: &Self) -> bool {
        other.terms.iter().all(|term| self.terms.contains(term))
    }
}

/// The terms of a chain of `&&` outside parentheses and quotes; None for any other expression
fn conjuncts(text: &str) -> Option<Vec<String>> {
    // GitHub reads text around `${{ }}` as a string, which is always true
    if text.contains("${{") || text.contains("}}") {
        return None;
    }
    let (mut depth, mut quoted, mut start) = (0_usize, false, 0);
    let mut terms = Vec::new();
    for (at, byte) in text.bytes().enumerate() {
        match byte {
            b'\'' => quoted = !quoted,
            _ if quoted => {}
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth = depth.checked_sub(1)?,
            _ if depth > 0 => {}
            b'|' if text[at..].starts_with("||") => return None,
            b'&' if at >= start && text[at..].starts_with("&&") => {
                terms.push(text[start..at].trim().to_owned());
                start = at + 2;
            }
            _ => {}
        }
    }
    terms.push(text[start..].trim().to_owned());
    (!quoted && depth == 0).then_some(terms)
}

fn parse_step(node: &Yaml, number: usize, at: &str) -> Result<Step> {
    let at = format!("{at} step {number}");
    if node.as_hash().is_none() {
        bail!("{at} is not a mapping");
    }
    let name = string_field(node, "name", &at)?;
    let condition = string_field(node, "if", &at)?.and_then(|raw| Condition::parse(&raw));
    let action = match (
        string_field(node, "uses", &at)?,
        string_field(node, "run", &at)?,
    ) {
        (Some(uses), None) => StepAction::Uses(ActionRef::parse(&uses).wrap_err(at.clone())?),
        (None, Some(run)) => StepAction::Run(Script::parse(&run)),
        (Some(_), Some(_)) => bail!("{at} has both `uses:` and `run:`"),
        (None, None) => bail!("{at} has neither `uses:` nor `run:`"),
    };
    Ok(Step {
        number,
        name,
        condition,
        action,
    })
}

impl Workflow {
    /// Parses a workflow's YAML; `file` names it in diagnostics
    pub fn parse(file: &str, text: &str) -> Result<Self> {
        let docs = YamlLoader::load_from_str(text).wrap_err_with(|| format!("{file}: bad YAML"))?;
        let [doc] = docs.as_slice() else {
            bail!("{file}: expected one YAML document, found {}", docs.len());
        };
        let jobs = doc["jobs"]
            .as_hash()
            .ok_or_else(|| eyre!("{file}: no `jobs:` mapping"))?;
        let jobs = jobs
            .iter()
            .map(|(id, job)| {
                let id = id
                    .as_str()
                    .ok_or_else(|| eyre!("{file}: a job key is not a string: {id:?}"))?
                    .to_string();
                let at = format!("{file}: job `{id}`");
                let body = match (&job["steps"], string_field(job, "uses", &at)?) {
                    (Yaml::Array(steps), None) => JobBody::Steps(
                        steps
                            .iter()
                            .enumerate()
                            .map(|(i, s)| parse_step(s, i + 1, &at))
                            .collect::<Result<_>>()?,
                    ),
                    (Yaml::BadValue, Some(uses)) => {
                        JobBody::Calls(ActionRef::parse(&uses).wrap_err(at.clone())?)
                    }
                    (Yaml::BadValue, None) => bail!("{at} has neither `steps:` nor `uses:`"),
                    (Yaml::Array(_), Some(_)) => bail!("{at} has both `steps:` and `uses:`"),
                    (other, _) => bail!("{at}: `steps` is not a list: {other:?}"),
                };
                Ok(Job { id, body })
            })
            .collect::<Result<_>>()?;
        Ok(Self {
            file: file.to_string(),
            jobs,
        })
    }
}

/// A broken rule, naming the workflow file, job and step
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Violation {
    /// A step runs `cargo` before any earlier step, or earlier command in the step, installs a
    /// Rust toolchain
    CargoWithoutToolchain {
        /// The workflow file
        file: String,
        /// The job's id
        job: String,
        /// The step that runs cargo
        step: String,
        /// The step that installs a toolchain only after the cargo command, when one does: this
        /// step itself or a later one
        installed_later: Option<String>,
    },
    /// A remote action or reusable workflow is not pinned to a full commit SHA
    UnpinnedAction {
        /// The workflow file
        file: String,
        /// The job's id
        job: String,
        /// The step, or `None` for a job-level `uses:`
        step: Option<String>,
        /// The action as written
        action: String,
    },
}

impl fmt::Display for Violation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CargoWithoutToolchain {
                file,
                job,
                step,
                installed_later,
            } => {
                write!(
                    f,
                    "{file}: job `{job}`, step `{step}` runs cargo, but nothing earlier in the job \
                     installs a Rust toolchain (uses: dtolnay/rust-toolchain@<sha>, or run: \
                     rustup toolchain install)"
                )?;
                match installed_later {
                    Some(later) if later == step => {
                        write!(f, "; the step installs one only after its cargo command")
                    }
                    Some(later) => write!(f, "; `{later}` installs one only after it"),
                    None => Ok(()),
                }
            }
            Self::UnpinnedAction {
                file,
                job,
                step,
                action,
            } => {
                let at = match step {
                    Some(s) => format!("step `{s}`"),
                    None => "the job".to_string(),
                };
                write!(
                    f,
                    "{file}: job `{job}`, {at} uses `{action}`, which is not pinned to a \
                     40-character commit SHA"
                )
            }
        }
    }
}

/// Every rule's violations in one workflow, in job and step order
pub fn check(workflow: &Workflow) -> Vec<Violation> {
    let mut out = Vec::new();
    for job in &workflow.jobs {
        let steps = match &job.body {
            JobBody::Steps(steps) => steps,
            JobBody::Calls(action) => {
                if !action.pinned() {
                    out.push(Violation::UnpinnedAction {
                        file: workflow.file.clone(),
                        job: job.id.clone(),
                        step: None,
                        action: action.to_string(),
                    });
                }
                continue;
            }
        };

        let installs = |s: &Step| match &s.action {
            StepAction::Uses(a) => a.installs_toolchain(),
            StepAction::Run(r) => r.installs_toolchain(),
        };
        let covers = |install: Option<&Condition>, step: Option<&Condition>| {
            install.is_none_or(|needed| step.is_some_and(|held| held.implies(needed)))
        };
        let mut installed_always = false;
        let mut installed_if = Vec::<Condition>::new();
        for (i, step) in steps.iter().enumerate() {
            let step_cond = step.condition.as_ref();
            let covered_here = |always: bool, conds: &[Condition]| {
                always || conds.iter().any(|needed| covers(Some(needed), step_cond))
            };
            match &step.action {
                StepAction::Uses(a) => {
                    if !a.pinned() {
                        out.push(Violation::UnpinnedAction {
                            file: workflow.file.clone(),
                            job: job.id.clone(),
                            step: Some(step.label()),
                            action: a.to_string(),
                        });
                    }
                    if a.installs_toolchain() {
                        match step_cond {
                            None => installed_always = true,
                            Some(c) => {
                                installed_if.push(c.clone());
                            }
                        }
                    }
                }
                // commands run in order, so only an install before cargo covers it
                StepAction::Run(r) => {
                    let mut reported = false;
                    for (j, command) in r.commands.iter().enumerate() {
                        match command {
                            RustCommand::InstallToolchain => match step_cond {
                                None => installed_always = true,
                                Some(c) => {
                                    installed_if.push(c.clone());
                                }
                            },
                            RustCommand::Cargo
                                if !covered_here(installed_always, &installed_if) && !reported =>
                            {
                                reported = true;
                                let later_here =
                                    r.commands[j + 1..].contains(&RustCommand::InstallToolchain);
                                out.push(Violation::CargoWithoutToolchain {
                                    file: workflow.file.clone(),
                                    job: job.id.clone(),
                                    step: step.label(),
                                    installed_later: if later_here {
                                        Some(step.label())
                                    } else {
                                        steps[i + 1..]
                                            .iter()
                                            .find(|s| {
                                                installs(s)
                                                    && covers(s.condition.as_ref(), step_cond)
                                            })
                                            .map(Step::label)
                                    },
                                });
                            }
                            RustCommand::Cargo => {}
                        }
                    }
                }
            }
        }
    }

    out
}

/// The workflow files under `root/.github/workflows`, sorted
pub fn workflow_files(root: &Path) -> Result<Vec<std::path::PathBuf>> {
    let dir = root.join(".github/workflows");
    let mut files = Vec::new();
    for entry in std::fs::read_dir(&dir).wrap_err_with(|| format!("reading {}", dir.display()))? {
        let path = entry?.path();
        if matches!(
            path.extension().and_then(|e| e.to_str()),
            Some("yml" | "yaml")
        ) {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

/// Parses and checks every workflow under `root`; a file that does not parse is an error
pub fn check_repo(root: &Path) -> Result<Vec<Violation>> {
    let mut out = Vec::new();
    for path in workflow_files(root)? {
        let file = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .into_owned();
        let text = std::fs::read_to_string(&path)
            .wrap_err_with(|| format!("reading {}", path.display()))?;
        out.extend(check(&Workflow::parse(&file, &text)?));
    }

    Ok(out)
}

/// `cargo xtask verify workflows`: prints each violation; true when there are none
pub fn run(root: &Path) -> Result<bool> {
    let files = workflow_files(root)?.len();
    let violations = check_repo(root)?;
    for v in &violations {
        eprintln!("{v}");
    }
    if violations.is_empty() {
        println!("workflows: {files} files, no violations");
    } else {
        eprintln!(
            "workflows: {} violations in {files} files",
            violations.len()
        );
    }
    Ok(violations.is_empty())
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::{Violation, Workflow, check, check_repo};

    const SHA: &str = "b725eda525362e7cf34af9a7243cac1e3f01a7ec";

    fn violations(text: &str) -> Vec<Violation> {
        check(&Workflow::parse("release.yml", text).unwrap())
    }

    #[test]
    fn every_workflow_in_the_checkout_passes() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let violations = check_repo(root).unwrap();
        assert!(violations.is_empty(), "{violations:#?}");
        // the checkout's workflows hold cargo jobs, so an empty parse cannot pass this
        let ci = std::fs::read_to_string(root.join(".github/workflows/ci.yml")).unwrap();
        let parsed = Workflow::parse("ci.yml", &ci).unwrap();
        assert!(parsed.jobs.iter().any(|j| j.id == "lint"), "{parsed:#?}");
        // without its toolchain action, the same file breaks the rule in its lint job
        let stripped = ci.replace("dtolnay/rust-toolchain@", "example/not-a-toolchain@");
        let broken = check(&Workflow::parse("ci.yml", &stripped).unwrap());
        assert!(
            broken.iter().any(|v| matches!(
                v,
                Violation::CargoWithoutToolchain { job, .. } if job == "lint"
            )),
            "{broken:#?}"
        );
    }

    #[test]
    fn cargo_in_a_node_only_job_names_the_job_and_step() {
        let text = r#"
on: push
jobs:
  check-versions:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803
      - uses: actions/setup-node@249970729cb0ef3589644e2896645e5dc5ba9c38
      - name: Check the versions
        run: node npm/scripts/npm.mjs check-versions
      - name: Test the generator
        run: cargo test --locked -p warpspec-gen --lib
"#;
        let v = violations(text);
        assert_eq!(
            v,
            vec![Violation::CargoWithoutToolchain {
                file: "release.yml".into(),
                job: "check-versions".into(),
                step: "Test the generator (step 4)".into(),
                installed_later: None,
            }]
        );
        let msg = v[0].to_string();
        assert!(
            msg.contains("release.yml: job `check-versions`, step `Test the generator (step 4)`"),
            "{msg}"
        );
    }

    #[test]
    fn toolchain_after_cargo_still_fails() {
        let text = format!(
            r#"
jobs:
  test:
    steps:
      - run: |
          set -e
          cargo test --locked
      - name: Install Rust
        uses: dtolnay/rust-toolchain@{SHA}
"#
        );
        assert_eq!(
            violations(&text),
            vec![Violation::CargoWithoutToolchain {
                file: "release.yml".into(),
                job: "test".into(),
                step: "run set -e (step 1)".into(),
                installed_later: Some("Install Rust (step 2)".into()),
            }]
        );
    }

    #[test]
    fn toolchain_before_cargo_passes() {
        let text = format!(
            r#"
jobs:
  test:
    steps:
      - uses: dtolnay/rust-toolchain@{SHA}
      - run: cargo test --locked
  nightly:
    steps:
      - run: rustup toolchain install nightly && cargo +nightly test
  pathed:
    steps:
      - run: rustup install stable
      - run: ~/.cargo/bin/cargo build
"#
        );
        assert_eq!(violations(&text), vec![]);
    }

    #[test]
    fn cargo_only_in_comments_or_paths_is_not_a_cargo_step() {
        let text = r##"
jobs:
  docs:
    steps:
      - name: Build the site
        run: |
          # cargo test runs in the ci workflow, not here
          npm run build # then cargo doc, one day
          ls ~/.cargo/registry "#not a comment" cargo-binstall
          echo "${#ARR}"
"##;
        assert_eq!(violations(text), vec![]);
        // and the same job with cargo outside the comment fails
        let bad = text.replace("echo \"${#ARR}\"", "(cd crates && cargo build)");
        assert_eq!(violations(&bad).len(), 1, "{bad}");
    }

    /// One job whose steps run `scripts` in order, as YAML block scalars
    fn job(scripts: &[&str]) -> String {
        let mut text = "jobs:\n  test:\n    steps:\n".to_string();
        for script in scripts {
            text.push_str("      - run: |\n");
            for line in script.lines() {
                text.push_str(&format!("          {line}\n"));
            }
        }
        text
    }

    fn cargo_steps(scripts: &[&str]) -> Vec<(String, Option<String>)> {
        violations(&job(scripts))
            .into_iter()
            .map(|v| match v {
                Violation::CargoWithoutToolchain {
                    step,
                    installed_later,
                    ..
                } => (step, installed_later),
                other => panic!("{other:?}"),
            })
            .collect()
    }

    #[test]
    fn an_install_after_cargo_in_the_same_step_still_fails() {
        for script in [
            "cargo test && rustup toolchain install stable",
            "cargo test\nrustup toolchain install stable",
        ] {
            let first = script.lines().next().unwrap();
            let step = format!("run {first} (step 1)");
            assert_eq!(
                cargo_steps(&[script, "cargo build"]),
                vec![(step.clone(), Some(step))],
                "{script}"
            );
        }
        // cargo twice before the install is still one violation, and the next step is covered
        assert_eq!(
            cargo_steps(&[
                "cargo fmt; cargo test; rustup install stable",
                "cargo build"
            ])
            .len(),
            1
        );
        let v = violations(&job(&["cargo test && rustup toolchain install stable"]));
        assert!(
            v[0].to_string()
                .ends_with("the step installs one only after its cargo command"),
            "{}",
            v[0]
        );
        assert_eq!(
            cargo_steps(&["rustup toolchain install stable && cargo test"]),
            vec![]
        );
    }

    #[test]
    fn only_the_command_word_runs_cargo_or_installs_rust() {
        let quiet = [
            r#"echo "cargo build""#,
            "echo cargo build",
            r#"printf '%s\n' "run cargo test""#,
            "echo 'rustup toolchain install stable; cargo test'",
            "grep -r cargo . | wc -l",
            "command -v cargo",
            "test -x ~/.cargo/bin/cargo || exit 1",
            "x=\"$(echo cargo)\"",
        ];
        for script in quiet {
            assert_eq!(cargo_steps(&[script]), vec![], "{script}");
        }
        let runs = [
            r#"RUSTFLAGS="-D warnings" cargo test"#,
            "env RUST_LOG=info cargo test",
            "env -u FOO -i PATH=/bin cargo test",
            "(cd crates && cargo build)",
            "if cargo test; then echo ok; fi",
            "{ cargo test; }",
            "for p in a b; do cargo test -p \"$p\"; done",
            "echo \"version $(cargo --version)\"",
            "v=`cargo --version`",
            "! cargo test",
            "time -p nohup exec cargo test",
            "command cargo test",
            "bash -ec 'cargo test'",
            "make all\\\n  ; cargo test",
        ];
        for script in runs {
            assert_eq!(cargo_steps(&[script]).len(), 1, "{script}");
        }
        // echo installs nothing, in the same step or for the next one
        let echoed = r#"echo "rustup toolchain install stable""#;
        assert_eq!(
            cargo_steps(&[&format!("{echoed}\ncargo test")]).len(),
            1,
            "same step"
        );
        assert_eq!(cargo_steps(&[echoed, "cargo test"]).len(), 1, "next step");
        // while a real install, however it is spelled, covers later steps
        for install in [
            "rustup toolchain install stable",
            "rustup -q install stable",
            "/usr/bin/rustup +stable toolchain install nightly",
            "RUSTUP_HOME=/r env rustup install stable",
        ] {
            assert_eq!(cargo_steps(&[install, "cargo test"]), vec![], "{install}");
        }
    }

    #[test]
    fn redirections_never_pose_as_the_command_word() {
        let runs = [
            "2>/dev/null cargo test",
            "2> /dev/null cargo test",
            "&>/dev/null cargo test",
            "&>> log cargo test",
            "2>&1 cargo test",
            "<input cargo test",
            ">>log cargo test",
            ">|log cargo test",
            "<<< \"hi\" cargo test",
            "{fd}>log cargo test",
            ">out.log RUSTFLAGS=\"-D warnings\" cargo test",
            "2>/dev/null env FOO=1 cargo test",
            ">$(echo out) cargo test",
            ">a>b 2>&- cargo test",
            "make 2>&1 >log; cargo test",
            "echo hi >&2 && cargo test",
        ];
        for script in runs {
            assert_eq!(cargo_steps(&[script]).len(), 1, "{script}");
        }
        // a substitution in a target still runs, before the command it redirects
        assert_eq!(cargo_steps(&[">$(cargo --version) echo"]).len(), 1);
        let quiet = [
            r#"2>/dev/null echo "cargo test""#,
            r#"echo "2>/dev/null" cargo"#,
            "echo \\>x cargo",
            "\"2\">x echo cargo",
            "echo cargo 2>&1 | tee log",
            "echo >cargo",
            "echo 2> cargo",
            "echo &>cargo test",
        ];
        for script in quiet {
            assert_eq!(cargo_steps(&[script]), vec![], "{script}");
        }
        // a redirected install still installs
        assert_eq!(
            cargo_steps(&["2>&1 rustup toolchain install stable >log && cargo test"]),
            vec![]
        );
    }

    #[test]
    fn substitutions_inside_parameter_expansions_run() {
        let runs = [
            "version=${VERSION:-$(cargo --version)}",
            r#"echo "${VERSION:-$(cargo --version)}""#,
            "x=${A:-${B:-$(cargo --version)}}",
            "x=${A:-`cargo --version`}",
            r#"x="${A:-"$(cargo --version)"}""#,
            r#"x="${A:-'$(cargo --version)'}""#,
            r#"echo ${A:-"${B}"}; cargo test"#,
            "echo \"${A:-\"${B}\"}\"\ncargo test",
        ];
        for script in runs {
            assert_eq!(cargo_steps(&[script]).len(), 1, "{script}");
        }
        let quiet = [
            r#"echo "${#ARR}""#,
            r#"echo "${VAR:-cargo}""#,
            "echo ${VAR:-cargo test}",
            "x=${A:-'$(cargo --version)'}",
            r#"x=${A:-\$(cargo --version)}"#,
            "${CARGO:-echo} hi",
        ];
        for script in quiet {
            assert_eq!(cargo_steps(&[script]), vec![], "{script}");
        }
        // the word after the expansion is still an argument of the same command
        assert_eq!(cargo_steps(&["echo ${A:-}} cargo"]), vec![]);
    }

    #[test]
    fn timeout_sudo_and_nice_run_the_command_they_wrap() {
        let runs = [
            "timeout 10m cargo test",
            "timeout -k 5s --signal TERM --preserve-status 60 cargo test",
            "timeout --signal=KILL 30 env FOO=1 cargo test",
            "timeout -- 30 cargo test",
            "/usr/bin/timeout 10m cargo test",
            "/usr/bin/env FOO=1 cargo test",
            "sudo -u runner -E cargo test",
            "sudo FOO=1 cargo test",
            "nice -n 10 cargo test",
            "nice --adjustment=5 cargo test",
            "nice -5 timeout 1h sudo cargo test",
            "/usr/bin/time -o t.log cargo test",
        ];
        for script in runs {
            assert_eq!(cargo_steps(&[script]).len(), 1, "{script}");
        }
        for script in [
            "timeout 10m echo cargo test",
            "timeout 10m",
            "sudo -u cargo echo hi",
            "nice -n 10 echo cargo",
        ] {
            assert_eq!(cargo_steps(&[script]), vec![], "{script}");
        }
        for install in [
            "timeout 10m rustup toolchain install stable && cargo test",
            "sudo -u runner rustup install stable && cargo test",
        ] {
            assert_eq!(cargo_steps(&[install]), vec![], "{install}");
        }
    }

    #[test]
    fn heredoc_bodies_are_data_but_unquoted_ones_expand() {
        let runs = [
            // an apostrophe in a body never opens a quote that swallows the next line
            "cat <<'EOF' > msg\ndon't forget\nEOF\ncargo test",
            "cat <<EOF > msg\ndon't forget\nEOF\ncargo test",
            "cat <<-EOF\n\t$(cargo --version)\n\tEOF",
            "cat <<EOF\n`cargo --version`\nEOF",
            "cat <<EOF\n${V:-$(cargo --version)}\nEOF",
            "cat <<\"EOF\" | tee x; cargo test\nbody\nEOF",
            "cat <<A <<'B'\na\nA\nb\nB\ncargo test",
        ];
        for script in runs {
            assert_eq!(cargo_steps(&[script]).len(), 1, "{script:?}");
        }
        let quiet = [
            "cat <<'EOF'\ncargo test\nEOF",
            "cat <<EOF\ncargo test\nEOF",
            "cat <<'EOF'\n$(cargo --version)\nEOF",
            "cat <<\\EOF\n$(cargo --version)\nEOF",
            "cat <<\"EOF\"\n`cargo --version`\nEOF",
            "cat <<-EOF\n\tcargo test\n\tEOF\necho done",
            "cat <<EOF\n\\$(cargo --version)\nEOF",
            // without `<<-` a tabbed line does not end the body
            "cat <<EOF\ncargo test\n\tEOF\ncargo build\nEOF",
            "cat <<< \"cargo test\"",
        ];
        for script in quiet {
            assert_eq!(cargo_steps(&[script]), vec![], "{script:?}");
        }
        // a heredoc that writes an install script installs nothing
        assert_eq!(
            cargo_steps(&[
                "cat <<'EOF' > install.sh\nrustup toolchain install stable\nEOF\ncargo test"
            ])
            .len(),
            1
        );
        // a body's substitution runs before the command the heredoc feeds
        assert_eq!(
            cargo_steps(&["rustup toolchain install stable <<EOF\n$(cargo --version)\nEOF"]).len(),
            1
        );
        assert_eq!(
            cargo_steps(&["rustup toolchain install stable\ncat <<EOF\n$(cargo --version)\nEOF"]),
            vec![]
        );
    }

    #[test]
    fn substitutions_close_past_comments_quotes_and_case_patterns() {
        let runs = [
            "echo \"$( # note )\ncargo test\n)\"",
            r#"echo "$(case "$OS" in linux) cargo test ;; esac)""#,
            r#"echo "$(echo "$(cargo --version)")""#,
            r#"echo "$(echo "a)b" "$(echo ")")" ; cargo test)""#,
            "x=$(case $OS in (linux) echo ;; mac) cargo test ;; esac)",
            "x=$(case $OS in linux) echo ;;& *) cargo test\nesac)",
            "x=$(case a in a) case b in b) echo ;; esac ;; esac; cargo test)",
            "x=$(echo `echo )` ; cargo test)",
            "x=$(case-tool in foo); cargo test",
            "x=$(case a in a) echo ;; esac); cargo test",
            r#"x=$(echo "${A:-"a)b"}"; cargo test)"#,
            r#"x=$(echo ${A:-"${B}"}); cargo test"#,
            "x=$(echo \"${A:-\"${B}\"}\")\ncargo test",
        ];
        for script in runs {
            assert_eq!(cargo_steps(&[script]).len(), 1, "{script:?}");
        }
        // what follows the substitution is still parsed as the rest of its command
        let quiet = [
            r#"echo "$(case "$OS" in linux) echo ;; esac)" cargo test"#,
            "echo \"$( # )\necho\n)\" cargo test",
            "x=$(echo case in a) echo cargo",
            r#"echo "$(echo "${A:-"a)b"}")" cargo test"#,
        ];
        for script in quiet {
            assert_eq!(cargo_steps(&[script]), vec![], "{script:?}");
        }
    }

    #[test]
    fn bundled_and_plus_flags_are_skipped_with_their_arguments() {
        let runs = [
            "bash -euo pipefail -c 'cargo test'",
            "bash +o errexit -c 'cargo test'",
            "bash -O extglob +O nullglob -ec 'cargo test'",
            "bash --rcfile x -c 'cargo test'",
            "sudo -Eu runner cargo test",
            "sudo -uroot cargo test",
            "env -iu FOO cargo test",
            "env -uFOO cargo test",
            "nice -n10 cargo test",
            "timeout -sKILL 10 cargo test",
        ];
        for script in runs {
            assert_eq!(cargo_steps(&[script]).len(), 1, "{script:?}");
        }
        let quiet = [
            "command -pv cargo",
            "command -pV cargo",
            "bash -euo pipefail 'cargo test'",
            "sudo -Eu cargo echo hi",
            "env -iu cargo echo",
        ];
        for script in quiet {
            assert_eq!(cargo_steps(&[script]), vec![], "{script:?}");
        }
    }

    #[test]
    fn toolchain_actions_and_reusable_workflows_must_pin_a_sha() {
        let text = r#"
jobs:
  test:
    steps:
      - uses: dtolnay/rust-toolchain@stable
      - uses: ./local-action
      - run: cargo test
  audit:
    uses: ./.github/workflows/soundness-audit.yml
  remote:
    uses: org/repo/.github/workflows/x.yml@v1
"#;
        let v = violations(text);
        assert_eq!(v.len(), 2, "{v:#?}");
        assert!(matches!(
            &v[0],
            Violation::UnpinnedAction { job, step: Some(_), action, .. }
                if job == "test" && action == "dtolnay/rust-toolchain@stable"
        ));
        assert!(matches!(
            &v[1],
            Violation::UnpinnedAction { job, step: None, .. } if job == "remote"
        ));
    }

    #[test]
    fn conditional_toolchain_install_only_covers_matching_steps() {
        let skipped = format!(
            r#"
jobs:
  build:
    steps:
      - uses: dtolnay/rust-toolchain@{SHA}
        if: runner.os == 'Linux'
      - run: cargo test
"#
        );
        let v = violations(&skipped);
        assert_eq!(v.len(), 1, "{v:#?}");
        assert!(matches!(&v[0], Violation::CargoWithoutToolchain { .. }));

        let matched = format!(
            r#"
jobs:
  build:
    steps:
      - uses: dtolnay/rust-toolchain@{SHA}
        if: ${{{{ runner.os == 'Linux' }}}}
      - run: cargo test
        if: runner.os == 'Linux'
"#
        );
        assert_eq!(violations(&matched), vec![]);

        let mismatched = format!(
            r#"
jobs:
  build:
    steps:
      - uses: dtolnay/rust-toolchain@{SHA}
        if: runner.os == 'Linux'
      - run: cargo test
        if: runner.os == 'Windows'
"#
        );
        assert_eq!(violations(&mismatched).len(), 1);
    }

    #[test]
    fn a_step_that_also_needs_the_condition_of_the_install_is_covered() {
        let install =
            format!("      - uses: dtolnay/rust-toolchain@{SHA}\n        if: needed == 'true'\n");
        let cargo = |condition: &str| format!("      - run: cargo test\n        if: {condition}\n");
        let job = |steps: &[&str]| format!("jobs:\n  build:\n    steps:\n{}", steps.concat());

        for covered in [
            "needed == 'true' && github.event_name == 'push'",
            "${{ !cancelled() && steps.a.outcome == 'success' && needed == 'true' }}",
            "${{ (a || b) && needed  ==  'true' }}",
            "needed == 'true' && name == 'a || b'",
        ] {
            assert_eq!(
                violations(&job(&[&install, &cargo(covered)])),
                vec![],
                "{covered}"
            );
        }
        for uncovered in [
            "needed == 'true' || github.event_name == 'push'",
            "needed == 'true' && a || b",
            "${{ !cancelled() && (needed == 'true' || b) }}",
            "${{ !(needed == 'true') && a }}",
            "${{ !needed == 'true' && a }}",
            "needed != 'true' && a",
            "needed == 'false' && a",
            "also.needed == 'true' && a",
            "name == 'x && needed == ''true'' && y' && a",
            "${{ a }} && needed == 'true' && ${{ b }}",
            "github.event_name == 'push'",
        ] {
            let found = violations(&job(&[&install, &cargo(uncovered)]));
            assert!(
                matches!(
                    &found[..],
                    [Violation::CargoWithoutToolchain {
                        installed_later: None,
                        ..
                    }]
                ),
                "{uncovered}: {found:#?}"
            );
        }

        let late = violations(&job(&[&cargo("needed == 'true' && a"), &install]));
        assert!(
            matches!(&late[..], [Violation::CargoWithoutToolchain { installed_later: Some(step), .. }]
                if step.ends_with("(step 2)")),
            "{late:#?}"
        );
    }

    #[test]
    fn case_patterns_are_not_commands() {
        let quiet = [
            r#"case "$x" in other) echo ok ;; cargo) echo ok ;; esac"#,
            r#"case "$x" in (a|cargo) echo ok ;; esac"#,
            r#"case cargo in cargo) echo ok ;; esac"#,
        ];
        for script in quiet {
            assert_eq!(cargo_steps(&[script]), vec![], "{script:?}");
        }
        let runs = [
            r#"case "$x" in other) echo ok ;; a) cargo test ;; esac"#,
            r#"case "$(cargo -V)" in a) echo ok ;; esac"#,
            r#"case "$x" in $(cargo -V)) echo ok ;; esac"#,
        ];
        for script in runs {
            assert_eq!(cargo_steps(&[script]).len(), 1, "{script:?}");
        }
    }

    #[test]
    fn malformed_steps_are_errors() {
        let both = "jobs:\n  a:\n    steps:\n      - run: x\n        uses: a/b@c\n";
        assert!(Workflow::parse("w.yml", both).is_err());
        let neither = "jobs:\n  a:\n    steps:\n      - name: x\n";
        assert!(Workflow::parse("w.yml", neither).is_err());
        let no_jobs = "on: push\n";
        assert!(Workflow::parse("w.yml", no_jobs).is_err());
    }
}
