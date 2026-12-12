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

    /// Whether any command runs `cargo`
    pub fn runs_cargo(&self) -> bool {
        self.commands.contains(&RustCommand::Cargo)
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
/// are dropped with their targets, so they never pose as the command word. Heredoc bodies are
/// not recognized and split as commands, which can only over-report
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
}

impl Splitter {
    fn push(&mut self, c: char) {
        self.word.get_or_insert_with(String::new).push(c);
    }

    fn push_str(&mut self, text: &str) {
        self.word.get_or_insert_with(String::new).push_str(text);
    }

    fn end_word(&mut self) {
        self.word_quoted = false;
        if let Some(w) = self.word.take()
            && !std::mem::take(&mut self.redirect_target)
        {
            self.command.push(w);
        }
    }

    fn end_command(&mut self) {
        self.end_word();
        // an operator with no target before the command ends names nothing to drop
        self.redirect_target = false;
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
        let mut depth = 1usize;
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
                    depth += 1;
                    self.push_str("${");
                    i += 2;
                    continue;
                }
                '"' => quoted = !quoted,
                '}' if !quoted => {
                    depth -= 1;
                    if depth == 0 {
                        self.push(c);
                        return i + 1;
                    }
                }
                _ => {}
            }
            self.push(c);
            i += 1;
        }
        i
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
                '\n' | ';' | '&' | '|' | '(' | ')' => self.end_command(),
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

/// The index of the `)` that closes a `(` opened before `start`, skipping quoted text, or
/// the end of the text
fn paren_end(chars: &[char], start: usize) -> usize {
    closing(chars, start, '(', ')')
}

fn closing(chars: &[char], start: usize, open: char, close: char) -> usize {
    let mut depth = 1usize;
    let mut i = start;
    while i < chars.len() {
        match chars[i] {
            '\\' => i += 1,
            '\'' => i = find(chars, i + 1, '\''),
            '"' => {
                i += 1;
                while i < chars.len() && chars[i] != '"' {
                    if chars[i] == '\\' {
                        i += 1;
                    }
                    i += 1;
                }
            }
            c if c == open => depth += 1,
            c if c == close => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
        i += 1;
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

/// `words` past its leading `-` flags; a flag in `takes_arg` also skips the word after it
fn skip_flags<'w>(mut words: &'w [String], takes_arg: &[&str]) -> &'w [String] {
    while let Some((first, tail)) = words.split_first() {
        if first == "--" {
            return tail;
        }
        if !first.starts_with('-') || first == "-" {
            break;
        }
        words = if takes_arg.contains(&first.as_str()) {
            tail.get(1..).unwrap_or_default()
        } else {
            tail
        };
    }
    words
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
            "env" => skip_flags(tail, &["-u", "--unset", "-C", "--chdir"]),
            "command" => {
                let rest = skip_flags(tail, &[]);
                // `command -v` and `-V` describe a command instead of running it
                let flags = &tail[..tail.len() - rest.len()];
                if flags.iter().any(|f| f == "-v" || f == "-V") {
                    return None;
                }
                rest
            }
            "exec" => skip_flags(tail, &["-a"]),
            "time" => skip_flags(tail, &["-o", "--output", "-f", "--format"]),
            "nice" => skip_flags(tail, &["-n", "--adjustment"]),
            // the first word past the flags is the duration
            "timeout" => skip_flags(tail, &["-k", "--kill-after", "-s", "--signal"])
                .get(1..)
                .unwrap_or_default(),
            "sudo" => skip_flags(
                tail,
                &[
                    "-u",
                    "--user",
                    "-g",
                    "--group",
                    "-C",
                    "--close-from",
                    "-p",
                    "--prompt",
                    "-r",
                    "--role",
                    "-t",
                    "--type",
                    "-h",
                    "--host",
                    "-D",
                    "--chdir",
                    "-U",
                    "--other-user",
                    "-T",
                    "--command-timeout",
                ],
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
            let rest = skip_flags(args, &["-o", "+o", "-O", "+O"]);
            let flags = &args[..args.len() - rest.len()];
            let has_c = flags
                .iter()
                .any(|f| !f.starts_with("--") && f.starts_with('-') && f.contains('c'));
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

fn parse_step(node: &Yaml, number: usize, at: &str) -> Result<Step> {
    let at = format!("{at} step {number}");
    if node.as_hash().is_none() {
        bail!("{at} is not a mapping");
    }
    let name = string_field(node, "name", &at)?;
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
        let mut installed = false;
        for (i, step) in steps.iter().enumerate() {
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
                    installed |= a.installs_toolchain();
                }
                // commands run in order, so only an install before cargo covers it
                StepAction::Run(r) => {
                    let mut reported = false;
                    for (j, command) in r.commands.iter().enumerate() {
                        match command {
                            RustCommand::InstallToolchain => installed = true,
                            RustCommand::Cargo if !installed && !reported => {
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
                                        steps[i + 1..].iter().find(|s| installs(s)).map(Step::label)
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
    fn malformed_steps_are_errors() {
        let both = "jobs:\n  a:\n    steps:\n      - run: x\n        uses: a/b@c\n";
        assert!(Workflow::parse("w.yml", both).is_err());
        let neither = "jobs:\n  a:\n    steps:\n      - name: x\n";
        assert!(Workflow::parse("w.yml", neither).is_err());
        let no_jobs = "on: push\n";
        assert!(Workflow::parse("w.yml", no_jobs).is_err());
    }
}
