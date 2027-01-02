#![warn(
    clippy::fn_params_excessive_bools,
    clippy::match_wildcard_for_single_variants,
    clippy::wildcard_in_or_patterns,
    clippy::unneeded_field_pattern
)]

//! A TLA+ front end in Rust, with no Java at run time: a port of SANY, the parser and
//! semantic analyzer of the TLA+ tools
//!
//! [`parse`] turns one module's text into its [`ast::Module`], or returns the first lexical or
//! syntax error. [`check_file`] loads a root module and every module it extends or
//! instantiates, resolves names, checks arities and levels as SANY does, and returns a
//! [`Checked`] spec or the errors SANY would report. [`Checked::dump`] renders the root
//! module's semantic graph in the normalized form the SANY parity harness
//! (`cargo xtask verify sany-parity`) compares against SANY's XML exporter
//!
//! For a model checker, [`Checked::spec`] reads an accepted spec's resolved modules,
//! definitions, instances and levels ([`resolved`]), [`Checked::sources`] gives the parsed
//! files it loaded, [`lower`] turns a parsed module into the desugared expression tree the
//! engines evaluate, and [`cfg`](mod@cfg) parses TLC's model configs

pub mod ast;
pub mod cfg;
mod diag;
mod dump;
mod lexer;
pub mod lower;
mod ops;
mod parser;
pub mod resolved;
mod sema;
mod snapshot;

use std::borrow::Cow;
use std::path::{Path, PathBuf};

pub use diag::{Diagnostic, Phase, Range};
pub use sema::load::{ModuleOrigin, SourceFile, standard_source};
pub use snapshot::{ReadError, ReadPolicy, Snapshot, is_rereadable};

/// Parses the text of one module (and any modules nested in it) into a syntax tree
///
/// `module` names the module in the returned error, usually the file's stem. Text before the
/// module header and after the closing `====` is ignored, as SANY ignores it
pub fn parse(module: &str, src: &str) -> Result<ast::Module, Diagnostic> {
    parser::parse(src)
        .map_err(|err| Diagnostic::new(err.phase, module.to_owned(), err.range, err.message))
}

/// [`Snapshot::tlc_interned_names`] of the spec in `path`, read once for this list alone, with
/// `_TLCTrace` loaded as TLC does by default
pub fn tlc_interned_names(path: &Path, library: &Library) -> Result<Vec<String>, Vec<Diagnostic>> {
    Snapshot::new(path, ReadPolicy::Any).tlc_interned_names(library, true)
}

/// [`Snapshot::tlc_loaded_modules`] of the spec in `path`, read once for this list alone
pub fn tlc_loaded_modules(
    path: &Path,
    library: &Library,
    generate_spec_te: bool,
) -> Result<Vec<String>, Vec<Diagnostic>> {
    Snapshot::new(path, ReadPolicy::Any).tlc_loaded_modules(library, generate_spec_te)
}

/// The names TLC interns as it loads `files`, in the order it interns them
fn interned_names(files: &[SourceFile]) -> Vec<String> {
    let lexed: Vec<(usize, Vec<String>, Vec<String>)> = files
        .iter()
        .map(|f| {
            let (tokens, strings) = file_names(&f.text);
            (f.parsed, tokens, strings)
        })
        .collect();
    let mut by_parse: Vec<&(usize, Vec<String>, Vec<String>)> = lexed.iter().collect();
    by_parse.sort_by_key(|(parsed, _, _)| *parsed);
    SANY_BUILT_INS
        .iter()
        .chain(SANY_OPERATORS)
        // the parser interns `@` as it is built, before it reads a token
        .chain(&["@"])
        .map(|n| n.to_string())
        .chain(
            by_parse
                .iter()
                .flat_map(|(_, tokens, _)| tokens.iter().cloned()),
        )
        // the semantic pass interns its own name for a LAMBDA before any string value
        .chain(std::iter::once("LAMBDA".to_string()))
        .chain(
            lexed
                .iter()
                .flat_map(|(_, _, strings)| strings.iter().cloned()),
        )
        .chain(
            TLC_GET_SET
                .iter()
                .chain(RECORD_VALUE)
                .map(|n| n.to_string()),
        )
        .collect()
}

/// Unique strings interned by the checker's TLCGetSet class initializer
const TLC_GET_SET: &[&str] = &[
    "exit",
    "pause",
    "config",
    "spec",
    "coverage",
    "action",
    "install",
    "id",
    "behavior",
    "all",
    "all:named",
    "mode",
    "deadlock",
    "seed",
    "fingerprint",
    "worker",
    "traces",
    "depth",
    "aril",
    "sched",
    "revision",
    "timestamp",
    "date",
    "count",
    "tag",
    "calver",
    "impliedinits",
    "impliedactions",
    "invariants",
    "impliedtemporals",
    "temporals",
    "actions",
    "inits",
    "variables",
    "actionconstraints",
    "constraints",
    "level",
    "stats",
    "duration",
    "generated",
    "diameter",
    "distinct",
    "initial",
    "queue",
    "retries",
    "distinctvalues",
    "levelmean",
    "levelvariance",
];

/// RecordValue interns these fields together, even for an unnamed action
const RECORD_VALUE: &[&str] = &[
    "beginLine",
    "beginColumn",
    "endLine",
    "endColumn",
    "module",
    "name",
    "location",
    "context",
    "parameters",
    "_action",
];

/// SANY's built-in operators (`BuiltInOperators.Properties`), which it interns before any spec
const SANY_BUILT_INS: &[&str] = &[
    "STRING",
    "FALSE",
    "TRUE",
    "BOOLEAN",
    "=",
    "/=",
    ".",
    "'",
    "\\lnot",
    "\\neg",
    "\\land",
    "\\lor",
    "\\equiv",
    "=>",
    "SUBSET",
    "UNION",
    "DOMAIN",
    "\\subseteq",
    "\\in",
    "\\notin",
    "\\",
    "\\intersect",
    "\\union",
    "\\times",
    "~>",
    "[]",
    "<>",
    "ENABLED",
    "UNCHANGED",
    "\\cdot",
    "-+->",
    "$AngleAct",
    "$BoundedChoose",
    "$BoundedExists",
    "$BoundedForall",
    "$CartesianProd",
    "$Case",
    "$ConjList",
    "$DisjList",
    "$Except",
    "$FcnApply",
    "$FcnConstructor",
    "$IfThenElse",
    "$NonRecursiveFcnSpec",
    "$Pair",
    "$RcdConstructor",
    "$RcdSelect",
    "$RecursiveFcnSpec",
    "$Seq",
    "$SetEnumerate",
    "$SetOfAll",
    "$SetOfFcns",
    "$SetOfRcds",
    "$SF",
    "$SquareAct",
    "$SubsetOf",
    "$TemporalExists",
    "$TemporalForall",
    "$TemporalWhile",
    "$Tuple",
    "$UnboundedChoose",
    "$UnboundedExists",
    "$UnboundedForall",
    "$WF",
    "$Nop",
    "$Qed",
    "$Pfcase",
    "$Have",
    "$Take",
    "$Pick",
    "$Witness",
    "$Suffices",
];

/// The operator symbols SANY's parser interns as it starts (`Operators`): the canonical ones,
/// then their synonyms
const SANY_OPERATORS: &[&str] = &[
    "[",
    ".",
    "'",
    "^",
    "/",
    "*",
    "-",
    "-.",
    "+",
    "=",
    "\\lnot",
    "\\land",
    "\\lor",
    "~>",
    "=>",
    "[]",
    "<>",
    "ENABLED",
    "UNCHANGED",
    "SUBSET",
    "UNION",
    "DOMAIN",
    "^+",
    "^*",
    "^#",
    "\\cdot",
    "\\equiv",
    "-+->",
    "/=",
    "\\subseteq",
    "\\in",
    "\\notin",
    "<",
    "\\leq",
    ">",
    "\\geq",
    "\\times",
    "\\",
    "\\intersect",
    "\\union",
    "...",
    "..",
    "|",
    "||",
    "&&",
    "&",
    "$$",
    "$",
    "??",
    "%%",
    "%",
    "##",
    "++",
    "--",
    "**",
    "//",
    "^^",
    "@@",
    "!!",
    "|-",
    "|=",
    "-|",
    "=|",
    "<:",
    ":>",
    ":=",
    "::=",
    "\\oplus",
    "\\ominus",
    "\\odot",
    "\\oslash",
    "\\otimes",
    "\\uplus",
    "\\sqcap",
    "\\sqcup",
    "\\div",
    "\\wr",
    "\\star",
    "\\o",
    "\\bigcirc",
    "\\bullet",
    "\\prec",
    "\\succ",
    "\\preceq",
    "\\succeq",
    "\\sim",
    "\\simeq",
    "\\ll",
    "\\gg",
    "\\asymp",
    "\\subset",
    "\\supset",
    "\\supseteq",
    "\\approx",
    "\\cong",
    "\\sqsubset",
    "\\sqsubseteq",
    "\\sqsupset",
    "\\sqsupseteq",
    "\\doteq",
    "\\propto",
    "~",
    "\\neg",
    "¬",
    "□",
    "◇",
    "/\\",
    "∧",
    "\\/",
    "∨",
    "<=>",
    "≡",
    "⇔",
    "#",
    "≠",
    "<=",
    "=<",
    "≤",
    ">=",
    "≥",
    "\\X",
    "×",
    "\\cap",
    "∩",
    "\\cup",
    "∪",
    "\\circ",
    "∘",
    "(+)",
    "⊕",
    "(-)",
    "⊖",
    "(.)",
    "⊙",
    "(/)",
    "⊘",
    "(\\X)",
    "⊗",
    "≈",
    "≔",
    "≍",
    "◯",
    "⩴",
    "●",
    "⋅",
    "≅",
    "÷",
    "≐",
    "‥",
    "…",
    "‼",
    "≫",
    "⇒",
    "∈",
    "⫤",
    "↝",
    "≪",
    "⊣",
    "∉",
    "⇸",
    "≺",
    "⪯",
    "∝",
    "⁇",
    "⊨",
    "⊢",
    "∼",
    "≃",
    "⊓",
    "⊔",
    "⊏",
    "⊑",
    "⊐",
    "⊒",
    "⋆",
    "⊂",
    "⊆",
    "≻",
    "⪰",
    "⊃",
    "⊇",
    "⊎",
    "‖",
    "≀",
    "⁺",
];

/// A file's tokens and string values in text order, from its first module's start through
/// its last module's end. SANY's parser interns each token's text as it reads it, operator
/// symbols, numbers and punctuation alike, except a string, whose value the semantic pass
/// interns
fn file_names(src: &str) -> (Vec<String>, Vec<String>) {
    let lexed = lexer::lex(src);
    let toks = &lexed.tokens;
    let first = toks.iter().position(|t| t.kind == lexer::Tk::BeginModule);
    let last = toks.iter().rposition(|t| t.kind == lexer::Tk::EndModule);
    let (Some(first), Some(last)) = (first, last) else {
        return (Vec::new(), Vec::new());
    };
    let (mut tokens, mut strings) = (Vec::new(), Vec::new());
    for t in &toks[first..=last] {
        let text = t.text(src);
        match t.kind {
            lexer::Tk::Str => strings.push(parser::unescape_str(text)),
            lexer::Tk::Eof => {}
            _ => tokens.push(text.to_string()),
        }
    }
    (tokens, strings)
}

/// One place on a [`Library`]'s search path
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SearchDir {
    /// The directory of the root module's file
    RootDir,
    /// A directory of its own; a relative one is relative to the working directory
    Dir(PathBuf),
}

/// Where modules named by EXTENDS and INSTANCE are looked up: each place on its search path in
/// order, then its in-memory modules, then the standard modules built into this crate
#[derive(Clone, Debug)]
pub struct Library {
    path: Vec<SearchDir>,
    modules: Vec<(String, Cow<'static, str>)>,
    /// Modules loaded beside the root module, which does not extend them
    beside_root: Vec<String>,
}

impl Default for Library {
    /// The root module's own directory alone
    fn default() -> Self {
        Self::new(Vec::new())
    }
}

impl Library {
    /// The root module's own directory, then these directories, tried in order
    pub fn new(dirs: Vec<PathBuf>) -> Self {
        Self::with_path(
            std::iter::once(SearchDir::RootDir)
                .chain(dirs.into_iter().map(SearchDir::Dir))
                .collect(),
        )
    }

    /// Exactly this search path, tried in order, such as SANY's, which starts at the working
    /// directory and never looks in the root module's own
    pub fn with_path(path: Vec<SearchDir>) -> Self {
        Self {
            path,
            modules: Vec::new(),
            beside_root: Vec::new(),
        }
    }

    /// This library with `name` loaded beside the root module, as TLC loads the module of
    /// each `-postCondition Mod!Op`: it loads as a dependency of the root module, so a cycle
    /// through it is refused, but the root module does not extend it, so neither sees the
    /// other's names; a module added twice is loaded once
    pub fn beside(mut self, name: impl Into<String>) -> Self {
        let name = name.into();
        if !self.beside_root.contains(&name) {
            self.beside_root.push(name);
        }
        self
    }

    /// The modules loaded beside the root module, in order
    pub fn beside_root(&self) -> &[String] {
        &self.beside_root
    }

    /// This library with the module `name` whose text is `source`, found when no directory
    /// holds `name.tla`, ahead of a standard module of the same name; a module added twice
    /// keeps its first text
    pub fn with_module(
        mut self,
        name: impl Into<String>,
        source: impl Into<Cow<'static, str>>,
    ) -> Self {
        self.modules.push((name.into(), source.into()));
        self
    }

    /// The search path, in order
    pub fn path(&self) -> &[SearchDir] {
        &self.path
    }

    /// The in-memory modules' names and texts, in the order added
    pub fn modules(&self) -> impl Iterator<Item = (&str, &str)> {
        self.modules
            .iter()
            .map(|(name, src)| (name.as_str(), src.as_ref()))
    }
}

/// Whether two module texts read as the same module to SANY: the same tokens, spelled the
/// same, each starting a line where the other's does and each on the same side of the junction
/// lists it is read against, so the texts differ only in comments, spacing, blank lines, line
/// endings or the text outside the outermost module
///
/// Columns matter only where the parser reads them, to tell which junction list holds a token,
/// and line starts because they are the only other layout SANY could read. A text that does not
/// lex is the same as another only when the two are the same lines, and one that does not parse
/// only when no token moves to another column
pub fn same_module_text(a: &str, b: &str) -> bool {
    if a.lines().eq(b.lines()) {
        return true;
    }
    let (la, lb) = (lexer::lex(a), lexer::lex(b));
    la.error.is_none()
        && lb.error.is_none()
        && Placed::new(a, &la.tokens, &[]).reads_as(&Placed::new(b, &lb.tokens, &[]))
}

/// Tokens of a module's text, each with whether it starts a line there
struct Placed<'a> {
    text: &'a str,
    tokens: Vec<(lexer::Token, bool)>,
}

impl<'a> Placed<'a> {
    /// The `tokens` of `text` outside the ranges `without`
    fn new(text: &'a str, tokens: &[lexer::Token], without: &[Range]) -> Self {
        let starts_line = |i: usize| i == 0 || tokens[i - 1].end_line < tokens[i].begin_line;
        let tokens = tokens
            .iter()
            .enumerate()
            .filter(|(_, t)| !without.iter().any(|r| holds(r, t)))
            .map(|(i, t)| (*t, starts_line(i)))
            .collect();
        Self { text, tokens }
    }

    fn reads_as(&self, other: &Self) -> bool {
        let spelled = |placed: &Self| -> Vec<_> {
            let spelling =
                |(t, starts): &(lexer::Token, bool)| (t.kind, t.text(placed.text), *starts);
            placed.tokens.iter().map(spelling).collect()
        };
        spelled(self) == spelled(other)
            && (self.columns().eq(other.columns())
                || self
                    .column_answers()
                    .is_some_and(|answers| Some(answers) == other.column_answers()))
    }

    fn columns(&self) -> impl Iterator<Item = u32> {
        self.tokens.iter().map(|(t, _)| t.begin_col)
    }

    fn column_answers(&self) -> Option<Vec<bool>> {
        parser::column_answers(self.text, self.tokens.iter().map(|(t, _)| *t).collect())
    }
}

fn holds(range: &Range, token: &lexer::Token) -> bool {
    let at = (token.begin_line, token.begin_col);
    (range.begin_line, range.begin_col) <= at && at <= (range.end_line, range.end_col)
}

/// The operators `module`, parsed from `text`, defines beside everything the module text
/// `original` holds, or none where the two differ in anything else
///
/// Without these definitions, and the RECURSIVE declarations of their names alone, the texts
/// are the same by the rule of [`same_module_text`]. No token of `original` spells one of the
/// names, so each token of it reads as it does without them
pub fn definitions_added(
    original: &str,
    text: &str,
    module: &ast::Module,
) -> Option<Vec<std::rc::Rc<str>>> {
    let (old, new) = (lexer::lex(original), lexer::lex(text));
    if old.error.is_some() || new.error.is_some() {
        return None;
    }
    let spelled: std::collections::HashSet<&str> =
        old.tokens.iter().map(|t| t.text(original)).collect();
    let is_own = |name: &str| {
        name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !spelled.contains(name)
    };
    let (mut names, mut ranges) = (Vec::new(), Vec::new());
    for unit in &module.units {
        match unit {
            ast::Unit::Def(def) if is_own(&def.name.name) => {
                match &def.kind {
                    ast::DefKind::Op { .. } | ast::DefKind::Fcn { .. } => {}
                    ast::DefKind::Instance { .. } => return None,
                }
                names.push(def.name.name.clone());
                ranges.push(def.range);
            }
            ast::Unit::Recursive(decls) if decls.iter().all(|d| is_own(&d.name.name)) => {
                let (first, last) = (decls.first()?.range, decls.last()?.range);
                let at = new.tokens.iter().position(|t| holds(&first, t))?;
                let keyword = new.tokens[at.checked_sub(1)?].range();
                ranges.push(Range {
                    begin_line: keyword.begin_line,
                    begin_col: keyword.begin_col,
                    ..last
                });
            }
            ast::Unit::Def(_)
            | ast::Unit::Recursive(_)
            | ast::Unit::Variables { .. }
            | ast::Unit::Constants { .. }
            | ast::Unit::Instance { .. }
            | ast::Unit::Assume { .. }
            | ast::Unit::Theorem(_)
            | ast::Unit::Module(_)
            | ast::Unit::UseOrHide(_)
            | ast::Unit::Separator => {}
        }
    }
    Placed::new(original, &old.tokens, &[])
        .reads_as(&Placed::new(text, &new.tokens, &ranges))
        .then_some(names)
}

/// Whether `name` is one of the standard modules built into this crate, the ones
/// `tla2tools.jar` ships under `tla2sany/StandardModules`
pub fn is_standard_module(name: &str) -> bool {
    sema::load::STANDARD_MODULES.iter().any(|(n, _)| *n == name)
}

/// The result of checking one root module
#[derive(Debug)]
pub struct Checked {
    root: String,
    diagnostics: Vec<Diagnostic>,
    warnings: Vec<Diagnostic>,
    /// Computed on demand so checking specs with deeply nested EXCEPT/@ chains does not
    /// pay the exponential expansion cost of SANY's XML dump unless a caller asks for it
    dump: std::sync::OnceLock<Vec<String>>,
    sources: Vec<SourceFile>,
    /// The semantic graph and each file's module node in analysis order, when accepted
    resolved: Option<(sema::graph::Graph, Vec<sema::graph::NodeId>)>,
}

impl Checked {
    /// The root module's name: the file's stem
    pub fn root(&self) -> &str {
        &self.root
    }

    /// Whether SANY would accept the spec: no lexical, syntax, semantic or level errors
    pub fn accepted(&self) -> bool {
        self.diagnostics.is_empty()
    }

    /// The errors, in the order they were found
    pub fn errors(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// The warnings, which do not make SANY reject a spec
    pub fn warnings(&self) -> &[Diagnostic] {
        &self.warnings
    }

    /// The root module's semantic graph as sorted entry lines (see the `dump` module for the
    /// format), or `None` when the spec was rejected
    pub fn dump(&self) -> Option<&[String]> {
        let (graph, modules) = self.resolved.as_ref()?;
        Some(
            self.dump
                .get_or_init(|| dump::dump(graph, modules, &self.root)),
        )
    }

    /// The resolved spec, or `None` when it was rejected
    pub fn spec(&self) -> Option<resolved::Spec<'_>> {
        self.resolved
            .as_ref()
            .map(|(graph, modules)| resolved::Spec::new(graph, modules))
    }

    /// The parsed files the spec loaded, in the order SANY analyzes them (dependencies first,
    /// the root file last); empty when loading failed
    pub fn sources(&self) -> &[SourceFile] {
        &self.sources
    }
}

/// Parses and checks the module in `path` and every module it extends or instantiates, reading
/// each file once
pub fn check_file(path: &Path, library: &Library) -> Checked {
    Snapshot::new(path, ReadPolicy::Any).check(library)
}
