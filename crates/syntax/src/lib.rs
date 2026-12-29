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
//! generator evaluates, and [`cfg`](mod@cfg) parses TLC's model configs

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

use std::borrow::Cow;
use std::path::{Path, PathBuf};

pub use diag::{Diagnostic, Phase, Range};
pub use sema::load::{
    SourceFile, resolved_paths, searched_paths, searched_paths_with, standard_source,
};

/// Parses the text of one module (and any modules nested in it) into a syntax tree
///
/// `module` names the module in the returned error, usually the file's stem. Text before the
/// module header and after the closing `====` is ignored, as SANY ignores it
pub fn parse(module: &str, src: &str) -> Result<ast::Module, Diagnostic> {
    parser::parse(src)
        .map_err(|err| Diagnostic::new(err.phase, module.to_owned(), err.range, err.message))
}

/// The names TLC interns for the spec in `path`, in the order it interns them, which is the
/// order it sorts strings and model values in, and so a record's fields. SANY's built-in
/// operators' names come first, then the operator symbols its parser knows. Then come the
/// tokens of each file, identifiers, keywords, operator symbols, numbers and punctuation
/// alike, in the order SANY parses the files; TLC loads `_TLCTrace` and the modules it extends
/// with every spec, as though the root module extended it last. Then comes the name SANY
/// gives a LAMBDA as its semantic pass starts, and then the string values of each file as
/// that pass creates them, dependencies first and the root module last. TLC's Java record
/// keys follow, keeping any earlier ranks from the spec. Comments and text
/// outside a file's modules are skipped, and a name is listed at each use; empty when the spec
/// does not load
pub fn tlc_interned_names(path: &Path, library: &Library) -> Vec<String> {
    tlc_interned_names_with_spec_te(path, library, true)
}

/// The modules TLC loads for the spec in `path` as it processes the cfg, in the order SANY
/// analyzes them: those the root module reaches and, with `generate_spec_te`, `_TLCTrace` and
/// the modules it reaches, which TLC loads to write a trace (`-noGenerateSpecTE`, `-noTE`,
/// `-tool` and `-continue` turn that off). A module loaded only beside the root, such as the
/// generated `_POSSIBLE` module's, is not among them. A spec that does not load gives the
/// loader's diagnostics
pub fn tlc_loaded_modules(
    path: &Path,
    library: &Library,
    generate_spec_te: bool,
) -> Result<Vec<String>, Vec<Diagnostic>> {
    RootModule::File(path).tlc_loaded_modules(library, generate_spec_te)
}

/// Like [`tlc_interned_names`], controlling whether TLC loads `_TLCTrace` and its extensions
/// (`generate_spec_te = false` matches `-noGenerateSpecTE` / `-noTE` / `-tool` / `-continue`)
pub fn tlc_interned_names_with_spec_te(
    path: &Path,
    library: &Library,
    generate_spec_te: bool,
) -> Vec<String> {
    RootModule::File(path).tlc_interned_names(library, generate_spec_te)
}

/// TLC's intern order for a root module supplied as text.
pub fn tlc_interned_names_from_source(
    name: &str,
    src: &str,
    library: &Library,
    generate_spec_te: bool,
) -> Vec<String> {
    RootModule::Source { name, src }.tlc_interned_names(library, generate_spec_te)
}

fn interned_names(files: Result<Vec<SourceFile>, Vec<Diagnostic>>) -> Vec<String> {
    let Ok(files) = files else {
        return Vec::new();
    };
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
/// same, each at the same column and each starting a line where the other's does, so the
/// texts differ only in comments, blank lines, trailing whitespace, line endings or the text
/// outside the outermost module
///
/// Columns are compared because a junction list's bullets are read by column, and line starts
/// because they are the only other layout SANY could read. A text that does not lex is the
/// same as another only when the two are the same lines
pub fn same_module_text(a: &str, b: &str) -> bool {
    if a.lines().eq(b.lines()) {
        return true;
    }
    let (la, lb) = (lexer::lex(a), lexer::lex(b));
    if la.error.is_some() || lb.error.is_some() || la.tokens.len() != lb.tokens.len() {
        return false;
    }
    let starts_line =
        |toks: &[lexer::Token], i: usize| i == 0 || toks[i - 1].end_line < toks[i].begin_line;
    (0..la.tokens.len()).all(|i| {
        let (x, y) = (&la.tokens[i], &lb.tokens[i]);
        x.kind == y.kind
            && x.text(a) == y.text(b)
            && x.begin_col == y.begin_col
            && starts_line(&la.tokens, i) == starts_line(&lb.tokens, i)
    })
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
    /// Candidate `.tla` paths probed and observed absent while resolving `sources`
    absent_files: Vec<PathBuf>,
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

    /// Candidate `.tla` paths the loader probed in search directories and observed absent while
    /// resolving [`Self::sources`]; empty when loading failed
    pub fn absent_files(&self) -> &[PathBuf] {
        &self.absent_files
    }
}

/// Parses and checks the module in `path` and every module it extends or instantiates
pub fn check_file(path: &Path, library: &Library) -> Checked {
    RootModule::File(path).check(library)
}

/// Checks a root module named by its stem. Only explicit library directories are searched.
pub fn check_source(name: &str, src: &str, library: &Library) -> Checked {
    RootModule::Source { name, src }.check(library)
}

/// The same root input for SANY analysis, TLC module order and string interning.
#[derive(Clone, Copy)]
pub enum RootModule<'a> {
    File(&'a Path),
    Source { name: &'a str, src: &'a str },
}

impl RootModule<'_> {
    fn name(self) -> String {
        match self {
            Self::File(path) => path
                .file_stem()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned(),
            Self::Source { name, .. } => name.to_owned(),
        }
    }

    /// Parses, resolves and level-checks the module graph.
    pub fn check(self, library: &Library) -> Checked {
        sema::check(self, library)
    }

    /// The module order used by TLC for configuration binding.
    pub fn tlc_loaded_modules(
        self,
        library: &Library,
        generate_spec_te: bool,
    ) -> Result<Vec<String>, Vec<Diagnostic>> {
        let files = sema::load::load_for_tlc_with(self, library, generate_spec_te)?;
        Ok(files.iter().map(|f| f.name.to_string()).collect())
    }

    /// The names TLC interns, in order, or an empty list on load failure.
    pub fn tlc_interned_names(self, library: &Library, generate_spec_te: bool) -> Vec<String> {
        interned_names(sema::load::load_for_tlc_with(
            self,
            library,
            generate_spec_te,
        ))
    }
}
