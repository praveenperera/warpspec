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
/// that pass creates them, dependencies first and the root module last. Comments and text
/// outside a file's modules are skipped, and a name is listed at each use; empty when the spec
/// does not load
pub fn tlc_interned_names(path: &Path, library: &Library) -> Vec<String> {
    tlc_interned_names_with_spec_te(path, library, true)
}

/// Like [`tlc_interned_names`], controlling whether TLC loads `_TLCTrace` and its extensions
/// (`generate_spec_te = false` matches `-noGenerateSpecTE` / `-noTE` / `-tool` / `-continue`)
pub fn tlc_interned_names_with_spec_te(
    path: &Path,
    library: &Library,
    generate_spec_te: bool,
) -> Vec<String> {
    let Ok(files) = sema::load::load_for_tlc_with(path, library, generate_spec_te) else {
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
        .collect()
}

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

/// Byte offset of the outer module's closing delimiter, excluding comments and postamble
pub fn module_end(src: &str) -> Option<usize> {
    lexer::lex(src)
        .tokens
        .iter()
        .rev()
        .find(|t| t.kind == lexer::Tk::EndModule)
        .map(|t| t.start as usize)
}

/// A LOCAL definition or instance that a module extending its module cannot see
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HiddenDeclaration<'a> {
    /// The defined name, or `None` for an unnamed `LOCAL INSTANCE`
    pub name: Option<&'a str>,
    /// The source text from `LOCAL` through its last token
    pub text: &'a str,
    /// Every identifier and canonical operator symbol in the text, which includes each name
    /// it uses
    pub mentions: Vec<&'a str>,
}

/// The outer module's LOCAL definitions and instances that a module extending it cannot see,
/// in declaration order
///
/// SANY exports a LOCAL definition that a RECURSIVE declaration names, so it is not listed
pub fn hidden_declarations<'a>(
    module: &'a ast::Module,
    src: &'a str,
) -> Option<Vec<HiddenDeclaration<'a>>> {
    let tokens = lexer::lex(src).tokens;
    let recursive: std::collections::HashSet<&str> = module
        .units
        .iter()
        .filter_map(|unit| match unit {
            ast::Unit::Recursive(decls) => Some(decls),
            _ => None,
        })
        .flatten()
        .map(|d| &*d.name.name)
        .collect();
    module
        .units
        .iter()
        .filter_map(|unit| match unit {
            ast::Unit::Def(def) if def.local && !recursive.contains(&*def.name.name) => {
                Some((Some(&*def.name.name), def.range))
            }
            ast::Unit::Instance {
                local: true,
                instance,
            } => Some((None, instance.range)),
            _ => None,
        })
        .map(|(name, r)| {
            let start = tokens
                .partition_point(|t| (t.begin_line, t.begin_col) < (r.begin_line, r.begin_col));
            let end =
                tokens.partition_point(|t| (t.end_line, t.end_col) <= (r.end_line, r.end_col));
            let span = tokens.get(start..end)?;
            let (first, last) = (span.first()?, span.last()?);
            let mentions = span
                .iter()
                .filter_map(|t| match t.kind {
                    lexer::Tk::Ident => Some(t.text(src)),
                    lexer::Tk::Op { canon, .. } => Some(canon),
                    _ => None,
                })
                .collect();
            Some(HiddenDeclaration {
                name,
                text: src.get(first.start as usize..last.end as usize)?,
                mentions,
            })
        })
        .collect()
}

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

    /// This library with `dir` searched just before the root module's own directory, or last
    /// when the path does not search that directory
    pub fn with_dir_before_root(mut self, dir: PathBuf) -> Self {
        let at = (self.path.iter())
            .position(|d| *d == SearchDir::RootDir)
            .unwrap_or(self.path.len());
        self.path.insert(at, SearchDir::Dir(dir));
        self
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

/// Parses and checks the module in `path` and every module it extends or instantiates
pub fn check_file(path: &Path, library: &Library) -> Checked {
    sema::check(path, library)
}
