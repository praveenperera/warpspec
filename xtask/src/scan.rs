//! Scans TLA+ specs and TLC configs for the features a new checker must support
//!
//! Writes `<prefix>-models.tsv` (one row per TLC model: cfg plus root module) and
//! `<prefix>-summary.md` (feature share across models); for tlaplus/Examples also
//! `<prefix>-oracle.tsv` from the manifests (models with distinctStates)
//!
//! Detection is regex-based on comment-stripped source, so counts are approximate: PlusCal
//! sits in comments and is caught through its translation, while operators defined but never
//! used still count. Feature use is taken over the root module plus every local module it
//! EXTENDS or INSTANCEs, transitively

use std::collections::{BTreeSet, HashMap, HashSet};
use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use clap::{Args, ValueEnum};
use color_eyre::eyre::{Result, WrapErr};
use rayon::prelude::*;
use regex::Regex;
use serde::{Deserialize, Deserializer};
use serde_json::Value;

#[derive(Debug, Args)]
pub struct ScanArgs {
    /// Corpus layout
    kind: CorpusKind,
    /// Corpus root
    root: PathBuf,
    /// Output prefix: writes <prefix>-models.tsv and <prefix>-summary.md
    prefix: PathBuf,
}

#[derive(Debug, Clone, Copy, ValueEnum)]
enum CorpusKind {
    /// tlaplus/Examples: models come from specifications/*/manifest.json
    Examples,
}

/// Runs the scan
pub fn run(args: ScanArgs) -> Result<()> {
    let root = args
        .root
        .canonicalize()
        .wrap_err_with(|| format!("could not resolve {}", args.root.display()))?;
    match args.kind {
        CorpusKind::Examples => scan_examples(&root, &args.prefix),
    }
}

/// A tlaplus/Examples `manifest.json`, down to the fields the tools read
#[derive(Debug, Deserialize)]
pub struct Manifest {
    #[serde(default)]
    pub modules: Vec<ManifestModule>,
}

impl Manifest {
    /// Reads and parses a manifest
    pub fn read(path: &Path) -> Result<Self> {
        let text = fs::read(path).wrap_err_with(|| format!("could not read {}", path.display()))?;
        serde_json::from_slice(&text)
            .wrap_err_with(|| format!("could not parse {}", path.display()))
    }
}

#[derive(Debug, Deserialize)]
pub struct ManifestModule {
    pub path: String,
    #[serde(default)]
    pub features: Vec<String>,
    #[serde(default)]
    pub models: Vec<ManifestModel>,
}

/// One model entry; values the reports print verbatim stay JSON values
#[derive(Debug, Deserialize)]
pub struct ManifestModel {
    pub path: String,
    #[serde(default)]
    pub mode: Value,
    #[serde(default)]
    pub result: Value,
    #[serde(default)]
    pub runtime: Value,
    #[serde(rename = "distinctStates", default, deserialize_with = "present")]
    pub distinct_states: Option<Value>,
    #[serde(rename = "totalStates", default, deserialize_with = "present")]
    pub total_states: Option<Value>,
    #[serde(rename = "stateDepth", default, deserialize_with = "present")]
    pub state_depth: Option<Value>,
    #[serde(default, deserialize_with = "present")]
    pub workers: Option<Value>,
}

/// A key that is present counts even when its value is null, as `key in dict` does
fn present<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Option<Value>, D::Error> {
    Value::deserialize(deserializer).map(Some)
}

/// Formats a JSON value the way Python's `str()` prints the decoded value
fn py_str(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        Value::Null => "None".to_owned(),
        Value::Bool(true) => "True".to_owned(),
        Value::Bool(false) => "False".to_owned(),
        other => other.to_string(),
    }
}

/// Operator families, matched on comment-stripped module text
const MODULE_FEATURES: [(&str, &str); 26] = [
    ("fairness_WF_SF", r"\b[WS]F_"),
    ("ENABLED", r"\bENABLED\b"),
    ("CHOOSE", r"\bCHOOSE\b"),
    (
        "sequences",
        r"\b(Append|Head|Tail|SubSeq|Len|Seq|SelectSeq)\s*\(|\\o\b",
    ),
    ("records", r"\[\s*[A-Za-z_][A-Za-z0-9_]*\s*\|->"),
    (
        "functions_ctor",
        r"\[\s*[A-Za-z_][A-Za-z0-9_]*\s*\\in\b[^\]]*\|->",
    ),
    ("function_sets", r"\[\s*[^\]|]*->\s*[^\]]*\]"),
    ("EXCEPT", r"\bEXCEPT\b"),
    ("SUBSET_powerset", r"\bSUBSET\b"),
    ("UNION", r"\bUNION\b"),
    ("strings", r#""[^"\n]*""#),
    ("RECURSIVE", r"\bRECURSIVE\b"),
    ("LAMBDA", r"\bLAMBDA\b"),
    ("Cardinality", r"\bCardinality\s*\("),
    (
        "Bags",
        r"\b(BagAdd|BagRemove|BagToSet|SetToBag|CopiesIn|EmptyBag)\b|\(\+\)|\(-\)",
    ),
    ("unbounded_Int_Nat", r"\\in\s+(Int|Nat)\b"),
    ("Reals", r"\bReals\b"),
    ("TLCGet_TLCSet", r"\bTLC(Get|Set)\s*\("),
    ("Print", r"\bPrintT?\s*\("),
    ("Assert", r"\bAssert\s*\("),
    ("RandomElement", r"\bRandomElement\s*\("),
    ("Permutations_SortSeq", r"\b(Permutations|SortSeq)\s*\("),
    (
        "TLCExt",
        r"\b(AssertError|AssertEq|Trace|CounterExample|ToTrace|TLCDefer|TLCNoOp|PickSuccessor|TLCModelValue|TLCCache|TLCFP|TLCEval|Unchanged)\b",
    ),
    (
        "IOUtils_Json_CSV",
        r"\b(IOExec|IOEnv|IOEnvExec|IOSerialize|IODeserialize|ndJsonDeserialize|ndJsonSerialize|JsonDeserialize|JsonSerialize|CSVWrite|CSVRead|CSVRecords|Serialize|Deserialize)\b",
    ),
    ("action_composition", r"\\cdot\b"),
    ("temporal_in_module", r"<>|~>|\[\]"),
];

static FEATURE_REGEXES: LazyLock<Vec<(&'static str, Regex)>> = LazyLock::new(|| {
    MODULE_FEATURES
        .iter()
        .map(|&(name, pattern)| (name, Regex::new(pattern).expect("feature regex")))
        .collect()
});

/// Standard and community modules, which are recorded but never followed into
const STD_MODULES: [&str; 42] = [
    "Naturals",
    "Integers",
    "Reals",
    "Sequences",
    "FiniteSets",
    "Bags",
    "TLC",
    "RealTime",
    "Randomization",
    "TLCExt",
    "Json",
    "IOUtils",
    "CSV",
    "Functions",
    "SequencesExt",
    "FiniteSetsExt",
    "Folds",
    "Relation",
    "Graphs",
    "BagsExt",
    "Bitwise",
    "DyadicRationals",
    "Combinatorics",
    "Statistics",
    "SVG",
    "UndirectedGraphs",
    "VectorClocks",
    "ShiftRegister",
    "Strings",
    "Apalache",
    "Variants",
    "TLAPS",
    "NaturalsInduction",
    "WellFoundedInduction",
    "SequenceTheorems",
    "FiniteSetTheorems",
    "FunctionTheorems",
    "Option",
    "DifferentialEquations",
    "Heap",
    "GraphViz",
    "Mapping",
];

/// The standard modules TLC ships, which don't count as community modules
const BUILTIN_MODULES: [&str; 12] = [
    "Naturals",
    "Integers",
    "Reals",
    "Sequences",
    "FiniteSets",
    "Bags",
    "TLC",
    "RealTime",
    "Randomization",
    "TLAPS",
    "Apalache",
    "Variants",
];

fn is_std_module(name: &str) -> bool {
    STD_MODULES.contains(&name)
}

fn is_community_module(name: &str) -> bool {
    is_std_module(name) && !BUILTIN_MODULES.contains(&name)
}

/// TLC config sections the scan records
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum CfgKey {
    Init,
    Next,
    Specification,
    Invariant,
    Property,
    Constant,
    Symmetry,
    View,
    Constraint,
    ActionConstraint,
    Alias,
    Postcondition,
    CheckDeadlock,
}

impl CfgKey {
    /// The section a config keyword opens, plural spellings included
    fn parse(token: &str) -> Option<Self> {
        Some(match token {
            "INIT" => Self::Init,
            "NEXT" => Self::Next,
            "SPECIFICATION" => Self::Specification,
            "INVARIANT" | "INVARIANTS" => Self::Invariant,
            "PROPERTY" | "PROPERTIES" => Self::Property,
            "CONSTANT" | "CONSTANTS" => Self::Constant,
            "SYMMETRY" => Self::Symmetry,
            "VIEW" => Self::View,
            "CONSTRAINT" | "CONSTRAINTS" => Self::Constraint,
            "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => Self::ActionConstraint,
            "ALIAS" => Self::Alias,
            "POSTCONDITION" | "POSTCONDITIONS" => Self::Postcondition,
            "CHECK_DEADLOCK" => Self::CheckDeadlock,
            _ => return None,
        })
    }
}

/// A TLC config as the tokens under each section keyword
#[derive(Debug, Default)]
struct Cfg(HashMap<CfgKey, Vec<String>>);

impl Cfg {
    fn parse(text: &str) -> Self {
        static LINE_COMMENT: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"\\\*[^\n]*").expect("cfg comment regex"));
        static BLOCK_COMMENT: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"(?s)\(\*.*?\*\)").expect("cfg comment regex"));
        static TOKEN: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"[A-Za-z_][A-Za-z0-9_!]*|<-|=|\{|\}|,|\S").expect("cfg token regex")
        });
        let text = LINE_COMMENT.replace_all(text, "");
        let text = BLOCK_COMMENT.replace_all(&text, "");
        let mut sections: HashMap<CfgKey, Vec<String>> = HashMap::new();
        let mut current = None;
        for token in TOKEN.find_iter(&text).map(|m| m.as_str()) {
            if let Some(key) = CfgKey::parse(token) {
                current = Some(key);
                sections.entry(key).or_default();
            } else if let Some(key) = current {
                sections.entry(key).or_default().push(token.to_owned());
            }
        }

        Self(sections)
    }

    fn tokens(&self, key: CfgKey) -> &[String] {
        self.0.get(&key).map(Vec::as_slice).unwrap_or_default()
    }

    fn has(&self, key: CfgKey) -> bool {
        !self.tokens(key).is_empty()
    }

    fn identifiers(&self, key: CfgKey) -> impl Iterator<Item = &str> {
        self.tokens(key)
            .iter()
            .map(String::as_str)
            .filter(|t| is_identifier(t))
    }
}

/// Python's `str.isidentifier` over the tokens a config yields
fn is_identifier(token: &str) -> bool {
    let mut chars = token.chars();
    chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
        && chars.all(|c| c == '_' || c.is_alphanumeric())
}

/// Reads a file as Python's `read_text(errors="replace")` does, universal newlines included
fn read_text(path: &Path) -> io::Result<String> {
    let bytes = fs::read(path)?;
    let text = String::from_utf8_lossy(&bytes);
    Ok(text.replace("\r\n", "\n").replace('\r', "\n"))
}

/// Drops TLA+ comments; block comments nest, so they are walked by depth
pub fn strip_comments(text: &str) -> String {
    // every delimiter is ASCII, so byte-wise copying never splits a character
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let (mut i, mut depth) = (0, 0usize);
    while i < bytes.len() {
        let rest = &bytes[i..];
        if rest.starts_with(b"(*") {
            depth += 1;
            i += 2;
        } else if depth > 0 && rest.starts_with(b"*)") {
            depth -= 1;
            i += 2;
        } else if depth > 0 {
            i += 1;
        } else if rest.starts_with(b"\\*") {
            i = rest
                .iter()
                .position(|&b| b == b'\n')
                .map_or(bytes.len(), |j| i + j);
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }

    String::from_utf8(out).expect("comment stripping keeps whole characters")
}

/// Module names a module EXTENDS or INSTANCEs, in name order
fn module_name_refs(code: &str) -> BTreeSet<String> {
    static EXTENDS: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"\bEXTENDS\b([^\n]*(?:\n\s*,[^\n]*)*)").expect("EXTENDS regex")
    });
    static IDENT: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"[A-Za-z_][A-Za-z0-9_]*").expect("identifier regex"));
    static INSTANCE: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"\bINSTANCE\s+([A-Za-z_][A-Za-z0-9_]*)").expect("INSTANCE regex")
    });
    let mut refs = BTreeSet::new();
    for caps in EXTENDS.captures_iter(code) {
        refs.extend(IDENT.find_iter(&caps[1]).map(|m| m.as_str().to_owned()));
    }

    refs.extend(INSTANCE.captures_iter(code).map(|caps| caps[1].to_owned()));
    refs
}

/// A spec tree local modules are looked up in
struct Corpus {
    root: PathBuf,
}

/// A root module plus every local module it reaches
struct Closure {
    /// Comment-stripped text of each module, in visit order
    modules: Vec<(PathBuf, String)>,
    /// Standard and community modules referenced along the way
    std: BTreeSet<String>,
}

impl Corpus {
    /// A local module lives next to the spec or in an ancestor within the corpus
    fn find_module(&self, start: &Path, name: &str) -> Option<PathBuf> {
        let mut dir = start;
        loop {
            let candidate = dir.join(format!("{name}.tla"));
            if candidate.exists() {
                return Some(candidate);
            }

            if dir == self.root {
                return None;
            }

            dir = dir.parent()?;
        }
    }

    fn closure(&self, root_module: &Path) -> io::Result<Closure> {
        let mut seen: HashSet<PathBuf> = HashSet::new();
        let mut modules = Vec::new();
        let mut std = BTreeSet::new();
        let mut stack = vec![root_module.to_path_buf()];
        while let Some(path) = stack.pop() {
            if seen.contains(&path) {
                continue;
            }

            let code = strip_comments(&read_text(&path)?);
            for name in module_name_refs(&code) {
                if is_std_module(&name) {
                    std.insert(name);
                } else if let Some(found) =
                    self.find_module(path.parent().unwrap_or(&self.root), &name)
                {
                    stack.push(found);
                }
            }

            seen.insert(path.clone());
            modules.push((path, code));
        }

        Ok(Closure { modules, std })
    }
}

/// The body of operator `name`'s first definition: from its `==` up to the next line that
/// starts a definition or the module's end
fn definition_body<'a>(code: &'a str, name: &str) -> &'a str {
    // anchored at a line start, the same shape as the head below
    static NEXT_DEFINITION: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"^(?:\s*[A-Za-z_][A-Za-z0-9_]*\s*(?:\([^)]*\))?\s*==|====)")
            .expect("definition regex")
    });
    let head = Regex::new(&format!(
        r"(?m)^\s*{}\s*(?:\([^)]*\))?\s*==",
        regex::escape(name)
    ))
    .expect("definition head regex");
    let Some(found) = head.find(code) else {
        return "";
    };

    let start = found.end();
    let bytes = code.as_bytes();
    // the body runs lazily up to the first line start where another definition begins
    let end = (start..code.len())
        .filter(|&p| p > 0 && bytes[p - 1] == b'\n')
        .find(|&p| NEXT_DEFINITION.is_match(&code[p..]))
        .unwrap_or(code.len());
    &code[start..end]
}

/// One TSV row: column name and printed value, in column order
type Row = Vec<(String, String)>;

fn push(row: &mut Row, key: &str, value: impl ToString) {
    row.push((key.to_owned(), value.to_string()));
}

/// Feature columns for one model
fn analyse(corpus: &Corpus, tla: &Path, cfg_path: &Path) -> io::Result<Row> {
    let closure = corpus.closure(tla)?;
    let code = closure
        .modules
        .iter()
        .map(|(_, code)| code.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    let cfg = Cfg::parse(&read_text(cfg_path)?);
    let mut row = Row::new();
    for (name, regex) in FEATURE_REGEXES.iter() {
        push(&mut row, name, u8::from(regex.is_match(&code)));
    }

    let community: Vec<&str> = closure
        .std
        .iter()
        .map(String::as_str)
        .filter(|name| is_community_module(name))
        .collect();
    push(&mut row, "community_modules", community.join(","));
    let java = tla.parent().is_some_and(has_java_file);
    push(&mut row, "java_override_nearby", u8::from(java));
    for (key, name) in [
        (CfgKey::Symmetry, "SYMMETRY"),
        (CfgKey::View, "VIEW"),
        (CfgKey::Constraint, "CONSTRAINT"),
        (CfgKey::ActionConstraint, "ACTION_CONSTRAINT"),
        (CfgKey::Alias, "ALIAS"),
        (CfgKey::Postcondition, "POSTCONDITION"),
    ] {
        push(&mut row, &format!("cfg_{name}"), u8::from(cfg.has(key)));
    }

    push(
        &mut row,
        "cfg_INVARIANT",
        cfg.identifiers(CfgKey::Invariant).count(),
    );
    let props: Vec<&str> = cfg.identifiers(CfgKey::Property).collect();
    push(&mut row, "cfg_PROPERTY", props.len());
    // a property is liveness when its body mentions eventually or leads-to
    let live = props
        .iter()
        .filter(|prop| {
            let body = definition_body(&code, prop);
            body.is_empty() || body.contains("<>") || body.contains("~>")
        })
        .count();
    push(&mut row, "liveness_props", live);
    let no_deadlock = cfg
        .tokens(CfgKey::CheckDeadlock)
        .iter()
        .any(|t| t == "FALSE");
    push(&mut row, "cfg_no_deadlock", u8::from(no_deadlock));
    let override_ = cfg.tokens(CfgKey::Constant).iter().any(|t| t == "<-");
    push(&mut row, "cfg_constant_override_<-", u8::from(override_));
    push(&mut row, "n_modules", closure.modules.len());
    Ok(row)
}

/// Whether any entry named `*.java` sits below `dir`, as `rglob("*.java")` finds them
fn has_java_file(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };

    entries.flatten().any(|entry| {
        entry.file_name().to_string_lossy().ends_with(".java")
            || entry
                .file_type()
                .is_ok_and(|kind| kind.is_dir() && has_java_file(&entry.path()))
    })
}

/// Entries directly in `dir` whose names satisfy `wanted`
fn find_in(dir: &Path, wanted: impl Fn(&str) -> bool) -> Vec<PathBuf> {
    fs::read_dir(dir)
        .map(|entries| {
            entries
                .flatten()
                .filter(|entry| wanted(&entry.file_name().to_string_lossy()))
                .map(|entry| entry.path())
                .collect()
        })
        .unwrap_or_default()
}

/// Analyses a model into `row`, recording the error instead when a file can't be read, so the
/// scan keeps going over odd specs
fn analyse_into(row: &mut Row, corpus: &Corpus, tla: &Path, cfg: &Path) {
    match analyse(corpus, tla, cfg) {
        Ok(features) => row.extend(features),
        Err(err) => push(row, "error", format!("{:?}: {err}", err.kind())),
    }
}

fn with_suffix(prefix: &Path, suffix: &str) -> PathBuf {
    let mut path = OsString::from(prefix.as_os_str());
    path.push(suffix);
    PathBuf::from(path)
}

fn scan_examples(root: &Path, prefix: &Path) -> Result<()> {
    let corpus = Corpus {
        root: root.to_path_buf(),
    };
    let mut manifests = find_in(&root.join("specifications"), |_| true)
        .into_iter()
        .map(|dir| dir.join("manifest.json"))
        .filter(|path| path.exists())
        .collect::<Vec<_>>();
    manifests.sort();

    let mut jobs = Vec::new();
    let mut oracle = Vec::new();
    for path in manifests {
        for module in Manifest::read(&path)?.modules {
            let pluscal = module.features.iter().any(|f| f == "pluscal");
            for model in &module.models {
                let mode = match &model.mode {
                    Value::String(mode) => mode.clone(),
                    _ => "simulate".to_owned(),
                };
                let mut row = Row::new();
                push(&mut row, "spec", &module.path);
                push(&mut row, "cfg", &model.path);
                push(&mut row, "mode", mode);
                push(&mut row, "result", py_str(&model.result));
                push(
                    &mut row,
                    "distinct",
                    model
                        .distinct_states
                        .as_ref()
                        .map(py_str)
                        .unwrap_or_default(),
                );
                push(&mut row, "runtime", py_str(&model.runtime));
                push(&mut row, "pluscal", u8::from(pluscal));
                jobs.push((row, root.join(&module.path), root.join(&model.path)));
                if let Some(distinct) = &model.distinct_states {
                    let optional = |v: &Option<Value>| v.as_ref().map(py_str).unwrap_or_default();
                    oracle.push((
                        distinct.as_f64().unwrap_or(0.0),
                        [
                            model.path.clone(),
                            py_str(distinct),
                            optional(&model.total_states),
                            optional(&model.state_depth),
                            py_str(&model.runtime),
                            py_str(&model.result),
                            optional(&model.workers),
                        ],
                    ));
                }
            }
        }
    }

    let rows: Vec<Row> = jobs
        .into_par_iter()
        .map(|(mut row, tla, cfg)| {
            analyse_into(&mut row, &corpus, &tla, &cfg);
            row
        })
        .collect();
    write(&rows, prefix)?;

    // most distinct states first; the stable sort keeps manifest order among ties
    oracle.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut tsv = String::from("cfg\tdistinct\ttotal\tdepth\truntime\tresult\tworkers\n");
    for (_, fields) in oracle {
        tsv.push_str(&fields.join("\t"));
        tsv.push('\n');
    }

    write_file(&with_suffix(prefix, "-oracle.tsv"), &tsv)
}

fn get<'r>(row: &'r Row, key: &str) -> Option<&'r str> {
    row.iter().find(|(k, _)| k == key).map(|(_, v)| v.as_str())
}

/// Counts in first-seen order, most common first, as `Counter.most_common` lists them
fn most_common<'a>(items: impl Iterator<Item = &'a str>) -> Vec<(&'a str, usize)> {
    let mut counts: Vec<(&str, usize)> = Vec::new();
    for item in items {
        match counts.iter_mut().find(|(k, _)| *k == item) {
            Some((_, n)) => *n += 1,
            None => counts.push((item, 1)),
        }
    }

    counts.sort_by_key(|&(_, n)| std::cmp::Reverse(n));
    counts
}

fn write(rows: &[Row], prefix: &Path) -> Result<()> {
    let mut cols: Vec<&str> = Vec::new();
    for row in rows {
        for (key, _) in row {
            if !cols.contains(&key.as_str()) {
                cols.push(key);
            }
        }
    }

    let mut tsv = cols.join("\t");
    tsv.push('\n');
    for row in rows {
        let fields: Vec<&str> = cols.iter().map(|c| get(row, c).unwrap_or("")).collect();
        tsv.push_str(&fields.join("\t"));
        tsv.push('\n');
    }

    write_file(&with_suffix(prefix, "-models.tsv"), &tsv)?;

    let n = rows.len();
    let tlc: Vec<&Row> = rows
        .iter()
        .filter(|row| {
            matches!(
                get(row, "mode"),
                Some("exhaustive search" | "simulate" | "generate" | "")
            )
        })
        .collect();
    let specs: HashSet<&str> = tlc.iter().filter_map(|row| get(row, "spec")).collect();
    const NOT_FEATURES: [&str; 9] = [
        "spec",
        "cfg",
        "mode",
        "result",
        "distinct",
        "runtime",
        "community_modules",
        "n_modules",
        "error",
    ];
    let mut lines = vec![
        "# Feature usage: tlaplus/Examples models listed in manifests".to_owned(),
        String::new(),
        format!(
            "{} TLC models (of {n} listed) over {} root modules",
            tlc.len(),
            specs.len()
        ),
        String::new(),
        "| feature | models using it | share of models | root modules using it |".to_owned(),
        "|---|---|---|---|".to_owned(),
    ];
    for col in cols.iter().filter(|c| !NOT_FEATURES.contains(c)) {
        let used: Vec<&&Row> = tlc
            .iter()
            .filter(|row| !matches!(get(row, col).unwrap_or("0"), "0" | "" | "None"))
            .collect();
        let used_specs: HashSet<&str> = used.iter().filter_map(|row| get(row, "spec")).collect();
        let share = 100.0 * used.len() as f64 / tlc.len().max(1) as f64;
        lines.push(format!(
            "| {col} | {} | {share:.0}% | {} |",
            used.len(),
            used_specs.len()
        ));
    }

    let modules = most_common(
        tlc.iter()
            .flat_map(|row| get(row, "community_modules").unwrap_or("").split(','))
            .filter(|m| !m.is_empty()),
    );
    let modules: Vec<String> = modules.iter().map(|(k, v)| format!("{k} {v}")).collect();
    lines.extend([
        String::new(),
        format!("Community modules (models): {}", modules.join(", ")),
    ]);
    let errors = rows
        .iter()
        .filter(|row| get(row, "error").is_some_and(|e| !e.is_empty()))
        .count();
    lines.extend([String::new(), format!("Scan errors: {errors}")]);

    let mut summary = lines.join("\n");
    summary.push('\n');
    write_file(&with_suffix(prefix, "-summary.md"), &summary)
}

fn write_file(path: &Path, text: &str) -> Result<()> {
    fs::write(path, text).wrap_err_with(|| format!("could not write {}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comments_strip_with_nesting() {
        let text = "a (* x (* y *) z *) b \\* line\nc (*) still *) d é";
        assert_eq!(strip_comments(text), "a  b \nc  d é");
    }

    #[test]
    fn definition_body_stops_at_the_next_definition() {
        let code =
            "Spec == Init /\\ [][Next]_v\n\nLive == <>(x = 1)\n  /\\ TRUE\nOther(a) == a\n====\n";
        assert_eq!(definition_body(code, "Live"), " <>(x = 1)\n  /\\ TRUE\n");
        assert_eq!(definition_body(code, "Spec"), " Init /\\ [][Next]_v\n");
        assert_eq!(definition_body(code, "Other"), " a\n");
        assert_eq!(definition_body(code, "Missing"), "");
    }

    #[test]
    fn cfg_sections_and_identifiers() {
        let cfg = Cfg::parse(
            "\\* note\nSPECIFICATION Spec\nINVARIANTS TypeOK Safe\nPROPERTIES (* c *) Live\n\
             CONSTANTS N = 3 Proc <- MCProc\nCHECK_DEADLOCK FALSE\n",
        );
        assert_eq!(
            cfg.identifiers(CfgKey::Invariant).collect::<Vec<_>>(),
            ["TypeOK", "Safe"]
        );
        assert_eq!(
            cfg.identifiers(CfgKey::Property).collect::<Vec<_>>(),
            ["Live"]
        );
        assert!(cfg.tokens(CfgKey::Constant).iter().any(|t| t == "<-"));
        assert_eq!(cfg.tokens(CfgKey::CheckDeadlock), ["FALSE"]);
        assert!(!cfg.has(CfgKey::Symmetry));
    }
}
