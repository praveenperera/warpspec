//! `tla2sany.xml.XMLExporter` for `warpspec java`: parses and semantically checks a TLA+ module
//! with `warpspec-syntax` and writes SANY's XML parse tree (`sany.xsd`) to stdout without Java.
//!
//! Accepts the flags of TLC's `tla2sany.xml.XMLExporter`:
//! - `-I DIR` (repeatable): add `DIR` to the module search path
//! - `-o`: offline mode (skip XML schema validation; always offline here)
//! - `-r`: restrict mode (include only entries reachable from the root module)
//! - `-t`: terse (compact XML without indentation or unnecessary newlines)
//! - `-u`: uncomment (accepted for compatibility)
//! - `-s`: accepted for compatibility
//! - `-h`, `-help`, `--help`: print usage and exit 0

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::ffi::OsString;
use std::fmt::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use warpspec_modules::Standard;
use warpspec_syntax::{Checked, Library, SearchDir, check_file};

use crate::java::ModulePath;

/// The pseudo-module name SANY assigns to built-in operators in XML `<filename>`
const BUILTINS_FILE: &str = "--TLA+ BUILTINS--";

const USAGE: &str =
    "Usage: tla2sany.xml.XMLExporter [-I DIR]... [-o] [-r] [-t] [-u] [-s] [-h] FILE";

const HELP: &str = "\
Emit SANY's semantic parse tree as XML (warpspec)

Usage: tla2sany.xml.XMLExporter [-I DIR]... [-o] [-r] [-t] [-u] [-s] [-h] FILE

Options:
  -I DIR              Include directory to search for module dependencies; repeatable
  -o                  Offline mode; skip XML schema validation step
  -r                  Restrict mode; include only entries reachable from the specified module
  -t                  Terse; format XML without indentation or extra newlines
  -u                  Uncomment; accepted for compatibility
  -s                  Accepted for compatibility
  -h, -help, --help   Print this usage information";

/// Known SANY XML context entry tags that appear as reference targets (`<TagRef>`)
const ENTRY_TAGS: &[&str] = &[
    "BuiltInKind",
    "UserDefinedOpKind",
    "ModuleInstanceKind",
    "NumberedProofStepKind",
    "OpDeclNode",
    "FormalParamNode",
    "ModuleNode",
    "TheoremDefNode",
    "AssumeDef",
    "TheoremNode",
    "AssumeNode",
];

/// A parsed `tla2sany.xml.XMLExporter` command line
#[derive(Debug, PartialEq, Eq)]
pub struct Invocation {
    pub spec: PathBuf,
    pub includes: Vec<PathBuf>,
    pub offline: bool,
    pub restrict: bool,
    pub terse: bool,
    pub uncomment: bool,
}

/// Why an `XMLExporter` command line cannot run
#[derive(Debug, PartialEq, Eq)]
pub enum ArgError {
    Help,
    Unknown(String),
    MissingValue(String),
    NoSpec,
    TooManySpecs(String, String),
}

impl fmt::Display for ArgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Help => f.write_str("-help"),
            Self::Unknown(flag) => write!(f, "unrecognized option: {flag}"),
            Self::MissingValue(flag) => write!(f, "the option {flag} needs a value"),
            Self::NoSpec => f.write_str("at least one .tla file must be given"),
            Self::TooManySpecs(a, b) => {
                write!(f, "only one TLA file to check allowed (got {a} and {b})")
            }
        }
    }
}

/// Parses `tla2sany.xml.XMLExporter`'s command line
pub fn parse(args: &[OsString]) -> Result<Invocation, ArgError> {
    let mut spec: Option<PathBuf> = None;
    let mut includes = Vec::new();
    let mut offline = false;
    let mut restrict = false;
    let mut terse = false;
    let mut uncomment = false;
    let mut only_specs = false;

    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        let text = arg.to_string_lossy();
        if only_specs || !text.starts_with('-') || text == "-" {
            let next = with_extension(PathBuf::from(arg));
            if let Some(first) = &spec {
                return Err(ArgError::TooManySpecs(
                    first.display().to_string(),
                    next.display().to_string(),
                ));
            }
            spec = Some(next);
            continue;
        }
        match &*text {
            "--" => only_specs = true,
            "-h" | "-help" | "--help" => return Err(ArgError::Help),
            "-o" => offline = true,
            "-r" => restrict = true,
            "-t" => terse = true,
            "-u" => uncomment = true,
            "-s" => {}
            "-I" => {
                let dir = iter
                    .next()
                    .ok_or_else(|| ArgError::MissingValue("-I".into()))?;
                includes.push(PathBuf::from(dir));
            }
            flag if flag.starts_with("-I") && flag.len() > 2 => {
                includes.push(PathBuf::from(&flag[2..]));
            }
            // Combined short flags such as `-ot` or `-ru`
            flag if flag.len() > 2
                && flag.starts_with('-')
                && !flag.starts_with("--")
                && flag[1..].chars().all(|c| "ortus".contains(c)) =>
            {
                for c in flag[1..].chars() {
                    match c {
                        'o' => offline = true,
                        'r' => restrict = true,
                        't' => terse = true,
                        'u' => uncomment = true,
                        's' => {}
                        _ => unreachable!(),
                    }
                }
            }
            flag => return Err(ArgError::Unknown(flag.into())),
        }
    }

    let spec = spec.ok_or(ArgError::NoSpec)?;
    Ok(Invocation {
        spec,
        includes,
        offline,
        restrict,
        terse,
        uncomment,
    })
}

fn with_extension(spec: PathBuf) -> PathBuf {
    if spec
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("tla"))
    {
        return spec;
    }
    let mut name = spec.into_os_string();
    name.push(".tla");
    PathBuf::from(name)
}

/// Runs `tla2sany.xml.XMLExporter` under `warpspec java`
pub fn main(args: &[OsString], module_path: &ModulePath) -> ExitCode {
    let inv = match parse(args) {
        Ok(inv) => inv,
        Err(ArgError::Help) => {
            println!("{HELP}");
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            eprintln!("ERROR: {e}\n{USAGE}");
            return ExitCode::from(1);
        }
    };

    let spec = find_spec(&inv.spec, &inv.includes, module_path);
    let library = build_library(&spec, &inv.includes, module_path);
    let checked = check_file(&spec, &library);

    if !checked.accepted() {
        for d in checked.errors() {
            eprintln!(
                "ERROR: {} error in module {}: {}",
                d.phase, d.module, d.message
            );
        }
        eprintln!("ERROR: Failed to parse module.");
        return ExitCode::from(2);
    }

    match export_xml(&checked, &library, inv.restrict, inv.terse) {
        Ok(xml) => {
            print!("{xml}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("ERROR: {e}");
            // TLC's `XMLExporter` exits 7 on XML serialization / character errors (2 is parse failure)
            ExitCode::from(7)
        }
    }
}

/// Finds the root spec as `tla2sany.xml.XMLExporter` does: where its path points, then `-I`
/// directories, then `ModulePath`
fn find_spec(spec: &Path, includes: &[PathBuf], module_path: &ModulePath) -> PathBuf {
    if spec.is_file() || spec.is_absolute() {
        return spec.to_path_buf();
    }
    for dir in includes.iter().cloned().chain(module_path.dirs()) {
        let candidate = dir.join(spec);
        if candidate.is_file() {
            return candidate;
        }
    }
    spec.to_path_buf()
}

/// Module search path for `XMLExporter`: working directory, `-I` dirs, spec's parent dir,
/// Java module path, then built-in CommunityModules/TLC/TLAPS and SANY standard modules
fn build_library(spec: &Path, includes: &[PathBuf], module_path: &ModulePath) -> Library {
    let mut dirs = vec![SearchDir::Dir(PathBuf::new())];
    dirs.extend(includes.iter().cloned().map(SearchDir::Dir));
    if let Some(parent) = spec.parent()
        && !parent.as_os_str().is_empty()
    {
        dirs.push(SearchDir::Dir(parent.to_path_buf()));
    }
    dirs.extend(module_path.dirs().map(SearchDir::Dir));
    warpspec_modules::add_to(Library::with_path(dirs), Standard::Sany)
}

/// Parsed S-expression from `warpspec_syntax::Checked::dump()`
#[derive(Clone, Debug, PartialEq, Eq)]
enum SExpr {
    Element { tag: String, children: Vec<SExpr> },
    Leaf { tag: String, text: String },
    Ref(RefKey),
}

/// Canonical identity of a context table entry
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct RefKey {
    tag: String,
    name: String,
    /// `None` for built-in operators (`--TLA+ BUILTINS--`), `Some((module, line, col))` otherwise
    loc: Option<(String, u32, u32)>,
}

/// Parses one line of `Checked::dump()` into an [`SExpr`]
fn parse_dump_line(line: &str, default_module: &str) -> Option<SExpr> {
    let mut p = Parser {
        bytes: line.as_bytes(),
        src: line,
        pos: 0,
        default_module,
    };
    p.skip_ws();
    p.parse_expr()
}

struct Parser<'a> {
    bytes: &'a [u8],
    src: &'a str,
    pos: usize,
    default_module: &'a str,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos] == b' ' {
            self.pos += 1;
        }
    }

    fn parse_expr(&mut self) -> Option<SExpr> {
        self.skip_ws();
        let b = *self.bytes.get(self.pos)?;
        if b == b'(' {
            self.pos += 1;
            let tag_start = self.pos;
            while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b' ' | b')') {
                self.pos += 1;
            }
            let tag = self.src[tag_start..self.pos].to_string();
            let mut children = Vec::new();
            loop {
                self.skip_ws();
                match self.bytes.get(self.pos) {
                    Some(b')') => {
                        self.pos += 1;
                        return Some(SExpr::Element { tag, children });
                    }
                    Some(_) => {
                        children.push(self.parse_expr()?);
                    }
                    None => return None,
                }
            }
        }

        // Either a leaf `tag="json-string"` or a reference `EntryTag:name[@[file:]line:col]`
        let start = self.pos;
        while self.pos < self.bytes.len()
            && (self.bytes[self.pos].is_ascii_alphanumeric()
                || matches!(self.bytes[self.pos], b'-' | b'_'))
        {
            self.pos += 1;
        }
        let head = &self.src[start..self.pos];
        match self.bytes.get(self.pos) {
            Some(b'=') => {
                self.pos += 1; // skip '='
                let text = self.parse_json_string()?;
                Some(SExpr::Leaf {
                    tag: head.to_string(),
                    text,
                })
            }
            Some(b':') if ENTRY_TAGS.contains(&head) => {
                self.pos += 1; // skip ':'
                let rest_start = self.pos;
                // Operator names like `(+)` or `(\X)` contain balanced parentheses
                let mut paren_depth = 0usize;
                while self.pos < self.bytes.len() {
                    match self.bytes[self.pos] {
                        b'(' => {
                            paren_depth += 1;
                            self.pos += 1;
                        }
                        b')' if paren_depth > 0 => {
                            paren_depth -= 1;
                            self.pos += 1;
                        }
                        b' ' | b')' => break,
                        _ => self.pos += 1,
                    }
                }
                let rest = &self.src[rest_start..self.pos];
                Some(SExpr::Ref(parse_ref_key(head, rest, self.default_module)))
            }
            _ => None,
        }
    }

    fn parse_json_string(&mut self) -> Option<String> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return None;
        }
        let start = self.pos;
        self.pos += 1;
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'\\' => self.pos += 2,
                b'"' => {
                    self.pos += 1;
                    return serde_json::from_str(&self.src[start..self.pos]).ok();
                }
                _ => self.pos += 1,
            }
        }
        None
    }
}

/// Splits the part after `Tag:` in a dump reference into `(name, loc)`
fn parse_ref_key(tag: &str, rest: &str, default_module: &str) -> RefKey {
    if let Some((before, after)) = rest.rsplit_once('@')
        && !before.is_empty()
        && let Some((module, line, col)) = parse_loc_suffix(after, default_module)
    {
        return RefKey {
            tag: tag.to_string(),
            name: before.to_string(),
            loc: Some((module, line, col)),
        };
    }
    RefKey {
        tag: tag.to_string(),
        name: rest.to_string(),
        loc: None,
    }
}

fn parse_loc_suffix(s: &str, default_module: &str) -> Option<(String, u32, u32)> {
    let mut parts = s.rsplitn(3, ':');
    let col: u32 = parts.next()?.parse().ok()?;
    let line: u32 = parts.next()?.parse().ok()?;
    let module = match parts.next() {
        Some(m) if !m.is_empty() => m.to_string(),
        None => default_module.to_string(),
        Some(_) => return None,
    };
    Some((module, line, col))
}

/// Collects every `RefKey` referenced anywhere inside `expr`
fn collect_refs(expr: &SExpr, out: &mut Vec<RefKey>) {
    match expr {
        SExpr::Ref(k) => out.push(k.clone()),
        SExpr::Element { children, .. } => {
            for c in children {
                collect_refs(c, out);
            }
        }
        SExpr::Leaf { .. } => {}
    }
}

/// Returns the `uniquename` child text of a top-level entry element, or `"_"` if unnamed
fn entry_uniquename(children: &[SExpr]) -> &str {
    children
        .iter()
        .find_map(|c| match c {
            SExpr::Leaf { tag, text } if tag == "uniquename" => Some(text.as_str()),
            _ => None,
        })
        .unwrap_or("_")
}

/// Returns the `originalOperator` `RefKey` of a `UserDefinedOpKind`, if present
fn original_operator_ref(children: &[SExpr]) -> Option<&RefKey> {
    children.iter().find_map(|c| match c {
        SExpr::Element { tag, children } if tag == "originalOperator" => {
            children.iter().find_map(|k| match k {
                SExpr::Ref(r) => Some(r),
                _ => None,
            })
        }
        _ => None,
    })
}

/// Returns the `(line, col)` of `(definition <TheoremDefNode|AssumeDef>:...@line:col)` when
/// present inside a named `TheoremNode` or `AssumeNode`
fn definition_ref_loc(children: &[SExpr], module_name: &str) -> Option<(u32, u32)> {
    children.iter().find_map(|c| match c {
        SExpr::Element { tag, children } if tag == "definition" => {
            children.iter().find_map(|k| match k {
                SExpr::Ref(r) => r
                    .loc
                    .as_ref()
                    .filter(|(m, _, _)| m == module_name)
                    .map(|(_, line, col)| (*line, *col)),
                _ => None,
            })
        }
        _ => None,
    })
}

/// Returns the child `TheoremNode` `(line, col)` locations referenced inside a `(steps ...)` proof
fn step_child_locs(children: &[SExpr], module_name: &str) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    for c in children {
        if let SExpr::Element { tag, children } = c
            && tag == "steps"
        {
            for s in children {
                if let SExpr::Ref(r) = s
                    && r.tag == "TheoremNode"
                    && let Some((m, l, col)) = &r.loc
                    && m == module_name
                {
                    out.push((*l, *col));
                }
            }
        }
    }
    out
}

/// Reorders `ModuleNode` children into the exact sequence required by `sany.xsd`:
/// `uniquename`, then `extends`, then declarations/definitions/assumes/theorems/instances
fn order_module_children(mut children: Vec<SExpr>) -> Vec<SExpr> {
    let rank = |e: &SExpr| -> u8 {
        match e {
            SExpr::Leaf { tag, .. } if tag == "uniquename" => 0,
            SExpr::Element { tag, .. } if tag == "extends" => 1,
            _ => 2,
        }
    };
    children.sort_by_key(rank);
    children
}

/// Arity of SANY's built-in operators (`--TLA+ BUILTINS--`), per `BuiltInOperators.Properties`
fn builtin_arity(name: &str) -> i32 {
    match name {
        "FALSE" | "TRUE" | "BOOLEAN" | "STRING" => 0,
        "\\lnot"
        | "\\neg"
        | "UNION"
        | "SUBSET"
        | "DOMAIN"
        | "'"
        | "[]"
        | "<>"
        | "ENABLED"
        | "UNCHANGED"
        | "$SquareAct"
        | "$AngleAct"
        | "$BoundedChoose"
        | "$UnboundedChoose"
        | "$BoundedExists"
        | "$UnboundedExists"
        | "$BoundedForall"
        | "$UnboundedForall"
        | "$TemporalExists"
        | "$TemporalForall"
        | "$SubsetOf"
        | "$SetOfAll"
        | "$FcnConstructor"
        | "$NonRecursiveFcnSpec"
        | "$RecursiveFcnSpec"
        | "$TemporalWhile" => 1,
        "=" | "/=" | "\\in" | "\\notin" | "\\subseteq" | "\\" | "\\intersect" | "\\union"
        | "\\land" | "\\lor" | "=>" | "\\equiv" | "~>" | "-+->" | "\\cdot" | "$Pair"
        | "$SetOfFcns" | "$RcdSelect" | "$WF" | "$SF" => 2,
        "$IfThenElse" => 3,
        "$SetEnumerate" | "$Tuple" | "$Seq" | "$CartesianProd" | "$ConjList" | "$DisjList"
        | "$Case" | "$Except" | "$FcnApply" | "$RcdConstructor" | "$SetOfRcds" => -1,
        _ => -1,
    }
}

/// Small RAII temporary directory so standard/built-in modules can be dumped via `check_file`
struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new() -> Option<Self> {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir =
            std::env::temp_dir().join(format!("warpspec-sany-xml-{}-{nanos}", std::process::id()));
        std::fs::create_dir_all(&dir).ok()?;
        Some(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Checks a dependency module (on-disk or standard/built-in) to obtain its full dump entries
fn check_dependency(
    name: &str,
    path: Option<&Path>,
    library: &Library,
    scratch: &mut Option<ScratchDir>,
) -> Option<Vec<SExpr>> {
    if let Some(p) = path {
        let dep = check_file(p, library);
        return dep.dump().map(|lines| {
            lines
                .iter()
                .filter_map(|l| parse_dump_line(l, name))
                .collect()
        });
    }
    // Standard or built-in module: write into a scratch dir once so `check_file` can dump it
    let src = warpspec_syntax::standard_source(name).or_else(|| warpspec_modules::source(name))?;
    let dir = match scratch {
        Some(d) => d,
        None => scratch.insert(ScratchDir::new()?),
    };
    let tmp = dir.path().join(format!("{name}.tla"));
    std::fs::write(&tmp, src).ok()?;
    let dep = check_file(&tmp, library);
    dep.dump().map(|lines| {
        lines
            .iter()
            .filter_map(|l| parse_dump_line(l, name))
            .collect()
    })
}

/// Renders an accepted [`Checked`] spec to `sany.xsd`-compliant SANY XML (`<modules>...</modules>`),
/// returning an error if any string value holds an XML 1.0-forbidden character (such as `\f`)
pub fn export_xml(
    checked: &Checked,
    library: &Library,
    restrict: bool,
    terse: bool,
) -> Result<String, String> {
    let root = checked.root();

    // Always collect full entries for the root module AND every dependency module so every
    // referenced `<TagRef><UID>` resolves to a schema-valid full entry (even under `-r`, where
    // unreferenced dependency entries are pruned after reachability analysis)
    let mut module_entries: Vec<(String, Vec<SExpr>)> = Vec::new();
    let mut root_keys: Vec<RefKey> = Vec::new();
    if let Some(lines) = checked.dump() {
        let parsed: Vec<SExpr> = lines
            .iter()
            .filter_map(|l| parse_dump_line(l, root))
            .collect();
        module_entries.push((root.to_string(), parsed));
    }

    let mut scratch: Option<ScratchDir> = None;
    for src in checked.sources() {
        if &*src.name == root {
            continue;
        }
        if let Some(parsed) =
            check_dependency(&src.name, src.path.as_deref(), library, &mut scratch)
        {
            module_entries.push((src.name.to_string(), parsed));
        }
    }

    // Gather all references across all collected entries so every entry and reference gets a
    // consistent UID
    let mut all_refs = Vec::new();
    for (_, entries) in &module_entries {
        for e in entries {
            collect_refs(e, &mut all_refs);
        }
    }

    // Group known locations per `(module, tag, name)` so each entry matches its referenced
    // `(line, col)` deterministically
    let mut locs_by_target: HashMap<(String, String, String), VecDeque<(u32, u32)>> =
        HashMap::new();
    let mut seen_locs: HashMap<(String, String, String), Vec<(u32, u32)>> = HashMap::new();
    for r in &all_refs {
        if let Some((module, line, col)) = &r.loc {
            let bucket = seen_locs
                .entry((module.clone(), r.tag.clone(), r.name.clone()))
                .or_default();
            if !bucket.contains(&(*line, *col)) {
                bucket.push((*line, *col));
            }
        }
    }
    for (k, mut v) in seen_locs {
        v.sort_unstable();
        locs_by_target.insert(k, VecDeque::from(v));
    }

    // Assign UIDs deterministically
    let mut uid_of: BTreeMap<RefKey, u32> = BTreeMap::new();
    let mut next_uid = 1u32;
    let mut intern = |key: RefKey| -> u32 {
        *uid_of.entry(key).or_insert_with(|| {
            let id = next_uid;
            next_uid += 1;
            id
        })
    };

    // Match each full entry to its RefKey and UID
    let mut full_entries: BTreeMap<u32, (RefKey, String, Vec<SExpr>)> = BTreeMap::new();
    let mut root_module_uid: Option<u32> = None;
    let mut all_module_uids: Vec<u32> = Vec::new();

    for (module_name, mut entries) in module_entries {
        // Match entries with an explicit self-location (`originalOperator` or `definition`) before
        // unnamed entries so named theorems/assumptions never lose their location to proof steps
        entries.sort_by_key(|expr| match expr {
            SExpr::Element { tag, children }
                if (tag == "UserDefinedOpKind" && original_operator_ref(children).is_some())
                    || (matches!(tag.as_str(), "TheoremNode" | "AssumeNode")
                        && definition_ref_loc(children, &module_name).is_some()) =>
            {
                0u8
            }
            SExpr::Element { tag, children }
                if tag == "TheoremNode" && !step_child_locs(children, &module_name).is_empty() =>
            {
                1u8
            }
            _ => 2u8,
        });
        for expr in entries {
            let SExpr::Element { tag, children } = expr else {
                continue;
            };
            let children = if tag == "ModuleNode" {
                order_module_children(children)
            } else {
                children
            };
            let name = entry_uniquename(&children).to_string();
            let explicit_loc = if tag == "UserDefinedOpKind" {
                original_operator_ref(&children).and_then(|r| {
                    r.loc
                        .as_ref()
                        .filter(|(m, _, _)| m == &module_name && r.name == name)
                        .map(|(_, l, c)| (*l, *c))
                })
            } else {
                None
            };
            let (line, col) = if let Some(lc) = explicit_loc {
                if let Some(q) =
                    locs_by_target.get_mut(&(module_name.clone(), tag.clone(), name.clone()))
                    && let Some(pos) = q.iter().position(|&x| x == lc)
                {
                    q.remove(pos);
                }
                lc
            } else if matches!(tag.as_str(), "TheoremNode" | "AssumeNode")
                && let Some((def_line, def_col)) = definition_ref_loc(&children, &module_name)
                && let Some(q) =
                    locs_by_target.get_mut(&(module_name.clone(), tag.clone(), name.clone()))
                && let Some(pos) = q
                    .iter()
                    .position(|&(l, c)| l == def_line && c <= def_col)
                    .or_else(|| q.iter().position(|&(l, _)| l == def_line))
            {
                q.remove(pos).expect("valid index")
            } else if tag == "TheoremNode"
                && let step_locs = step_child_locs(&children, &module_name)
                && !step_locs.is_empty()
                && let Some(q) =
                    locs_by_target.get_mut(&(module_name.clone(), tag.clone(), name.clone()))
                && let Some(min_step_line) = step_locs.iter().map(|&(l, _)| l).min()
                && let Some(pos) = q
                    .iter()
                    .position(|&lc| !step_locs.contains(&lc) && lc.0 < min_step_line)
                    .or_else(|| q.iter().position(|&lc| !step_locs.contains(&lc)))
            {
                q.remove(pos).expect("valid index")
            } else if let Some(q) =
                locs_by_target.get_mut(&(module_name.clone(), tag.clone(), name.clone()))
                && let Some(lc) = q.pop_front()
            {
                lc
            } else if tag == "ModuleNode" {
                (1, 1)
            } else {
                (0, 0)
            };

            let key = RefKey {
                tag: tag.clone(),
                name: name.clone(),
                loc: Some((module_name.clone(), line, col)),
            };
            let uid = intern(key.clone());
            if tag == "ModuleNode" && name == module_name && !all_module_uids.contains(&uid) {
                all_module_uids.push(uid);
            }
            if module_name == root {
                root_keys.push(key.clone());
                if tag == "ModuleNode" && name == root {
                    root_module_uid = Some(uid);
                }
            }
            full_entries.entry(uid).or_insert((key, tag, children));
        }
    }

    // Ensure every reference in every full entry has an assigned UID
    for r in all_refs {
        intern(r);
    }
    drop(intern);

    // Track each module name's `ModuleNode` UID so any fallback `UserDefinedOpKind` stub's
    // `originallyDefinedInModule` ALWAYS targets a real `ModuleNode` entry, never the operator
    let mut module_uid_by_name: HashMap<String, u32> = HashMap::new();
    for (key, &uid) in &uid_of {
        if key.tag == "ModuleNode" {
            module_uid_by_name.entry(key.name.clone()).or_insert(uid);
        }
    }
    let unresolved_stub_modules: Vec<String> = uid_of
        .iter()
        .filter(|(k, u)| k.tag == "UserDefinedOpKind" && !full_entries.contains_key(u))
        .map(|(k, _)| {
            k.loc
                .as_ref()
                .map_or_else(|| root.to_string(), |(m, _, _)| m.clone())
        })
        .collect();
    for mod_name in unresolved_stub_modules {
        module_uid_by_name
            .entry(mod_name.clone())
            .or_insert_with(|| {
                let key = RefKey {
                    tag: "ModuleNode".to_string(),
                    name: mod_name.clone(),
                    loc: Some((mod_name, 1, 1)),
                };
                *uid_of.entry(key).or_insert_with(|| {
                    let id = next_uid;
                    next_uid += 1;
                    id
                })
            });
    }

    // Under `-r` (restrict mode), keep only the root module's entries plus the transitive closure
    // of UIDs referenced by them so the XML stays self-contained and schema-valid
    let keep_uids: Option<BTreeSet<u32>> = if restrict {
        let mut kept = BTreeSet::new();
        let mut work = VecDeque::new();
        for key in &root_keys {
            if let Some(&uid) = uid_of.get(key)
                && kept.insert(uid)
            {
                work.push_back(uid);
            }
        }
        let mut key_by_uid: HashMap<u32, RefKey> =
            uid_of.iter().map(|(k, &u)| (u, k.clone())).collect();
        while let Some(uid) = work.pop_front() {
            if let Some((_, _, children)) = full_entries.get(&uid) {
                let mut refs = Vec::new();
                for c in children {
                    collect_refs(c, &mut refs);
                }
                for r in refs {
                    if let Some(&target) = uid_of.get(&r)
                        && kept.insert(target)
                    {
                        work.push_back(target);
                    }
                }
            } else if let Some(key) = key_by_uid.remove(&uid)
                && key.tag == "UserDefinedOpKind"
            {
                let mod_name = key.loc.as_ref().map_or(root, |(m, _, _)| m.as_str());
                if let Some(&mod_uid) = module_uid_by_name.get(mod_name)
                    && kept.insert(mod_uid)
                {
                    work.push_back(mod_uid);
                }
            }
        }
        Some(kept)
    } else {
        None
    };

    // Emit XML
    let mut w = XmlWriter::new(terse);
    w.raw("<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"no\"?>");
    w.nl();
    w.open("modules");
    w.leaf("RootModule", root)?;
    w.open("context");

    let mut by_uid: Vec<(u32, RefKey)> = uid_of
        .iter()
        .filter(|(_, u)| keep_uids.as_ref().is_none_or(|k| k.contains(u)))
        .map(|(k, &u)| (u, k.clone()))
        .collect();
    by_uid.sort_by_key(|(u, _)| *u);

    for (uid, key) in by_uid {
        w.open("entry");
        w.leaf("UID", &uid.to_string())?;
        if let Some((_, tag, children)) = full_entries.get(&uid) {
            w.open(tag);
            write_location(&mut w, &key)?;
            for child in children {
                write_sexpr(&mut w, child, &uid_of)?;
            }
            w.close(tag);
        } else {
            write_stub_entry(&mut w, &key, uid, root, &module_uid_by_name)?;
        }
        w.close("entry");
    }

    w.close("context");
    if restrict {
        if let Some(uid) = root_module_uid {
            w.open("ModuleNodeRef");
            w.leaf("UID", &uid.to_string())?;
            w.close("ModuleNodeRef");
        }
    } else {
        for uid in all_module_uids {
            w.open("ModuleNodeRef");
            w.leaf("UID", &uid.to_string())?;
            w.close("ModuleNodeRef");
        }
    }
    w.close("modules");
    Ok(w.finish())
}

/// Emits a `sany.xsd`-valid entry for built-ins (`--TLA+ BUILTINS--`) and any unresolved external
/// reference
fn write_stub_entry(
    w: &mut XmlWriter,
    key: &RefKey,
    uid: u32,
    root: &str,
    module_uid_by_name: &HashMap<String, u32>,
) -> Result<(), String> {
    w.open(&key.tag);
    write_location(w, key)?;
    match key.tag.as_str() {
        "BuiltInKind" => {
            w.leaf("level", "0")?;
            w.leaf("uniquename", &key.name)?;
            w.leaf("arity", &builtin_arity(&key.name).to_string())?;
            w.empty("params");
        }
        "OpDeclNode" => {
            w.leaf("level", "0")?;
            w.leaf("uniquename", &key.name)?;
            w.leaf("arity", "0")?;
            w.leaf("kind", "2")?;
        }
        "FormalParamNode" => {
            w.leaf("level", "0")?;
            w.leaf("uniquename", &key.name)?;
            w.leaf("arity", "0")?;
        }
        "ModuleNode" => {
            w.leaf("uniquename", &key.name)?;
            w.empty("extends");
        }
        "UserDefinedOpKind" => {
            let mod_name = key.loc.as_ref().map_or(root, |(m, _, _)| m.as_str());
            let mod_uid = module_uid_by_name
                .get(mod_name)
                .copied()
                .or_else(|| module_uid_by_name.get(root).copied())
                .ok_or_else(|| format!("missing ModuleNode entry for module {mod_name}"))?;
            w.leaf("level", "0")?;
            w.leaf("uniquename", &key.name)?;
            w.leaf("arity", "0")?;
            w.open("originalOperator");
            w.open("UserDefinedOpKindRef");
            w.leaf("UID", &uid.to_string())?;
            w.close("UserDefinedOpKindRef");
            w.close("originalOperator");
            w.open("originallyDefinedInModule");
            w.open("ModuleNodeRef");
            w.leaf("UID", &mod_uid.to_string())?;
            w.close("ModuleNodeRef");
            w.close("originallyDefinedInModule");
            w.open("body");
            w.open("StringNode");
            w.leaf("level", "0")?;
            w.leaf("StringValue", "")?;
            w.close("StringNode");
            w.close("body");
            w.empty("params");
        }
        _ => {
            if key.name != "_" {
                w.leaf("uniquename", &key.name)?;
            }
        }
    }
    w.close(&key.tag);
    Ok(())
}

fn write_location(w: &mut XmlWriter, key: &RefKey) -> Result<(), String> {
    let (file, line, col) = match &key.loc {
        Some((m, l, c)) => (m.as_str(), *l, *c),
        None => (BUILTINS_FILE, 0, 0),
    };
    let line_s = line.to_string();
    let col_s = col.to_string();
    w.open("location");
    w.open("column");
    w.leaf("begin", &col_s)?;
    w.leaf("end", &col_s)?;
    w.close("column");
    w.open("line");
    w.leaf("begin", &line_s)?;
    w.leaf("end", &line_s)?;
    w.close("line");
    w.leaf("filename", file)?;
    w.close("location");
    Ok(())
}

fn write_sexpr(
    w: &mut XmlWriter,
    expr: &SExpr,
    uid_of: &BTreeMap<RefKey, u32>,
) -> Result<(), String> {
    match expr {
        SExpr::Leaf { tag, text } => w.leaf(tag, text)?,
        SExpr::Ref(key) => {
            // `sany.xsd` names references to `TheoremDefNode` as `TheoremDefRef`
            let ref_tag = match key.tag.as_str() {
                "TheoremDefNode" => "TheoremDefRef".to_string(),
                other => format!("{other}Ref"),
            };
            let uid = uid_of.get(key).copied().unwrap_or(0);
            w.open(&ref_tag);
            w.leaf("UID", &uid.to_string())?;
            w.close(&ref_tag);
        }
        SExpr::Element { tag, children } => {
            if children.is_empty() {
                w.empty(tag);
            } else {
                w.open(tag);
                for c in children {
                    write_sexpr(w, c, uid_of)?;
                }
                w.close(tag);
            }
        }
    }
    Ok(())
}

struct XmlWriter {
    out: String,
    depth: usize,
    terse: bool,
}

impl XmlWriter {
    fn new(terse: bool) -> Self {
        Self {
            out: String::new(),
            depth: 0,
            terse,
        }
    }

    fn raw(&mut self, s: &str) {
        self.out.push_str(s);
    }

    fn nl(&mut self) {
        if !self.terse {
            self.out.push('\n');
        }
    }

    fn indent(&mut self) {
        if !self.terse {
            for _ in 0..self.depth {
                self.out.push_str("  ");
            }
        }
    }

    fn open(&mut self, tag: &str) {
        self.indent();
        let _ = write!(self.out, "<{tag}>");
        self.nl();
        self.depth += 1;
    }

    fn close(&mut self, tag: &str) {
        self.depth = self.depth.saturating_sub(1);
        self.indent();
        let _ = write!(self.out, "</{tag}>");
        self.nl();
    }

    fn empty(&mut self, tag: &str) {
        self.indent();
        let _ = write!(self.out, "<{tag}/>");
        self.nl();
    }

    fn leaf(&mut self, tag: &str, text: &str) -> Result<(), String> {
        self.indent();
        let _ = write!(self.out, "<{tag}>");
        write_escaped(&mut self.out, text)?;
        let _ = write!(self.out, "</{tag}>");
        self.nl();
        Ok(())
    }

    fn finish(mut self) -> String {
        if self.terse && !self.out.ends_with('\n') {
            self.out.push('\n');
        }
        self.out
    }
}

/// Whether `ch` is permitted in XML 1.0 (`Char ::= #x9 | #xA | #xD | [#x20-#xD7FF] | ...`)
fn is_valid_xml10_char(ch: char) -> bool {
    let cp = ch as u32;
    matches!(cp, 0x9 | 0xA | 0xD | 0x20..=0xD7FF | 0xE000..=0xFFFD | 0x10000..=0x10FFFF)
}

fn write_escaped(out: &mut String, text: &str) -> Result<(), String> {
    for ch in text.chars() {
        if !is_valid_xml10_char(ch) {
            return Err(format!(
                "invalid XML 1.0 character U+{:04X} in SANY XML output",
                ch as u32
            ));
        }
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            // XML 1.0 parsers normalize literal `\r` to `\n`; character reference preserves it
            '\r' => out.push_str("&#13;"),
            _ => out.push(ch),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(a: &[&str]) -> Vec<OsString> {
        a.iter().map(OsString::from).collect()
    }

    #[test]
    fn parses_xmlexporter_flags() {
        let inv = parse(&args(&[
            "-I", "dir1", "-Idir2", "-o", "-r", "-t", "-u", "-s", "Spec",
        ]))
        .expect("parses");
        assert_eq!(
            inv,
            Invocation {
                spec: PathBuf::from("Spec.tla"),
                includes: vec![PathBuf::from("dir1"), PathBuf::from("dir2")],
                offline: true,
                restrict: true,
                terse: true,
                uncomment: true,
            }
        );
        let combined = parse(&args(&["-ortu", "Spec.tla"])).expect("combined flags parse");
        assert!(combined.offline && combined.restrict && combined.terse && combined.uncomment);
        assert_eq!(parse(&args(&["-h"])), Err(ArgError::Help));
        assert_eq!(parse(&args(&["-help"])), Err(ArgError::Help));
        assert_eq!(parse(&args(&[])), Err(ArgError::NoSpec));
        assert_eq!(
            parse(&args(&["-I"])),
            Err(ArgError::MissingValue("-I".into()))
        );
        assert!(matches!(
            parse(&args(&["A.tla", "B.tla"])),
            Err(ArgError::TooManySpecs(..))
        ));
    }

    #[test]
    fn parses_dump_sexpr_with_tricky_operators() {
        let line = r#"(OpApplNode level="1" (operator BuiltInKind:(:>)) (operands (OpApplNode level="1" (operator UserDefinedOpKind:(+)@5:1) (operands)) (StringNode level="0" StringValue=" a \"q\"")))"#;
        let expr = parse_dump_line(line, "M").expect("parses");
        let mut refs = Vec::new();
        collect_refs(&expr, &mut refs);
        assert_eq!(
            refs,
            vec![
                RefKey {
                    tag: "BuiltInKind".into(),
                    name: "(:>)".into(),
                    loc: None,
                },
                RefKey {
                    tag: "UserDefinedOpKind".into(),
                    name: "(+)".into(),
                    loc: Some(("M".into(), 5, 1)),
                },
            ]
        );
    }

    #[test]
    fn exports_valid_xml_for_a_module() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("Sample.tla");
        std::fs::write(
            &path,
            "---- MODULE Sample ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\nASSUME N > 0\nInc(a) == a + 1\nInit == x = 0\nNext == x' = Inc(x)\n====\n",
        )
        .expect("write");
        let lib = build_library(&path, &[], &ModulePath::default());
        let checked = check_file(&path, &lib);
        assert!(checked.accepted(), "{:?}", checked.errors());
        let xml = export_xml(&checked, &lib, true, false).expect("valid xml");
        assert!(xml.contains("<RootModule>Sample</RootModule>"), "{xml}");
        assert!(xml.contains("<uniquename>Inc</uniquename>"), "{xml}");
        assert!(xml.contains("<leibnizparam>"), "{xml}");
        assert!(xml.contains("<leibniz/>"), "{xml}");
        assert!(xml.contains("<ModuleNodeRef>"), "{xml}");
        let terse = export_xml(&checked, &lib, true, true).expect("terse xml");
        assert_eq!(terse.lines().count(), 1, "terse output should be one line");
    }
}
