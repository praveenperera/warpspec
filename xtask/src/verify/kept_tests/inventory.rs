//! Every test a commit's Cargo targets reach, with what it expects and when it runs
//!
//! Tests are found by following `mod` declarations from the roots of the targets Cargo tests,
//! so a test in a file no target loads is not there

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use serde::{Deserialize, Serialize};
use syn::punctuated::Punctuated;
use syn::{Attribute, ImplItem, Item, Meta, Token};

use super::body::Body;
use super::expand::{Macro, has_test};
use crate::arch::scan::{child_dir_of, mod_file};
use crate::verify::release_record::collect::git;

/// The Rust sources and manifests of one commit or of the checkout, in a directory of its own
pub(super) struct Tree {
    dir: tempfile::TempDir,
}

impl Tree {
    pub fn at(root: &Path, commit: &str) -> Result<Self> {
        Self::of_paths(root, commit, &["*.rs", "*Cargo.toml"])
    }

    /// The files of `commit` that `paths` match
    pub fn of_paths(root: &Path, commit: &str, paths: &[&str]) -> Result<Self> {
        let dir = tempfile::tempdir()?;
        let tar = dir.path().join("tree.tar");
        let run = |cmd: &mut Command| -> Result<()> {
            let out = cmd.output()?;
            ensure!(
                out.status.success(),
                "{cmd:?}: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            );
            Ok(())
        };
        run(Command::new("git")
            .current_dir(root)
            .args(["archive", "--format=tar", "-o"])
            .arg(&tar)
            .args([commit, "--"])
            .args(paths))?;
        run(Command::new("tar")
            .current_dir(dir.path())
            .arg("xf")
            .arg(&tar))?;
        fs::remove_file(tar)?;
        Ok(Self { dir })
    }

    /// The checkout as it is on disk, with what git does not track yet and does not ignore
    pub fn checkout(root: &Path) -> Result<Self> {
        let dir = tempfile::tempdir()?;
        let files = git(
            root,
            &[
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
                "*.rs",
                "*Cargo.toml",
            ],
        )?;
        for file in files.split_terminator('\0') {
            let from = root.join(file);
            // a deleted file is tracked until the deletion is staged
            if from.is_file() {
                let to = dir.path().join(file);
                if let Some(parent) = to.parent() {
                    fs::create_dir_all(parent)?;
                }
                fs::copy(from, to)?;
            }
        }
        Ok(Self { dir })
    }

    pub(super) fn root(&self) -> Result<PathBuf> {
        Ok(self.dir.path().canonicalize()?)
    }

    /// Each file by its path in the repository, its text read as far as it is UTF-8
    pub fn texts(&self) -> Result<Vec<(String, String)>> {
        let root = self.root()?;
        let read = |path: PathBuf| {
            let text = String::from_utf8_lossy(&fs::read(&path)?).into_owned();
            let name = path.strip_prefix(&root)?.display().to_string();
            Ok((name, text))
        };
        files(&root)?.into_iter().map(read).collect()
    }
}

/// Every file below `root`
fn files(root: &Path) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    let mut open = vec![root.to_path_buf()];
    while let Some(dir) = open.pop() {
        for entry in fs::read_dir(&dir)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            if kind.is_dir() {
                open.push(entry.path());
            } else if kind.is_file() {
                found.push(entry.path());
            }
        }
    }
    Ok(found)
}

/// A test's place: `package/target::module::name`, or `file::module::name` for one read from a
/// file alone
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub(super) struct TestId(String);

impl TestId {
    /// The function's own name
    pub fn name(&self) -> &str {
        self.0.rsplit("::").next().unwrap_or(&self.0)
    }

    fn join(&self, name: impl fmt::Display) -> Self {
        Self(format!("{self}::{name}"))
    }
}

impl fmt::Display for TestId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl From<&str> for TestId {
    fn from(text: &str) -> Self {
        Self(text.to_owned())
    }
}

/// A test, or a helper tests call
#[derive(Clone, Debug)]
pub(super) struct Entry {
    pub body: Body,
    pub runs: Runs,
}

/// When a test runs
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Runs {
    /// The `cfg` conditions around it, other than `test`
    conditions: BTreeSet<String>,
    /// The conditions under which no `cfg_attr` ignores it
    unignored: BTreeSet<String>,
    ignored: bool,
}

impl Runs {
    /// What keeps a test from running now, on some platform CI tests, and did not before
    pub fn stopped_by(&self, now: &Self) -> Option<String> {
        if now.ignored && !self.ignored {
            return Some("#[ignore]".to_owned());
        }
        let (mut conditions, mut platforms) = (BTreeSet::new(), BTreeSet::new());
        for platform in Platform::ALL {
            if self.may_run_on(platform) {
                let unmet: Vec<_> = (now.required())
                    .filter(|c| !self.required().any(|known| known == *c))
                    .filter(|c| holds(c, platform) != Some(true))
                    .collect();
                if !unmet.is_empty() {
                    conditions.extend(unmet);
                    platforms.insert(platform);
                }
            }
        }
        let list = |names: Vec<String>| names.join(", ");
        (!platforms.is_empty()).then(|| {
            format!(
                "#[cfg({})] not met on {}",
                list(conditions.into_iter().cloned().collect()),
                list(platforms.iter().map(Platform::to_string).collect())
            )
        })
    }

    /// Whether the Linux CI jobs run it
    pub fn in_ci(&self) -> bool {
        !self.ignored && self.may_run_on(Platform::Linux)
    }

    fn required(&self) -> impl Iterator<Item = &String> {
        self.conditions.iter().chain(&self.unignored)
    }

    fn may_run_on(&self, platform: Platform) -> bool {
        self.required().all(|c| holds(c, platform) != Some(false))
    }

    /// Whether a build for `platform` holds it, where libtest lists it even if it is ignored
    pub fn is_built_on(&self, platform: Platform) -> Result<bool> {
        let mut unsettled = None;
        for condition in &self.conditions {
            match holds(condition, platform) {
                Some(true) => {}
                Some(false) => return Ok(false),
                None => unsettled = Some(condition),
            }
        }
        unsettled.map_or(Ok(true), |condition| {
            Err(eyre!("the source does not settle #[cfg({condition})]"))
        })
    }

    fn with(&self, attrs: &[Attribute]) -> Self {
        let mut runs = self.clone();
        for attr in attrs {
            if attr.path().is_ident("cfg")
                && let Ok(meta) = attr.parse_args::<Meta>()
            {
                runs.require(&meta);
            }
            if attr.path().is_ident("cfg_attr")
                && let Ok(parts) =
                    attr.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
                && let Some(when) = parts.first()
                && parts.iter().skip(1).any(|m| m.path().is_ident("ignore"))
            {
                let when = when.to_token_stream();
                runs.unignored.insert(format!("not ({when})"));
            }
            runs.ignored |= attr.path().is_ident("ignore");
        }
        runs
    }

    fn require(&mut self, meta: &Meta) {
        match meta {
            Meta::Path(path) if path.is_ident("test") => {}
            Meta::List(list) if list.path.is_ident("all") => {
                for meta in metas(list).unwrap_or_default() {
                    self.require(&meta);
                }
            }
            other => {
                self.conditions.insert(other.to_token_stream().to_string());
            }
        }
    }

    /// Whether some build runs the code: not `#[cfg(any())]`, nor Kani's proofs
    fn is_ever_built(&self) -> bool {
        !self
            .conditions
            .iter()
            .any(|c| matches!(c.as_str(), "any ()" | "kani"))
    }
}

/// A system CI runs tests on
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, strum_macros::Display)]
#[strum(serialize_all = "lowercase")]
pub(super) enum Platform {
    Linux,
    Macos,
    Windows,
}

impl Platform {
    const ALL: [Self; 3] = [Self::Linux, Self::Macos, Self::Windows];

    fn arch(self) -> &'static str {
        match self {
            Self::Linux | Self::Windows => "x86_64",
            Self::Macos => "aarch64",
        }
    }

    fn family(self) -> &'static str {
        match self {
            Self::Linux | Self::Macos => "unix",
            Self::Windows => "windows",
        }
    }
}

/// Whether a `cfg` condition holds in `platform`'s tests. None for one the source does not
/// settle, such as a feature
fn holds(condition: &str, platform: Platform) -> Option<bool> {
    meta_holds(&syn::parse_str(condition).ok()?, platform)
}

fn meta_holds(meta: &Meta, platform: Platform) -> Option<bool> {
    match meta {
        Meta::Path(path) => match path.get_ident()?.to_string().as_str() {
            "test" | "debug_assertions" => Some(true),
            "kani" | "miri" => Some(false),
            family @ ("unix" | "windows") => Some(family == platform.family()),
            _ => None,
        },
        Meta::NameValue(pair) => {
            let value = pair.value.to_token_stream().to_string();
            let is = |want: &str| Some(value.trim_matches('"') == want);
            match pair.path.get_ident()?.to_string().as_str() {
                "target_os" => is(&platform.to_string()),
                "target_arch" => is(platform.arch()),
                "target_family" => is(platform.family()),
                _ => None,
            }
        }
        Meta::List(list) => {
            let inner = metas(list).ok()?;
            let mut each = inner.iter().map(|meta| meta_holds(meta, platform));
            if list.path.is_ident("not") {
                each.next()?.map(|holds| !holds)
            } else {
                let settles = list.path.is_ident("any");
                let each: Vec<_> = each.collect();
                if each.contains(&Some(settles)) {
                    Some(settles)
                } else if each.contains(&None) {
                    None
                } else {
                    Some(!settles)
                }
            }
        }
    }
}

fn metas(list: &syn::MetaList) -> syn::Result<Punctuated<Meta, Token![,]>> {
    list.parse_args_with(Punctuated::parse_terminated)
}

/// The tests and test helpers of one commit
#[derive(Clone, Debug, Default)]
pub(super) struct Inventory {
    pub tests: BTreeMap<TestId, Entry>,
    /// The functions, constants and tables of test code that are no tests
    pub helpers: BTreeMap<TestId, Entry>,
    /// The names of the functions, types, variants, constants and macros outside test code
    pub code: BTreeSet<String>,
    /// What the command lines accept: the subcommands, options and values `clap` derives
    pub commands: BTreeSet<String>,
}

impl Inventory {
    pub fn of(tree: &Tree) -> Result<Self> {
        Self::of_targets(tree, |_| true)
    }

    /// The tests of the targets whose id, `package/target`, is `wanted`
    pub fn of_targets(tree: &Tree, wanted: impl Fn(&str) -> bool) -> Result<Self> {
        let root = tree.root()?;
        let sources = Sources::read(&root)?;
        let mut inventory = Self::default();
        for target in targets(&root)? {
            let id = format!("{}/{}", target.package, target.name);
            if !wanted(&id) {
                continue;
            }
            let mut walk = Walk {
                sources: &sources,
                inventory: &mut inventory,
            };
            walk.file(
                &target.root,
                true,
                &Scope {
                    id: TestId(id),
                    runs: Runs {
                        conditions: target.features.clone(),
                        ..Runs::default()
                    },
                    in_tests: target.is_test,
                },
            )?;
            if target.is_test {
                inventory.add_compile_fixtures(&target, &sources);
            }
        }
        ensure!(!inventory.tests.is_empty(), "no target has a test");
        Ok(inventory)
    }

    /// Adds each program `trybuild` compiles for the target, which no function names
    fn add_compile_fixtures(&mut self, target: &Target, sources: &Sources) {
        let uses_trybuild = (sources.parse(&target.root)).is_ok_and(|file| {
            let tokens = file.to_token_stream().to_string();
            tokens.contains("trybuild")
        });
        if !uses_trybuild {
            return;
        }
        let dir = target.root.with_extension("");
        for path in sources.texts.keys() {
            let Some(name) = path.file_stem().filter(|_| path.parent() == Some(&dir)) else {
                continue;
            };
            // a fixture need not parse
            let Ok(file) = sources.parse(path) else {
                continue;
            };
            let id = format!(
                "{}/{}::{}",
                target.package,
                target.name,
                name.to_string_lossy()
            );
            let entry = Entry {
                body: Body::of(file.to_token_stream()),
                runs: Runs::default(),
            };
            Self::add(&mut self.tests, TestId(id), entry);
        }
    }

    /// The tests written in one test file, its submodules left out
    pub fn of_file(path: &str, text: &str) -> Result<Self> {
        let path = PathBuf::from(path);
        let sources = Sources::of([(path.clone(), text.to_owned())].into());
        let file = sources.parse(&path)?;
        let mut inventory = Self::default();
        let scope = Scope {
            id: TestId(path.display().to_string()),
            runs: Runs::default(),
            in_tests: path.iter().any(|part| part == "tests"),
        };
        Walk {
            sources: &sources,
            inventory: &mut inventory,
        }
        .items(&file.items, &path, None, &scope)?;
        Ok(inventory)
    }

    fn add(entries: &mut BTreeMap<TestId, Entry>, id: TestId, entry: Entry) {
        if !entry.runs.is_ever_built() {
            return;
        }
        // alternatives under opposite `cfg`s share a name
        entries
            .entry(id)
            .and_modify(|known| {
                known.body.append(entry.body.clone());
                let (was, also) = (&mut known.runs, &entry.runs);
                was.conditions = &was.conditions & &also.conditions;
                was.unignored = &was.unignored & &also.unignored;
                was.ignored &= also.ignored;
            })
            .or_insert(entry);
    }
}

/// Every file, and the macros that write tests. A parsed file takes far more room than
/// its text, so each is parsed where it is read and dropped after
struct Sources {
    texts: BTreeMap<PathBuf, String>,
    /// By name, with the file each definition is in
    macros: BTreeMap<String, Vec<(PathBuf, Macro)>>,
}

impl Sources {
    fn read(root: &Path) -> Result<Self> {
        let mut texts = BTreeMap::new();
        for path in files(root)? {
            if path.extension().is_some_and(|e| e == "rs") {
                let text = fs::read_to_string(&path)?;
                texts.insert(path, text);
            }
        }
        Ok(Self::of(texts))
    }

    fn of(texts: BTreeMap<PathBuf, String>) -> Self {
        let mut found = Vec::new();
        for (path, text) in &texts {
            // a fixture need not parse; a module that is loaded must, in `Walk::file`
            if text.contains("macro_rules")
                && let Ok(file) = syn::parse_file(text)
            {
                definitions(&file.items, path, &mut found);
            }
        }
        let mut writers: BTreeSet<String> = BTreeSet::new();
        let parsed: Vec<_> = found
            .into_iter()
            .filter_map(|(path, name, tokens)| {
                let parsed = Macro::parse(&name, tokens).ok()?;
                Some((path, name, parsed))
            })
            .collect();
        loop {
            let more: BTreeSet<_> = parsed
                .iter()
                .filter(|(_, name, m)| {
                    !writers.contains(name) && (m.writes_tests() || m.calls(&writers))
                })
                .map(|(_, name, _)| name.clone())
                .collect();
            if more.is_empty() {
                break;
            }
            writers.extend(more);
        }
        let mut macros: BTreeMap<String, Vec<(PathBuf, Macro)>> = BTreeMap::new();
        for (path, name, parsed) in parsed {
            if writers.contains(&name) {
                macros.entry(name).or_default().push((path, parsed));
            }
        }
        Self { texts, macros }
    }

    fn parse(&self, path: &Path) -> Result<syn::File> {
        let text = (self.texts.get(path)).ok_or_else(|| eyre!("{} is missing", path.display()))?;
        syn::parse_file(text).wrap_err_with(|| format!("parsing {}", path.display()))
    }

    /// The test-writing macro a call in `file` means: its own, else the nearest one
    fn find(&self, name: &str, file: &Path) -> Option<&Macro> {
        let shared = |path: &Path| {
            path.components()
                .zip(file.components())
                .take_while(|(a, b)| a == b)
                .count()
        };
        self.macros
            .get(name)?
            .iter()
            .max_by_key(|(path, _)| shared(path))
            .map(|(_, found)| found)
    }
}

/// The names an item outside test code defines, those in its modules left out
fn code_names(item: &Item) -> Vec<&syn::Ident> {
    match item {
        Item::Fn(f) if !is_cfg_test(&f.attrs) => vec![&f.sig.ident],
        Item::Struct(s) => vec![&s.ident],
        Item::Enum(e) => [&e.ident]
            .into_iter()
            .chain(e.variants.iter().map(|variant| &variant.ident))
            .collect(),
        Item::Trait(t) => [&t.ident]
            .into_iter()
            .chain(t.items.iter().filter_map(|item| match item {
                syn::TraitItem::Fn(f) => Some(&f.sig.ident),
                _ => None,
            }))
            .collect(),
        Item::Impl(block) if !is_cfg_test(&block.attrs) => block
            .items
            .iter()
            .filter_map(|item| match item {
                ImplItem::Fn(f) => Some(&f.sig.ident),
                ImplItem::Const(c) => Some(&c.ident),
                _ => None,
            })
            .collect(),
        Item::Const(c) => vec![&c.ident],
        Item::Static(s) => vec![&s.ident],
        Item::Type(t) => vec![&t.ident],
        Item::Macro(m) => m.ident.iter().collect(),
        Item::Mod(m) if !is_cfg_test(&m.attrs) => vec![&m.ident],
        _ => Vec::new(),
    }
}

/// The subcommands, options and values `clap` derives from an item
fn command_names(item: &Item) -> Vec<String> {
    let of_fields = |fields: &syn::Fields| -> Vec<String> {
        let named = |field: &syn::Field| {
            let name = field.ident.iter().map(ToString::to_string);
            name.chain(given_names(&field.attrs)).collect::<Vec<_>>()
        };
        fields.iter().flat_map(named).collect()
    };
    match item {
        Item::Struct(s) if derives(&s.attrs, &["Parser", "Args"]) => {
            [given_names(&s.attrs), of_fields(&s.fields)].concat()
        }
        Item::Enum(e) if derives(&e.attrs, &["Parser", "Subcommand", "ValueEnum"]) => e
            .variants
            .iter()
            .flat_map(|variant| {
                let own = vec![variant.ident.to_string()];
                [own, given_names(&variant.attrs), of_fields(&variant.fields)].concat()
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn derives(attrs: &[Attribute], any: &[&str]) -> bool {
    let derive = attrs.iter().filter(|attr| attr.path().is_ident("derive"));
    let lists = derive.filter_map(|attr| attr.meta.require_list().ok());
    lists
        .filter_map(|list| metas(list).ok())
        .flatten()
        .any(|meta| {
            let last = meta.path().segments.last();
            last.is_some_and(|last| any.iter().any(|name| last.ident == name))
        })
}

/// The names `clap`'s own attributes give, such as `#[arg(long = "old-name")]`
fn given_names(attrs: &[Attribute]) -> Vec<String> {
    const CLAP: [&str; 4] = ["arg", "command", "value", "clap"];
    fn strings(tokens: TokenStream, found: &mut Vec<String>) {
        for token in tokens {
            match token {
                TokenTree::Group(group) => strings(group.stream(), found),
                TokenTree::Literal(text) => {
                    found.extend(
                        syn::parse_str::<syn::LitStr>(&text.to_string()).map(|s| s.value()),
                    );
                }
                TokenTree::Ident(_) | TokenTree::Punct(_) => {}
            }
        }
    }
    let mut found = Vec::new();
    for attr in attrs {
        if let Meta::List(list) = &attr.meta
            && CLAP.iter().any(|name| list.path.is_ident(name))
        {
            strings(list.tokens.clone(), &mut found);
        }
    }
    found
}

fn definitions(items: &[Item], path: &Path, found: &mut Vec<(PathBuf, String, TokenStream)>) {
    for item in items {
        match item {
            Item::Macro(m) => {
                if let Some(name) = &m.ident {
                    found.push((path.to_path_buf(), name.to_string(), m.mac.tokens.clone()));
                }
            }
            Item::Mod(m) => {
                if let Some((_, items)) = &m.content {
                    definitions(items, path, found);
                }
            }
            _ => {}
        }
    }
}

/// A target whose tests Cargo runs
struct Target {
    package: String,
    name: String,
    root: PathBuf,
    /// The features it needs, as conditions
    features: BTreeSet<String>,
    /// An integration test, all of whose code is test code
    is_test: bool,
}

fn targets(root: &Path) -> Result<Vec<Target>> {
    let mut out = Vec::new();
    let mut open = vec![root.to_path_buf()];
    while let Some(dir) = open.pop() {
        for entry in fs::read_dir(&dir)? {
            let path = entry?.path();
            if path.is_dir() {
                open.push(path);
            }
        }
        let manifest = dir.join("Cargo.toml");
        if manifest.is_file() {
            let manifest = toml::from_str(&fs::read_to_string(&manifest)?)
                .wrap_err_with(|| format!("parsing {}", manifest.display()))?;
            out.extend(package_targets(&dir, &manifest)?);
        }
    }
    Ok(out)
}

fn package_targets(dir: &Path, manifest: &toml::Table) -> Result<Vec<Target>> {
    let Some(package) = manifest.get("package") else {
        return Ok(Vec::new());
    };
    let name = package
        .get("name")
        .and_then(toml::Value::as_str)
        .ok_or_else(|| eyre!("{}: a package without a name", dir.display()))?;
    let flag = |table: &toml::Value, key: &str| {
        table
            .get(key)
            .and_then(toml::Value::as_bool)
            .unwrap_or(true)
    };
    let mut roots: BTreeMap<PathBuf, Option<Target>> = BTreeMap::new();
    let mut add = |path: PathBuf, target: &str, table: Option<&toml::Value>, is_test: bool| {
        let runs = table.is_none_or(|t| flag(t, "test") && flag(t, "harness"));
        let features = table
            .and_then(|t| t.get("required-features")?.as_array())
            .into_iter()
            .flatten()
            .filter_map(toml::Value::as_str)
            .map(|feature| format!("feature = \"{feature}\""))
            .collect();
        roots.entry(path.clone()).or_insert_with(|| {
            runs.then(|| Target {
                package: name.to_owned(),
                name: target.to_owned(),
                root: path,
                features,
                is_test,
            })
        });
    };
    let text = |table: &toml::Value, key: &str| {
        table
            .get(key)
            .and_then(toml::Value::as_str)
            .map(str::to_owned)
    };
    let lib = manifest.get("lib");
    let path = lib.and_then(|t| text(t, "path"));
    add(
        dir.join(path.as_deref().unwrap_or("src/lib.rs")),
        "lib",
        lib,
        false,
    );
    for (kind, folder, is_test) in [("bin", "src/bin", false), ("test", "tests", true)] {
        for table in manifest
            .get(kind)
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            let target = text(table, "name").unwrap_or_else(|| name.to_owned());
            let path = text(table, "path").map_or_else(
                || {
                    let file = dir.join(folder).join(format!("{target}.rs"));
                    if file.is_file() {
                        file
                    } else {
                        dir.join(folder).join(&target).join("main.rs")
                    }
                },
                |path| dir.join(path),
            );
            add(path, &target, Some(table), is_test);
        }
        if flag(package, &format!("auto{kind}s")) {
            for (target, path) in discovered(&dir.join(folder))? {
                add(path, &target, None, is_test);
            }
        }
    }
    add(dir.join("src/main.rs"), name, None, false);
    Ok(roots
        .into_values()
        .flatten()
        .filter(|target| target.root.is_file())
        .collect())
}

/// The targets Cargo finds by itself in `tests` or `src/bin`
fn discovered(dir: &Path) -> Result<Vec<(String, PathBuf)>> {
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        let Some(name) = path.file_stem().and_then(|s| s.to_str()) else {
            continue;
        };
        if path.extension().is_some_and(|e| e == "rs") {
            out.push((name.to_owned(), path.clone()));
        } else if path.join("main.rs").is_file() {
            out.push((name.to_owned(), path.join("main.rs")));
        }
    }
    Ok(out)
}

/// Where the walk is
#[derive(Clone)]
struct Scope {
    id: TestId,
    runs: Runs,
    /// Whether the code around is compiled only for tests
    in_tests: bool,
}

impl Scope {
    fn inside(&self, name: impl fmt::Display, attrs: &[Attribute]) -> Self {
        Self {
            id: self.id.join(name),
            runs: self.runs.with(attrs),
            in_tests: self.in_tests || is_cfg_test(attrs),
        }
    }
}

/// The directories submodules of a file's inline module are in
struct Dirs {
    declaring: PathBuf,
    children: PathBuf,
}

struct Walk<'a> {
    sources: &'a Sources,
    inventory: &'a mut Inventory,
}

impl Walk<'_> {
    fn file(&mut self, path: &Path, is_root: bool, scope: &Scope) -> Result<()> {
        let file = self.sources.parse(path)?;
        let scope = Scope {
            id: scope.id.clone(),
            runs: scope.runs.with(&file.attrs),
            in_tests: scope.in_tests || is_cfg_test(&file.attrs),
        };
        let dirs = Dirs {
            declaring: path.parent().unwrap_or(Path::new("")).to_path_buf(),
            children: child_dir_of(path, is_root),
        };
        self.items(&file.items, path, Some(&dirs), &scope)
    }

    /// Reads `items`, and with `dirs` the files their `mod` declarations load
    fn items(
        &mut self,
        items: &[Item],
        path: &Path,
        dirs: Option<&Dirs>,
        scope: &Scope,
    ) -> Result<()> {
        for item in items {
            if !scope.in_tests {
                let names = code_names(item).into_iter().map(ToString::to_string);
                self.inventory.code.extend(names);
                self.inventory.commands.extend(command_names(item));
            }
            match item {
                Item::Mod(module) => {
                    let name = module.ident.to_string();
                    let scope = scope.inside(&name, &module.attrs);
                    if let Some((_, items)) = &module.content {
                        let dirs = dirs.map(|dirs| Dirs {
                            declaring: dirs.children.join(&name),
                            children: dirs.children.join(&name),
                        });
                        self.items(items, path, dirs.as_ref(), &scope)?;
                    } else if let Some(dirs) = dirs {
                        let file = mod_file(&module.attrs, &name, &dirs.declaring, &dirs.children);
                        // a generated module's file is not in the tree
                        if file.is_file() {
                            let is_mod_rs = module.attrs.iter().any(|a| a.path().is_ident("path"));
                            self.file(&file, is_mod_rs, &scope)?;
                        }
                    }
                }
                Item::Fn(function) => {
                    let scope = scope.inside(&function.sig.ident, &function.attrs);
                    let body = function.block.to_token_stream();
                    let is_test = function.attrs.iter().any(|a| {
                        a.path()
                            .segments
                            .last()
                            .is_some_and(|last| last.ident == "test")
                    });
                    self.add(is_test, &scope, body);
                }
                Item::Const(table) => {
                    let scope = scope.inside(&table.ident, &table.attrs);
                    self.add(false, &scope, table.expr.to_token_stream());
                }
                Item::Static(table) => {
                    let scope = scope.inside(&table.ident, &table.attrs);
                    self.add(false, &scope, table.expr.to_token_stream());
                }
                Item::Impl(block) => {
                    let owner = block.self_ty.to_token_stream().to_string();
                    let scope = scope.inside(owner.replace(' ', ""), &block.attrs);
                    for item in &block.items {
                        if let ImplItem::Fn(function) = item {
                            let scope = scope.inside(&function.sig.ident, &function.attrs);
                            self.add(false, &scope, function.block.to_token_stream());
                        }
                    }
                }
                Item::Macro(call) if call.ident.is_none() => {
                    self.call(call, path, dirs, scope)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn call(
        &mut self,
        call: &syn::ItemMacro,
        path: &Path,
        dirs: Option<&Dirs>,
        scope: &Scope,
    ) -> Result<()> {
        let Some(name) = call.mac.path.segments.last().map(|s| s.ident.to_string()) else {
            return Ok(());
        };
        let Some(found) = self.sources.find(&name, path) else {
            ensure!(
                dirs.is_none() || !has_test(&call.mac.tokens),
                "{}: unknown macro {name} writes tests",
                path.display()
            );
            return Ok(());
        };
        let written = found
            .expand(call.mac.tokens.clone())
            .wrap_err_with(|| path.display().to_string())?;
        let written: syn::File = syn::parse2(written)
            .wrap_err_with(|| format!("{}: what macro {name} writes", path.display()))?;
        let scope = Scope {
            id: scope.id.clone(),
            runs: scope.runs.with(&call.attrs),
            in_tests: scope.in_tests || is_cfg_test(&call.attrs),
        };
        self.items(&written.items, path, dirs, &scope)
    }

    fn add(&mut self, is_test: bool, scope: &Scope, body: TokenStream) {
        let entries = if is_test {
            &mut self.inventory.tests
        } else if scope.in_tests {
            &mut self.inventory.helpers
        } else {
            return;
        };
        let entry = Entry {
            body: Body::of(body),
            runs: scope.runs.clone(),
        };
        Inventory::add(entries, scope.id.clone(), entry);
    }
}

/// Whether the attributes compile the item only for tests
fn is_cfg_test(attrs: &[Attribute]) -> bool {
    fn requires_test(meta: &Meta) -> bool {
        match meta {
            Meta::Path(path) => path.is_ident("test"),
            Meta::List(list) if list.path.is_ident("all") => {
                metas(list).is_ok_and(|metas| metas.iter().any(requires_test))
            }
            _ => false,
        }
    }
    attrs.iter().any(|a| {
        a.path().is_ident("cfg") && a.parse_args::<Meta>().is_ok_and(|m| requires_test(&m))
    })
}
