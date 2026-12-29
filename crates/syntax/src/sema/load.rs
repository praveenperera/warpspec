//! Finding, reading and parsing the files of a spec, as SANY's `modanalyzer` does
//!
//! A root file names other modules in EXTENDS and INSTANCE. A name that a module's context
//! resolves needs no file: the context holds the inner modules defined before it, those of
//! the modules it extends, and the inner modules of the files it extends. Any other name is
//! looked up as `Name.tla` in the root file's directory, then in each library directory,
//! then among the library's in-memory modules, then among the standard modules built into
//! this crate. Failing those, SANY's
//! `MonolithSpecExtractor` copies the module out of the root file itself, which is how TLC's
//! trace-explorer files carry several modules after the root one. The files come back in
//! the order SANY analyzes them in, dependencies first

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use crate::ast::{self, DefKind, Unit};
use crate::diag::{Diagnostic, Phase};
use crate::{Library, RootModule, SearchDir, parser};

/// The standard modules of `tla2tools.jar`, which SANY finds when no directory has them
pub(crate) const STANDARD_MODULES: &[(&str, &str)] = &[
    ("Bags", include_str!("../../stdlib/Bags.tla")),
    ("FiniteSets", include_str!("../../stdlib/FiniteSets.tla")),
    ("Integers", include_str!("../../stdlib/Integers.tla")),
    ("Json", include_str!("../../stdlib/Json.tla")),
    ("Naturals", include_str!("../../stdlib/Naturals.tla")),
    (
        "Randomization",
        include_str!("../../stdlib/Randomization.tla"),
    ),
    ("RealTime", include_str!("../../stdlib/RealTime.tla")),
    ("Reals", include_str!("../../stdlib/Reals.tla")),
    ("Sequences", include_str!("../../stdlib/Sequences.tla")),
    ("TLC", include_str!("../../stdlib/TLC.tla")),
    ("TLCExt", include_str!("../../stdlib/TLCExt.tla")),
    ("Toolbox", include_str!("../../stdlib/Toolbox.tla")),
    ("_CBORTrace", include_str!("../../stdlib/_CBORTrace.tla")),
    ("_DotTrace", include_str!("../../stdlib/_DotTrace.tla")),
    ("_JsonTrace", include_str!("../../stdlib/_JsonTrace.tla")),
    ("_Possible", include_str!("../../stdlib/_Possible.tla")),
    (
        "_TLAPlusCounterExample",
        include_str!("../../stdlib/_TLAPlusCounterExample.tla"),
    ),
    (
        "_TLCActionTrace",
        include_str!("../../stdlib/_TLCActionTrace.tla"),
    ),
    ("_TLCTESpec", include_str!("../../stdlib/_TLCTESpec.tla")),
    ("_TLCTrace", include_str!("../../stdlib/_TLCTrace.tla")),
    (
        "_TLCTracePlain",
        include_str!("../../stdlib/_TLCTracePlain.tla"),
    ),
];

/// The text of standard module `name` built into this crate, which SANY finds when no
/// directory has the module
pub fn standard_source(name: &str) -> Option<&'static str> {
    STANDARD_MODULES
        .iter()
        .find(|(standard, _)| *standard == name)
        .map(|&(_, src)| src)
}

/// One parsed file of a spec
#[derive(Clone, Debug)]
pub struct SourceFile {
    /// The outermost module's name, which is also the file's stem
    pub name: Rc<str>,
    /// The outermost module, shared with other checks when it is a standard module
    pub module: Rc<ast::Module>,
    /// Whether it is one of the standard modules built into this crate, rather than a file or
    /// one of the library's in-memory modules
    pub standard: bool,
    /// The file it was read from, the root module's file for a module copied out of it;
    /// `None` for a standard or in-memory module
    pub path: Option<PathBuf>,
    /// The text it was parsed from
    pub text: Rc<str>,
    /// Its place in the order SANY parsed the files in, the root file's 0
    pub parsed: usize,
}

/// The module TLC loads with every spec, as though the root module extended it last
const TLC_TRACE: &str = "_TLCTrace";

/// Reads and parses the root module and every file it depends on, returning them in the
/// order SANY analyzes them (dependencies first, the root last) alongside every candidate `.tla`
/// path probed and found absent, or the error that stopped loading
///
/// This ports SANY's `SpecObj.loadSpec`: every module of every file gets a context of the
/// module names it can see, and the loop loads the next EXTENDS name no context resolves,
/// anywhere in the spec, before any INSTANCE name, binding the inner modules of each
/// extended file into the contexts of the modules that extend it
pub fn load(
    input: RootModule<'_>,
    library: &Library,
) -> Result<(Vec<SourceFile>, Vec<PathBuf>), Vec<Diagnostic>> {
    load_with(input, library, None)
}

/// `load` as TLC loads a spec, optionally with `_TLCTrace` and the modules it extends when
/// `generate_spec_te` is true
pub(crate) fn load_for_tlc_with(
    input: RootModule<'_>,
    library: &Library,
    generate_spec_te: bool,
) -> Result<Vec<SourceFile>, Vec<Diagnostic>> {
    load_with(input, library, generate_spec_te.then_some(TLC_TRACE)).map(|(files, _)| files)
}

/// All on-disk module file paths the spec at `path` imports with `library`: a module that is
/// missing, fails to parse or imports itself is skipped, so the files the spec's other
/// imports resolve to are still listed
pub fn resolved_paths(path: &Path, library: &Library) -> Vec<PathBuf> {
    probe_paths(path, library, None).0
}

/// Every on-disk path the loader probes while resolving the imports of `path` with `library`
/// (including `_TLCTrace` and its extensions when `generate_spec_te` is true, and empty
/// search-path slots where creating a new file would shadow a later directory or a built-in
/// module)
pub fn searched_paths_with(path: &Path, library: &Library, generate_spec_te: bool) -> Vec<PathBuf> {
    let (mut paths, searched) = probe_paths(path, library, generate_spec_te.then_some(TLC_TRACE));
    paths.extend(searched);
    paths
}

/// Every on-disk path the loader probes while resolving the imports of `path` with `library`
/// (including `_TLCTrace` and its extensions, and empty search-path slots where creating a
/// new file would shadow a later directory or a built-in module)
pub fn searched_paths(path: &Path, library: &Library) -> Vec<PathBuf> {
    searched_paths_with(path, library, true)
}

fn probe_paths(
    path: &Path,
    library: &Library,
    extra: Option<&str>,
) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let stem = path
        .file_stem()
        .map(|stem| stem.to_string_lossy().into_owned())
        .unwrap_or_default();
    let root_dir = path.parent().map(Path::to_path_buf).unwrap_or_default();
    let Some(root_src) = read_source(path) else {
        return (Vec::new(), Vec::new());
    };
    let mut spec = Spec {
        dirs: library
            .path()
            .iter()
            .map(|dir| match dir {
                SearchDir::RootDir => root_dir.clone(),
                SearchDir::Dir(d) => d.clone(),
            })
            .collect(),
        root_src: root_src.clone(),
        root_path: Some(path.to_path_buf()),
        modules: library
            .modules()
            .map(|(name, src)| (name.to_owned(), src.to_owned()))
            .collect(),
        units: Vec::new(),
        by_name: HashMap::new(),
        mods: Vec::new(),
        resolved_files: Vec::new(),
        searched_files: Vec::new(),
        absent_files: Vec::new(),
        skipped: Some(HashSet::new()),
        validated_units: HashSet::new(),
        validation_errors: Vec::new(),
    };
    let beside: Vec<&str> = library.beside_root().iter().map(String::as_str).collect();
    let extra: Vec<&str> = extra.into_iter().collect();
    let _ = spec.load(&stem, root_src, &extra, &beside);
    (spec.resolved_files, spec.searched_files)
}

/// `load`, with the root module extending the library's root extensions and then `extra`
/// after the modules it lists
fn load_with(
    input: RootModule<'_>,
    library: &Library,
    extra: Option<&str>,
) -> Result<(Vec<SourceFile>, Vec<PathBuf>), Vec<Diagnostic>> {
    let stem = input.name();
    let (root_path, root_src) = match input {
        RootModule::File(path) => {
            let Some(src) = read_source(path) else {
                return Err(vec![
                    Diagnostic::new(
                        Phase::Load,
                        stem,
                        None,
                        format!("cannot read {}", path.display()),
                    )
                    .in_file(Some(path.to_path_buf())),
                ]);
            };
            (Some(path.to_path_buf()), src)
        }
        RootModule::Source { src, .. } => (None, src.to_owned()),
    };
    let mut spec = Spec {
        dirs: library
            .path()
            .iter()
            .filter_map(|dir| match dir {
                SearchDir::RootDir => root_path
                    .as_ref()
                    .map(|p| p.parent().map(Path::to_path_buf).unwrap_or_default()),
                SearchDir::Dir(d) => Some(d.clone()),
            })
            .collect(),
        root_src: root_src.clone(),
        root_path,
        modules: library
            .modules()
            .map(|(name, src)| (name.to_owned(), src.to_owned()))
            .collect(),
        units: Vec::new(),
        by_name: HashMap::new(),
        mods: Vec::new(),
        resolved_files: Vec::new(),
        searched_files: Vec::new(),
        absent_files: Vec::new(),
        skipped: None,
        validated_units: HashSet::new(),
        validation_errors: Vec::new(),
    };
    let beside: Vec<&str> = library.beside_root().iter().map(String::as_str).collect();
    let extra: Vec<&str> = extra.into_iter().collect();
    let files = spec.load(&stem, root_src, &extra, &beside)?;
    Ok((files, spec.absent_files))
}

/// Reads a module file as SANY's reader does, decoding malformed UTF-8 to U+FFFD, which no
/// token takes, so a bad byte is a lexical error rather than a missing file
fn read_source(path: &Path) -> Option<String> {
    let bytes = fs::read(path).ok()?;
    Some(match String::from_utf8(bytes) {
        Ok(text) => text,
        Err(err) => String::from_utf8_lossy(err.as_bytes()).into_owned(),
    })
}

/// A parsed file, SANY's `ParseUnit`
struct ParseUnit {
    file: SourceFile,
    /// The file's outermost module
    root: ModId,
    /// The files its modules extend, and after a circularity test also the files they
    /// instantiate, as SANY's test appends them in place
    extendees: Vec<usize>,
    /// The files its modules instantiate
    instancees: Vec<usize>,
}

/// An index into [`Spec::mods`]
type ModId = usize;

/// A module of a file, SANY's `ModulePointer` with its `ModuleRelatives`
struct ModPtr {
    name: Rc<str>,
    unit: usize,
    parent: Option<ModId>,
    /// Its direct inner modules, in order
    inner: Vec<ModId>,
    /// The names its EXTENDS lists
    extends: Vec<Rc<str>>,
    /// The names its INSTANCEs name, SANY's `directlyInstantiatedModuleNames`
    instances: Vec<Rc<str>>,
    /// For each name a top-level INSTANCE of the body names, whether an inner module of that
    /// name comes before the first such INSTANCE (`instanceResolvesToInternalModule`)
    internal_instances: Vec<(Rc<str>, bool)>,
    /// The module names it can see and the modules they denote
    context: HashMap<Rc<str>, ModId>,
}

/// SANY's `SpecObj` while it loads a spec
struct Spec {
    dirs: Vec<PathBuf>,
    root_src: String,
    root_path: Option<PathBuf>,
    /// The library's in-memory modules
    modules: Vec<(String, String)>,
    units: Vec<ParseUnit>,
    by_name: HashMap<Rc<str>, usize>,
    mods: Vec<ModPtr>,
    /// On-disk files resolved during loading, recorded before parsing so broken modules stay listed
    resolved_files: Vec<PathBuf>,
    /// Every search-path candidate probed before resolving an imported module, including empty
    /// slots where creating a file would shadow a later directory or a standard module
    searched_files: Vec<PathBuf>,
    /// Candidate `.tla` paths probed and found absent while resolving modules
    absent_files: Vec<PathBuf>,
    /// None loads as SANY does, stopping at the first module it cannot load; Some looks on
    /// past such a module for every file the spec's other imports resolve to, holding the
    /// names it could not load, which no context binds
    skipped: Option<HashSet<Rc<str>>>,
    /// Units already passed through `validate_pcal_unit`
    validated_units: HashSet<usize>,
    /// Non-aborting parse-phase errors from `SpecObj.validateParseUnit`, checked after `loadSpec`
    validation_errors: Vec<Diagnostic>,
}

/// What the next pass of `loadSpec`'s loop resolves
enum Next {
    Extension,
    Instantiation,
}

impl Spec {
    fn load(
        &mut self,
        root: &str,
        root_src: String,
        extra: &[&str],
        beside: &[&str],
    ) -> Result<Vec<SourceFile>, Vec<Diagnostic>> {
        let root_unit = self
            .parse_unit(root, Cow::Owned(root_src), false, self.root_path.clone())
            .map_err(|e| vec![e])?;
        if self.skipped.is_none() {
            self.validate_pcal_unit(root_unit);
        }
        let root_mod = self.units[root_unit].root;
        // a module loaded beside the root is a dependency, so it loads first and a cycle
        // through it is refused, the root module itself named so included, as TLC refuses
        // them, while the root module does not extend it
        for &name in beside {
            if !self.mods[root_mod].extends.iter().any(|e| **e == *name) {
                self.mods[root_mod].extends.push(Rc::from(name));
            }
        }
        for &extra in extra {
            // the root module named again extends itself, which the circularity test refuses
            // as SANY does
            if self.mods[root_mod].extends.iter().any(|e| **e == *extra) {
                continue;
            }
            self.mods[root_mod].extends.push(Rc::from(extra));
            // the semantic pass and the lowering read the EXTENDS from the module itself, which
            // names the extension where it names the module
            let module = Rc::make_mut(&mut self.units[root_unit].file.module);
            let range = module.name.range;
            module.extends.push(ast::Ident {
                name: Rc::from(extra),
                range,
            });
        }
        loop {
            let (name, extender, next) = if let Some((name, extender)) =
                self.unresolved_extension(root_mod, &mut HashSet::new())
            {
                (name, extender, Next::Extension)
            } else if let Some((name, instancer)) =
                self.unresolved_instantiation(root_mod, &mut HashSet::new())
            {
                (name, instancer, Next::Instantiation)
            } else {
                break;
            };
            let unit = match self.by_name.get(&name) {
                Some(&unit) => unit,
                None => match self.find_unit(&name, extender) {
                    Ok(unit) => unit,
                    Err(e) => match &mut self.skipped {
                        Some(skipped) => {
                            skipped.insert(name);
                            continue;
                        }
                        None => return Err(vec![e]),
                    },
                },
            };
            let referrer = self.mods[extender].unit;
            match next {
                Next::Extension => {
                    if self.skipped.is_none() {
                        self.validate_pcal_unit(unit);
                    }
                    self.units[referrer].extendees.push(unit);
                }
                Next::Instantiation => self.units[referrer].instancees.push(unit),
            }
            if let Err(e) = self.non_circularity(unit) {
                match &mut self.skipped {
                    Some(skipped) => {
                        skipped.insert(name);
                        continue;
                    }
                    None => return Err(vec![e]),
                }
            }
            let unit_root = self.units[unit].root;
            let unit_name = self.units[unit].file.name.clone();
            match next {
                Next::Extension => {
                    bind_if_not_bound(&mut self.mods[extender].context, &unit_name, unit_root);
                    for module in self.modules_extending(extender) {
                        self.bind_extended_inner_modules(module, unit_root);
                    }
                }
                Next::Instantiation => {
                    bind_if_not_bound(&mut self.mods[extender].context, &unit_name, unit_root);
                }
            }
        }
        if self.skipped.is_none() && !self.validation_errors.is_empty() {
            return Err(std::mem::take(&mut self.validation_errors));
        }
        let order = self.dependencies(root_unit);
        let mut units: Vec<Option<ParseUnit>> = std::mem::take(&mut self.units)
            .into_iter()
            .map(Some)
            .collect();
        Ok(order
            .into_iter()
            .filter_map(|unit| units[unit].take().map(|unit| unit.file))
            .collect())
    }

    /// SANY's `SpecObj.validateParseUnit` / `pcal.Validator.validate`: checks the parse-time
    /// `ParseAlgorithm.uncomment` error condition (`ValidationResult.ERROR_ENCOUNTERED`), which
    /// is the only validation outcome that turns into a parse-phase error rather than a warning
    fn validate_pcal_unit(&mut self, unit: usize) {
        if !self.validated_units.insert(unit) {
            return;
        }
        let file = &self.units[unit].file;
        let range = file.module.range;
        if pcal_uncomment_fails(&file.text, range.begin_line, range.end_line) {
            let diagnostic = Diagnostic::new(
                Phase::Parse,
                file.name.to_string(),
                None,
                format!(
                    "An unexpected problem was encountered attempting to validate the specification for {}",
                    file.name
                ),
            )
            .in_file(file.path.clone());
            if !self.validation_errors.contains(&diagnostic) {
                self.validation_errors.push(diagnostic);
            }
        }
    }

    /// `findOrCreateParsedUnit` for a name no context resolves: the file `Name.tla` in the
    /// root module's directory or a library directory, a library module, a standard module,
    /// or failing those the module copied out of the root file
    fn find_unit(&mut self, name: &str, importer: ModId) -> Result<usize, Diagnostic> {
        // SANY takes the first path that exists, so one it then cannot read (a directory, say)
        // is a missing module rather than a reason to try the standard modules
        let mut local = None;
        for dir in &self.dirs {
            let candidate = dir.join(format!("{name}.tla"));
            self.searched_files.push(candidate.clone());
            if candidate.exists() {
                local = Some(candidate);
                break;
            }
            self.absent_files.push(candidate);
        }
        let found = match local {
            Some(path) => read_source(&path).map(|src| (Cow::Owned(src), false, Some(path))),
            None => self
                .modules
                .iter()
                .find(|(module, _)| module == name)
                .map(|(_, src)| (Cow::Owned(src.clone()), false, None))
                .or_else(|| standard_source(name).map(|src| (Cow::Borrowed(src), true, None)))
                .or_else(|| {
                    extract_module(&self.root_src, name)
                        .map(|src| (Cow::Owned(src), false, self.root_path.clone()))
                }),
        };
        let importer_name = self.mods[importer].name.clone();
        let Some((src, standard, path)) = found else {
            let importer_file = self.units[self.mods[importer].unit].file.path.clone();
            return Err(Diagnostic::new(
                Phase::Load,
                importer_name.to_string(),
                None,
                format!(
                    "cannot find source file for module {name} imported in module {importer_name}"
                ),
            )
            .in_file(importer_file));
        };
        self.parse_unit(name, src, standard, path)
    }

    /// Parses a file and builds its modules' pointers and contexts
    fn parse_unit(
        &mut self,
        name: &str,
        src: Cow<'_, str>,
        standard: bool,
        path: Option<PathBuf>,
    ) -> Result<usize, Diagnostic> {
        if let Some(p) = &path {
            self.resolved_files.push(p.clone());
        }
        let name: Rc<str> = Rc::from(name);
        let parsed = if standard {
            parse_standard(&name, &src)
        } else {
            parser::parse_tree(&src).map(|parsed| Rc::new(parsed.module))
        };
        let module = parsed.map_err(|err| {
            Diagnostic::new(err.phase, name.to_string(), err.range, err.message)
                .in_file(path.clone())
        })?;
        if *module.name.name != *name {
            return Err(Diagnostic::new(
                Phase::Load,
                name.to_string(),
                Some(module.name.range),
                format!(
                    "file name '{name}' does not match the name '{}' of the top level module it contains",
                    module.name.name
                ),
            )
            .in_file(path));
        }
        let unit = self.units.len();
        let root = self.mods.len();
        self.by_name.insert(name.clone(), unit);
        self.units.push(ParseUnit {
            file: SourceFile {
                name,
                module: module.clone(),
                standard,
                path,
                text: Rc::from(&*src),
                parsed: unit,
            },
            root,
            extendees: Vec::new(),
            instancees: Vec::new(),
        });
        self.add_module(unit, &module, None);
        Ok(unit)
    }

    /// `determineModuleRelationships`: a module's context is fixed when it is created, before
    /// its inner modules, so it sees only the peers defined before it
    fn add_module(&mut self, unit: usize, module: &ast::Module, parent: Option<ModId>) -> ModId {
        let id = self.mods.len();
        self.mods.push(ModPtr {
            name: module.name.name.clone(),
            unit,
            parent,
            inner: Vec::new(),
            extends: module.extends.iter().map(|e| e.name.clone()).collect(),
            instances: module.instantiated.iter().map(|i| i.name.clone()).collect(),
            internal_instances: internal_instances(module),
            context: HashMap::new(),
        });
        if let Some(parent) = parent {
            self.mods[parent].inner.push(id);
        }
        self.calculate_context(id);
        for unit_item in &module.units {
            if let Unit::Module(inner) = unit_item {
                self.add_module(unit, inner, Some(id));
            }
        }
        id
    }

    /// `calculateContextWithinParseUnit`
    fn calculate_context(&mut self, current: ModId) {
        let mut context = HashMap::new();
        let mut ancestor = current;
        while let Some(parent) = self.mods[ancestor].parent {
            for (name, &module) in &self.mods[parent].context {
                bind_if_not_bound(&mut context, name, module);
            }
            // the parent's inner modules so far end with `ancestor` itself
            let peers = &self.mods[parent].inner;
            for &peer in &peers[..peers.len() - 1] {
                bind_if_not_bound(&mut context, &self.mods[peer].name, peer);
            }
            ancestor = parent;
        }
        self.mods[current].context = context;
        self.handle_extensions(current, current, &mut HashSet::new());
    }

    /// `handleExtensions`: the inner modules of a module `other` extends become visible to
    /// `current`, and so do those of the modules it extends in turn
    fn handle_extensions(&mut self, current: ModId, other: ModId, visited: &mut HashSet<ModId>) {
        if !visited.insert(other) {
            return;
        }
        for extendee in self.mods[other].extends.clone() {
            let Some(&resolved) = self.mods[current].context.get(&extendee) else {
                continue;
            };
            for inner in self.mods[resolved].inner.clone() {
                let name = self.mods[inner].name.clone();
                bind_if_not_bound(&mut self.mods[current].context, &name, inner);
                self.handle_extensions(current, resolved, visited);
            }
        }
    }

    /// `findNextUnresolvedExtentionBody`: the first EXTENDS name no context resolves, in
    /// SANY's search order, with the module that names it
    fn unresolved_extension(
        &self,
        current: ModId,
        visited: &mut HashSet<ModId>,
    ) -> Option<(Rc<str>, ModId)> {
        if !visited.insert(current) {
            return None;
        }
        let module = &self.mods[current];
        if let Some(name) = module
            .extends
            .iter()
            .find(|name| !module.context.contains_key(*name) && !self.was_skipped(name))
        {
            return Some((name.clone(), current));
        }
        let resolved = |name: &Rc<str>| module.context.get(name).copied();
        let next: Vec<ModId> = module
            .extends
            .iter()
            .filter_map(resolved)
            .chain(module.instances.iter().filter_map(resolved))
            .chain(module.inner.iter().copied())
            .collect();
        next.into_iter()
            .find_map(|next| self.unresolved_extension(next, visited))
    }

    /// `findNextUnresolvedInstantiationBody`: the first INSTANCE name that neither a context
    /// nor an earlier inner module resolves, in SANY's search order
    fn unresolved_instantiation(
        &self,
        current: ModId,
        visited: &mut HashSet<ModId>,
    ) -> Option<(Rc<str>, ModId)> {
        if !visited.insert(current) {
            return None;
        }
        let module = &self.mods[current];
        if let Some(name) = module.instances.iter().find(|name| {
            !module.context.contains_key(*name)
                && !self.was_skipped(name)
                && !module
                    .internal_instances
                    .iter()
                    .any(|(seen, internal)| seen == *name && *internal)
        }) {
            return Some((name.clone(), current));
        }
        let resolved = |name: &Rc<str>| module.context.get(name).copied();
        let next: Vec<ModId> = module
            .extends
            .iter()
            .filter_map(resolved)
            .chain(module.instances.iter().filter_map(resolved))
            .chain(module.inner.iter().copied())
            .collect();
        next.into_iter()
            .find_map(|next| self.unresolved_instantiation(next, visited))
    }

    /// Whether a look past unloadable modules skipped `name`
    fn was_skipped(&self, name: &str) -> bool {
        self.skipped.as_ref().is_some_and(|s| s.contains(name))
    }

    /// `getModulesIndirectlyExtending`: `module` and every module that extends it, directly or
    /// through others
    fn modules_extending(&self, module: ModId) -> Vec<ModId> {
        let mut extenders = vec![module];
        let mut i = 0;
        while i < extenders.len() {
            let target = extenders[i];
            for (id, candidate) in self.mods.iter().enumerate() {
                let extends_target = candidate
                    .extends
                    .iter()
                    .any(|name| candidate.context.get(name) == Some(&target));
                if extends_target && !extenders.contains(&id) {
                    extenders.push(id);
                }
            }
            i += 1;
        }
        extenders
    }

    /// `resolveNamesBetweenModuleAndExtention`: the EXTENDS and INSTANCE names of `module` and
    /// its inner modules that name an inner module of an extended file's outermost module
    /// denote that inner module
    fn bind_extended_inner_modules(&mut self, module: ModId, extendee_root: ModId) {
        let extendee_inner = self.mods[extendee_root].inner.clone();
        let names: Vec<Rc<str>> = self.mods[module]
            .extends
            .iter()
            .chain(&self.mods[module].instances)
            .cloned()
            .collect();
        for name in names {
            if let Some(&inner) = extendee_inner
                .iter()
                .find(|&&inner| self.mods[inner].name == name)
            {
                bind_if_not_bound(&mut self.mods[module].context, &name, inner);
            }
        }
        for inner in self.mods[module].inner.clone() {
            self.bind_extended_inner_modules(inner, extendee_root);
        }
    }

    /// `nonCircularityTest`: no file may depend on itself; like SANY, it appends each visited
    /// file's instancees to its extendees, which the analysis order then follows
    fn non_circularity(&mut self, unit: usize) -> Result<(), Diagnostic> {
        let mut visited = HashSet::new();
        let mut path = vec![unit];
        self.non_circularity_from(unit, unit, &mut visited, &mut path)
    }

    fn non_circularity_from(
        &mut self,
        target: usize,
        candidate: usize,
        visited: &mut HashSet<usize>,
        path: &mut Vec<usize>,
    ) -> Result<(), Diagnostic> {
        if !visited.insert(candidate) {
            return Ok(());
        }
        for instancee in self.units[candidate].instancees.clone() {
            if !self.units[candidate].extendees.contains(&instancee) {
                self.units[candidate].extendees.push(instancee);
            }
        }
        for referencee in self.units[candidate].extendees.clone() {
            if referencee == target {
                let cycle: Vec<&str> = path
                    .iter()
                    .map(|&unit| &*self.units[unit].file.name)
                    .collect();
                return Err(Diagnostic::new(
                    Phase::Load,
                    self.units[target].file.name.to_string(),
                    None,
                    format!(
                        "circular dependency among .tla files; dependency cycle is: {}",
                        cycle.join(", ")
                    ),
                )
                .in_file(self.units[target].file.path.clone()));
            }
            path.push(referencee);
            self.non_circularity_from(target, referencee, visited, path)?;
            path.pop();
        }
        Ok(())
    }

    /// `calculateDependencies`: the order SANY analyzes files in, each file after those it
    /// extends or instantiates
    fn dependencies(&self, root: usize) -> Vec<usize> {
        fn visit(spec: &Spec, unit: usize, placed: &mut [bool], order: &mut Vec<usize>) {
            // a file is placed only after every file below it, and the dependencies have no
            // cycle, so a placed file's files are placed too: visiting it again adds nothing,
            // and on a diamond of EXTENDS would take exponentially many visits
            if placed[unit] {
                return;
            }
            let unit_ref = &spec.units[unit];
            for &next in unit_ref.extendees.iter().chain(&unit_ref.instancees) {
                visit(spec, next, placed, order);
            }
            placed[unit] = true;
            order.push(unit);
        }
        let mut placed = vec![false; self.units.len()];
        let mut order = Vec::new();
        visit(self, root, &mut placed, &mut order);
        order
    }
}

fn bind_if_not_bound(context: &mut HashMap<Rc<str>, ModId>, name: &Rc<str>, module: ModId) {
    context.entry(name.clone()).or_insert(module);
}

/// For each name a top-level INSTANCE of `module`'s body names, whether an inner module of
/// that name comes before the first such INSTANCE
fn internal_instances(module: &ast::Module) -> Vec<(Rc<str>, bool)> {
    let mut inner_seen: Vec<Rc<str>> = Vec::new();
    let mut first: Vec<(Rc<str>, bool)> = Vec::new();
    for unit in &module.units {
        let instance = match unit {
            Unit::Module(inner) => {
                inner_seen.push(inner.name.name.clone());
                continue;
            }
            Unit::Instance { instance, .. } => instance,
            Unit::Def(ast::Def {
                kind: DefKind::Instance { instance, .. },
                ..
            }) => instance,
            _ => continue,
        };
        let name = &instance.module.name;
        if !first.iter().any(|(seen, _)| seen == name) {
            first.push((name.clone(), inner_seen.contains(name)));
        }
    }
    first
}

thread_local! {
    /// The parsed standard modules, which most specs extend, so that checking many specs
    /// parses each once
    static STANDARD_PARSED: RefCell<HashMap<Rc<str>, Rc<ast::Module>>> =
        RefCell::new(HashMap::new());
}

/// Parses the embedded standard module `name`, whose text is `src`, once per thread
fn parse_standard(name: &Rc<str>, src: &str) -> Result<Rc<ast::Module>, parser::ParseError> {
    if let Some(module) = STANDARD_PARSED.with_borrow(|parsed| parsed.get(name).cloned()) {
        return Ok(module);
    }
    let module = Rc::new(parser::parse_tree(src)?.module);
    STANDARD_PARSED.with_borrow_mut(|parsed| parsed.insert(name.clone(), module.clone()));
    Ok(module)
}

/// Copies module `name` out of `root` as SANY's `MonolithSpecExtractor.module` does: from the
/// first line that is exactly a `---- MODULE name ----` header through the next line that
/// starts with `====`, or to the end of the text when none does
fn extract_module(root: &str, name: &str) -> Option<String> {
    let mut lines = java_lines(root);
    let header = lines.find(|line| is_module_header(line, name))?;
    let mut out = format!("{header}\n");
    for line in lines {
        out.push_str(line);
        out.push('\n');
        if line.starts_with("====") {
            break;
        }
    }
    Some(out)
}

/// Splits text into lines the way Java's `BufferedReader.readLine` does, at `\n`, `\r` or
/// `\r\n`
fn java_lines(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = text;
    std::iter::from_fn(move || {
        if rest.is_empty() {
            return None;
        }
        let end = rest.find(['\n', '\r']).unwrap_or(rest.len());
        let line = &rest[..end];
        let skip = if rest[end..].starts_with("\r\n") {
            2
        } else {
            usize::from(end < rest.len())
        };
        rest = &rest[end + skip..];
        Some(line)
    })
}

/// Whether `line` matches the whole of Java's `-----*\s*MODULE\s+name\s*----*`
fn is_module_header(line: &str, name: &str) -> bool {
    // java's `\s` is ASCII space, tab, newline, vertical tab, form feed or carriage return
    let space = |c: char| matches!(c, ' ' | '\t' | '\n' | '\u{b}' | '\u{c}' | '\r');
    let after_dashes = line.trim_start_matches('-');
    if line.len() - after_dashes.len() < 4 {
        return false;
    }
    let Some(after_keyword) = after_dashes
        .trim_start_matches(space)
        .strip_prefix("MODULE")
    else {
        return false;
    };
    let after_space = after_keyword.trim_start_matches(space);
    if after_space.len() == after_keyword.len() {
        return false;
    }
    let Some(tail) = after_space.strip_prefix(name) else {
        return false;
    };
    let dashes = tail.trim_start_matches(space);
    dashes.len() >= 3 && dashes.chars().all(|c| c == '-')
}

/// Ports SANY's `pcal.Validator.validate` + `pcal.ParseAlgorithm.uncomment`: returns true iff
/// `ParseAlgorithm.uncomment` throws `ParseAlgorithmException` (producing
/// `ValidationResult.ERROR_ENCOUNTERED`), which `SpecObj.validateParseUnit` records as a
/// parse-phase error
fn pcal_uncomment_fails(text: &str, begin_line: u32, end_line: u32) -> bool {
    let mut seen_algo = false;
    let mut lines = Vec::new();
    for (idx, line) in java_lines(text).enumerate() {
        let line_no = (idx + 1) as u32;
        if line_no < begin_line {
            continue;
        }
        if line_no > end_line {
            break;
        }
        // Validator.java: line.indexOf(PcalParams.BeginAlg.substring(2)) > 0
        if line.find("algorithm").is_some_and(|pos| pos > 0) {
            seen_algo = true;
        }
        lines.push(line);
    }
    if !seen_algo {
        return false;
    }

    // pcal.trans.removeTabs: expand tabs to 8-col stops (UTF-16 units) and append one space
    let detabbed: Vec<String> = lines
        .iter()
        .map(|old_line| {
            let mut out = String::with_capacity(old_line.len() + 1);
            let mut col = 0usize;
            for ch in old_line.chars() {
                if ch == '\t' {
                    let add = 8 - (col % 8);
                    for _ in 0..add {
                        out.push(' ');
                    }
                    col += add;
                } else {
                    out.push(ch);
                    col += ch.len_utf16();
                }
            }
            out.push(' ');
            out
        })
        .collect();

    let mut alg_line = 0usize;
    let mut alg_col = 0usize;
    let mut found_begin = false;
    // pcal.trans.removeTabs appends a space to every line before pcal.Validator matches
    // `^[=]+$`, so SANY never stops at an inner `====` (the outer closing `====` is already
    // excluded by `end_line` above)
    while alg_line < detabbed.len() && !found_begin {
        let line = &detabbed[alg_line];
        if let Some(pos) = line.find("--algorithm") {
            alg_col = line[..pos].chars().count() + "--algorithm".len();
            found_begin = true;
        } else if let Some(pos) = line.find("--fair") {
            alg_col = line[..pos].chars().count() + "--fair".len();
            found_begin = true;
        } else {
            alg_line += 1;
        }
    }

    let translation_line = find_token_pair(&detabbed, 0, "BEGIN", "TRANSLATION");
    let end_start = translation_line.map_or(0, |line| line + 1);
    let end_translation_line = find_token_pair(&detabbed, end_start, "END", "TRANSLATION");
    if translation_line.is_none() && end_translation_line.is_none() {
        return false;
    }
    if !found_begin {
        return false;
    }

    // ParseAlgorithm.uncomment: scan from (alg_line, alg_col) to the first unmatched `*)`
    let mut line_idx = alg_line;
    let mut col = alg_col;
    let mut comment_depth = 0usize;
    let mut not_done = true;
    while not_done && line_idx < detabbed.len() {
        let chars: Vec<char> = detabbed[line_idx].chars().collect();
        let mut in_string = false;
        while not_done && col < chars.len() {
            let ch = chars[col];
            if ch == '(' && !in_string && col + 1 < chars.len() && chars[col + 1] == '*' {
                comment_depth += 1;
                col += 2;
            } else if ch == '*' && !in_string && col + 1 < chars.len() && chars[col + 1] == ')' {
                if comment_depth == 0 {
                    not_done = false;
                } else {
                    comment_depth -= 1;
                }
                col += 2;
            } else if comment_depth == 0 {
                if in_string {
                    if ch == '"' {
                        in_string = false;
                        col += 1;
                    } else if ch == '\\' && col + 1 < chars.len() {
                        col += 2;
                    } else {
                        col += 1;
                    }
                } else if ch == '\\' && col + 1 < chars.len() && chars[col + 1] == '*' {
                    break;
                } else if ch == '"' {
                    in_string = true;
                    col += 1;
                } else {
                    col += 1;
                }
            } else {
                col += 1;
            }
        }
        if in_string {
            return true;
        }
        col = 0;
        line_idx += 1;
    }
    false
}

/// Ports `pcal.trans.findTokenPair`: first line at or after `from` where `tok1` is followed by
/// zero or more spaces and `tok2` (at `tok2`'s first occurrence on that line)
fn find_token_pair(lines: &[String], from: usize, tok1: &str, tok2: &str) -> Option<usize> {
    for (i, line) in lines.iter().enumerate().skip(from) {
        let Some(col) = line.find(tok1) else {
            continue;
        };
        let bytes = line.as_bytes();
        let mut next = col + tok1.len();
        while next < bytes.len() && bytes[next] == b' ' {
            next += 1;
        }
        if next < bytes.len() && line.find(tok2) == Some(next) {
            return Some(i);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::pcal_uncomment_fails;

    #[test]
    fn pcal_uncomment_matches_sany_around_inner_and_outer_module_end() {
        // SANY validates PlusCal blocks that appear after an inner submodule's `====`
        // (pcal.trans.removeTabs appends a space to every line before Validator checks `^[=]+$`)
        let inner = "\
---- MODULE InnerEq ----
---- MODULE Inner ----
x == 1
====
(* --algorithm A {
  variable y = \"unterminated
} *)
\\* BEGIN TRANSLATION
\\* END TRANSLATION
====
";
        assert!(pcal_uncomment_fails(inner, 1, 10));

        // text after the outer module's closing `====` lies past `end_line` and is ignored
        let after_outer = "\
---- MODULE AfterEnd ----
x == 1
====
(* --algorithm A {
  variable y = \"unterminated
} *)
\\* BEGIN TRANSLATION
\\* END TRANSLATION
";
        assert!(!pcal_uncomment_fails(after_outer, 1, 3));
    }
}
