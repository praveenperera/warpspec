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

mod context;
mod extract;
mod order;
mod pcal;
mod standard;

pub(crate) use standard::STANDARD_MODULES;
pub use standard::standard_source;

use crate::diag::{Diagnostic, Phase};
use crate::snapshot::{FileText, Probe, ReadError, Snapshot};
use crate::{Library, SearchDir, ast, parser};
use context::{Next, bind_if_not_bound};
use extract::extract_module;
use standard::{parse_library, parse_standard};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// Which place on a [`Library`]'s search path supplied a module
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModuleOrigin {
    /// A file `Name.tla` of its own, the root module's included
    File(PathBuf),
    /// The root module's file, which holds the module after the root one
    RootFile(PathBuf),
    /// One of the library's in-memory modules
    Library,
    /// A standard module built into this crate
    Standard,
}

impl ModuleOrigin {
    /// The file the text was read from, none for a module that is in memory
    pub fn path(&self) -> Option<&Path> {
        match self {
            Self::File(path) | Self::RootFile(path) => Some(path),
            Self::Library | Self::Standard => None,
        }
    }
}

/// One parsed file of a spec
#[derive(Clone, Debug)]
pub struct SourceFile {
    /// The outermost module's name, which is also the file's stem
    pub name: Rc<str>,
    /// The outermost module, shared with other checks when it is a standard module
    pub module: Rc<ast::Module>,
    /// Which place on the search path supplied its text
    pub origin: ModuleOrigin,
    /// Whether `origin` is [`ModuleOrigin::Standard`]
    pub standard: bool,
    /// The file of `origin`, if it has one ([`ModuleOrigin::path`])
    pub path: Option<PathBuf>,
    /// The text it was parsed from
    pub text: Rc<str>,
    /// Its place in the order SANY parsed the files in, the root file's 0
    pub parsed: usize,
}

/// The module TLC loads with every spec, as though the root module extended it last
const TLC_TRACE: &str = "_TLCTrace";

/// Parses the snapshot's root module and every file it depends on, returning them in the order
/// SANY analyzes them (dependencies first, the root last), or the error that stopped loading
///
/// This ports SANY's `SpecObj.loadSpec`: every module of every file gets a context of the
/// module names it can see, and the loop loads the next EXTENDS name no context resolves,
/// anywhere in the spec, before any INSTANCE name, binding the inner modules of each
/// extended file into the contexts of the modules that extend it
pub(crate) fn load(
    snapshot: &Snapshot,
    library: &Library,
) -> Result<Vec<SourceFile>, Vec<Diagnostic>> {
    load_with(snapshot, library, None)
}

/// `load` as TLC loads a spec, with `_TLCTrace` and the modules it extends when
/// `generate_spec_te` is true
pub(crate) fn load_for_tlc(
    snapshot: &Snapshot,
    library: &Library,
    generate_spec_te: bool,
) -> Result<Vec<SourceFile>, Vec<Diagnostic>> {
    load_with(snapshot, library, generate_spec_te.then_some(TLC_TRACE))
}

/// `load`, with the root module extending the library's root extensions and then `extra`
/// after the modules it lists
fn load_with(
    snapshot: &Snapshot,
    library: &Library,
    extra: Option<&str>,
) -> Result<Vec<SourceFile>, Vec<Diagnostic>> {
    Spec::open(snapshot, library)?.load(&root_name(snapshot), extra)
}

/// Probes the file of every module the spec reaches, passing over one that is missing, does
/// not parse or is in no file
pub(crate) fn probe_imports(snapshot: &Snapshot, library: &Library) {
    let Ok(mut spec) = Spec::open(snapshot, library) else {
        return;
    };
    let root = Found::File {
        path: snapshot.root().to_path_buf(),
        file: spec.root.clone(),
    };
    if spec.parse_unit(&root_name(snapshot), root).is_err() {
        return;
    }
    let mut tried = HashSet::new();
    for name in library.beside_root() {
        tried.insert(Rc::from(name.as_str()));
        let _ = spec.find_unit(name, 0);
    }
    let mut next = 0;
    while let Some(module) = spec.mods.get(next) {
        let names = module.extends.iter().chain(&module.instances);
        for name in names.cloned().collect::<Vec<_>>() {
            if tried.insert(name.clone()) {
                let _ = spec.find_unit(&name, next);
            }
        }
        next += 1;
    }
}

/// The root module's name, its file's stem
fn root_name(snapshot: &Snapshot) -> String {
    let stem = snapshot.root().file_stem();
    stem.map(|stem| stem.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// A module's text and where it came from
enum Found {
    /// A file, whose parse the snapshot keeps
    File { path: PathBuf, file: Rc<FileText> },
    /// A standard module built into this crate
    Standard(&'static str),
    /// One of the library's in-memory modules
    Library(Rc<str>),
    /// A module copied out of the root file, whose path this is
    Extracted { text: Rc<str>, path: PathBuf },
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
struct Spec<'a> {
    snapshot: &'a Snapshot,
    library: &'a Library,
    /// The directories of the library's search path
    dirs: Vec<PathBuf>,
    root: Rc<FileText>,
    units: Vec<ParseUnit>,
    by_name: HashMap<Rc<str>, usize>,
    mods: Vec<ModPtr>,
    /// Units already passed through `validate_pcal_unit`
    validated_units: HashSet<usize>,
    /// Non-aborting parse-phase errors from `SpecObj.validateParseUnit`, checked after `loadSpec`
    validation_errors: Vec<Diagnostic>,
}

impl<'a> Spec<'a> {
    /// A spec of which only the root file is read yet, or why it cannot be
    fn open(snapshot: &'a Snapshot, library: &'a Library) -> Result<Self, Vec<Diagnostic>> {
        let path = snapshot.root();
        let unread = |message| {
            vec![
                Diagnostic::new(Phase::Load, root_name(snapshot), None, message)
                    .in_file(Some(path.to_path_buf())),
            ]
        };
        let root = match snapshot.probe(path) {
            Probe::File(file) => file,
            Probe::Unreadable(err) if matches!(*err, ReadError::NotRereadable(_)) => {
                return Err(unread(err.to_string()));
            }
            Probe::Absent | Probe::Unreadable(_) => {
                return Err(unread(format!("cannot read {}", path.display())));
            }
        };
        let root_dir = path.parent().unwrap_or_else(|| std::path::Path::new(""));
        Ok(Spec {
            snapshot,
            library,
            dirs: library
                .path()
                .iter()
                .map(|dir| match dir {
                    SearchDir::RootDir => root_dir.to_path_buf(),
                    SearchDir::Dir(d) => d.clone(),
                })
                .collect(),
            root,
            units: Vec::new(),
            by_name: HashMap::new(),
            mods: Vec::new(),
            validated_units: HashSet::new(),
            validation_errors: Vec::new(),
        })
    }

    fn load(
        &mut self,
        root: &str,
        extra: Option<&str>,
    ) -> Result<Vec<SourceFile>, Vec<Diagnostic>> {
        let found = Found::File {
            path: self.snapshot.root().to_path_buf(),
            file: self.root.clone(),
        };
        let root_unit = self.parse_unit(root, found).map_err(|e| vec![e])?;
        self.validate_pcal_unit(root_unit);
        let root_mod = self.units[root_unit].root;
        // a module loaded beside the root is a dependency, so it loads first and a cycle
        // through it is refused, the root module itself named so included, as TLC refuses
        // them, while the root module does not extend it
        for name in self.library.beside_root() {
            if !self.mods[root_mod].extends.iter().any(|e| **e == **name) {
                self.mods[root_mod].extends.push(Rc::from(name.as_str()));
            }
        }
        // the root module named again extends itself, which the circularity test refuses as SANY
        // does
        if let Some(extra) = extra
            && !self.mods[root_mod].extends.iter().any(|e| **e == *extra)
        {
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
        // SANY exhausts extensions across the whole graph before each INSTANCE.
        while let Some((name, extender, next)) = [Next::Extension, Next::Instantiation]
            .into_iter()
            .find_map(|next| self.unresolved(root_mod, next, &mut HashSet::new()))
        {
            let unit = match self.by_name.get(&name) {
                Some(&unit) => unit,
                None => self.find_unit(&name, extender).map_err(|e| vec![e])?,
            };
            let referrer = self.mods[extender].unit;
            match next {
                Next::Extension => {
                    self.validate_pcal_unit(unit);
                    self.units[referrer].extendees.push(unit);
                }
                Next::Instantiation => self.units[referrer].instancees.push(unit),
            }
            self.non_circularity(unit).map_err(|e| vec![e])?;
            let unit_root = self.units[unit].root;
            let unit_name = self.units[unit].file.name.clone();
            bind_if_not_bound(&mut self.mods[extender].context, &unit_name, unit_root);
            if let Next::Extension = next {
                for module in self.modules_extending(extender) {
                    self.bind_extended_inner_modules(module, unit_root);
                }
            }
        }
        if !self.validation_errors.is_empty() {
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

    /// `findOrCreateParsedUnit` for a name no context resolves: the file `Name.tla` in the
    /// root module's directory or a library directory, a library module, a standard module,
    /// or failing those the module copied out of the root file
    fn find_unit(&mut self, name: &str, importer: ModId) -> Result<usize, Diagnostic> {
        // SANY takes the first path that exists, so one it then cannot read (a directory, say)
        // is a missing module rather than a reason to try the standard modules
        let mut local = None;
        for dir in &self.dirs {
            let candidate = dir.join(format!("{name}.tla"));
            match self.snapshot.probe(&candidate) {
                Probe::Absent => {}
                probe @ (Probe::Unreadable(_) | Probe::File(_)) => {
                    local = Some((candidate, probe));
                    break;
                }
            }
        }
        let mut refused = None;
        let found = match local {
            Some((path, Probe::File(file))) => Some(Found::File { path, file }),
            Some((_, Probe::Unreadable(err))) => {
                if matches!(*err, ReadError::NotRereadable(_)) {
                    refused = Some(err);
                }
                None
            }
            Some((_, Probe::Absent)) | None => self
                .library
                .modules()
                .find(|(module, _)| *module == name)
                .map(|(_, src)| Found::Library(Rc::from(src)))
                .or_else(|| standard_source(name).map(Found::Standard))
                .or_else(|| {
                    extract_module(&self.root.text, name).map(|src| Found::Extracted {
                        text: Rc::from(src),
                        path: self.snapshot.root().to_path_buf(),
                    })
                }),
        };
        let Some(found) = found else {
            let importer = &self.mods[importer];
            let mut message = format!(
                "cannot find source file for module {name} imported in module {}",
                importer.name
            );
            if let Some(err) = refused {
                message = format!(
                    "cannot load module {name} imported in module {}: {err}",
                    importer.name
                );
            }
            return Err(
                Diagnostic::new(Phase::Load, importer.name.to_string(), None, message)
                    .in_file(self.units[importer.unit].file.path.clone()),
            );
        };
        self.parse_unit(name, found)
    }

    /// Parses a file and builds its modules' pointers and contexts
    fn parse_unit(&mut self, name: &str, found: Found) -> Result<usize, Diagnostic> {
        let name: Rc<str> = Rc::from(name);
        let parse = |text: &str| parser::parse_tree(text).map(|parsed| Rc::new(parsed.module));
        let (parsed, text, origin) = match found {
            Found::File { path, file } => {
                (file.parse(), file.text.clone(), ModuleOrigin::File(path))
            }
            Found::Standard(src) => (
                parse_standard(&name, src),
                Rc::from(src),
                ModuleOrigin::Standard,
            ),
            Found::Library(text) => (parse_library(&text), text, ModuleOrigin::Library),
            Found::Extracted { text, path } => (parse(&text), text, ModuleOrigin::RootFile(path)),
        };
        let path = origin.path().map(Path::to_path_buf);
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
                standard: origin == ModuleOrigin::Standard,
                origin,
                path,
                text,
                parsed: unit,
            },
            root,
            extendees: Vec::new(),
            instancees: Vec::new(),
        });
        self.add_module(unit, &module, None);
        Ok(unit)
    }
}
