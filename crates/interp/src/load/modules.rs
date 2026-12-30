//! Reading spec and cfg files, running SANY checks, lowering modules, and expanding top-level
//! `INSTANCE` statements (the sole owner of host filesystem reads under `load/`)

use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use warpspec_sema::binding::{Binding, DeclSource};
use warpspec_sema::cfg::cfg_names;
use warpspec_sema::hir::{BuiltinId, JavaNative};
use warpspec_sema::scopes::{Scopes, local_names, parameterized_with, sany_levels, unkept_modules};
use warpspec_sema::shadow::{
    JAVA_STANDARD, Loaded, PROOF_OR_REALS as PROOF, STANDARD, is_java_bundled,
    modified_java_bundled_in, source_only_copy,
};
use warpspec_sema::{LoadedModules, PlanError, SpecProcessor, TLC_TRACE_MODULE};
use warpspec_syntax::cfg;
use warpspec_syntax::lower::{self, Ast, Def, Module};
use warpspec_syntax::{
    Checked, Diagnostic, Library, ReadPolicy, SearchDir, Snapshot, same_module_text,
};

use super::apart::{Apart, record_apart};
use super::let_instances::expand_let_instances;
use super::possible::POSSIBLE_MODULE;
use super::{
    ConfigFault, L, LoadMode, Loader, Options, Program, StandardScope, bindings, config, locals,
    unsupported,
};
use crate::bundled;
use crate::check::{SpecError, Stop};
use crate::value::{Budget, Interner};

impl Options {
    fn base_library(&self) -> Library {
        let path = self
            .lib_first
            .iter()
            .cloned()
            .map(SearchDir::Dir)
            .chain([SearchDir::RootDir])
            .chain(self.libs.iter().cloned().map(SearchDir::Dir))
            .collect();
        bundled::all().fold(Library::with_path(path), |lib, (n, src)| {
            lib.with_module(n, src)
        })
    }

    /// The spec's module search path, bundled fallback and command-line postconditions.
    /// Source discovery must resolve the same imports as startup before reusing a model
    pub fn library(&self) -> Library {
        let mut library = self.base_library();
        for check in &self.command_checks {
            if let crate::diag::CommandCheck::Postcondition { module, .. } = check {
                library = library.beside(module);
            }
        }
        library
    }
}

/// Everything startup takes from the file system for one spec and cfg. Each file is read at
/// most once, so all startup derives from the sources describes one text of each, and the
/// snapshot knows every path that text depended on
struct Inputs {
    cfg: cfg::Config,
    cfg_text: String,
    snapshot: Snapshot,
    /// The spec with every module startup loads for it
    checked: Checked,
    /// Where the spec's own imports resolve, `-postCondition` modules beside it
    spec_library: Library,
    /// `spec_library` with the module of the cfg's `_POSSIBLE` predicates, if it has any
    library: Library,
}

impl Inputs {
    fn read(spec: &Path, cfg_path: &Path, opts: &Options, policy: ReadPolicy) -> L<Self> {
        let cfg_name = cfg_path.display().to_string();
        let unreadable = |message| Stop::ConfigFile(cfg::ErrorKind::Unreadable, message);
        let cfg_bytes = policy
            .read(cfg_path)
            .map_err(|e| unreadable(e.to_string()))?;
        let cfg_text = String::from_utf8(cfg_bytes).map_err(|_| {
            unreadable(format!(
                "cannot read {cfg_name}: stream did not contain valid UTF-8"
            ))
        })?;
        let cfg =
            cfg::parse_with_range(&cfg_name, &cfg_text, opts.integers.range()).map_err(|d| {
                match cfg::out_of_range_numeral(&d.diagnostic) {
                    Some(n) => numeral_error(opts.integers, n, crate::NumeralSite::Cfg),
                    None => Stop::ConfigFile(d.kind, d.to_string()),
                }
            })?;
        let spec_library = opts.library();
        // TLC parses the module it builds for the cfg's _POSSIBLE predicates after the spec,
        // extending the root module and `_Possible`, whose operators wrap them
        let library = match cfg.possible.is_empty() {
            true => spec_library.clone(),
            false => spec_library.clone().beside(POSSIBLE_MODULE),
        };
        // load the trace dependency in the same graph, but do not extend it into the root
        let graph = if opts.generate_spec_te {
            library.clone().beside(TLC_TRACE_MODULE)
        } else {
            library.clone()
        };
        let snapshot = Snapshot::new(spec, policy);
        let checked = snapshot.check(&graph);
        Ok(Self {
            cfg,
            cfg_text,
            snapshot,
            checked,
            spec_library,
            library,
        })
    }

    fn rejected(errors: &[Diagnostic]) -> Stop {
        let errors: Vec<String> = errors.iter().map(ToString::to_string).collect();
        Stop::Spec(SpecError::Written(errors.join("\n")))
    }

    /// Refuses a local Java class or trace module that TLC would load in place of the operators
    /// the interpreter computes, and gives the paths where a class would have been found
    fn absent_overrides(&self, opts: &Options) -> L<Vec<PathBuf>> {
        let mut search_dirs: Vec<PathBuf> = opts.lib_first.clone();
        if let Some(dir) = self.snapshot.root().parent() {
            search_dirs.push(dir.to_path_buf());
        }
        search_dirs.extend(opts.libs.iter().cloned());
        let absent = warpspec_sema::check_user_module_overrides(
            self.checked.sources(),
            &search_dirs,
        )
        .map_err(|(module, class_path)| {
            unsupported(format!(
                "local Java module override {} overrides module {module}, which the interpreter does not execute",
                class_path.display()
            ))
        })?;
        if opts.generate_spec_te
            && let Some(path) = warpspec_sema::shadowed_tlc_trace(self.checked.sources())
        {
            return Err(unsupported(format!(
                "local copy {} shadows built-in {TLC_TRACE_MODULE}, which TLC loads implicitly at startup; remove it, keep it unmodified, or pass -noGenerateSpecTE",
                path.display()
            )));
        }
        Ok(absent)
    }

    /// The modules TLC processes the cfg against, those it loads to write a trace included
    fn load_order(&self, library: &Library, opts: &Options) -> L<Vec<String>> {
        self.snapshot
            .tlc_loaded_modules(library, opts.generate_spec_te)
            .map_err(|errors| Self::rejected(&errors))
    }

    /// The modules of the spec, and those only a `-postCondition` loads, which the spec cannot
    /// name
    fn loaded_modules(&self, opts: &Options) -> L<(Vec<String>, HashSet<String>)> {
        let loaded = self.load_order(&self.spec_library, opts)?;
        if self.spec_library.beside_root().is_empty() {
            return Ok((loaded, HashSet::new()));
        }
        let of_spec = self.load_order(&opts.base_library(), opts)?;
        let option_only = loaded
            .iter()
            .filter(|m| !of_spec.contains(m) && !STANDARD.contains(&m.as_str()))
            .cloned()
            .collect();
        Ok((loaded, option_only))
    }

    /// The spec's names in the order TLC interns them
    fn interned_names(&self, opts: &Options) -> L<Vec<String>> {
        let of = |library| {
            self.snapshot
                .tlc_interned_names(library, opts.generate_spec_te)
                .map_err(|errors| Self::rejected(&errors))
        };
        // TLC parses and interns the spec's tokens and string literals before
        // `SpecProcessor.processConfigPossible` loads `_Possible`, so `_Possible`'s names must
        // come after the spec's own interned strings
        let mut names = of(&self.spec_library)?;
        if !self.cfg.possible.is_empty() {
            names.extend(of(&self.library)?);
        }
        Ok(names)
    }

    /// What startup has depended on so far, with `absent_overrides` where it looked for classes
    fn source_deps(&self, absent_overrides: Vec<PathBuf>) -> super::SourceDeps {
        let (mut root_bytes, mut files) = (Vec::new(), Vec::new());
        for (path, bytes) in self.snapshot.files() {
            if path == self.snapshot.root() {
                root_bytes = bytes;
            } else {
                files.push((path, bytes));
            }
        }
        let mut absent_paths = self.snapshot.absent();
        absent_paths.extend(absent_overrides);
        absent_paths.sort();
        absent_paths.dedup();
        super::SourceDeps {
            root_bytes,
            cfg_bytes: self.cfg_text.as_bytes().to_vec(),
            files,
            absent_paths,
        }
    }
}

impl super::SourceDeps {
    /// What startup of `spec` under `cfg` with `opts` would depend on, reading only the files
    /// `policy` allows. It resolves modules as startup itself does, so two equal answers mean
    /// two startups that load the same text
    pub fn read(spec: &Path, cfg: &Path, opts: &Options, policy: ReadPolicy) -> L<Self> {
        let inputs = Inputs::read(spec, cfg, opts, policy)?;
        if !inputs.checked.accepted() {
            return Err(Inputs::rejected(inputs.checked.errors()));
        }
        let absent_overrides = inputs.absent_overrides(opts)?;
        inputs.loaded_modules(opts)?;
        inputs.interned_names(opts)?;
        Ok(inputs.source_deps(absent_overrides))
    }

    /// The recorded files as a snapshot of `spec`, which reads nothing
    pub fn snapshot(&self, spec: &Path) -> Snapshot {
        let files = self.files.iter().map(|(p, b)| (p.as_path(), b.as_slice()));
        Snapshot::recorded(
            spec,
            files.chain(std::iter::once((spec, self.root_bytes.as_slice()))),
        )
    }
}

/// The parsed syntax trees of the modules `checked` loaded beyond the standard ones, and of
/// the modules nested in them, by name
fn parsed_modules(checked: &Checked) -> HashMap<String, Rc<warpspec_syntax::ast::Module>> {
    fn add(
        m: &Rc<warpspec_syntax::ast::Module>,
        out: &mut HashMap<String, Rc<warpspec_syntax::ast::Module>>,
    ) {
        out.insert(m.name.name.to_string(), m.clone());
        for u in &m.units {
            if let warpspec_syntax::ast::Unit::Module(inner) = u {
                add(&Rc::new((**inner).clone()), out);
            }
        }
    }
    let mut out = HashMap::new();
    for f in checked.sources().iter().filter(|f| !f.standard) {
        add(&f.module, &mut out);
    }
    out
}

/// Loads the spec `spec` under the cfg `cfg_path` for `mode`
pub(crate) fn load(spec: &Path, cfg_path: &Path, opts: &Options, mode: LoadMode) -> L<Program> {
    let inputs = Inputs::read(spec, cfg_path, opts, ReadPolicy::Any)?;
    let (cfg, checked) = (&inputs.cfg, &inputs.checked);
    let option_modules = inputs.spec_library.beside_root();
    if !checked.accepted() {
        return Err(Inputs::rejected(checked.errors()));
    }
    // standard and proof modules follow the same shared rule as `warpspec-gen` (`Loaded::of`):
    // unmodified copies (per `same_module_text`) are built-in, local proof modules holding only
    // theorems and non-shadowing definitions (`Loaded::Theorems`, e.g. an older `TLAPS.tla`)
    // are accepted, and any other local copy of a standard/proof module is refused
    let is_native_op = |op: &str| {
        op == "Range"
            || BuiltinId::named(op).is_some()
            || JavaNative::has_op_name(op)
            || warpspec_sema::resolve::is_java_override_name(op)
    };
    for f in checked.sources() {
        if let Loaded::Ignored(why) = Loaded::of(f, is_native_op) {
            return Err(unsupported(format!(
                "the local copy of the standard module {}: {why}",
                f.name
            )));
        }
    }
    // TLC binds the Java of Bags and Java-backed CommunityModules by module and operator name,
    // whatever a local copy or its transitive dependencies define, so modified copies of those
    // modules (or of any non-standard module they extend/instantiate) are refused unless the
    // local copy defines none of the operators TLC computes in Java (`source_only_copy`); pure
    // TLA+ bundled modules (such as `Relation`) not depended on by any loaded Java-backed module
    // are lowered from their actual local source, matching TLC
    if let Some((owner, dep)) =
        modified_java_bundled_in(checked.sources(), bundled::source, JavaNative::overrides)
    {
        let msg = if owner == dep {
            format!(
                "the local copy of the module {owner}, which differs from the built-in one whose operators TLC computes in Java"
            )
        } else {
            format!(
                "the local copy of the module {dep}, which {owner} depends on and differs from the built-in one whose operators TLC computes in Java"
            )
        };
        return Err(unsupported(msg));
    }
    if let Some(index) = opts.jvm.custom_override_index() {
        return Err(unsupported(format!(
            "custom Java module override property -D{}={index:?} changes the default override index, which the interpreter does not execute",
            warpspec_sema::OVERRIDES_PROPERTY,
        )));
    }
    let absent_overrides = inputs.absent_overrides(opts)?;
    // a selector `I!Def!lab` is defined in the module that defines Def, so each module defines
    // the selections every loaded module writes
    let mut selections = lower::Selections::default();
    for file in checked.sources() {
        if !STANDARD.contains(&&*file.name)
            && let Ok(s) = lower::Selections::of(&file.module)
        {
            selections.extend(s);
        }
    }
    let mut sources: HashMap<String, Result<Module, String>> = HashMap::new();
    let mut standard_mods: HashMap<String, (Module, bool)> = HashMap::new();
    for file in checked.sources() {
        if STANDARD.contains(&&*file.name) {
            if let Ok(m) = lower::lower(&file.module) {
                let java = JAVA_STANDARD.contains(&&*file.name);
                standard_mods.insert(file.name.to_string(), (m, java));
            }
            continue;
        }
        let lowered = lower::lower_selecting(&file.module, &selections);
        // TLC reads every numeral of the modules it loads before it computes a state
        let numeral = match &lowered {
            Err(e) => lower::too_big_numeral(e).map(str::to_string),
            Ok(_) if opts.integers == crate::IntegerPolicy::Math => None,
            Ok(m) => numeral_past_i32(m).map(|n| n.to_string()),
        };
        if let Some(n) = numeral {
            return Err(numeral_error(opts.integers, &n, crate::NumeralSite::Spec));
        }
        let mut lowered = lowered.map_err(|e| e.to_string());
        if let Ok(m) = &mut lowered {
            warpspec_sema::overrides::lower_callbacks(m);
        }
        if let Ok(m) = &lowered {
            let mut inner: Vec<&Module> = m.inner.iter().collect();
            while let Some(x) = inner.pop() {
                inner.extend(&x.inner);
                if STANDARD.contains(&x.name.as_str()) || sources.contains_key(&x.name) {
                    return Err(unsupported(format!(
                        "a nested module is named {}, as another loaded module is",
                        x.name
                    )));
                }
                sources.insert(x.name.clone(), Ok(x.clone()));
            }
        }
        sources.entry(file.name.to_string()).or_insert(lowered);
    }

    let mut out = Vec::new();
    let scopes = Scopes::new(&sources, &standard_mods, checked.root());
    // TLC checks the cfg against the spec once, in its own order, before anything reads it
    let lowered = warpspec_sema::cfg::from_config(cfg.clone()).map_err(|e| match e {
        warpspec_sema::CfgError::Config(m) => config(ConfigFault::General, m),
        warpspec_sema::CfgError::TooBig(n) => {
            numeral_error(opts.integers, &n, crate::NumeralSite::Cfg)
        }
        warpspec_sema::CfgError::Unsupported(m) => unsupported(m),
        e @ warpspec_sema::CfgError::TableRowAfterValue { .. } => unsupported(e.to_string()),
    })?;
    let plan_error = |e: PlanError| match e {
        PlanError::Config(m) => config(ConfigFault::General, m),
        PlanError::Refusal(m) => unsupported(m.to_string()),
    };
    let (loaded, option_only) = inputs.loaded_modules(opts)?;
    let clashes = locals::Clashes::of(&sources, checked.root(), &option_only);
    let resolved = checked
        .spec()
        .ok_or_else(|| Stop::Spec("the spec SANY accepted has no resolved graph".into()))?;
    let sany = LoadedModules::of(&resolved, &loaded).map_err(plan_error)?;
    let plan =
        SpecProcessor::plan(sany, &lowered.base, &lowered.scoped_values).map_err(plan_error)?;
    let parsed = parsed_modules(checked);
    let bindings = bindings::Bindings::new(&scopes, &plan, &option_only);
    let mut scope = LoadScope {
        bindings: &bindings,
        let_overrides: scopes.let_overrides(
            plan.declarations()
                .iter()
                .filter(|(_, d)| {
                    d.source() == DeclSource::Replacement
                        || matches!(d.binding(), Binding::Table(_))
                })
                .map(|(_, d)| bindings::lowered(d.name())),
        ),
        sources: &sources,
        standard: &standard_mods,
        clashes: &clashes,
        scoping: Scoping {
            option_only: option_only.clone(),
            ..Scoping::default()
        },
        apart: Apart::new(),
        substitutions: HashSet::new(),
    };
    if !cfg.possible.is_empty() {
        load_module(&mut scope, POSSIBLE_MODULE, &mut out)?;
    }
    for m in option_modules {
        load_module(&mut scope, m, &mut out)?;
    }
    load_module(&mut scope, checked.root(), &mut out)?;
    if let Some(m) = out
        .iter()
        .find(|m| option_only.contains(&m.name) && !m.variables.is_empty())
    {
        return Err(unsupported(format!(
            "the module {}, which only -postCondition loads and which declares variables",
            m.name
        )));
    }
    // one namespace holds a constant of each name, and only the spec's has a cfg value
    let (apart, of_spec): (Vec<&Module>, Vec<&Module>) =
        out.iter().partition(|m| option_only.contains(&m.name));
    for m in apart {
        let shared = m.constants.iter().find(|&c| {
            of_spec.iter().any(|s| {
                s.constants.contains(c)
                    || s.variables.contains(c)
                    || s.defs.iter().any(|d| d.name == *c)
            })
        });
        if let Some(c) = shared {
            return Err(unsupported(format!(
                "the constant {c} of module {}, which only -postCondition loads, beside the spec's own {c}",
                m.name
            )));
        }
    }
    scope.let_overrides.install(&mut out, checked.root());
    let scoping = scope.scoping;
    let apart = scope.apart;
    let substitutions = scope.substitutions;
    let locals = local_names(&sources, checked.root());

    let interner = Interner::with_order(
        cfg_names(cfg)
            .into_iter()
            .chain(inputs.interned_names(opts)?),
    );
    let fresh = unkept_modules(&sources);
    let standard = StandardScope {
        library: checked
            .sources()
            .iter()
            .filter(|f| {
                let name = &*f.name;
                !STANDARD.contains(&name)
                    && !PROOF.contains(&name)
                    && (name == POSSIBLE_MODULE
                        || bundled::source(name).is_some_and(|src| {
                            // TLC binds its Java methods to a rewritten copy that defines them
                            same_module_text(src, &f.text)
                                || is_java_bundled(name) && !source_only_copy(f, bundled::source)
                        }))
            })
            .map(|f| f.name.to_string())
            .collect(),
    };
    let mut loader = Loader::new(
        &out,
        &bindings,
        scoping,
        &locals,
        standard,
        interner,
        opts.integers,
    )?;
    let mut limit = Budget::outside_eval(opts.integers);
    limit.max_set_size = opts.max_set_size;
    loader.cfg_faults.oversized = super::CfgFaults::oversized(cfg, limit);
    loader.bind_scopes(&apart);
    loader.proof = checked.sources().iter().any(|f| PROOF.contains(&&*f.name));
    loader.sany_levels = sany_levels(checked);
    loader.substitutions = substitutions;
    loader.parsed = parsed;
    let mut program = loader.finish(cfg, opts, mode, &fresh, &bindings)?;
    program.modules = checked
        .sources()
        .iter()
        .filter_map(|f| f.path.clone())
        .collect();
    program.source_deps = inputs.source_deps(absent_overrides);
    Ok(program)
}

fn numeral_error(policy: crate::IntegerPolicy, numeral: &str, site: crate::NumeralSite) -> Stop {
    match policy {
        crate::IntegerPolicy::Math => unsupported(format!(
            "the numeral {numeral} exceeds the signed 64-bit range"
        )),
        crate::IntegerPolicy::Tlc32
            if site == crate::NumeralSite::Cfg && numeral.starts_with('-') =>
        {
            unsupported(format!(
                "negative configuration integer {numeral} exceeds the signed 32-bit range"
            ))
        }
        crate::IntegerPolicy::Tlc32 => Stop::NumberTooBig {
            site,
            numeral: numeral.to_owned(),
        },
    }
}

/// The first numeral of `m`, or of a module nested in it, outside TLC's 32-bit integers
fn numeral_past_i32(m: &Module) -> Option<i64> {
    fn walk(a: &Ast) -> Option<i64> {
        match a {
            Ast::Num(n) if i32::try_from(*n).is_err() => Some(*n),
            _ => lower::children(a).into_iter().find_map(walk),
        }
    }
    m.defs
        .iter()
        .map(|d| &d.body)
        .chain(m.assumes.iter().map(|a| &a.expr))
        .chain(
            m.instances
                .iter()
                .flat_map(|i| i.subs.iter().map(|(_, e)| e)),
        )
        .find_map(walk)
        .or_else(|| m.inner.iter().find_map(numeral_past_i32))
}

/// What [`load_module`] reads across the modules it loads
pub(super) struct LoadScope<'s> {
    pub(super) bindings: &'s bindings::Bindings<'s>,
    pub(super) let_overrides: warpspec_sema::let_instance::LetOverrides,
    pub(super) sources: &'s HashMap<String, Result<Module, String>>,
    pub(super) standard: &'s HashMap<String, (Module, bool)>,
    pub(super) clashes: &'s locals::Clashes<'s>,
    /// What it records as it loads them
    pub(super) scoping: Scoping,
    /// The variables each copy's ENABLED primes apart
    pub(super) apart: Apart,
    /// Definitions an expansion makes for an instance's substitutions (`I!__sub_x`, and their
    /// copies in an enclosing instance)
    pub(super) substitutions: HashSet<String>,
}

/// Which names of the loaded modules do not mean what they say in the one namespace
#[derive(Default)]
pub(super) struct Scoping {
    /// The instances that do not expand, whose uses are refused where they are evaluated
    pub(super) skipped: HashSet<String>,
    /// Each definition a module other than the root sees alone renamed apart, by its new
    /// name: that module and the definition's name there
    pub(super) renamed: HashMap<String, (String, String)>,
    /// The definitions of the modules around each nested module that were renamed apart, by the
    /// nested module's name: each name it reads one by, and the new one
    pub(super) nested: HashMap<String, Vec<(String, String)>>,
    /// The modules only a `-postCondition` loads, which the spec cannot name
    pub(super) option_only: HashSet<String>,
}

/// Loads module `name` and those it extends into `out`, expanding its instances; one that
/// does not expand is named in `scope.scoping.skipped`, so its uses are refused where they are
/// evaluated, the variables each copy's ENABLED primes apart are recorded in `scope.apart`,
/// and substitution definitions are named in `scope.substitutions`
pub(super) fn load_module(scope: &mut LoadScope<'_>, name: &str, out: &mut Vec<Module>) -> L<()> {
    let sources = scope.sources;
    if out.iter().any(|m| m.name == name) || STANDARD.contains(&name) {
        return Ok(());
    }
    let mut m = match sources.get(name) {
        Some(Ok(m)) => m.clone(),
        Some(Err(e)) => return Err(unsupported(format!("module {name}: {e}"))),
        None => return Err(unsupported(format!("module {name} not found"))),
    };
    // `THEOREM T == e` is the definition `T!:`; TLA+ also lets `T` name e
    let theorems: Vec<Arc<Def>> = m
        .defs
        .iter()
        .filter_map(|d| {
            let n = d.name.strip_suffix(lower::THEOREM_STATEMENT)?;
            (!m.defs.iter().any(|x| x.name == n)).then(|| {
                Arc::new(Def {
                    name: n.to_string(),
                    params: vec![],
                    op_arity: vec![],
                    body: d.body.clone(),
                    in_recursive: d.in_recursive,
                    instance: d.instance,
                    origin: d.origin.clone(),
                })
            })
        })
        .collect();
    m.defs.extend(theorems);
    for e in m.extends.clone() {
        load_module(scope, &e, out)?;
    }
    let mut copied: Vec<locals::Copies> = Vec::new();
    // the names a bare LOCAL INSTANCE copied in, which `m` alone sees
    let mut imported: Vec<String> = Vec::new();
    for (instance_index, mut inst) in m.instances.clone().into_iter().enumerate() {
        let key = if inst.name.is_empty() {
            inst.module.clone()
        } else {
            inst.name.clone()
        };
        let mut group = Vec::new();
        if load_module(scope, &inst.module, &mut group).is_err() {
            scope.scoping.skipped.insert(key);
            continue;
        }
        scope.bindings.implicit(&mut inst, &group);
        // a parameterized instance's definitions take its parameters first, and so does the
        // substitution of a variable one of them stands for
        let expanded = scope
            .let_overrides
            .check_context(&inst, &group)
            .and_then(|_| {
                if inst.params.is_empty() {
                    return lower::expand(&inst, &group);
                }
                inst = lower::pinst::variable_params(&inst, &group)?;
                lower::pinst::expand(&inst, &group)
            });
        match expanded {
            Ok(x) => {
                record_apart(&inst, &group, &m, out, &x.defs, &mut scope.apart);
                // the expansion renames the group's definitions with the instance's prefix,
                // a substitution's among them
                let prefix = if inst.name.is_empty() {
                    String::new()
                } else {
                    format!("{}!", inst.name)
                };
                let copies: Vec<String> = group
                    .iter()
                    .flat_map(|g| &g.defs)
                    .filter(|d| scope.substitutions.contains(&d.name))
                    .map(|d| format!("{prefix}{}", d.name))
                    .collect();
                scope.substitutions.extend(copies);
                scope
                    .substitutions
                    .extend(x.defs[..inst.subs.len()].iter().map(|d| d.name.clone()));
                let start = m.defs.len();
                let subs = inst.subs.len();
                copied.push(locals::Copies {
                    defs: start + subs..start + x.defs.len(),
                    external: lower::free_external_names(&group),
                });
                // Record SANY's declaration-wrapping metadata for INSTANCE copies, matching
                // `gen/src/frontend.rs` so unscoped cfg overrides bind to the exact same
                // declarations as TLC
                let substitutes = group
                    .iter()
                    .any(|g| !g.constants.is_empty() || !g.variables.is_empty());
                let mut wrapped: HashMap<String, Vec<String>> = x.wrapped_by.into_iter().collect();
                if prefix.is_empty() {
                    let copied_in: HashMap<String, String> = x.copied_by.into_iter().collect();
                    let origins_in: HashMap<&str, &str> = x
                        .origins
                        .iter()
                        .map(|(n, (om, _))| (n.as_str(), om.as_str()))
                        .collect();
                    for d in x.defs.iter().skip(subs) {
                        let owner = wrapped
                            .get(&d.name)
                            .and_then(|v| v.last())
                            .map(String::as_str)
                            .or_else(|| origins_in.get(d.name.as_str()).copied())
                            .unwrap_or(&inst.module);
                        let wraps = substitutes
                            && parameterized_with(
                                |name| match (scope.sources.get(name), scope.standard.get(name)) {
                                    (Some(Ok(m)), _) | (_, Some((m, _))) => Some(m),
                                    _ => None,
                                },
                                owner,
                            );
                        // expansion also carries private helpers for the copied bodies;
                        // only exports become local declarations of the importing module
                        let local = inst.local
                            && scope
                                .bindings
                                .plan
                                .symbol(&inst.module, &d.name)
                                .is_some_and(|s| s.is_exported());
                        if local {
                            imported.push(d.name.clone());
                        }
                        if wraps || local {
                            m.copied_by.insert(d.name.clone(), m.name.clone());
                        } else if let Some(by) = copied_in.get(&d.name) {
                            m.copied_by.insert(d.name.clone(), by.clone());
                        }
                        if wraps {
                            wrapped
                                .entry(d.name.clone())
                                .or_default()
                                .push(m.name.clone());
                        }
                    }
                } else {
                    m.copied_by.extend(x.copied_by);
                    m.named_copies
                        .extend(x.defs.iter().skip(subs).map(|d| d.name.clone()));
                }
                m.wrapped_by.extend(wrapped);
                m.internal_refs.extend(x.internal_refs);
                m.record_instance_order(instance_index, &group, &x.defs, &prefix);
                m.defs.extend(x.defs);
                m.origins.extend(x.origins);
            }
            Err(_) => {
                scope.scoping.skipped.insert(key);
            }
        }
    }
    // lowering the module alone resolved the operator symbols it binds itself; those the
    // modules it extends or instantiates bind are resolved here
    let visible: HashSet<String> = out
        .iter()
        .chain(std::iter::once(&m))
        .flat_map(|x| {
            x.defs
                .iter()
                .map(|d| d.name.clone())
                .chain(x.constants.iter().cloned())
        })
        .collect();
    // make cfg-bound infix and prefix calls ordinary Apply sites before expansion,
    // so each occurrence owns a name and keeps its source scope through copies
    let user = |n: &str| visible.contains(n) || scope.bindings.affects(n);
    m.defs = m
        .defs
        .iter()
        .enumerate()
        .map(|(k, d)| {
            if copied.iter().any(|c| c.defs.contains(&k)) {
                d.clone()
            } else {
                Arc::new(lower::resolve_def_symbols(d, &user))
            }
        })
        .collect();
    for a in &mut m.assumes {
        a.expr = lower::resolve_symbols(&a.expr, &user);
    }

    locals::rename_local_clashes(
        &mut m,
        &copied,
        &imported,
        scope.clashes,
        scope.bindings.plan,
        &mut scope.scoping,
    )?;
    // Keep `apart` keyed by each definition's renamed name when a local or bare LOCAL INSTANCE
    // definition was renamed apart within `m`.
    let renamed_here: HashMap<&str, &str> = scope
        .scoping
        .renamed
        .iter()
        .filter(|(_, (mod_name, _))| mod_name == &m.name)
        .map(|(new_name, (_, old_name))| (old_name.as_str(), new_name.as_str()))
        .collect();
    if !renamed_here.is_empty() {
        let moved: Vec<_> = scope
            .apart
            .keys()
            .filter(|(mod_name, _)| mod_name == &m.name)
            .cloned()
            .collect();
        for key in moved {
            let set = scope.apart.remove(&key).expect("present");
            let new_key_name = renamed_here
                .get(key.1.as_str())
                .map_or(key.1, |n| (*n).to_string());
            let new_set: BTreeSet<String> = set
                .into_iter()
                .map(|v| renamed_here.get(v.as_str()).map_or(v, |n| (*n).to_string()))
                .collect();
            scope.apart.insert((key.0, new_key_name), new_set);
        }
    }
    expand_let_instances(scope, &mut m);
    out.push(m);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::SourceDeps;
    use super::*;

    #[test]
    fn reading_apart_from_startup_finds_what_startup_depends_on() {
        let dir = std::env::temp_dir().join(format!("warpspec-source-deps-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (spec, cfg) = (dir.join("M.tla"), dir.join("M.cfg"));
        let write = |name: &str, body: &str| {
            let text = format!("---- MODULE {name} ----\n{body}\n====\n");
            std::fs::write(dir.join(format!("{name}.tla")), &text).unwrap();
            text
        };
        let root = write(
            "M",
            "EXTENDS Dep\nVARIABLE x\nInit == x = K\nNext == x' = x\nP == x = K",
        );
        let dep = write("Dep", "K == 0");
        let post = write("Post", "Passed == TRUE");
        for (possible, generate_spec_te, post_condition) in [
            (false, false, false),
            (true, false, false),
            (false, true, false),
            (false, false, true),
            (true, true, true),
        ] {
            let case = format!("{possible} {generate_spec_te} {post_condition}");
            let cfg_text = match possible {
                true => "INIT Init\nNEXT Next\n_POSSIBLE P\n",
                false => "INIT Init\nNEXT Next\n",
            };
            std::fs::write(&cfg, cfg_text).unwrap();
            let mut opts = Options {
                generate_spec_te,
                ..Options::default()
            };
            if post_condition {
                opts.command_checks
                    .push(crate::diag::CommandCheck::Postcondition {
                        module: "Post".into(),
                        operator: "Passed".into(),
                    });
            }
            let program = load(&spec, &cfg, &opts, LoadMode::Bfs).unwrap();
            let deps = &program.source_deps;
            assert_eq!(
                &SourceDeps::read(&spec, &cfg, &opts, ReadPolicy::RereadableOnly).unwrap(),
                deps,
                "{case}"
            );
            assert_eq!(deps.root_bytes, root.as_bytes(), "{case}");
            assert_eq!(deps.cfg_bytes, cfg_text.as_bytes(), "{case}");
            let mut files = vec![(dir.join("Dep.tla"), dep.clone().into_bytes())];
            if post_condition {
                files.push((dir.join("Post.tla"), post.clone().into_bytes()));
            }
            assert_eq!(deps.files, files, "{case}");
            let absent = |name: &str| deps.absent_paths.contains(&dir.join(name));
            assert_eq!(absent("_Possible.tla"), possible, "{case}");
            assert_eq!(absent("_TLCTrace.tla"), generate_spec_te, "{case}");
            assert_eq!(absent("Post.class"), post_condition, "{case}");
            assert!(absent("M.class") && absent("Dep.class"), "{case}");
            // the recorded text loads again with no file read
            let again = deps.snapshot(&spec).check(&opts.library());
            assert!(again.accepted(), "{case}: {:?}", again.errors());
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
