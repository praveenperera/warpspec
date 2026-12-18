//! Frontend pass: SANY module loading, local clash renaming, and `.cfg` override resolution.

use crate::startup::{cfg_cv, tlc_order};
use crate::univ::Staged;
use crate::{Args, NotLowered, Rejected, config_error, hinted, too_big};
use crate::{act, bundled, cfg, meta, shadow, stage, subst, univ};
use color_eyre::eyre::{Result, bail, eyre};
use shadow::Loaded;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use univ::Value;
use warpspec_modules::Standard;
use warpspec_sema::{
    BindingPlan, JAVA_STANDARD, OverrideEntry, OverrideKind, PlanError, STANDARD, SanyTables,
    SpecProcessor,
};
use warpspec_syntax::lower::Intrinsic;
use warpspec_syntax::lower::{Assume, Ast, Def, InternalRef, Module, pinst, rename};
use warpspec_syntax::resolved::Level;
use warpspec_syntax::{Library, SearchDir, check_file};
use warpspec_trace::gen_meta::GenHint;

/// What loading the modules learned about them, beyond their definitions
#[derive(Default)]
pub(crate) struct Uses {
    meta: Rc<meta::MetaSink>,
    /// The root definitions whose body a module-scoped `<-` binds to another definition, by
    /// that definition's name: TLC keeps the replacement's value on it alone
    pub(crate) scoped_replaced: HashMap<String, String>,
    let_overrides: warpspec_sema::let_instance::LetOverrides,
    /// the definition `I!__sub_x` of each variable x an INSTANCE substitutes
    pub(crate) abstract_vars: HashSet<String>,
    /// (module, definition) -> the substituted variables an `ENABLED` stated in that
    /// definition, which INSTANCE produced, primes as variables of their own: those of each
    /// instance that encloses the statement (`Cx::fresh`)
    pub(crate) fresh: HashMap<(String, String), BTreeSet<String>>,
    /// (module, definition) for each definition an INSTANCE with substitutions copied into
    /// the module, whose body TLC never splits into actions (`Tool.getActions` on a
    /// `SubstInNode`)
    pub(crate) substituted_copies: HashSet<(String, String)>,
    /// the modules whose source is the built-in text, wherever it was read from
    pub(crate) builtin_text: HashSet<String>,
    /// Outermost modules eligible for Java overrides, including local copies
    pub(crate) java_modules: HashSet<String>,
    /// per module read from a copy that is not the built-in text, the operators TLC
    /// replaces with Java that the copy may define otherwise (`bundled::java_differs`)
    pub(crate) java_differs: HashMap<String, Vec<&'static str>>,
    /// (module, x) for each `INSTANCE .. WITH x <- x` a module writes, where x must mean
    /// that module's own x
    pub(crate) identity: Vec<(String, String)>,
    /// the LOCAL scoping of each loaded module, instantiated ones included
    pub(crate) locals: HashMap<String, Locals>,
    /// the names each loaded module sees: its own definitions and constants, and those the
    /// modules it extends do not hide
    pub(crate) visible: HashMap<String, HashSet<String>>,
    /// the definitions a module other than the root keeps LOCAL and the root does not see,
    /// which the cfg cannot name
    pub(crate) cfg_hidden: HashSet<String>,
    /// every constant and variable a loaded module declares, instantiated ones included
    pub(crate) declared: HashSet<String>,
    /// the definitions of the `STANDARD` modules the spec loads, which are evaluated natively
    /// rather than lowered, so a cfg substitution for one still names a definition
    pub(crate) standard_defs: HashSet<String>,
    /// (module, definition) -> how many leading parameters a definition brought by
    /// parameterized instances takes from them, `P(a, b)!X` two
    pub(crate) instance_params: HashMap<(String, String), usize>,
}

/// A module's LOCAL scoping, which the generator's one namespace would read as global
#[derive(Clone, Default)]
pub(crate) struct Locals {
    /// its own definitions declared LOCAL, which only it sees
    pub(crate) own: HashSet<String>,
    /// the definitions its LOCAL INSTANCEs brought in, which it sees and the modules that
    /// extend it do not
    instanced: HashSet<String>,
    /// each instance's expansion into the module's definitions
    groups: Vec<Group>,
    /// Indices into the flattened definitions in lexical binding order, including
    /// nested instances. Only a LET expansion needs this order
    let_order: Vec<usize>,
}

/// The definitions one INSTANCE expansion appended to a module's definitions
#[derive(Clone)]
struct Group {
    /// their indices in `Module::defs`, after the WITH substitutions' `__sub_` definitions
    range: std::ops::Range<usize>,
    /// those the instantiating module cannot see, because the instantiated modules hide them
    hidden: HashSet<String>,
    /// the module and name each of them was written as, in order; `Module::origins` keeps one
    /// per name, which two LOCAL definitions of one name from different modules share
    origins: Vec<(String, String)>,
}

impl Locals {
    /// Every name the module hides from a module that extends or instantiates it
    fn hidden(&self) -> impl Iterator<Item = &String> {
        self.own
            .iter()
            .chain(&self.instanced)
            .chain(self.groups.iter().flat_map(|g| &g.hidden))
    }

    /// The module and name each definition of `m` was written as, in order
    fn origins(&self, m: &Module) -> Vec<(String, String)> {
        m.defs
            .iter()
            .enumerate()
            .map(|(j, d)| {
                self.groups
                    .iter()
                    .find(|g| g.range.contains(&j))
                    .and_then(|g| g.origins.get(j - g.range.start).cloned())
                    .unwrap_or_else(|| (m.name.clone(), d.name.clone()))
            })
            .collect()
    }
}

/// The spec's modules, each lowered, by name: the root module, every module it extends or
/// instantiates, directly or not, and the modules nested in them; a module that failed to
/// lower holds the error
pub(crate) struct Sources {
    pub(crate) modules: HashMap<String, std::result::Result<Module, String>>,
    /// The names TLC interns for the spec, in the order it interns them (see
    /// `warpspec_syntax::tlc_interned_names` and `stage::TlcOrder`)
    pub(crate) names: Vec<String>,
    /// The level SANY gave each definition in the root module's scope
    pub(crate) levels: HashMap<String, Level>,
    /// SANY's parameters of the body of each definition without parameters in the root
    /// module's scope, which `-view` prints a VIEW by
    pub(crate) all_params: HashMap<String, Vec<String>>,
    /// The `STANDARD` modules the spec loads, lowered for their names and parameters only, with
    /// whether TLC implements them in Java (`JAVA_STANDARD`)
    pub(crate) standard: HashMap<String, (Module, bool)>,
    /// The parsed syntax trees of the loaded non-standard modules (and nested inner modules),
    /// kept so tableau diagnostics can report SANY's exact source spans on demand
    pub(crate) parsed: HashMap<String, Rc<warpspec_syntax::ast::Module>>,
    /// SANY's module table, in its order, which the cfg is bound against
    pub(crate) sany: SanyTables,
}

/// Inserts `m` and any nested `Unit::Module`s into `out` by module name
fn collect_parsed(
    m: &warpspec_syntax::ast::Module,
    out: &mut HashMap<String, Rc<warpspec_syntax::ast::Module>>,
) {
    out.insert(m.name.name.to_string(), Rc::new(m.clone()));
    for u in &m.units {
        if let warpspec_syntax::ast::Unit::Module(inner) = u {
            collect_parsed(inner, out);
        }
    }
}

/// An operator of a module named on TLC's command line as `-postCondition Mod!Op`, which the
/// root module extends
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PostconditionOp {
    pub module: String,
    pub op: String,
}

impl PostconditionOp {
    /// Reads `Mod!Op`, which the CLI checked as TLC does
    pub(crate) fn parse(s: &str) -> std::result::Result<Self, String> {
        match s.split_once('!') {
            Some((module, op)) if !module.is_empty() && !op.is_empty() && !op.contains('!') => {
                Ok(Self {
                    module: module.to_string(),
                    op: op.to_string(),
                })
            }
            _ => Err(format!("expected MOD!OP, found {s}")),
        }
    }
}

/// One external `-postCondition MOD!OP` module (outside the spec's own module graph) and its
/// transitive `EXTENDS` dependencies, kept in its own lexical scope
pub(crate) struct OptionScope {
    pub module: String,
    pub modules: Vec<Module>,
    pub uses: Uses,
    /// Modules in `modules` that are also part of the spec's own module graph
    pub shared_modules: HashSet<String>,
    /// Instances in this option scope that failed to load or expand
    skipped: Vec<String>,
    /// Whether any definition in `modules` uses `\cdot`
    pub cdot: bool,
}

/// Whether `modules` contains module `m` directly or through an expanded INSTANCE's origins
pub(crate) fn has_module(modules: &[Module], m: &str) -> bool {
    modules
        .iter()
        .any(|md| md.name == m || md.origins.values().any(|(om, _)| om == m))
}

/// Loads each external `-postCondition Mod!Op` module (not in the spec's module graph) into
/// its own isolated `OptionScope`, as TLC loads it beside the root module without checking
/// its ASSUMEs or leaking its names into the spec
fn load_option_scopes(
    args: &Args,
    sources: &Sources,
    spec_modules: &[Module],
    spec_uses: &Uses,
) -> Result<Vec<OptionScope>> {
    let spec_names: HashSet<&str> = spec_modules.iter().map(|m| m.name.as_str()).collect();
    let mut scopes: Vec<OptionScope> = Vec::new();
    let mut seen: HashSet<&str> = HashSet::new();
    for module in args
        .postconditions
        .iter()
        .map(|p| p.module.as_str())
        .chain(args.parsed_modules.iter().map(String::as_str))
    {
        if spec_names.contains(module) || STANDARD.contains(&module) || !seen.insert(module) {
            continue;
        }
        let mut opt_modules = Vec::new();
        let mut opt_uses = Uses {
            builtin_text: spec_uses.builtin_text.clone(),
            java_modules: spec_uses.java_modules.clone(),
            java_differs: spec_uses.java_differs.clone(),
            standard_defs: spec_uses.standard_defs.clone(),
            ..Uses::default()
        };
        let mut opt_skipped = Vec::new();
        load(
            sources,
            module,
            &mut opt_modules,
            &mut opt_uses,
            &mut opt_skipped,
        )?;
        for m in &mut opt_modules {
            m.assumes.clear();
        }
        check_identity(&opt_modules, &opt_uses.identity)?;
        let cdot = opt_modules
            .iter()
            .flat_map(|m| &m.defs)
            .any(|d| writes_cdot(&d.body));
        // a module loaded beside the root takes none of the cfg's root-scope values or `<-`,
        // and front() refuses a module-scoped one into it, so a clash left shared is harmless
        rename_local_clashes(&mut opt_modules, &mut opt_uses, module, &HashSet::new());
        let shared_modules = opt_modules
            .iter()
            .filter(|m| spec_names.contains(m.name.as_str()))
            .map(|m| m.name.clone())
            .collect();
        scopes.push(OptionScope {
            module: module.to_string(),
            modules: opt_modules,
            uses: opt_uses,
            shared_modules,
            skipped: opt_skipped,
            cdot,
        });
    }
    Ok(scopes)
}

/// The modules slice in which `-postCondition MOD!OP` lives: the spec's own modules when the
/// spec loads MOD, else MOD's isolated option scope
pub(crate) fn postcondition_scope<'m>(
    spec_modules: &'m [Module],
    option_scopes: &'m [OptionScope],
    module: &str,
) -> Option<&'m [Module]> {
    if spec_modules.iter().any(|m| m.name == module) {
        Some(spec_modules)
    } else {
        option_scopes
            .iter()
            .find(|o| o.module == module)
            .map(|o| o.modules.as_slice())
    }
}

/// Checks each `-postCondition Mod!Op` names an operator Mod defines, which TLC looks up once
/// the check is done and stops on without one; warpspec refuses it before the check
pub(crate) fn check_postcondition_ops(
    spec_modules: &[Module],
    option_scopes: &[OptionScope],
    ops: &[PostconditionOp],
) -> Result<()> {
    for p in ops {
        let found = postcondition_scope(spec_modules, option_scopes, &p.module)
            .and_then(|ms| postcondition_def(ms, &p.module, &p.op));
        if found.is_none() {
            bail!("Could not find operator: {} in module: {}", p.op, p.module);
        }
    }
    Ok(())
}

/// The definition `-postCondition MOD!OP` names and the module that writes it, as TLC looks
/// OP up among MOD's definitions: MOD's own, LOCAL ones included, then those MOD inherits
/// through EXTENDS, which leave out the extended modules' LOCAL ones
pub fn postcondition_def<'m>(
    modules: &'m [Module],
    module: &str,
    op: &str,
) -> Option<(&'m Module, &'m Arc<Def>)> {
    let find = |name: &str| modules.iter().find(|m| m.name == name);
    let root = find(module)?;
    // a LOCAL one that clashes with another module's goes by the name its rename gave it
    let local = local_name(op, module);
    if let Some(d) = (root.defs.iter()).find(|d| d.name == op || d.name == local) {
        return Some((root, d));
    }
    let mut todo: Vec<&str> = root.extends.iter().map(String::as_str).collect();
    let mut seen = HashSet::new();
    while let Some(n) = todo.pop() {
        if !seen.insert(n) {
            continue;
        }
        let Some(m) = find(n) else { continue };
        let local = m.decls.iter().any(|d| {
            matches!(d, warpspec_syntax::lower::Decl::Sym { name, local: true, .. } if name == op)
        });
        if let Some(d) = m.defs.iter().find(|d| d.name == op).filter(|_| !local) {
            return Some((m, d));
        }
        todo.extend(m.extends.iter().map(String::as_str));
    }
    None
}

/// The module search library for `args`: `--lib-first`, the spec's directory, `--lib`, then
/// the built-in modules, with the module of each `-postCondition` and `--parse-module` loaded
/// beside the root module, in its own scope, as TLC loads them
pub(crate) fn spec_library(args: &Args) -> Library {
    let library = warpspec_modules::add_to(
        Library::with_path(
            args.lib_first
                .iter()
                .cloned()
                .map(SearchDir::Dir)
                .chain([SearchDir::RootDir])
                .chain(args.lib.iter().cloned().map(SearchDir::Dir))
                .collect(),
        ),
        Standard::Generator,
    );
    args.postconditions
        .iter()
        .map(|p| &p.module)
        .chain(&args.parsed_modules)
        .fold(library, |l, m| l.beside(m.clone()))
}

/// Parses and checks the spec `args.spec` as SANY does, then lowers each module it loaded,
/// except the `STANDARD` ones the generator evaluates natively. A spec SANY rejects is
/// refused with SANY's messages, and a local copy of a `STANDARD` module that holds what the
/// generator would ignore is refused too (see `shadow`)
fn check_spec(args: &Args, uses: &mut Uses) -> Result<Sources> {
    // the spec's directory, then each --lib directory, then the built-in modules, so a spec
    // or --lib copy wins over a built-in one
    let library = spec_library(args);
    let checked = check_file(&args.spec, &library);
    if !checked.accepted() {
        let errors: Vec<String> = checked.errors().iter().map(ToString::to_string).collect();
        return Err(Rejected::Spec(errors.join("\n")).into());
    }
    let jvm = crate::startup::jvm_properties(args)?;
    if let Some(index) = jvm.custom_override_index() {
        bail!(
            "custom Java module override property -D{}={index:?} changes the default override index, which the generator does not execute",
            warpspec_sema::OVERRIDES_PROPERTY,
        );
    }
    let mut search_dirs: Vec<std::path::PathBuf> = args.lib_first.clone();
    if let Some(dir) = args.spec.parent() {
        search_dirs.push(dir.to_path_buf());
    }
    search_dirs.extend(args.lib.iter().cloned());
    if let Some((module, class_path)) =
        warpspec_sema::user_module_override(checked.sources(), &search_dirs)
    {
        bail!(
            "local Java module override {} overrides module {module}, which the generator does not execute",
            class_path.display()
        );
    }
    let levels = checked.spec().map_or_else(HashMap::new, |spec| {
        spec.root()
            .definitions()
            .filter_map(|d| Some((d.name().to_string(), d.level()?)))
            .collect()
    });
    let all_params = checked.spec().map_or_else(HashMap::new, |spec| {
        spec.root()
            .definitions()
            .filter(|d| d.arity() == 0)
            .map(|d| {
                let ps = d.all_params().into_iter().map(str::to_string).collect();
                (d.name().to_string(), ps)
            })
            .collect()
    });
    let mut sources = Sources {
        modules: HashMap::new(),
        names: warpspec_syntax::tlc_interned_names_with_spec_te(
            &args.spec,
            &library,
            !args.no_generate_spec_te,
        ),
        levels,
        all_params,
        standard: HashMap::new(),
        parsed: HashMap::new(),
        sany: checked
            .spec()
            .map(|s| SanyTables::of(&s))
            .unwrap_or_default(),
    };
    // a selector `I!Def!lab` is defined in the module that defines Def, so each module defines
    // the selections every loaded module writes
    let mut selections = warpspec_syntax::lower::Selections::default();
    for file in checked.sources() {
        if !STANDARD.contains(&&*file.name)
            && let Ok(s) = warpspec_syntax::lower::Selections::of(&file.module)
        {
            selections.extend(s);
        }
    }
    for file in checked.sources() {
        // a module copied out of the root file has the root file's path
        let shown = file.path.as_ref().map_or_else(
            || format!("(built-in) {}.tla", file.name),
            |p| p.display().to_string(),
        );
        match Loaded::of(file) {
            Loaded::Lowered => {}
            Loaded::BuiltIn | Loaded::Theorems => {
                if let Ok(m) = warpspec_syntax::lower::lower(&file.module) {
                    let java = JAVA_STANDARD.contains(&&*file.name);
                    if java {
                        uses.standard_defs
                            .extend(m.defs.iter().map(|d| d.name.clone()));
                    }
                    sources.standard.insert(file.name.to_string(), (m, java));
                }
                continue;
            }
            Loaded::Ignored(why) => bail!("{shown}: {why}"),
        }
        if warpspec_sema::shadow::is_java_bundled(&file.name) {
            uses.java_modules.insert(file.name.to_string());
        }
        if bundled::is_builtin_text(&file.name, &file.text) {
            uses.builtin_text.insert(file.name.to_string());
        }
        collect_parsed(&file.module, &mut sources.parsed);
        let lowered = warpspec_syntax::lower::lower_selecting(&file.module, &selections);
        // TLC reads every numeral of the modules it loads before it computes a state
        if args.tlc_ints {
            let numeral = match &lowered {
                Err(e) => warpspec_syntax::lower::too_big_numeral(e).map(str::to_string),
                Ok(m) => too_big(m).map(|n| n.to_string()),
            };
            if let Some(numeral) = numeral {
                return Err(Rejected::TooBig {
                    numeral,
                    in_cfg: false,
                }
                .into());
            }
        }
        let lowered = lowered.map_err(|e| format!("{shown}: {e}"));
        if let Ok(m) = &lowered {
            // a nested module is found by its name, as SANY resolves it
            let mut inner: Vec<&Module> = m.inner.iter().collect();
            while let Some(x) = inner.pop() {
                inner.extend(&x.inner);
                // SANY resolves the name to the nested module, but the generator evaluates a
                // standard or proof module natively by its name
                if STANDARD.contains(&x.name.as_str()) {
                    bail!(
                        "{shown}: a nested module is named {}, which the generator reads as the standard module",
                        x.name
                    );
                }
                sources.add(&x.name, Ok(x.clone()))?;
            }
        }
        sources.add(&file.name, lowered)?;
    }
    if !args.no_generate_spec_te
        && let Some((module, path)) =
            warpspec_sema::shadowed_tlc_trace(checked.sources(), &search_dirs)
    {
        bail!(
            "local copy {} shadows built-in {module}, which TLC loads implicitly at startup; remove it, keep it unmodified, or pass -noGenerateSpecTE",
            path.display()
        );
    }
    // Check every loaded Java-backed module (local and built-in) against
    // its full resolved transitive import closure so a changed EXTENDS/INSTANCE or modified
    // imported helper cannot silently diverge from TLC's Java override
    let standard: HashSet<&str> = STANDARD.iter().copied().collect();
    for name in &uses.java_modules {
        let differs =
            bundled::java_differs_in(name, &sources.modules, &standard, &uses.builtin_text);
        if !differs.is_empty() {
            uses.java_differs.insert(name.clone(), differs);
        }
    }
    for name in uses.java_differs.keys() {
        uses.builtin_text.remove(name);
    }
    Ok(sources)
}

impl Sources {
    /// Adds module `name`. SANY scopes a nested module to the module enclosing it, but the
    /// generator reads modules by name, so a name two different modules share is refused. The
    /// same module may come twice: SANY copies a module nested in the root file out of it for
    /// a module that cannot see it
    fn add(&mut self, name: &str, m: std::result::Result<Module, String>) -> Result<()> {
        if let Some(prev) = self.modules.get(name) {
            let same = match (prev, &m) {
                (Ok(a), Ok(b)) => format!("{a:?}") == format!("{b:?}"),
                _ => false,
            };
            if !same {
                bail!(
                    "two loaded modules are named {name}, one of them nested in another module; the generator reads modules by name, so rename one"
                );
            }
            return Ok(());
        }
        self.modules.insert(name.to_string(), m);
        Ok(())
    }
}

/// Whether `a` writes action composition, `\\cdot`
fn writes_cdot(a: &Ast) -> bool {
    matches!(a, Ast::Bin(op, ..) if *op == act::CDOT)
        || warpspec_syntax::lower::children(a)
            .into_iter()
            .any(writes_cdot)
}

/// Loads module `name` of `sources` and those it extends into `out`, expanding its
/// instances; an instance that fails to lower or expand is named in `skipped`
fn load(
    sources: &Sources,
    name: &str,
    out: &mut Vec<Module>,
    uses: &mut Uses,
    skipped: &mut Vec<String>,
) -> Result<()> {
    if out.iter().any(|m| m.name == name) || STANDARD.contains(&name) {
        return Ok(());
    }
    let mut m = match sources.modules.get(name) {
        Some(Ok(m)) => m.clone(),
        Some(Err(e)) => return Err(NotLowered(e.clone()).into()),
        None => {
            return Err(hinted(
                GenHint::MissingModule,
                format!("module {name} not found"),
            ));
        }
    };
    if uses.java_modules.contains(name) {
        bundled::lower_overrides(&mut m);
    }
    if let Some(differs) = uses.java_differs.get(name) {
        bundled::refuse_modified_java(&mut m, differs);
    }
    let mut locals = Locals::default();
    for d in &m.decls {
        if let warpspec_syntax::lower::Decl::Sym {
            name,
            local: true,
            var: false,
        } = d
        {
            locals.own.insert(name.clone());
        }
    }
    // `THEOREM T == e` is the definition `T!:`; TLA+ also lets `T` name e, as `ASSUME T` does
    let (statements, theorems): (Vec<usize>, Vec<Arc<Def>>) = m
        .defs
        .iter()
        .enumerate()
        .filter_map(|(i, d)| {
            let name = d
                .name
                .strip_suffix(warpspec_syntax::lower::THEOREM_STATEMENT)?;
            (!m.defs.iter().any(|x| x.name == name)).then(|| {
                let alias = Arc::new(Def {
                    name: name.to_string(),
                    params: vec![],
                    op_arity: vec![],
                    body: d.body.clone(),
                    in_recursive: d.in_recursive,
                    instance: d.instance,
                    origin: d.origin.clone(),
                });
                (i, alias)
            })
        })
        .unzip();
    let written = m.defs.len();
    m.defs.extend(theorems);
    // a LET binding sees only those before it, so the name `T` binds where `THEOREM T` is
    // written, right after its statement, rather than after every definition of the module
    let aliases: HashMap<usize, usize> = statements
        .into_iter()
        .enumerate()
        .map(|(k, i)| (i, written + k))
        .collect();
    let own_order = |range: std::ops::Range<usize>| {
        range.flat_map(|i| std::iter::once(i).chain(aliases.get(&i).copied()))
    };
    let mut next_own = 0;
    for e in m.extends.clone() {
        load(sources, &e, out, uses, skipped)?;
    }
    for (index, inst) in m.instances.clone().into_iter().enumerate() {
        let mut inst = inst;
        let mut group = Vec::new();
        // an INSTANCE the model never uses may fail to lower or expand; skip it then, as SANY
        // has already checked the spec
        if let Err(e) = load(sources, &inst.module, &mut group, uses, skipped) {
            if e.downcast_ref::<NotLowered>().is_none() {
                return Err(e);
            }
            uses.meta
                .note(format!("INSTANCE {} not loaded: {e}", inst.module));
            skipped.push(inst.module.clone());
            continue;
        }
        if !inst.name.is_empty() {
            for g in &mut group {
                bundled::refuse_qualified_natives(g, uses);
            }
        }
        // the modules whose names the INSTANCE sees: this one and those it extends
        let mut scope: Vec<&Module> = vec![&m];
        let mut k = 0;
        while k < scope.len() {
            for e in &scope[k].extends {
                if let Some(x) = out.iter().find(|x| x.name == *e)
                    && !scope.iter().any(|s| s.name == x.name)
                {
                    scope.push(x);
                }
            }
            k += 1;
        }
        // the group keeps one namespace too: a LOCAL definition of a module M extends may share
        // its name with one of M's, and each module reads its own
        let renamed = rename_local_clashes(&mut group, uses, &inst.module, &HashSet::new()).renamed;
        // a parameter that names a variable of M is that variable's substitution
        if !inst.params.is_empty() {
            match pinst::variable_params(&inst, &group) {
                Ok(with_vars) => inst = with_vars,
                Err(e) => {
                    uses.meta
                        .note(format!("INSTANCE {} not expanded: {e}", inst.module));
                    skipped.push(inst.module.clone());
                    continue;
                }
            }
        }
        uses.identity.extend(
            inst.subs
                .iter()
                .filter(|(x, e)| matches!(e, Ast::Ident(y) if y == x))
                .map(|(x, _)| (m.name.clone(), x.clone())),
        );
        let expanded = uses
            .let_overrides
            .check_context(&inst, &group)
            .and_then(|_| match inst.params.is_empty() {
                false => pinst::expand(&inst, &group),
                true => pinst::check_group(&inst, &group)
                    .and_then(|()| warpspec_syntax::lower::expand(&inst, &group)),
            });
        match expanded {
            Ok(mut x) => {
                let group_vars: BTreeSet<&str> = group
                    .iter()
                    .flat_map(|g| &g.variables)
                    .map(String::as_str)
                    .collect();
                let owner = if inst.name.is_empty() {
                    &inst.module
                } else {
                    &inst.name
                };
                // this instance's substituted variables
                let mut direct = BTreeSet::new();
                let mut by_constant = Vec::new();
                for v in &group_vars {
                    let here = || scope.iter();
                    if inst.subs.iter().any(|(x, _)| x == v) {
                        // the name of the substitution's definition
                        direct.insert(format!("{owner}!__sub_{v}"));
                    } else if here()
                        .any(|x| x.defs.iter().any(|d| d.name == *v && d.params.is_empty()))
                    {
                        // implicitly substituted by a definition of the same name here
                        direct.insert(v.to_string());
                    } else if here().any(|x| x.constants.iter().any(|c| c == v)) {
                        // or by a constant, which M's ENABLED still primes as a variable
                        by_constant.push(v.to_string());
                    }
                }
                uses.abstract_vars.extend(direct.iter().cloned());
                direct.extend(by_constant);
                // each definition of a named instance is prefixed, and none of a bare one
                let prefix = if inst.name.is_empty() {
                    String::new()
                } else {
                    format!("{}!", inst.name)
                };
                let own_subs: HashSet<String> = inst
                    .subs
                    .iter()
                    .map(|(x, _)| format!("{owner}!__sub_{x}"))
                    .collect();
                // SANY substitutes each CONSTANT and VARIABLE the instantiated module declares,
                // named in the WITH or not, and wraps each copy's body in the substitution
                let substitutes = group
                    .iter()
                    .any(|g| !g.constants.is_empty() || !g.variables.is_empty());
                for d in &x.defs {
                    let Some(inner) = d.name.strip_prefix(&prefix) else {
                        continue;
                    };
                    if substitutes {
                        uses.substituted_copies
                            .insert((m.name.clone(), d.name.clone()));
                    }
                    // a substituted variable of an instance M makes stays one in each copy
                    if !prefix.is_empty() && uses.abstract_vars.contains(inner) {
                        uses.abstract_vars.insert(d.name.clone());
                    }
                    let origin = group
                        .iter()
                        .find(|g| g.defs.iter().any(|gd| gd.name == inner));
                    let leading = inst.params.len()
                        + origin
                            .and_then(|g| {
                                uses.instance_params
                                    .get(&(g.name.clone(), inner.to_string()))
                            })
                            .copied()
                            .unwrap_or(0);
                    if leading > 0 {
                        uses.instance_params
                            .insert((m.name.clone(), d.name.clone()), leading);
                    }
                    // the WITH expressions are stated here, not in M
                    if own_subs.contains(&d.name) {
                        continue;
                    }
                    let carried = origin
                        .and_then(|g| uses.fresh.get(&(g.name.clone(), inner.to_string())))
                        .into_iter()
                        .flatten()
                        .map(|v| format!("{prefix}{v}"));
                    let set: BTreeSet<String> = direct.iter().cloned().chain(carried).collect();
                    if !set.is_empty() {
                        uses.fresh.insert((m.name.clone(), d.name.clone()), set);
                    }
                }
                // the standard modules' operators, which no expansion copies, are the
                // instance's too
                if !prefix.is_empty() && inst.params.is_empty() {
                    for (module, d) in standard_reached(sources, &inst.module) {
                        let name = format!("{prefix}{}", d.name);
                        if x.defs.iter().all(|e| e.name != name) {
                            x.origins
                                .push((name.clone(), (module.clone(), d.name.clone())));
                            x.defs.push(standard_alias(name, d));
                        }
                    }
                }
                // a LOCAL definition renamed apart above has a name of its own, and what is
                // left under its old name is the definition the instantiating module sees
                let hidden: HashSet<String> = group
                    .iter()
                    .filter_map(|g| Some((&g.name, uses.locals.get(&g.name)?)))
                    .flat_map(|(g, l)| {
                        l.hidden()
                            .filter(|n| !renamed.contains(&(g.clone(), (*n).clone())))
                    })
                    .map(|n| format!("{prefix}{n}"))
                    .collect();
                if inst.local {
                    locals
                        .instanced
                        .extend(x.defs.iter().map(|d| d.name.clone()));
                }
                // the expansion starts with a `__sub_` definition per WITH substitution,
                // whose expression is the instantiating module's and so outside the scope
                let subs = inst.subs.len();
                // module lookup can use the appended copies, but each LET binding
                // captures only its predecessors. Interleave the imports at their
                // source positions, with WITH expressions before the copied bodies
                let at = m.instance_offsets[index];
                locals.let_order.extend(own_order(next_own..at));
                next_own = at;
                let mut start = m.defs.len() + subs;
                locals.let_order.extend(m.defs.len()..start);
                for g in &group {
                    let order = &uses.locals[&g.name].let_order;
                    locals.let_order.extend(order.iter().map(|i| start + i));
                    start += g.defs.len();
                }
                locals.let_order.extend(start..m.defs.len() + x.defs.len());
                // the expansion copies the group's definitions in order, then for a
                // parameterized instance adds the theorems', which the expansion's origins name
                let mut origins: Vec<(String, String)> = group
                    .iter()
                    .flat_map(|g| match uses.locals.get(&g.name) {
                        Some(l) => l.origins(g),
                        None => g
                            .defs
                            .iter()
                            .map(|d| (g.name.clone(), d.name.clone()))
                            .collect(),
                    })
                    .collect();
                for d in &x.defs[(subs + origins.len()).min(x.defs.len())..] {
                    let o = x.origins.iter().rev().find(|(n, _)| *n == d.name);
                    origins.push(
                        o.map_or_else(|| (m.name.clone(), d.name.clone()), |(_, o)| o.clone()),
                    );
                }
                origins.truncate(x.defs.len() - subs);
                locals.groups.push(Group {
                    range: m.defs.len() + subs..m.defs.len() + x.defs.len(),
                    hidden,
                    origins,
                });
                // SANY wraps a copied body in a SubstInNode only where the instance substitutes
                // and the body's owning module has constants or variables; a non-local bare
                // INSTANCE that does not wrap keeps the original declaration, while a LOCAL or
                // wrapping bare INSTANCE creates one of this module's own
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
                        let wraps = substitutes && module_has_params(sources, owner);
                        if wraps || inst.local {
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
                m.record_instance_order(index, &group, &x.defs, &prefix);
                m.defs.extend(x.defs);
                m.origins.extend(x.origins);
            }
            Err(e) => {
                uses.meta
                    .note(format!("INSTANCE {} not expanded: {e}", inst.module));
                skipped.push(inst.module.clone());
            }
        }
    }
    // lowering the module alone resolved the operator symbols it binds itself; those a module
    // it extends or instantiates binds are resolved here, in its own definitions (the WITH
    // substitutions' included) and ASSUMEs, which an expansion has not copied from elsewhere
    let visible = visible_names(&m, &locals, out, uses);
    let user = |n: &str| visible.contains(n);
    let copied = |k: usize| locals.groups.iter().any(|g| g.range.contains(&k));
    m.defs = m
        .defs
        .iter()
        .enumerate()
        .map(|(k, d)| match copied(k) {
            true => d.clone(),
            false => Arc::new(warpspec_syntax::lower::resolve_def_symbols(d, &user)),
        })
        .collect();
    for a in &mut m.assumes {
        a.expr = warpspec_syntax::lower::resolve_symbols(&a.expr, &user);
    }
    expand_let_instances(sources, &mut m, uses, skipped)?;
    // TLA+ lets a LOCAL definition of an instantiated module share a name with a constant or
    // variable here, where the one namespace would read the definition for both, and a WITH
    // substitution for the constant would also take the definition's uses
    if let Some(d) = m
        .defs
        .iter()
        .find(|d| m.constants.contains(&d.name) || m.variables.contains(&d.name))
    {
        bail!(
            "{} is declared by {} and defined by a module it instantiates (a LOCAL definition), which the generator reads as one",
            d.name,
            m.name
        );
    }
    locals.let_order.extend(own_order(next_own..written));
    uses.locals.insert(m.name.clone(), locals);
    uses.visible.insert(m.name.clone(), visible);
    uses.declared
        .extend(m.constants.iter().chain(&m.variables).cloned());
    out.push(m);
    Ok(())
}

/// Orders local bindings so a closure captures the definitions it uses
///
/// Module loading appends nested instances after their users. The interpreter binds
/// the whole group at once, but staged LET closures capture only earlier bindings
fn let_bindings(defs: Vec<Arc<Def>>, refs: &[InternalRef]) -> Vec<Arc<Def>> {
    let mut dependencies = vec![Vec::new(); defs.len()];
    let mut index = HashMap::new();
    for (i, d) in defs.iter().enumerate() {
        index.entry(d.name.as_str()).or_insert(i);
    }
    for r in refs {
        if let (Some(&user), Some(&dep)) = (index.get(r.def.as_str()), index.get(r.names.as_str()))
        {
            dependencies[user].push(dep);
        }
    }
    let mut ordered = Vec::with_capacity(defs.len());
    let mut seen = vec![false; defs.len()];
    let mut stack = Vec::new();
    for i in 0..defs.len() {
        stack.push((i, false));
        while let Some((j, ready)) = stack.pop() {
            if ready {
                ordered.push(defs[j].clone());
            } else if !seen[j] {
                seen[j] = true;
                stack.push((j, true));
                stack.extend(dependencies[j].iter().rev().map(|&k| (k, false)));
            }
        }
    }
    ordered
}

/// Expands every `LET`-scoped [`Ast::LetInstance`] in `m` into a local [`Ast::Let`] in place,
/// after `m`'s own operator symbols have been resolved
fn expand_let_instances(
    sources: &Sources,
    m: &mut Module,
    uses: &mut Uses,
    skipped: &mut Vec<String>,
) -> Result<()> {
    fn has_let_instance(a: &Ast) -> bool {
        matches!(a, Ast::LetInstance(..))
            || warpspec_syntax::lower::children(a)
                .into_iter()
                .any(has_let_instance)
    }
    fn collect_inst_info(
        sources: &Sources,
        a: &Ast,
        uses: &mut Uses,
        skipped: &mut Vec<String>,
        groups: &mut HashMap<String, Vec<Module>>,
        shadows: &mut HashSet<String>,
        inst_declared: &mut HashMap<String, HashSet<String>>,
    ) -> Result<()> {
        if let Ast::LetInstance(inst, body) = a {
            for (_, e) in &inst.subs {
                collect_inst_info(sources, e, uses, skipped, groups, shadows, inst_declared)?;
            }
            if !groups.contains_key(&inst.module) {
                let mut group = Vec::new();
                match load(sources, &inst.module, &mut group, uses, skipped) {
                    Ok(()) => {
                        groups.insert(inst.module.clone(), group);
                    }
                    Err(e) if e.downcast_ref::<NotLowered>().is_some() => {}
                    Err(e) => return Err(e),
                }
            }
            if let Some(group) = groups.get(&inst.module) {
                shadows.extend(warpspec_syntax::lower::free_external_names(group));
                inst_declared
                    .entry(inst.module.clone())
                    .or_insert_with(|| warpspec_syntax::lower::declared_params(group));
            }
            return collect_inst_info(sources, body, uses, skipped, groups, shadows, inst_declared);
        }
        for c in warpspec_syntax::lower::children(a) {
            collect_inst_info(sources, c, uses, skipped, groups, shadows, inst_declared)?;
        }
        Ok(())
    }
    fn walk(
        sources: &Sources,
        m_name: &str,
        a: &Ast,
        uses: &mut Uses,
        skipped: &mut Vec<String>,
    ) -> Result<Ast> {
        match a {
            Ast::LetInstance(inst, body) => {
                let mut subs = Vec::with_capacity(inst.subs.len());
                for (x, e) in &inst.subs {
                    subs.push((x.clone(), walk(sources, m_name, e, uses, skipped)?));
                }
                let mut inst = warpspec_syntax::lower::Instance {
                    subs,
                    ..(**inst).clone()
                };
                let body = walk(sources, m_name, body, uses, skipped)?;
                let mut group = Vec::new();
                if let Err(e) = load(sources, &inst.module, &mut group, uses, skipped) {
                    if e.downcast_ref::<NotLowered>().is_none() {
                        return Err(e);
                    }
                    uses.meta
                        .note(format!("INSTANCE {} not loaded: {e}", inst.module));
                    skipped.push(inst.module.clone());
                    return Ok(Ast::Let(Vec::new(), Box::new(body)));
                }
                // local LET definitions from a LET INSTANCE shadow top-level native operators in
                // staging, and 0-arity Java overrides in LET INSTANCE can diverge between TLC's
                // expression and action evaluators, so refuse both rather than staging mismatched
                // bodies or host Java overrides
                for g in &mut group {
                    bundled::refuse_qualified_natives(g, uses);
                    bundled::lower_let_overrides(g, uses);
                }
                let _ = rename_local_clashes(&mut group, uses, &inst.module, &HashSet::new());
                // keep the flattened indices through clash resolution, then bind
                // only this local copy in declaration order
                for g in &mut group {
                    let order = &uses.locals[&g.name].let_order;
                    g.defs = order.iter().map(|&i| g.defs[i].clone()).collect();
                }
                match uses.let_overrides.expand(&mut inst, &group, &body) {
                    Ok(x) => {
                        for (x_name, e) in &inst.subs {
                            if matches!(e, Ast::Ident(y) if y == x_name) {
                                uses.identity.push((m_name.to_string(), x_name.clone()));
                            }
                        }
                        Ok(Ast::Let(
                            let_bindings(x.defs, &x.internal_refs),
                            Box::new(body),
                        ))
                    }
                    Err(e) => {
                        uses.meta
                            .note(format!("INSTANCE {} not expanded: {e}", inst.module));
                        skipped.push(inst.module.clone());
                        Ok(Ast::Let(Vec::new(), Box::new(body)))
                    }
                }
            }
            _ => {
                let mut err: Option<color_eyre::Report> = None;
                let out = warpspec_syntax::lower::map_children(a, &mut |c| {
                    if err.is_some() {
                        return c.clone();
                    }
                    match walk(sources, m_name, c, uses, skipped) {
                        Ok(v) => v,
                        Err(e) => {
                            err = Some(e);
                            c.clone()
                        }
                    }
                });
                match err {
                    Some(e) => Err(e),
                    None => Ok(out),
                }
            }
        }
    }
    if !m.defs.iter().any(|d| has_let_instance(&d.body))
        && !m.assumes.iter().any(|a| has_let_instance(&a.expr))
    {
        return Ok(());
    }
    let m_name = m.name.clone();
    let mut groups: HashMap<String, Vec<Module>> = HashMap::new();
    let mut defs = Vec::with_capacity(m.defs.len());
    for d in &m.defs {
        if !has_let_instance(&d.body) {
            defs.push(d.clone());
            continue;
        }
        let mut shadows = HashSet::new();
        let mut inst_declared = HashMap::new();
        collect_inst_info(
            sources,
            &d.body,
            uses,
            skipped,
            &mut groups,
            &mut shadows,
            &mut inst_declared,
        )?;
        let renamed =
            warpspec_syntax::lower::alpha_rename_let_instance_shadows(d, &shadows, &inst_declared);
        defs.push(Arc::new(Def {
            name: renamed.name,
            params: renamed.params,
            op_arity: renamed.op_arity,
            in_recursive: renamed.in_recursive,
            body: walk(sources, &m_name, &renamed.body, uses, skipped)?,
            instance: renamed.instance,
            origin: renamed.origin,
        }));
    }
    m.defs = defs;
    for a in &mut m.assumes {
        if has_let_instance(&a.expr) {
            let mut shadows = HashSet::new();
            let mut inst_declared = HashMap::new();
            collect_inst_info(
                sources,
                &a.expr,
                uses,
                skipped,
                &mut groups,
                &mut shadows,
                &mut inst_declared,
            )?;
            let renamed = warpspec_syntax::lower::alpha_rename_let_instance_shadows_ast(
                &a.expr,
                &shadows,
                &inst_declared,
            );
            a.expr = walk(sources, &m_name, &renamed, uses, skipped)?;
        }
    }
    Ok(())
}

/// The names `m`'s own definitions can read: its definitions and constants, LOCAL or not, those
/// its INSTANCEs bring in that the instantiated modules do not hide, and those of the modules
/// it extends, loaded into `out`, that they do not hide. A `STANDARD` module's are not among
/// them: the evaluator computes those itself
fn visible_names(m: &Module, locals: &Locals, out: &[Module], uses: &Uses) -> HashSet<String> {
    let hidden: HashSet<&String> = locals.groups.iter().flat_map(|g| &g.hidden).collect();
    let mut names: HashSet<String> = m
        .defs
        .iter()
        .map(|d| &d.name)
        .filter(|n| !hidden.contains(n))
        .chain(&m.constants)
        .cloned()
        .collect();
    let mut todo: Vec<&str> = m.extends.iter().map(String::as_str).collect();
    let mut seen = HashSet::new();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        let Some(x) = out.iter().find(|x| x.name == e) else {
            continue;
        };
        let hides: HashSet<&String> = uses
            .locals
            .get(e)
            .map(|l| l.hidden().collect())
            .unwrap_or_default();
        names.extend(
            x.defs
                .iter()
                .map(|d| &d.name)
                .chain(&x.constants)
                .filter(|n| !hides.contains(n))
                .cloned(),
        );
        todo.extend(x.extends.iter().map(String::as_str));
    }
    names
}

/// Whether `module` or any module it transitively EXTENDS declares a constant or variable,
/// matching when SANY wraps definitions owned by `module` in a `SubstInNode` on a substituting
/// bare INSTANCE
fn module_has_params(sources: &Sources, module: &str) -> bool {
    let mut todo = vec![module.to_string()];
    let mut seen = HashSet::new();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        let m = match (sources.modules.get(&n), sources.standard.get(&n)) {
            (Some(Ok(m)), _) | (_, Some((m, _))) => m,
            _ => continue,
        };
        if !m.constants.is_empty() || !m.variables.is_empty() {
            return true;
        }
        todo.extend(m.extends.iter().cloned());
    }
    false
}

/// The non-LOCAL definitions of the `STANDARD` modules an instance of `module` brings in,
/// each with its module's name: those of `module` itself when it is one, and of the standard
/// modules it and the modules it extends reach through EXTENDS and bare INSTANCEs that are not
/// LOCAL. The generator evaluates them natively, so no expansion copies them
fn standard_reached<'s>(sources: &'s Sources, module: &str) -> Vec<(&'s String, &'s Def)> {
    let mut todo = vec![module.to_string()];
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        let m = match (sources.standard.get_key_value(&n), sources.modules.get(&n)) {
            (Some((name, (m, true))), _) => {
                let local: HashSet<&str> = m
                    .decls
                    .iter()
                    .filter_map(|d| match d {
                        warpspec_syntax::lower::Decl::Sym {
                            name, local: true, ..
                        } => Some(name.as_str()),
                        _ => None,
                    })
                    .collect();
                out.extend(
                    m.defs
                        .iter()
                        .filter(|d| !local.contains(d.name.as_str()))
                        .map(|d| (name, &**d)),
                );
                m
            }
            (None, Some(Ok(m))) => m,
            _ => continue,
        };
        todo.extend(m.extends.iter().cloned());
        todo.extend(
            m.instances
                .iter()
                .filter(|i| i.name.is_empty() && !i.local)
                .map(|i| i.module.clone()),
        );
    }
    out
}

/// The definition `name` (`I!Op`) a named instance gives the natively evaluated standard
/// operator `d`: the evaluator's own operator applied to its parameters, `-.` and an infix
/// operator by their symbols, which name only the evaluator's operators, and any other by its
/// name under `stage::STANDARD`, which no definition, operator parameter or cfg substitution of
/// the name replaces, as TLC's `I!Op` is the standard module's whatever the spec defines
fn standard_alias(name: String, d: &Def) -> Arc<Def> {
    let params: Vec<String> = (1..=d.params.len()).map(|i| format!("${i}")).collect();
    let mut args: Vec<Ast> = params.iter().cloned().map(Ast::Ident).collect();
    let symbol = warpspec_syntax::lower::spelling(&d.name).filter(|_| {
        !d.name
            .starts_with(|c: char| c.is_alphanumeric() || c == '_')
    });
    let native = format!("{}{}", stage::STANDARD, d.name);
    let body = match (symbol, args.len()) {
        (_, 0) => Ast::Ident(native),
        (Some("-."), 1) => Ast::Neg(Box::new(args.remove(0))),
        (Some(op), 2) => {
            let r = args.remove(1);
            Ast::Bin(op, Box::new(args.remove(0)), Box::new(r))
        }
        _ => Ast::Apply(native, args),
    };
    Arc::new(Def {
        name,
        params,
        op_arity: d.op_arity.clone(),
        body,
        in_recursive: d.in_recursive,
        instance: d.instance,
        origin: d.origin.clone(),
    })
}

/// The name `rename_local_clashes` gives the LOCAL definition `x` that `owner` hides
fn local_name(x: &str, owner: &str) -> String {
    format!("{x}__local_{owner}")
}

/// What `rename_local_clashes` did
struct LocalRenames {
    /// The origins (module, name) of the definitions that still share a name with another in
    /// one module, which a scoped override cannot single out
    shared: HashSet<(String, String)>,
    /// Each (module, name) of a definition it renamed
    renamed: HashSet<(String, String)>,
}

/// Where a LOCAL definition is seen, which its rename covers
#[derive(Clone)]
enum Scope {
    /// the definitions an INSTANCE expansion appended, when the instantiating module cannot
    /// see it
    Expansion(std::ops::Range<usize>),
    /// the whole module and its ASSUMEs, when only the modules extending it cannot
    Module,
}

/// Renames each LOCAL definition that has the same name as a different definition elsewhere,
/// with every use in its scope, which is all that can see it; the generator keeps one namespace,
/// where the two would otherwise read as one. The scope of a definition an instance hides
/// from the instantiating module (LOCAL where it was written, or brought in by a LOCAL
/// INSTANCE there) is that instance's expansion; the scope of one a module hides from those
/// that extend it (its own LOCAL definitions and those its LOCAL INSTANCEs bring in) is that
/// whole module. The root module's own names stay, since the cfg names them. It runs before
/// the cfg's scoped overrides, which find a renamed definition by its origin. A rename is
/// skipped when its scope defines the name twice, when any loaded module declares a constant
/// or variable of that name (an INSTANCE substitution may already have taken its uses), when
/// a binder in the scope takes the name, when the generator computes the operator as TLC's
/// Java does, or when INSTANCE's ENABLED bookkeeping names it in a way the rename cannot
/// follow; check_one_definition then refuses the clash. An operator symbol the spec binds is
/// applied by name, so its calls are renamed as any other's, and an operator of a standard
/// module the spec loads, which the generator computes natively under its name, counts as
/// another definition of it. Across a whole module, the definitions an INSTANCE expansion
/// copied keep any other module's x: only an expansion that defines x reads the module's.
/// `root` is the spec's root module, or the instantiated module when `modules` is an
/// INSTANCE's group, and `replaced` the names the cfg replaces in the root module's scope
fn rename_local_clashes(
    modules: &mut [Module],
    uses: &mut Uses,
    root: &str,
    replaced: &HashSet<&str>,
) -> LocalRenames {
    let Uses {
        locals,
        declared,
        fresh,
        substituted_copies,
        abstract_vars,
        instance_params,
        standard_defs,
        java_modules,
        ..
    } = uses;
    // every distinct definition of each name, so copies of one module's definition are no clash
    let mut bodies: HashMap<String, HashSet<String>> = HashMap::new();
    for m in modules.iter() {
        for d in &m.defs {
            bodies
                .entry(d.name.clone())
                .or_default()
                .insert(format!("{:?}|{:?}|{:?}", d.params, d.op_arity, d.body));
        }
    }
    // names the ENABLED bookkeeping holds as substitutes, which a rename would leave stale
    let substitutes: HashSet<&String> = fresh
        .values()
        .flatten()
        .chain(abstract_vars.iter())
        .collect();
    // a module nested in the LOCAL definition's module reads it by its name, which the rename
    // would leave reading another module's definition
    let nested_reads = |owner: &str, x: &str| {
        let mut inner: Vec<&Module> = modules
            .iter()
            .filter(|m| m.name == owner)
            .flat_map(|m| &m.inner)
            .collect();
        while let Some(n) = inner.pop() {
            if n.defs.iter().any(|d| pinst::mentions(&d.body, x))
                || n.assumes.iter().any(|a| pinst::mentions(&a.expr, x))
            {
                return true;
            }
            inner.extend(&n.inner);
        }
        false
    };
    // (module, scope, the LOCAL definition, its new name)
    let mut todo: Vec<(usize, Scope, usize, String)> = Vec::new();
    let origins: Vec<Vec<(String, String)>> = modules
        .iter()
        .map(|m| match locals.get(&m.name) {
            Some(l) => l.origins(m),
            None => m
                .defs
                .iter()
                .map(|d| (m.name.clone(), d.name.clone()))
                .collect(),
        })
        .collect();
    for (i, m) in modules.iter().enumerate() {
        let Some(l) = locals.get(&m.name) else {
            continue;
        };
        for (j, d) in m.defs.iter().enumerate() {
            let x = &d.name;
            // a standard module's operator, which the evaluator computes natively under its
            // name, is a definition of the name too
            // and a name the cfg replaces in the root module's scope, which leaves this LOCAL
            // definition as written however alike the two are
            let clashes =
                bodies[x].len() > 1 || standard_defs.contains(x) || replaced.contains(x.as_str());
            if !clashes || declared.contains(x) || substitutes.contains(x) {
                continue;
            }
            let group = l.groups.iter().find(|g| g.range.contains(&j));
            let (om, on) = origins[i][j].clone();
            let (scope, owner) = match group {
                Some(g) if g.hidden.contains(x) => (Scope::Expansion(g.range.clone()), om.clone()),
                _ if m.name != root
                    && (group.is_none() && l.own.contains(x) || l.instanced.contains(x)) =>
                {
                    (Scope::Module, m.name.clone())
                }
                _ => continue,
            };
            let range = match &scope {
                Scope::Expansion(r) => r.clone(),
                Scope::Module => 0..m.defs.len(),
            };
            let twice =
                |r: std::ops::Range<usize>| m.defs[r].iter().filter(|e| e.name == *x).count() > 1;
            // a natively computed operator is bound by its module and name, which renaming loses;
            // ENABLED's scope is keyed by the module and name, which must stay one definition's
            if java_modules.contains(&om) && bundled::has_native(&om, &on)
                || nested_reads(&owner, x)
                || twice(range)
                || fresh.contains_key(&(m.name.clone(), x.clone())) && twice(0..m.defs.len())
            {
                continue;
            }
            let y = local_name(x, &owner);
            // y may already be this very definition, renamed in the copy an INSTANCE's group
            // loaded of the module
            let free = bodies.get(&y).is_none_or(|b| {
                rename(&d.body, x, &y).is_ok_and(|body| {
                    b.len() == 1
                        && b.contains(&format!("{:?}|{:?}|{:?}", d.params, d.op_arity, body))
                })
            });
            if free && !declared.contains(&y) {
                todo.push((i, scope, j, y));
            }
        }
    }
    let mut renamed_names = HashSet::new();
    for (i, scope, j, y) in todo {
        let m = &mut modules[i];
        let x = m.defs[j].name.clone();
        let range = match &scope {
            Scope::Expansion(r) => r.clone(),
            Scope::Module => 0..m.defs.len(),
        };
        // across the module, a definition an expansion copied reads x as the module does only
        // where x is the expansion's own definition, which a LOCAL INSTANCE brought; any other
        // x there is another module's, such as a standard module's operator. No implicit
        // substitution names x: a declared name is never renamed
        let groups = locals.get(&m.name).map_or(&[][..], |l| &l.groups[..]);
        let reads = |k: usize| match scope {
            Scope::Expansion(_) => true,
            Scope::Module => groups
                .iter()
                .find(|g| g.range.contains(&k))
                .is_none_or(|g| g.range.contains(&j)),
        };
        let renamed: std::result::Result<Vec<Arc<Def>>, String> = m.defs[range.clone()]
            .iter()
            .zip(range.clone())
            .map(|(d, k)| {
                if !reads(k) {
                    return Ok(d.clone());
                }
                if d.params.iter().any(|p| *p == x || *p == y) {
                    return Err(format!("{} binds {x}", d.name));
                }
                Ok(Arc::new(Def {
                    name: if d.name == x {
                        y.clone()
                    } else {
                        d.name.clone()
                    },
                    params: d.params.clone(),
                    op_arity: d.op_arity.clone(),
                    body: rename(&d.body, &x, &y)?,
                    in_recursive: d.in_recursive,
                    instance: d.instance,
                    origin: d.origin.clone(),
                }))
            })
            .collect();
        let assumes: std::result::Result<Vec<Assume>, String> = match scope {
            Scope::Module => m
                .assumes
                .iter()
                .map(|a| {
                    Ok(Assume {
                        name: a.name.clone(),
                        expr: rename(&a.expr, &x, &y)?,
                        is_axiom: a.is_axiom,
                        range: a.range,
                    })
                })
                .collect(),
            Scope::Expansion(_) => Ok(m.assumes.clone()),
        };
        // a binder of the name leaves the clash for check_one_definition to refuse
        let (Ok(renamed), Ok(assumes)) = (renamed, assumes) else {
            continue;
        };
        // a copy's record of what it reads follows the rename; one for another definition of
        // the same name is kept too, which only adds a name the redirect finds unread
        let touched: HashSet<&str> = m.defs[range.clone()]
            .iter()
            .zip(range.clone())
            .filter(|(_, k)| reads(*k))
            .map(|(d, _)| d.name.as_str())
            .collect();
        let follow: Vec<InternalRef> = m
            .internal_refs
            .iter()
            .filter(|r| touched.contains(r.def.as_str()) && (r.def == x || r.names == x))
            .map(|r| {
                let mut r = r.clone();
                for n in [&mut r.def, &mut r.names] {
                    if *n == x {
                        n.clone_from(&y);
                    }
                }
                r
            })
            .collect();
        m.internal_refs.extend(follow);
        m.defs.splice(range, renamed);
        m.assumes = assumes;
        renamed_names.insert((m.name.clone(), x.clone()));
        // each definition of either name keeps its own origin, so a scoped override finds it;
        // the module's own definitions have none
        let by = m.copied_by.remove(&x).or_else(|| m.copied_by.remove(&y));
        let wrapped = m.wrapped_by.remove(&x).or_else(|| m.wrapped_by.remove(&y));
        // the definition renamed y is the named copy x was
        if m.named_copies.remove(&x) {
            m.named_copies.insert(y.clone());
        }
        for n in [&x, &y] {
            m.origins.remove(n);
            let own = (m.name.clone(), n.clone());
            if let Some(o) = m
                .defs
                .iter()
                .zip(&origins[i])
                .find(|(d, o)| d.name == *n && **o != own)
            {
                m.origins.insert(n.clone(), o.1.clone());
                if let Some(by) = &by {
                    m.copied_by.insert(n.clone(), by.clone());
                }
                if let Some(w) = &wrapped {
                    m.wrapped_by.insert(n.clone(), w.clone());
                }
            }
        }
        // the bookkeeping follows the definition; a module-wide rename leaves no x in this
        // module to misread the old key, which another copy of the module, loaded for an
        // INSTANCE's group or for the spec, still reads
        let key = (m.name.clone(), x.clone());
        let keep = matches!(scope, Scope::Module);
        if let Some(n) = instance_params.get(&key).copied() {
            if !keep {
                instance_params.remove(&key);
            }
            instance_params.insert((m.name.clone(), y.clone()), n);
        }
        if substituted_copies.contains(&key) {
            if !keep {
                substituted_copies.remove(&key);
            }
            substituted_copies.insert((m.name.clone(), y.clone()));
        }
        if let Some(set) = fresh.get(&key).cloned() {
            if !keep {
                fresh.remove(&key);
            }
            fresh.insert((m.name.clone(), y), set);
        }
    }
    // the origins two definitions of one name in one module have, which a scoped override
    // naming either would apply to both
    let mut shared = HashSet::new();
    for (m, os) in modules.iter().zip(&origins) {
        let mut by_name: HashMap<&str, HashSet<&(String, String)>> = HashMap::new();
        for (d, o) in m.defs.iter().zip(os) {
            by_name.entry(&d.name).or_default().insert(o);
        }
        shared.extend(
            by_name
                .into_values()
                .filter(|os| os.len() > 1)
                .flatten()
                .cloned(),
        );
    }
    LocalRenames {
        shared,
        renamed: renamed_names,
    }
}

/// Refuses a name two loaded definitions define differently, in two modules or in one module
/// and an instance it expands. TLA+ allows that only when one definition is `LOCAL`, and then
/// each scope's uses mean its own definition, where the generator's one namespace would read
/// the last one for all of them; rename_local_clashes has renamed those it can apart
fn check_one_definition(modules: &[Module]) -> Result<()> {
    let mut seen: HashMap<&str, (&str, &Def)> = HashMap::new();
    for m in modules {
        for d in &m.defs {
            match seen.get(d.name.as_str()) {
                Some((other, e))
                    if e.params != d.params
                        || e.op_arity != d.op_arity
                        || format!("{:?}", e.body) != format!("{:?}", d.body) =>
                {
                    if *other == m.name {
                        bail!(
                            "{} is defined twice in {other}, by the module and an INSTANCE (a LOCAL definition), which the generator reads as one",
                            d.name
                        );
                    }
                    bail!(
                        "{} is defined in both {other} and {} (a LOCAL definition), which the generator reads as one",
                        d.name,
                        m.name
                    );
                }
                _ => {
                    seen.insert(&d.name, (&m.name, d));
                }
            }
        }
    }
    Ok(())
}

/// Refuses an `INSTANCE .. WITH x <- x` in module M when a module loaded after M, one that
/// extends M or a sibling of it, also declares x: TLA+ allows that only when M's x is
/// `LOCAL`, and then the substitution means M's x, where the generator's one namespace
/// would read the other
fn check_identity(modules: &[Module], identity: &[(String, String)]) -> Result<()> {
    for (m, x) in identity {
        let Some(i) = modules.iter().position(|md| md.name == *m) else {
            continue;
        };
        if let Some(later) = modules[i + 1..].iter().find(|md| {
            md.defs.iter().any(|d| d.name == *x)
                || md.constants.contains(x)
                || md.variables.contains(x)
        }) {
            bail!(
                "INSTANCE in {m} WITH {x} <- {x}: {} declares {x} too, which hides a LOCAL {x} of {m}",
                later.name
            );
        }
    }
    Ok(())
}

/// The spec loaded and checked, and the cfg read, before anything is staged
pub(crate) struct Front {
    pub(crate) modules: Vec<Module>,
    /// External `-postCondition MOD!OP` modules (outside `modules`) in their own scopes
    pub(crate) option_scopes: Vec<OptionScope>,
    pub(crate) uses: Uses,
    pub(crate) skipped: Vec<String>,
    pub(crate) cfg: cfg::Base,
    pub(crate) scoped_values: Vec<cfg::ScopedValue>,
    pub(crate) cdot: bool,
    /// The level SANY gave each definition in the root module's scope
    pub(crate) levels: HashMap<String, Level>,
    /// SANY's parameters of the body of each definition without parameters in the root
    /// module's scope
    pub(crate) all_params: HashMap<String, Vec<String>>,
    /// The definition the cfg's VIEW names (through a `<-`) as its module wrote it: TLC
    /// takes the view's body from there, past the cfg's module-scoped overrides
    pub(crate) view_written: Option<Arc<Def>>,
    /// The definition each `-postCondition` names as its module wrote it, past the cfg's
    /// module-scoped override of that definition, in the command line's order
    pub(crate) postconditions_written: Vec<Option<Arc<Def>>>,
    /// The definitions of the cfg's INIT, NEXT, INVARIANT, PROPERTY and CONSTRAINT as their
    /// module wrote them, where a module-scoped override replaces the body every use reads
    /// but not the one TLC checks the cfg entry from
    pub(crate) cfg_written: HashMap<String, Arc<Def>>,
    /// Parsed AST modules for on-demand source span resolution of tableau errors
    pub(crate) parsed: HashMap<String, Rc<warpspec_syntax::ast::Module>>,
    /// The order TLC sorts strings and model values in
    pub(crate) order: stage::TlcOrder,
    /// The constant function each cfg table `F(a, b) = v` became, by its constant's name
    pub(crate) tables: Vec<(String, Value)>,
    /// The cfg's value TLC holds for each declared constant or definition, through `<-`,
    /// which it reads in place of the name: one other than TRUE for an INVARIANT or PROPERTY
    /// is refused where TLC reaches the name, as is a conjunct of a PROPERTY not TRUE
    pub(crate) held: HashMap<String, cfg::Value>,
    /// LHS names of unscoped `x <- y` where `y` is a built-in constant (`TRUE`, `FALSE`,
    /// `BOOLEAN`, `STRING`), which TLC holds as a value in `defns` rather than an OpDefNode
    pub(crate) builtin_substs: HashSet<String>,
    /// The names in the root's scope whose definition a module-scoped override replaces,
    /// which TLC checks on states rather than at startup
    pub(crate) root_overridden: HashSet<String>,
    /// Names that hold a standard Java method in TLC's top-level cfg `defns` table
    pub(crate) java_methods: HashMap<String, String>,
    /// Definitions in the root scope written in an unlowered non-Java module
    pub(crate) skipped_defs: HashMap<String, String>,
}

/// Loads and checks `args.spec` and reads `args.cfg`, refusing what the generator does not
/// support in either
pub(crate) fn front(session: &crate::ctx::GenSession, args: &Args) -> Result<Front> {
    let name = args.spec.file_stem().unwrap().to_string_lossy().to_string();
    let mut modules = Vec::new();
    let mut uses = Uses {
        meta: session.meta.clone(),
        ..Default::default()
    };
    let mut skipped = Vec::new();
    // TLC reads the cfg before it parses the spec, so a malformed cfg is reported first
    let parsed = cfg::parse(&args.cfg, args.tlc_ints)?;
    let mut sources = check_spec(args, &mut uses)?;
    // every value made from here on, the cfg's included, takes TLC's order of the names
    let mut order = tlc_order(args, &sources);
    order.tracker.domain = Some(session.name_domain.clone());
    order.tracker.pending = session.undecided.clone();
    let cfg::Cfg {
        base: mut cfg,
        scoped_values,
    } = parsed.lower()?;
    uses.let_overrides = subst::Scopes::new(&sources.modules, &sources.standard, &name)
        .let_overrides(
            cfg.substitutions
                .iter()
                .map(|(n, _)| n.as_str())
                .chain(cfg.tables.iter().map(|t| t.name.as_str())),
        );
    load(&sources, &name, &mut modules, &mut uses, &mut skipped)?;
    uses.let_overrides.install(&mut modules, &name);
    check_identity(&modules, &uses.identity)?;
    let root_sees = uses.visible.get(&name).cloned().unwrap_or_default();
    uses.cfg_hidden = uses
        .locals
        .iter()
        .filter(|(m, _)| **m != name)
        .flat_map(|(_, l)| l.hidden())
        .filter(|n| !root_sees.contains(*n))
        .cloned()
        .collect();
    let cdot = modules
        .iter()
        .flat_map(|m| &m.defs)
        .any(|d| writes_cdot(&d.body));
    // before the cfg's scoped overrides, which find a renamed definition by its origin and
    // then put the root module's names into it
    // the names the cfg replaces by a value or an unscoped `<-`, in the root module's scope only
    let replaced: HashSet<&str> = cfg
        .constants
        .iter()
        .map(|(n, _)| n.as_str())
        .chain(cfg.substitutions.iter().map(|(x, _)| x.as_str()))
        .collect();
    let shared = rename_local_clashes(&mut modules, &mut uses, &name, &replaced).shared;
    // external -postCondition modules load in their own isolated scopes, never mixed into
    // the spec's module list
    let mut option_scopes = load_option_scopes(args, &sources, &modules, &uses)?;
    check_symbol_spellings(&cfg)?;
    let scopes = subst::Scopes::new(&sources.modules, &sources.standard, &name);
    let plan =
        SpecProcessor::plan(&scopes, &sources.sany, &cfg, &scoped_values).map_err(|e| match e {
            PlanError::Config(m) => config_error(m),
            PlanError::Refusal(m) => eyre!(m),
        })?;
    if let Some((what, n)) = scopes.hidden(&cfg) {
        return Err(config_error(format!(
            "the {what} {n} named in the cfg is not defined in the spec"
        )));
    }
    // an unscoped value or `<-` sits on the root's declaration, which TLC's lookup reads
    // before the body every module-scoped one sets, so the root reads it whatever those say
    let unscoped: HashSet<String> = cfg
        .substitutions
        .iter()
        .map(|(x, _)| x.clone())
        .chain(cfg.constants.iter().map(|(x, _)| x.clone()))
        .collect();
    let reached = plan.scoped_winners();
    // the names of the root's scope whose definition a module-scoped override reaches, through
    // any body it reads, and no unscoped one sets, which TLC checks on states rather than at
    // startup
    let root_overridden: HashSet<String> = reached
        .iter()
        .map(|(_, o)| o.name.as_str())
        .filter(|x| !unscoped.contains(*x))
        .filter(|x| {
            let Some(id) = scopes.root_node(x) else {
                return false;
            };
            let held = declaration_defs(&modules, &id);
            if held.is_empty() {
                return scopes
                    .body(&name, x)
                    .is_some_and(|b| reached.iter().any(|(l, _)| *l == b));
            }
            held.iter().any(|&(i, j)| {
                body_layers(&modules[i], &modules[i].defs[j])
                    .iter()
                    .any(|l| reached.iter().any(|(w, _)| w == l))
            })
        })
        .map(str::to_string)
        .collect();
    refuse_written_reads(&modules, &cfg, &root_overridden, &sources.levels)?;
    let has_op_override = !cfg.substitutions.is_empty()
        || !cfg.scoped_substitutions.is_empty()
        || !cfg.tables.is_empty()
        || !scoped_values.is_empty()
        || cfg
            .constants
            .iter()
            .any(|(n, _)| !uses.declared.contains(n));
    if has_op_override {
        isolate_java_override_bodies(&mut modules, &uses);
        for opt in &mut option_scopes {
            isolate_java_override_bodies(&mut opt.modules, &opt.uses);
        }
    }
    let standard_substs =
        resolve_standard_substitutions(&mut modules, &scopes, &mut cfg, &uses.standard_defs)?;
    let java_methods = java_methods(&uses.standard_defs, standard_substs, &cfg.substitutions);
    let skipped_defs = scopes.skipped_root_defs();
    // the definition the cfg names (through a `<-`) as its module wrote it, before the
    // module-scoped overrides replace its body
    let written = |n: &String| {
        let r = cfg
            .substitutions
            .iter()
            .find(|(x, _)| x == n)
            .map_or(n, |(_, y)| y);
        // the stager's table keeps the last definition of a name
        modules
            .iter()
            .flat_map(|m| &m.defs)
            .rfind(|d| d.name == *r)
            .cloned()
    };
    let view_written = cfg.view.as_ref().and_then(written);
    let is_unscoped = |n: &str| {
        cfg.substitutions.iter().any(|(x, _)| x == n) || cfg.constants.iter().any(|(c, _)| c == n)
    };
    let cfg_written: HashMap<String, Arc<Def>> = cfg
        .init
        .iter()
        .chain(&cfg.next)
        .chain(&cfg.invariants)
        .chain(&cfg.properties)
        .chain(&cfg.constraints)
        .filter(|n| root_overridden.contains(*n) && !is_unscoped(n))
        .filter_map(|n| Some((n.clone(), written(n)?)))
        .collect();
    for (m, x, y) in &mut cfg.scoped_substitutions {
        // `x <-[M] TRUE` names the built-in operator as an unscoped one does
        if let Some(def) = cfg::install_builtin_subst(&mut modules, x, y) {
            *y = def;
        }
        if let Some((_, n)) = shared.iter().find(|(om, _)| om == m) {
            bail!(
                "CONSTANT {x} <-[{m}] {y}: a module holds {m}'s {n} and another of that name (a LOCAL definition), which the generator cannot tell apart"
            );
        }
        if scopes.node(m, x).is_none() {
            bail!("CONSTANT {x} <-[{m}] {y}: {m} defines no {x}");
        }
    }
    // the cfg's module-scoped overrides reach the spec's modules only (`apply_body_overrides`),
    // so one that names a module a `-postCondition` module loads beside the root, where TLC
    // applies it too, is refused rather than evaluated without it
    for opt in &option_scopes {
        let named = scoped_values
            .iter()
            .map(|s| s.module.as_str())
            .chain(cfg.scoped_substitutions.iter().map(|(m, _, _)| m.as_str()))
            .find(|m| has_module(&opt.modules, m) || opt.skipped.iter().any(|s| s == m));
        if let Some(m) = named {
            bail!(
                "-postCondition {}: the cfg overrides a definition of module {m}, which that module loads beside the root, where the generator applies no module-scoped override",
                opt.module
            );
        }
    }
    for s in &scoped_values {
        // a module that did not load defines nothing, which its note explains
        if skipped.contains(&s.module) {
            bail!(
                "CONSTANT {} = [{}]: INSTANCE {} did not load or expand",
                s.name,
                s.module,
                s.module
            );
        }
        if shared.contains(&(s.module.clone(), s.name.clone())) {
            bail!(
                "CONSTANT {} = [{}]: a module holds {}'s {} and another of that name (a LOCAL definition), which the generator cannot tell apart",
                s.name,
                s.module,
                s.module,
                s.name
            );
        }
    }
    // the bodies the scoped overrides reach, read again from the substitutions as the passes
    // above left them: a standard operator's is applied by `resolve_standard_substitutions`,
    // a symbol the spec defines goes by its lowered name, and a built-in right side by the
    // definition installed for it
    let winners = scoped_override_winners(&plan, &scopes, &cfg);
    uses.scoped_replaced = root_overridden
        .iter()
        .filter_map(|n| {
            let layers = scopes.body_layers(&name, n);
            let (_, e) = layers
                .iter()
                .find_map(|l| winners.iter().find(|(w, _)| w == l))?;
            match &e.kind {
                OverrideKind::Replace(by) => Some((n.clone(), by.clone())),
                OverrideKind::Value(_) => None,
            }
        })
        .collect();
    // TLC evaluates a `-postCondition` M!OP's body as M wrote it, past a module-scoped
    // override of OP itself, while every other override reaches the names it reads, so where
    // the cfg overrides OP a copy of the modules takes every override but that one
    let mut postconditions_written = Vec::with_capacity(args.postconditions.len());
    for p in &args.postconditions {
        let own = scopes.body(&p.module, &p.op);
        let others: Vec<_> = winners
            .iter()
            .filter(|(l, _)| Some(l) != own.as_ref())
            .cloned()
            .collect();
        if others.len() == winners.len() || !has_module(&modules, &p.module) {
            postconditions_written.push(None);
            continue;
        }
        let mut copy = modules.clone();
        apply_body_overrides(
            &mut copy,
            &scopes,
            &others,
            &uses.instance_params,
            &unscoped,
        )?;
        postconditions_written
            .push(postcondition_def(&copy, &p.module, &p.op).map(|(_, d)| d.clone()));
    }
    apply_body_overrides(
        &mut modules,
        &scopes,
        &winners,
        &uses.instance_params,
        &unscoped,
    )?;
    refuse_cfg_overridden_let_instances(&mut modules, &scopes, &cfg, &scoped_values);
    // the others read the body every override leaves, found where `MOD!OP` names it: the
    // spec's modules or the module's own scope beside the root, which no override reaches
    let postconditions_written: Vec<Option<Arc<Def>>> = postconditions_written
        .into_iter()
        .zip(&args.postconditions)
        .map(|(copied, p)| {
            copied.or_else(|| {
                postcondition_scope(&modules, &option_scopes, &p.module)
                    .and_then(|ms| postcondition_def(ms, &p.module, &p.op))
                    .map(|(_, d)| d.clone())
            })
        })
        .collect();
    // a value for a name only a LOCAL definition of a module the root extends has names
    // nothing TLC sees, and the definition keeps its body
    cfg.constants.retain(|(n, _)| {
        let declared = modules.iter().any(|m| m.constants.contains(n));
        let defined = modules.iter().any(|m| m.defs.iter().any(|d| d.name == *n));
        declared || !defined || scopes.root_defines(n)
    });
    // the value TLC holds for each declared constant or definition the cfg gives one, which
    // it reads in place of the name. A `<-` for the name wins over its value and holds
    // what TLC holds for its target: the cfg's value if the target has one (whether it is a
    // declared constant or a root definition), and otherwise the target's definition
    let mut held: HashMap<String, cfg::Value> = HashMap::new();
    for n in modules
        .iter()
        .flat_map(|m| m.constants.iter().chain(m.defs.iter().map(|d| &d.name)))
        .filter(|n| !java_methods.contains_key(*n))
    {
        let target = match cfg.substitutions.iter().find(|(x, _)| x == n) {
            Some((_, y))
                if modules.iter().any(|m| m.constants.contains(y)) || scopes.root_defines(y) =>
            {
                y
            }
            Some(_) => continue,
            None => n,
        };
        if let Some((_, v)) = cfg.constants.iter().find(|(c, _)| c == target) {
            held.insert(n.clone(), v.clone());
        }
    }
    // a PROPERTY or INVARIANT naming a name TLC holds a value for: TLC checks it once, at
    // startup, ignoring one equal to TRUE and refusing any other value where it reaches the
    // name; a value for a name the spec does not declare leaves the name undefined
    for names in [&mut cfg.properties, &mut cfg.invariants] {
        names.retain(|n| !matches!(held.get(n), Some(cfg::Value::Bool(true))));
    }
    // `x <- FALSE` and the like name a built-in operator, which a definition stands for
    let mut builtin_substs = HashSet::new();
    for (x, y) in &mut cfg.substitutions {
        if let Some(def) = cfg::install_builtin_subst(&mut modules, x, y) {
            *y = def;
            builtin_substs.insert(x.clone());
        }
    }
    // each `F(a, b) = v` table becomes a constant function and a definition reading it,
    // which replaces F
    let mut tables = Vec::new();
    for t in std::mem::take(&mut cfg.tables) {
        // TLC takes an explicit `F <- R` over a table for F, in either order
        if cfg.substitutions.iter().any(|(x, _)| *x == t.name) {
            continue;
        }
        let def = cfg::install_table(&mut modules, &t)?;
        let graph = t.rows.iter().map(|(args, v)| {
            let key = Value::tuple_entries(args.iter().map(|v| cfg_cv(&order, v)).collect());
            (key, cfg_cv(&order, v))
        });
        // the sort is stable and keeps the first of equal keys, so the first entry wins, as in TLC
        tables.push((
            cfg::table_name(&t.name),
            order.tracker.stage_fun(graph.collect()),
        ));
        cfg.substitutions.push((t.name, def));
    }
    // a definition of the root module's scope the cfg gives a value is that value wherever
    // it is applied, whatever arguments it takes, as TLC holds the value in place of the
    // definition; a `<-` for the name wins
    let mut standard_values = Vec::new();
    for (n, v) in &cfg.constants {
        if cfg.substitutions.iter().any(|(x, _)| x == n) {
            continue;
        }
        let name = cfg::def_value_name(n);
        // only the definition the root module's scope names, and its INSTANCE copies, as
        // TLC overrides that one node: a LOCAL definition of the same name in a module the
        // root extends keeps its body
        let held = scopes
            .root_node(n)
            .map(|id| declaration_defs(&modules, &id))
            .unwrap_or_default();
        let mut found = !held.is_empty();
        for (i, j) in held {
            let d = &mut modules[i].defs[j];
            *d = Arc::new(Def {
                name: d.name.clone(),
                params: d.params.clone(),
                op_arity: d.op_arity.clone(),
                body: Ast::Ident(name.clone()),
                in_recursive: d.in_recursive,
                instance: d.instance,
                origin: d.origin.clone(),
            });
        }
        // a standard operator the root module's scope holds, such as Len, which no loaded
        // definition writes: a definition of the root module reading the value replaces it
        let standard =
            !found && !modules.iter().any(|m| m.constants.contains(n)) && scopes.root_defines(n);
        if standard && let Some(root) = modules.last_mut() {
            let k = scopes.arity(None, n).unwrap_or(0);
            let def = format!("{name}/{k}");
            root.defs.push(Arc::new(Def {
                name: def.clone(),
                op_arity: vec![0; k],
                params: (0..k).map(|i| format!("a{i}")).collect(),
                body: Ast::Ident(name.clone()),
                in_recursive: false,
                origin: None,
                instance: Default::default(),
            }));
            standard_values.push((n.clone(), def));
            found = true;
        }
        if found {
            tables.push((name, cfg_cv(&order, v)));
        }
    }
    cfg.substitutions.extend(standard_values);
    let unscoped: Vec<&str> = cfg
        .substitutions
        .iter()
        .map(|(x, _)| x.as_str())
        .chain(cfg.constants.iter().map(|(x, _)| x.as_str()))
        .collect();
    follow_internal_refs(&mut modules, &scopes, &unscoped, &uses.instance_params)?;
    // after the cfg's scoped overrides, which can tell apart two definitions that were alike
    check_one_definition(&modules)?;
    for opt in &option_scopes {
        check_one_definition(&opt.modules)?;
    }

    let levels = std::mem::take(&mut sources.levels);
    let all_params = std::mem::take(&mut sources.all_params);
    let parsed = std::mem::take(&mut sources.parsed);
    Ok(Front {
        modules,
        option_scopes,
        uses,
        skipped,
        cfg,
        scoped_values,
        cdot,
        levels,
        all_params,
        view_written,
        postconditions_written,
        cfg_written,
        parsed,
        order,
        tables,
        held,
        builtin_substs,
        root_overridden,
        java_methods,
        skipped_defs,
    })
}

/// Whether `x` is an operator symbol, such as `++`, `\oplus` or `+`, rather than a name
fn operator_symbol(x: &str) -> bool {
    !x.starts_with(|c: char| c.is_alphanumeric() || c == '_')
        && warpspec_syntax::lower::canonical_name(x).is_some()
}

/// Refuses an operator symbol the cfg writes other than as SANY names it, on either side of
/// `<-`: TLC looks the symbol up as written, so `<=` or `(+)` names nothing where `\leq` and
/// `\oplus` name the operators
fn check_symbol_spellings(cfg: &cfg::Base) -> Result<()> {
    let sides = cfg
        .substitutions
        .iter()
        .flat_map(|(x, y)| [x, y])
        .chain(cfg.scoped_substitutions.iter().flat_map(|(_, x, y)| [x, y]));
    for x in sides {
        if operator_symbol(x) && warpspec_syntax::lower::canonical_name(x) != Some(x.as_str()) {
            return Err(config_error(format!(
                "the cfg names {x}, which SANY spells {}, and TLC refuses that (\"the identifier {x} does not appear in the specification\")",
                warpspec_syntax::lower::canonical_name(x).unwrap_or(x)
            )));
        }
    }
    Ok(())
}

/// Refuses what TLC reads past a module-scoped override, by the definition's written body,
/// which the generator's one table of definitions cannot hold beside the override: a name
/// the cfg checks (INIT, an INVARIANT, ...), which TLC evaluates from its own body, and the
/// right-hand side of a `<-` that is itself overridden, which TLC reads as written, or a
/// standard operator or one with parameters whose cfg value TLC takes in its place. VIEW,
/// INIT, NEXT, INVARIANT, PROPERTY and CONSTRAINT keep their written bodies (`view_written`,
/// `cfg_written`)
fn refuse_written_reads(
    modules: &[Module],
    cfg: &cfg::Base,
    root_overridden: &HashSet<String>,
    levels: &HashMap<String, Level>,
) -> Result<()> {
    let unscoped = |n: &str| {
        cfg.substitutions.iter().any(|(x, _)| x == n) || cfg.constants.iter().any(|(c, _)| c == n)
    };
    let named: [(&str, &[String]); 10] = [
        ("SPECIFICATION", cfg.spec.as_slice()),
        ("INIT", cfg.init.as_slice()),
        ("NEXT", cfg.next.as_slice()),
        ("INVARIANT", &cfg.invariants),
        ("PROPERTY", &cfg.properties),
        ("CONSTRAINT", &cfg.constraints),
        ("ACTION_CONSTRAINT", &cfg.action_constraints),
        ("SYMMETRY", cfg.symmetry.as_slice()),
        ("ALIAS", cfg.alias.as_slice()),
        ("POSTCONDITION", &cfg.postconditions),
    ];
    for (what, names) in named {
        for n in names {
            // TLC refuses an INVARIANT whose written body is above a state predicate first,
            // which `check_invariants` reports from that body's level
            let above = what == "INVARIANT" && levels.get(n).is_some_and(|l| *l >= Level::Action);
            // INIT, NEXT, INVARIANT, PROPERTY and CONSTRAINT keep their written bodies
            let kept = matches!(
                what,
                "INIT" | "NEXT" | "INVARIANT" | "PROPERTY" | "CONSTRAINT"
            );
            if root_overridden.contains(n) && !unscoped(n) && !above && !kept {
                bail!(
                    "the cfg's {what} {n} is overridden in a module's scope (`<-[M]` or `= [M]`), and TLC checks {n} by its written body rather than the override, which the generator does not keep beside it"
                );
            }
        }
    }
    let declared = |y: &str| modules.iter().any(|m| m.constants.iter().any(|c| c == y));
    let rhs = cfg
        .substitutions
        .iter()
        .map(|(x, y)| (x, y))
        .chain(cfg.scoped_substitutions.iter().map(|(_, x, y)| (x, y)));
    for (x, y) in rhs {
        if declared(y) {
            continue;
        }
        // a value for a definition without parameters is that value wherever the
        // definition is read, as TLC holds it, so `x <- y` reads it too
        let plain = modules
            .iter()
            .any(|m| m.defs.iter().any(|d| d.name == *y && d.params.is_empty()));
        let valued = cfg.constants.iter().any(|(c, _)| c == y);
        if root_overridden.contains(y) || (valued && !plain) {
            bail!(
                "the cfg substitutes {y} for {x} and also overrides {y}: TLC reads {y}'s written body for {x}, or the value it gives {y}, which the generator does not tell apart"
            );
        }
    }
    Ok(())
}

/// Lets the cfg replace a standard module's operator symbol, as `+ <- Left` does, and replace
/// an operator by one: TLC replaces it wherever the spec applies it, which the lowered
/// modules write as `Ast::Bin` or `Ast::Neg`, in definitions and ASSUMEs alike, so those
/// applications become calls of the symbol, which the substitution resolves as it resolves
/// any definition's. Each such symbol takes its lowered spelling, on either side, whether a
/// standard module or the spec defines it, as SANY names `\leq` and `<=` alike. A
/// module-scoped replacement of a standard symbol (`+ <-[M] Left`) replaces it everywhere,
/// as the standard module that defines it is the one every module reads it from; of two, TLC
/// applies the one scoped to the module that reads the other's last, and the generator
/// refuses two whose modules neither reads the other, which only SANY's order decides. A standard
/// operator on the right, such as `Len` in `F <- Len`, becomes a definition `[cfg]Len` taking
/// F's arguments, so every call of F and every use of F as an argument reaches the Java
/// operator TLC calls
fn resolve_standard_substitutions(
    modules: &mut [Module],
    scopes: &subst::Scopes,
    cfg: &mut cfg::Base,
    standard_defs: &HashSet<String>,
) -> Result<HashMap<String, String>> {
    use warpspec_syntax::lower::{resolve_def_symbols, resolve_symbols, spelling};
    let defined: HashSet<String> = modules
        .iter()
        .flat_map(|m| m.defs.iter().map(|d| d.name.clone()))
        .collect();
    let lowered = |x: &str| spelling(x).filter(|_| operator_symbol(x));
    let standard =
        |x: &str| lowered(x).filter(|l| !defined.contains(*l) && standard_defs.contains(*l));
    // a standard operator named by a word: TLC reads the right side of `x <- y` from its cfg
    // table after the Java methods replaced every definition of their names, so a definition
    // of the spec's own of that name does not shadow it there (see `java_methods`)
    let named_standard = |y: &str| !operator_symbol(y) && standard_defs.contains(y);
    // what the generator calls the standard operator y by: y itself, or where a definition
    // of the spec's hides it, a named instance's copy of it taking the k arguments x does
    let standard_ref = |x: &str, y: &str, k: usize| -> Result<String> {
        if !defined.contains(y) {
            return Ok(y.to_string());
        }
        modules
            .iter()
            .flat_map(|md| md.defs.iter().map(move |d| (md, d)))
            .find(|(md, d)| standard_copy(scopes, md, d) == Some(y) && d.params.len() == k)
            .map(|(_, d)| d.name.clone())
            .ok_or_else(|| {
                eyre!(
                    "CONSTANT {x} <- {y}: TLC binds {x} to the standard Java operator {y}, which a definition of the spec named {y} hides from the generator"
                )
            })
    };
    // a symbol the spec defines, by the name its lowered definition has
    let spec_symbol = |x: &mut String| {
        if let Some(l) = lowered(x).filter(|l| defined.contains(*l)) {
            *x = l.to_string();
        }
    };
    // an unscoped replacement of the symbol wins over a scoped one, in either order
    let scoped = std::mem::take(&mut cfg.scoped_substitutions);
    let mut symbols: Vec<(String, String, String)> = Vec::new();
    for (m, x, y) in scoped {
        if standard(&x).is_none() {
            cfg.scoped_substitutions.push((m, x, y));
            continue;
        }
        if cfg.substitutions.iter().any(|(u, _)| *u == x) {
            // the unscoped one holds for the root's declaration, the scoped one for the body a
            // named instance's copy shares, which the generator cannot give both
            let lowered = standard(&x).unwrap_or_default();
            let copied = modules.iter().any(|md| {
                md.defs
                    .iter()
                    .any(|d| standard_copy(scopes, md, d).is_some_and(|o| o == lowered))
            });
            if copied {
                bail!(
                    "CONSTANT {x} <- and {x} <-[{m}] {y}: TLC applies the first to the root's {x} and the second to a named instance's copy of it, which the generator does not tell apart"
                );
            }
            continue;
        }
        match symbols.iter_mut().find(|(_, u, _)| *u == x) {
            None => symbols.push((m, x, y)),
            Some(c) if c.0 == m || scopes.reads(&m, &c.0) => *c = (m, x, y),
            Some(c) if scopes.reads(&c.0, &m) => {}
            Some(c) => bail!(
                "CONSTANT {x} <-[{}] {} and {x} <-[{m}] {y}: TLC applies the one whose module SANY finishes last, which neither module reading the other leaves to SANY's order",
                c.0,
                c.2
            ),
        }
    }
    // a scoped replacement reaches a named instance's own declaration `I!+` too, through the
    // body it shares with the standard `+`; an unscoped one only the root's declaration, which
    // every other definition, a named instance's copy included, calls
    let scoped_symbols: HashSet<&str> =
        symbols.iter().filter_map(|(_, x, _)| standard(x)).collect();
    cfg.substitutions
        .extend(symbols.into_iter().map(|(_, x, y)| (x, y)));
    let mut applied = HashSet::new();
    for (x, _) in &mut cfg.substitutions {
        if let Some(lowered) = standard(x) {
            *x = lowered.to_string();
            applied.insert(lowered);
        }
    }
    // `++ <- +` replaces ++ by the standard operator, which a definition
    // `[cfg]+(l, r) == l + r` stands for, as `x <- FALSE` takes `[cfg]FALSE`
    let mut operators = Vec::new();
    let mut named = Vec::new();
    let mut standard_substs = HashMap::new();
    let pairs = cfg
        .substitutions
        .iter_mut()
        .map(|(x, y)| (None, x, y))
        .chain(
            cfg.scoped_substitutions
                .iter_mut()
                .map(|(m, x, y)| (Some(m.as_str()), x, y)),
        );
    for (m, x, y) in pairs {
        // as many arguments as the declaration x names where the cfg replaces it takes
        let k = scopes.arity(m, x).unwrap_or(0);
        spec_symbol(x);
        spec_symbol(y);
        if let Some(lowered) = standard(y) {
            if m.is_none() {
                standard_substs.insert(x.clone(), lowered.to_string());
            }
            operators.push(lowered);
            *y = cfg::table_name(lowered);
        } else if named_standard(y) {
            if m.is_none() {
                standard_substs.insert(x.clone(), y.clone());
            }
            // TLC calls the Java operator with as many arguments as x takes, whatever its own
            // arity, so two replacements by it may take different numbers of them
            let target = standard_ref(x, y, k)?;
            let name = format!("{}/{k}", cfg::table_name(y));
            *y = name.clone();
            named.push((target, k, name));
        }
    }
    // the root module, loaded after every module it reads
    if let Some(root) = modules.last_mut() {
        let p = |n: &str| Ast::Ident(n.to_string());
        let wrappers = operators.into_iter().map(|op| {
            let (params, body) = match op {
                "-." => (vec!["l".to_string()], Ast::Neg(Box::new(p("l")))),
                _ => (
                    vec!["l".to_string(), "r".to_string()],
                    Ast::Bin(op, Box::new(p("l")), Box::new(p("r"))),
                ),
            };
            (cfg::table_name(op), params, body)
        });
        let named = named.into_iter().map(|(op, k, name)| {
            let params: Vec<String> = (0..k).map(|i| format!("a{i}")).collect();
            let body = match k {
                0 => p(&op),
                _ => Ast::Apply(op.clone(), params.iter().map(|a| p(a)).collect()),
            };
            (name, params, body)
        });
        for (name, params, body) in wrappers.chain(named).collect::<Vec<_>>() {
            if root.defs.iter().any(|d| d.name == name) {
                continue;
            }
            root.defs
                .push(std::sync::Arc::new(warpspec_syntax::lower::Def {
                    name,
                    op_arity: vec![0; params.len()],
                    params,
                    body,
                    in_recursive: false,
                    origin: None,
                    instance: Default::default(),
                }));
        }
    }
    if applied.is_empty() {
        return Ok(standard_substs);
    }
    let user = |op: &str| applied.contains(op);
    let copied = |op: &str| scoped_symbols.contains(op);
    for m in modules.iter_mut() {
        let defs: Vec<_> = m
            .defs
            .iter()
            .map(|d| {
                if d.instance == warpspec_syntax::lower::InstanceRole::BuiltinCopy {
                    return d.clone();
                }
                let (om, on) = written_as(m, d);
                if warpspec_sema::overrides::bypasses_body(&om, &on, d.params.len()) {
                    return d.clone();
                }
                std::sync::Arc::new(match standard_copy(scopes, m, d) {
                    Some(_) => resolve_def_symbols(d, &copied),
                    None => resolve_def_symbols(d, &user),
                })
            })
            .collect();
        m.defs = defs;
        for a in &mut m.assumes {
            a.expr = resolve_symbols(&a.expr, &user);
        }
    }
    Ok(standard_substs)
}

/// The names TLC's top-level cfg table (`Defns`) holds a standard Java method for, each with
/// that method's name. `SpecProcessor` puts the root's declarations and definitions, and the
/// cfg's values for them, into the table first, then overrides with its Java method every
/// definition of a loaded module that has one, however the module was loaded (EXTENDS or an
/// INSTANCE, named or not), and only then applies the cfg's `x <- y`, which reads `y` from the
/// table. So a Java method wins over a definition or a constant of the spec of the same name
/// and over a value the cfg gives it, and only `x <- y` for the name itself replaces it, while
/// `x <- StdOp` binds `x` to the Java method. An expression naming the spec's own definition
/// still means that definition, as SANY resolved it
fn java_methods(
    standard_defs: &HashSet<String>,
    standard_substs: HashMap<String, String>,
    substitutions: &[(String, String)],
) -> HashMap<String, String> {
    let mut java = standard_substs;
    for s in standard_defs {
        if !substitutions.iter().any(|(x, _)| x == s) {
            java.insert(s.clone(), s.clone());
        }
    }
    java
}

/// The standard operator whose own declaration a named instance copied as `d` (`I!+`), which
/// SANY declares apart from the standard operator every other definition calls
fn standard_copy<'m>(scopes: &subst::Scopes, md: &'m Module, d: &Def) -> Option<&'m str> {
    let (om, on) = md.origins.get(&d.name)?;
    (md.named_copies.contains(&d.name) && scopes.standard_module(om)).then_some(on.as_str())
}

/// The module and name the definition `d` of module `md` was written as
fn written_as(md: &Module, d: &Def) -> (String, String) {
    match md.origins.get(&d.name) {
        Some((om, on)) => (om.clone(), on.clone()),
        None => (md.name.clone(), d.name.clone()),
    }
}

/// (module index, definition index) of every loaded definition that is the declaration `id`,
/// which an unscoped value or `<-` sets as TLC sets the root's declaration: the definition
/// written as it, or the copy the bare INSTANCE of `id` made, and no named instance's copy,
/// which SANY declares apart. None for a standard operator's declaration itself, which stands
/// for an operator the generator implements
fn declaration_defs(modules: &[Module], id: &subst::DeclId) -> Vec<(usize, usize)> {
    use subst::Node;
    let holds = |md: &Module, d: &Def| {
        let named = md.named_copies.contains(&d.name);
        let by = md.copied_by.get(&d.name);
        let (from, ok) = match &id.at {
            Node::Written(e) => (e, !named && by.is_none()),
            Node::Copied { by: b, from } => (from, by == Some(b) && !named),
        };
        ok && written_as(md, d) == (from.clone(), id.name.clone())
    };
    let mut held = Vec::new();
    for (i, md) in modules.iter().enumerate() {
        for (j, d) in md.defs.iter().enumerate() {
            if holds(md, d) {
                held.push((i, j));
            }
        }
    }
    held
}

/// Points each INSTANCE copy's reference at the unscoped override TLC reads there. SANY
/// points a copied body at the declarations its own module sees, and an unscoped value or
/// `<-` sits on the root's declaration, so `I!F`'s reference to `G`, which the expansion
/// names `I!G`, reads the override of `G` exactly when the root's `G` is the declaration `F`
/// was written against, while `I!G`, a declaration of its own, keeps its body. A reference
/// whose name reads an override its declaration does not hold, as a substituting bare
/// INSTANCE's copy of `G` does for the copy of `F` reading the `G` it wrapped, is refused
fn follow_internal_refs(
    modules: &mut [Module],
    scopes: &subst::Scopes,
    unscoped: &[&str],
    instance_params: &HashMap<(String, String), usize>,
) -> Result<()> {
    /// An overridden declaration: the root's name for it and the definitions holding it
    struct Overridden<'n> {
        name: &'n str,
        id: subst::DeclId,
        held: Vec<(usize, usize)>,
    }
    let overridden: Vec<Overridden> = unscoped
        .iter()
        .filter_map(|&name| {
            let id = scopes.root_node(name)?;
            let held = declaration_defs(modules, &id);
            (!held.is_empty()).then_some(Overridden { name, id, held })
        })
        .collect();
    if overridden.is_empty() {
        return Ok(());
    }
    for (i, md) in modules.iter_mut().enumerate() {
        for r in md.internal_refs.clone() {
            let Some(x) = md.defs.iter().rposition(|d| d.name == r.def) else {
                continue;
            };
            let at = match &r.copied_by {
                Some(by) => subst::Node::Copied {
                    by: by.clone(),
                    from: r.module.clone(),
                },
                None => subst::Node::Written(r.module.clone()),
            };
            let stands_for = subst::DeclId {
                name: r.name.clone(),
                at,
            };
            let follows = overridden
                .iter()
                .find(|o| o.id == stands_for)
                .map(|o| o.name);
            let reads = md
                .defs
                .iter()
                .rposition(|d| d.name == r.names)
                .and_then(|c| {
                    overridden
                        .iter()
                        .find(|o| o.held.contains(&(i, c)))
                        .map(|o| o.name)
                });
            let d = md.defs[x].clone();
            let unread = |body: &Ast| rename(body, &r.names, "\0").is_ok_and(|b| b == *body);
            match (follows, reads) {
                (Some(n), Some(m)) if n == m => {}
                (Some(n), _) => {
                    if unread(&d.body) {
                        continue;
                    }
                    let twice = md.defs.iter().filter(|e| e.name == r.def).count() > 1;
                    let leading = instance_params
                        .get(&(md.name.clone(), r.names.clone()))
                        .copied()
                        .unwrap_or(0);
                    if twice || leading > 0 || d.params.iter().any(|p| p == n) {
                        bail!(
                            "CONSTANT {n}: {} reads the root's {n} through {}, which TLC overrides there and the generator cannot point it at",
                            r.def,
                            r.names
                        );
                    }
                    let body = rename(&d.body, &r.names, n)
                        .map_err(|w| eyre!("CONSTANT {n}: {}: {w}", r.def))?;
                    md.defs[x] = Arc::new(Def {
                        name: d.name.clone(),
                        params: d.params.clone(),
                        op_arity: d.op_arity.clone(),
                        body,
                        in_recursive: d.in_recursive,
                        instance: d.instance,
                        origin: d.origin.clone(),
                    });
                }
                (None, Some(m)) if !unread(&d.body) => bail!(
                    "CONSTANT {m}: {} reads {}, which an INSTANCE copied apart from the declaration {} was written against, so TLC does not read the override there and the generator cannot tell the two apart",
                    r.def,
                    r.names,
                    r.def
                ),
                _ => {}
            }
        }
    }
    Ok(())
}

/// Rewrites any `LET`-expanded `INSTANCE` definition in `modules` whose `(origin_module,
/// origin_name)` matches a resolved unscoped or module-scoped cfg override to fail staging if
/// reached, matching the interpreter's refusal so compiled tiers never bypass cfg overrides
/// inside `LET` (including overrides scoped to an inheriting module via `EXTENDS` or `INSTANCE`)
fn refuse_cfg_overridden_let_instances(
    modules: &mut [Module],
    scopes: &subst::Scopes,
    cfg: &cfg::Base,
    scoped_values: &[cfg::ScopedValue],
) {
    let overrides = scopes.let_instance_cfg_overrides(
        cfg.constants
            .iter()
            .map(|(n, _)| (None, n.as_str()))
            .chain(
                cfg.substitutions
                    .iter()
                    .map(|(n, _)| n.as_str())
                    .chain(cfg.tables.iter().map(|t| t.name.as_str()))
                    .filter(|n| scopes.let_operator(n).is_none())
                    .map(|n| (None, n)),
            )
            .chain(
                cfg.scoped_substitutions
                    .iter()
                    .map(|(m, n, _)| (Some(m.as_str()), n.as_str())),
            )
            .chain(
                scoped_values
                    .iter()
                    .map(|s| (Some(s.module.as_str()), s.name.as_str())),
            ),
    );
    if overrides.is_empty() {
        return;
    }
    fn walk(a: &Ast, overrides: &HashSet<(Option<String>, String)>) -> Ast {
        match a {
            Ast::Let(defs, body) => {
                let defs = defs
                    .iter()
                    .map(|d| {
                        let body = match &d.origin {
                            Some((om, on))
                                if overrides.contains(&(None, on.clone()))
                                    || overrides.contains(&(Some(om.clone()), on.clone())) =>
                            {
                                Ast::Intrinsic(
                                    Intrinsic::LetCfgOverride,
                                    vec![Ast::Str(format!("{om}!{on}"))],
                                )
                            }
                            _ => walk(&d.body, overrides),
                        };
                        Arc::new(Def {
                            name: d.name.clone(),
                            params: d.params.clone(),
                            op_arity: d.op_arity.clone(),
                            body,
                            in_recursive: d.in_recursive,
                            instance: d.instance,
                            origin: d.origin.clone(),
                        })
                    })
                    .collect();
                Ast::Let(defs, Box::new(walk(body, overrides)))
            }
            _ => warpspec_syntax::lower::map_children(a, &mut |c| walk(c, overrides)),
        }
    }
    for md in modules.iter_mut() {
        for d in &mut md.defs {
            let body = walk(&d.body, &overrides);
            *d = Arc::new(Def {
                name: d.name.clone(),
                params: d.params.clone(),
                op_arity: d.op_arity.clone(),
                body,
                in_recursive: d.in_recursive,
                instance: d.instance,
                origin: d.origin.clone(),
            });
        }
        for a in &mut md.assumes {
            a.expr = walk(&a.expr, &overrides);
        }
    }
}

/// The module-scoped override `plan` binds each body to, a replacement by the right side the
/// passes before left in `cfg`: a built-in by the definition installed for it, a symbol by
/// its lowered name. One those passes moved to the unscoped replacements, a standard
/// operator's, is applied there
fn scoped_override_winners(
    plan: &BindingPlan,
    scopes: &subst::Scopes,
    cfg: &cfg::Base,
) -> Vec<(subst::DeclId, OverrideEntry)> {
    plan.scoped_winners()
        .into_iter()
        .filter_map(|(body, mut entry)| {
            if let OverrideKind::Replace(by) = &mut entry.kind {
                let (_, _, y) = cfg.scoped_substitutions.iter().find(|(m, x, _)| {
                    entry.module.as_deref() == Some(m.as_str())
                        && (*x == entry.name || scopes.body(m, x).as_ref() == Some(&body))
                })?;
                *by = y.clone();
            }
            Some((body, entry))
        })
        .collect()
}

/// The bodies the definition `d` of module `md` reads, outermost first: one a substituting
/// bare INSTANCE wrapped it in, each such INSTANCE's in turn, then the one its module wrote.
/// TLC's lookup takes the override of the first that holds one
fn body_layers(md: &Module, d: &Def) -> Vec<subst::DeclId> {
    let (from, name) = written_as(md, d);
    let mut layers = vec![subst::DeclId {
        name: name.clone(),
        at: subst::Node::Written(from.clone()),
    }];
    for by in md.wrapped_by.get(&d.name).into_iter().flatten() {
        layers.push(subst::DeclId {
            name: name.clone(),
            at: subst::Node::Copied {
                by: by.clone(),
                from: from.clone(),
            },
        });
    }
    layers.reverse();
    layers
}

/// Applies the cfg's module-scoped overrides as TLC holds them ([`scoped_override_winners`]): each
/// definition reads the override of the outermost body it reads that holds one, so one
/// scoped to a module reaches every module and INSTANCE copy sharing that body, a named
/// instance's `I!Op` included. A body no loaded definition holds, such as a standard
/// operator's, is read as the substitution wherever a module sharing its declaration names
/// it, ASSUMEs included, unless an unscoped override of that declaration, which TLC's lookup
/// reads first, holds it
fn apply_body_overrides(
    modules: &mut [Module],
    scopes: &subst::Scopes,
    winners: &[(subst::DeclId, OverrideEntry)],
    instance_params: &HashMap<(String, String), usize>,
    unscoped: &HashSet<String>,
) -> Result<()> {
    let replace = |d: &Def, body| {
        Arc::new(Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body,
            in_recursive: d.in_recursive,
            instance: d.instance,
            origin: d.origin.clone(),
        })
    };
    let mut applied = vec![false; winners.len()];
    for md in modules.iter_mut() {
        for j in 0..md.defs.len() {
            let d = md.defs[j].clone();
            let layers = body_layers(md, &d);
            let Some(k) = layers
                .iter()
                .find_map(|l| winners.iter().position(|(w, _)| w == l))
            else {
                continue;
            };
            applied[k] = true;
            let entry = &winners[k].1;
            let module = entry.module.as_deref().unwrap_or("");
            let body = match &entry.kind {
                OverrideKind::Value(_) => {
                    // a definition of a parameterized instance `P(a, b)!X` takes a and b first
                    let leading = instance_params
                        .get(&(md.name.clone(), d.name.clone()))
                        .copied()
                        .unwrap_or(0);
                    if d.params.len() != leading {
                        bail!(
                            "CONSTANT {} = [{module}]: {} takes arguments, so it cannot be given a value",
                            entry.name,
                            d.name
                        );
                    }
                    Ast::Ident(cfg::value_name(module, &entry.name))
                }
                OverrideKind::Replace(by) => {
                    if d.params.iter().any(|p| p == by) {
                        bail!(
                            "CONSTANT {} <-[{module}] {by}: {} binds {by} itself",
                            entry.name,
                            d.name
                        );
                    }
                    if d.params.is_empty() {
                        Ast::Ident(by.clone())
                    } else {
                        Ast::Apply(
                            by.clone(),
                            d.params.iter().map(|p| Ast::Ident(p.clone())).collect(),
                        )
                    }
                }
            };
            md.defs[j] = replace(&d, body);
        }
    }
    for ((layer, entry), applied) in winners.iter().zip(applied) {
        let from = match &layer.at {
            subst::Node::Written(e) | subst::Node::Copied { from: e, .. } => e,
        };
        let module = entry.module.as_deref().unwrap_or("");
        match &entry.kind {
            OverrideKind::Value(_) if !applied => {
                bail!(
                    "CONSTANT {} = [{module}]: no loaded module {module} defines {}",
                    entry.name,
                    entry.name
                );
            }
            OverrideKind::Replace(by) if scopes.standard_module(from) => {
                // every module whose scope reads this standard body sees the scoped override,
                // unless its declaration is the root's declaration and an unscoped override
                // sits on it, which TLC's lookup reads first
                let shadowed = unscoped
                    .contains(&entry.name)
                    .then(|| scopes.root_node(&entry.name))
                    .flatten();
                rename_standard_uses(
                    modules,
                    scopes,
                    layer,
                    shadowed.as_ref(),
                    module,
                    &entry.name,
                    by,
                )?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// Renames the uses of the standard operator `x` in every module sharing its overridden body
/// `body` (except those whose declaration matches `shadowed`) to `y`, as `x <-[m] y` makes TLC
/// read y there: a standard operator's own declaration is no definition, so its uses are what
/// the override reaches
fn rename_standard_uses(
    modules: &mut [Module],
    scopes: &subst::Scopes,
    body: &subst::DeclId,
    shadowed: Option<&subst::DeclId>,
    m: &str,
    x: &str,
    y: &str,
) -> Result<()> {
    let replace = |d: &Def, body| {
        Arc::new(Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body,
            in_recursive: d.in_recursive,
            instance: d.instance,
            origin: d.origin.clone(),
        })
    };
    let sharing = scopes.sharing_body(body, shadowed);
    let err = |w: String| eyre!("CONSTANT {x} <-[{m}] {y}: {w}");
    for md in modules.iter_mut() {
        for j in 0..md.defs.len() {
            let d = md.defs[j].clone();
            if d.instance == warpspec_syntax::lower::InstanceRole::BuiltinCopy {
                continue;
            }
            let (om, on) = written_as(md, &d);
            if warpspec_sema::overrides::bypasses_body(&om, &on, d.params.len()) {
                continue;
            }
            if !sharing.contains(&om) {
                continue;
            }
            if d.params.iter().any(|p| p == x || p == y) {
                bail!(
                    "CONSTANT {x} <-[{m}] {y}: {} binds {x} or {y} itself",
                    d.name
                );
            }
            md.defs[j] = replace(&d, rename(&d.body, x, y).map_err(err)?);
        }
        if sharing.contains(&md.name) {
            for a in &mut md.assumes {
                a.expr = rename(&a.expr, x, y).map_err(err)?;
            }
        }
    }
    Ok(())
}

/// Isolates the TLA+ bodies of Java-overridden operators from `.cfg` overrides on other operators.
///
/// In TLC, when a Java-overridden operator such as `Bags!BagIn` is not directly overridden in
/// `.cfg`, TLC runs `tlc2.module.Bags.BagIn` directly and never calls cfg-overridden operators
/// like `BagToSet <- Override` referenced inside `Bags.tla`. Because the generator evaluates
/// some Java methods from their built-in TLA+ bodies, we clone any referenced definitions
/// under private qualified names before `.cfg` overrides mutate module bodies,
/// and rewrite free operator references inside Java-overridden bodies (and their pristine helper
/// copies) to call those pristine copies or `!standard!<op>`. Direct overrides of a Java-overridden
/// operator itself (`BagIn <- Override`, `BagIn = TRUE`, `BagIn <-[Bags] Override`) still override
/// the operator's top-level binding as in TLC, while operator parameters (such as `F` in
/// `BagOfAll(F(_), B)`) stay bound to the caller's arguments.
fn isolate_java_override_bodies(modules: &mut [Module], uses: &Uses) {
    type DefEntry = (String, String, Arc<Def>);
    let mut def_lookup: HashMap<String, DefEntry> = HashMap::new();
    for md in modules.iter() {
        for d in &md.defs {
            let (om, on) = written_as(md, d);
            def_lookup.insert(d.name.clone(), (om, on, d.clone()));
        }
    }

    fn is_synthetic_refusal(body: &Ast) -> bool {
        matches!(
            body,
            Ast::Intrinsic(
                Intrinsic::JavaOverride | Intrinsic::ModifiedJava | Intrinsic::QualifiedNative,
                _
            )
        )
    }

    fn rewrite_bound(
        b: &warpspec_syntax::lower::Bound,
        bound: &HashSet<String>,
        def_lookup: &HashMap<String, DefEntry>,
        queued: &mut HashSet<String>,
        queue: &mut Vec<(String, Arc<Def>)>,
    ) -> warpspec_syntax::lower::Bound {
        warpspec_syntax::lower::Bound {
            names: b.names.clone(),
            tuple: b.tuple,
            set: rewrite_ast(&b.set, bound, def_lookup, queued, queue),
            shares_set: b.shares_set,
        }
    }

    fn rewrite_name(
        x: &str,
        bound: &HashSet<String>,
        def_lookup: &HashMap<String, DefEntry>,
        queued: &mut HashSet<String>,
        queue: &mut Vec<(String, Arc<Def>)>,
    ) -> String {
        if bound.contains(x) || x.starts_with(stage::STANDARD) {
            return x.to_string();
        }
        if let Some((tom, ton, tdef)) = def_lookup.get(x) {
            if matches!(
                (tom.as_str(), ton.as_str()),
                ("Functions", "Range" | "FoldFunctionOnSet") | ("FiniteSetsExt", "FoldSet")
            ) {
                return format!("{}{ton}", stage::STANDARD);
            }
            let jb_name = format!("{tom}::{ton}");
            if queued.insert(jb_name.clone()) {
                queue.push((jb_name.clone(), tdef.clone()));
            }
            return jb_name;
        }
        if warpspec_sema::shadow::is_standard_op(x) {
            return format!("{}{x}", stage::STANDARD);
        }
        x.to_string()
    }

    fn rewrite_ast(
        a: &Ast,
        bound: &HashSet<String>,
        def_lookup: &HashMap<String, DefEntry>,
        queued: &mut HashSet<String>,
        queue: &mut Vec<(String, Arc<Def>)>,
    ) -> Ast {
        match a {
            Ast::Ident(x) => Ast::Ident(rewrite_name(x, bound, def_lookup, queued, queue)),
            Ast::Apply(x, args) => {
                let new_args = args
                    .iter()
                    .map(|arg| rewrite_ast(arg, bound, def_lookup, queued, queue))
                    .collect();
                let new_x = rewrite_name(x, bound, def_lookup, queued, queue);
                Ast::Apply(new_x, new_args)
            }
            Ast::Let(defs, body) => {
                let mut inner = bound.clone();
                for d in defs {
                    inner.insert(d.name.clone());
                }
                let new_defs = defs
                    .iter()
                    .map(|d| {
                        let mut db = inner.clone();
                        db.extend(d.params.iter().cloned());
                        Arc::new(Def {
                            name: d.name.clone(),
                            params: d.params.clone(),
                            op_arity: d.op_arity.clone(),
                            body: rewrite_ast(&d.body, &db, def_lookup, queued, queue),
                            in_recursive: d.in_recursive,
                            instance: d.instance,
                            origin: d.origin.clone(),
                        })
                    })
                    .collect();
                Ast::Let(
                    new_defs,
                    Box::new(rewrite_ast(body, &inner, def_lookup, queued, queue)),
                )
            }
            Ast::Quant(all, bs, body) => {
                let new_bs: Vec<_> = bs
                    .iter()
                    .map(|b| rewrite_bound(b, bound, def_lookup, queued, queue))
                    .collect();
                let mut inner = bound.clone();
                for b in bs {
                    inner.extend(b.names.iter().cloned());
                }
                Ast::Quant(
                    *all,
                    new_bs,
                    Box::new(rewrite_ast(body, &inner, def_lookup, queued, queue)),
                )
            }
            Ast::SetMap(body, bs) => {
                let new_bs: Vec<_> = bs
                    .iter()
                    .map(|b| rewrite_bound(b, bound, def_lookup, queued, queue))
                    .collect();
                let mut inner = bound.clone();
                for b in bs {
                    inner.extend(b.names.iter().cloned());
                }
                Ast::SetMap(
                    Box::new(rewrite_ast(body, &inner, def_lookup, queued, queue)),
                    new_bs,
                )
            }
            Ast::FuncCons(bs, body) => {
                let new_bs: Vec<_> = bs
                    .iter()
                    .map(|b| rewrite_bound(b, bound, def_lookup, queued, queue))
                    .collect();
                let mut inner = bound.clone();
                for b in bs {
                    inner.extend(b.names.iter().cloned());
                }
                Ast::FuncCons(
                    new_bs,
                    Box::new(rewrite_ast(body, &inner, def_lookup, queued, queue)),
                )
            }
            Ast::Choose(b, body) => {
                let new_b = rewrite_bound(b, bound, def_lookup, queued, queue);
                let mut inner = bound.clone();
                inner.extend(b.names.iter().cloned());
                Ast::Choose(
                    Box::new(new_b),
                    Box::new(rewrite_ast(body, &inner, def_lookup, queued, queue)),
                )
            }
            Ast::SetFilter(b, body) => {
                let new_b = rewrite_bound(b, bound, def_lookup, queued, queue);
                let mut inner = bound.clone();
                inner.extend(b.names.iter().cloned());
                Ast::SetFilter(
                    Box::new(new_b),
                    Box::new(rewrite_ast(body, &inner, def_lookup, queued, queue)),
                )
            }
            Ast::Lambda(ps, body) => {
                let mut inner = bound.clone();
                inner.extend(ps.iter().cloned());
                Ast::Lambda(
                    ps.clone(),
                    Box::new(rewrite_ast(body, &inner, def_lookup, queued, queue)),
                )
            }
            _ => warpspec_syntax::lower::map_children(a, &mut |c| {
                rewrite_ast(c, bound, def_lookup, queued, queue)
            }),
        }
    }

    let mut queued: HashSet<String> = HashSet::new();
    let mut queue: Vec<(String, Arc<Def>)> = Vec::new();

    for md in modules.iter_mut() {
        for j in 0..md.defs.len() {
            let d = md.defs[j].clone();
            let (om, on) = written_as(md, &d);
            if !(STANDARD.contains(&om.as_str()) || uses.java_modules.contains(&om))
                || !warpspec_sema::overrides::bypasses_body(&om, &on, d.params.len())
                || uses.java_differs.contains_key(&om)
                || is_synthetic_refusal(&d.body)
            {
                continue;
            }
            let bound: HashSet<String> = d.params.iter().cloned().collect();
            let new_body = rewrite_ast(&d.body, &bound, &def_lookup, &mut queued, &mut queue);
            if new_body != d.body {
                md.defs[j] = Arc::new(Def {
                    name: d.name.clone(),
                    params: d.params.clone(),
                    op_arity: d.op_arity.clone(),
                    body: new_body,
                    in_recursive: d.in_recursive,
                    instance: d.instance,
                    origin: d.origin.clone(),
                });
            }
        }
    }

    let mut pristine_defs: Vec<Arc<Def>> = Vec::new();
    let mut idx = 0;
    while idx < queue.len() {
        let (jb_name, orig_def) = queue[idx].clone();
        idx += 1;
        let bound: HashSet<String> = orig_def.params.iter().cloned().collect();
        let new_body = rewrite_ast(&orig_def.body, &bound, &def_lookup, &mut queued, &mut queue);
        pristine_defs.push(Arc::new(Def {
            name: jb_name,
            params: orig_def.params.clone(),
            op_arity: orig_def.op_arity.clone(),
            body: new_body,
            in_recursive: orig_def.in_recursive,
            origin: None,
            instance: warpspec_syntax::lower::InstanceRole::BuiltinCopy,
        }));
    }

    if let Some(root) = modules.last_mut() {
        root.defs.extend(pristine_defs);
    }
}
