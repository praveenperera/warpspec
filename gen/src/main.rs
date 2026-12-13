//! tla-gpu-gen: compiles a TLA+ spec and its .cfg into a `no_std` Rust model file in
//! the shape of the hand-compiled `model/lamport.rs`, which the CPU and GPU drivers run
//!
//!   tla-gpu-gen SPEC.tla CFG.cfg OUT.rs [--int-bits N] [--lib DIR]...
//!
//! CommunityModules and TLC's TLCExt, Randomization and Bags are built in (`bundled.rs`); a
//! `--lib` directory or the spec's own directory overrides them
//!
//! The front end is `warpspec-syntax`, which parses and checks the spec as SANY does and
//! lowers each module to the expression tree evaluated here. See `stage.rs` for values, `act.rs` for successor enumeration,
//! `ty.rs` for types and layout, and `emit.rs` for the generated file

mod act;
mod alias;
mod bundled;
mod cfg;
mod const_eval;
mod cv;
mod emit;
mod gpu;
mod layout;
mod liveness;
mod locate;
mod pinst;
mod postcond;
mod stage;
mod sym;
mod text;
mod ty;

use clap::Parser as _;
use color_eyre::eyre::{Result, bail, eyre};
use cv::CV;
use stage::{Cx, Env, Gen, V};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use ty::{Edge, Layout, Promotion, Reach, Step, Ty};
use warpspec_lir::gpu::{Blocker, Kind};
use warpspec_lir::{Dialect, LiveOff};
use warpspec_syntax::lower::{Ast, Def, Module};
use warpspec_syntax::resolved::Level;
use warpspec_syntax::{Library, check_file};

#[derive(Clone, clap::Parser)]
struct Args {
    spec: PathBuf,
    cfg: PathBuf,
    out: PathBuf,
    /// Bits for an integer whose type and constraints leave a side unbounded: 1 to 32, as
    /// TLC's integers are 32-bit, 5 when not given. Given explicitly, it also gives an
    /// integer typed only by Init's values that much room below them when Next may store
    /// a value below them
    #[arg(long, value_parser = clap::value_parser!(u32).range(1..=32))]
    int_bits: Option<u32>,
    /// Extra directories to look for EXTENDS modules in, before the built-in CommunityModules
    #[arg(long)]
    lib: Vec<PathBuf>,
    /// Check safety only: PROPERTY entries other than `[]P` are left unchecked instead of
    /// lowered for the liveness pass; the model's header and the generator's output name them
    #[arg(long)]
    skip_liveness: bool,
    /// Also lower the model to MSL for the Metal backend: writes this .metal file and its
    /// metadata beside it as .json, unless the lowering refuses the model, which
    /// --gpu-eligibility then says why
    #[arg(long)]
    emit_msl: Option<PathBuf>,
    /// Also lower the model to CUDA C++ for the NVRTC backend: writes this .cu file and its
    /// metadata beside it as .json, unless the lowering refuses the model, which
    /// --gpu-eligibility then says why
    #[arg(long)]
    emit_cuda: Option<PathBuf>,
    /// Also lower the model to a C99 model library for the CPU runner, which a C compiler
    /// builds with no rustc: writes this .c file, its metadata and state layout beside it as
    /// .json and the IR it was written from as .lir (which the CPU JIT loads), unless the
    /// lowering refuses the model, which --gpu-eligibility then says why
    #[arg(long)]
    emit_c: Option<PathBuf>,
    /// Write what keeps the model off the GPU here, as `{"blockers": [...]}` (warpspec-lir's
    /// `gpu::Blocker`s): PROPERTIES that need the liveness pass and, with one of --emit-msl,
    /// --emit-cuda or --emit-c, what that lowering refused; an empty list when nothing does
    #[arg(long)]
    gpu_eligibility: Option<PathBuf>,
    /// The seed `RandomElement` draws from when it is evaluated on constants, which
    /// `TLCGet("config").seed` reports; the same seed draws the same values
    #[arg(long, default_value_t = 0)]
    seed: u64,
    /// The directory relative file names given to IOUtils, Json and CSV operators resolve
    /// against, TLC's working directory; the generator's own by default
    #[arg(long)]
    io_dir: Option<PathBuf>,
    /// Evaluate the constants without writing the files their CSV and Json operators write
    /// or printing what they print, for a second run over inputs a first run already did
    /// that for
    #[arg(long)]
    no_effects: bool,
    /// After performing the file writes, record here, as a JSON object from path to text
    /// (null for a file that did not exist), what each written file held before
    #[arg(long)]
    io_record: Option<PathBuf>,
    /// Read the files an `--io-record` lists as they were before that run wrote them, so a
    /// second run over the same inputs sees what the first saw
    #[arg(long)]
    io_replay: Option<PathBuf>,
    /// `KEY=VALUE`, or `KEY` alone to leave it out: what `IOEnv` reports for a variable the
    /// caller set for the generator alone, such as `RUST_BACKTRACE`
    #[arg(long = "ioenv", value_name = "KEY[=VALUE]")]
    ioenv: Vec<String>,
    /// Leaves Init gives integers, by path, that stay integers when Next also stores a value
    /// of another kind there, so storing it stops the run as an overflow, rather than being
    /// typed as an enum of every value; set for leaves whose enum fails (see `generate`)
    #[arg(skip)]
    int_leaves: BTreeSet<String>,
    /// Instead of generating a model, print counterexample states through the cfg's ALIAS:
    /// reads `{"states": [{var: TLA+ text}], "steps": [[state, next state]]}` from this file
    /// and writes each step's aliased state to OUT as `{"alias", "steps": [...]}`
    #[arg(long, conflicts_with_all = ["emit_msl", "emit_cuda", "emit_c", "gpu_eligibility"])]
    eval_alias: Option<PathBuf>,
    /// Instead of generating a model, evaluate the cfg's POSTCONDITIONs after a run: reads
    /// `{"counts": {key: {"tla": text} | {"error": message}}, "config": text, "counterexample":
    /// {"states": [{var: TLA+ text}], "steps": [[state, action, next state]]} | null}` from
    /// this file and writes `{"postconditions": [{name, location, result, message}],
    /// "printed": [...]}` to OUT, performing the file writes they make
    #[arg(long, conflicts_with_all = ["emit_msl", "emit_cuda", "emit_c", "gpu_eligibility", "eval_alias"])]
    eval_postcondition: Option<PathBuf>,
}

/// The `--int-bits` an integer with an unbounded side gets when the flag is not given
const DEFAULT_INT_BITS: u32 = 5;

/// Modules TLC builds in, which are never read from source here
const STANDARD: &[&str] = &[
    "Naturals",
    "Integers",
    "Sequences",
    "FiniteSets",
    "TLC",
    "TLAPS",
    "NaturalsInduction",
    "WellFoundedInduction",
    "FiniteSetTheorems",
    "SequenceTheorems",
    "SequencesExtTheorems",
    "FunctionTheorems",
    "Reals",
];

/// A module `warpspec_syntax::lower` cannot lower, though SANY accepts it; an INSTANCE of it
/// the model never uses is skipped, unlike any other error loading it
#[derive(Debug)]
struct NotLowered(String);

impl std::fmt::Display for NotLowered {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for NotLowered {}

/// What loading the modules learned about them, beyond their definitions
#[derive(Default)]
struct Uses {
    /// the definition `I!__sub_x` of each variable x an INSTANCE substitutes
    abstract_vars: HashSet<String>,
    /// (module, definition) -> the substituted variables an `ENABLED` stated in that
    /// definition, which INSTANCE produced, primes as variables of their own: those of each
    /// instance that encloses the statement (`Cx::fresh`)
    fresh: HashMap<(String, String), BTreeSet<String>>,
    /// the modules whose source is the built-in text, wherever it was read from
    builtin_text: HashSet<String>,
    /// (module, x) for each `INSTANCE .. WITH x <- x` a module writes, where x must mean
    /// that module's own x
    identity: Vec<(String, String)>,
    /// the LOCAL scoping of each loaded module, instantiated ones included
    locals: HashMap<String, Locals>,
    /// every constant and variable a loaded module declares, instantiated ones included
    declared: HashSet<String>,
    /// (module, definition) -> how many leading parameters a definition brought by
    /// parameterized instances takes from them, `P(a, b)!X` two
    instance_params: HashMap<(String, String), usize>,
}

/// A module's LOCAL scoping, which the generator's one namespace would read as global
#[derive(Clone, Default)]
struct Locals {
    /// its own definitions declared LOCAL, which only it sees
    own: HashSet<String>,
    /// the definitions its LOCAL INSTANCEs brought in, which it sees and the modules that
    /// extend it do not
    instanced: HashSet<String>,
    /// each instance's expansion into the module's definitions
    groups: Vec<Group>,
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
struct Sources {
    modules: HashMap<String, std::result::Result<Module, String>>,
    /// The names TLC interns for the spec, in the order it interns them (see
    /// `warpspec_syntax::tlc_interned_names` and `stage::TlcOrder`)
    names: Vec<String>,
    /// The level SANY gave each definition in the root module's scope
    levels: HashMap<String, Level>,
}

/// Parses and checks the spec `args.spec` as SANY does, then lowers each module it loaded,
/// except the `STANDARD` ones the generator evaluates natively. A spec SANY rejects is
/// refused with SANY's messages
fn check_spec(args: &Args, uses: &mut Uses) -> Result<Sources> {
    // the spec's directory, then each --lib directory, then the built-in modules, so a spec
    // or --lib copy wins over a built-in one
    let library = bundled::all().fold(Library::new(args.lib.clone()), |lib, (name, src)| {
        lib.with_module(name, src)
    });
    let checked = check_file(&args.spec, &library);
    if !checked.accepted() {
        bail!(
            "{}",
            checked
                .errors()
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
    let levels = checked.spec().map_or_else(HashMap::new, |spec| {
        spec.root()
            .definitions()
            .filter_map(|d| Some((d.name().to_string(), d.level()?)))
            .collect()
    });
    let mut sources = Sources {
        modules: HashMap::new(),
        names: warpspec_syntax::tlc_interned_names(&args.spec, &library),
        levels,
    };
    for file in checked.sources() {
        if STANDARD.contains(&&*file.name) {
            continue;
        }
        // a module copied out of the root file has the root file's path
        let shown = file.path.as_ref().map_or_else(
            || format!("(built-in) {}.tla", file.name),
            |p| p.display().to_string(),
        );
        if bundled::is_builtin_text(&file.name, &file.text) {
            uses.builtin_text.insert(file.name.to_string());
        }
        let lowered =
            warpspec_syntax::lower::lower(&file.module).map_err(|e| format!("{shown}: {e}"));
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
        None => bail!("module {name} not found"),
    };
    let params: HashMap<String, Vec<String>> = m
        .instances
        .iter()
        .filter(|i| !i.params.is_empty())
        .map(|i| (i.name.clone(), i.params.clone()))
        .collect();
    bundled::refuse_overrides(&mut m);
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
    let theorems: Vec<Rc<Def>> = m
        .defs
        .iter()
        .filter_map(|d| {
            let name = d
                .name
                .strip_suffix(warpspec_syntax::lower::THEOREM_STATEMENT)?;
            (!m.defs.iter().any(|x| x.name == name)).then(|| {
                Rc::new(Def {
                    name: name.to_string(),
                    params: vec![],
                    op_arity: vec![],
                    body: d.body.clone(),
                })
            })
        })
        .collect();
    m.defs.extend(theorems);
    for e in m.extends.clone() {
        load(sources, &e, out, uses, skipped)?;
    }
    for inst in m.instances.clone() {
        let mut group = Vec::new();
        // an INSTANCE the model never uses may fail to lower or expand; skip it then, as SANY
        // has already checked the spec
        if let Err(e) = load(sources, &inst.module, &mut group, uses, skipped) {
            if e.downcast_ref::<NotLowered>().is_none() {
                return Err(e);
            }
            eprintln!("note: INSTANCE {} not loaded: {e}", inst.module);
            skipped.push(inst.module.clone());
            continue;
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
        let own = params.get(&inst.name).map_or(&[][..], Vec::as_slice);
        uses.identity.extend(
            inst.subs
                .iter()
                .filter(|(x, e)| matches!(e, Ast::Ident(y) if y == x))
                .map(|(x, _)| (m.name.clone(), x.clone())),
        );
        let expanded = match params.get(&inst.name) {
            Some(ps) => pinst::expand(&inst, ps, &group),
            None => pinst::check_group(&inst, &group)
                .and_then(|()| warpspec_syntax::lower::expand(&inst, &group)),
        };
        match expanded {
            Ok(x) => {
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
                for d in &x.defs {
                    let Some(inner) = d.name.strip_prefix(&prefix) else {
                        continue;
                    };
                    // a substituted variable of an instance M makes stays one in each copy
                    if !prefix.is_empty() && uses.abstract_vars.contains(inner) {
                        uses.abstract_vars.insert(d.name.clone());
                    }
                    let origin = group
                        .iter()
                        .find(|g| g.defs.iter().any(|gd| gd.name == inner));
                    let leading = own.len()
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
                let hidden: HashSet<String> = group
                    .iter()
                    .filter_map(|g| uses.locals.get(&g.name))
                    .flat_map(Locals::hidden)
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
                m.defs.extend(x.defs);
                m.origins.extend(x.origins);
            }
            Err(e) => {
                eprintln!("note: INSTANCE {} not expanded: {e}", inst.module);
                skipped.push(inst.module.clone());
            }
        }
    }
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
    uses.locals.insert(m.name.clone(), locals);
    uses.declared
        .extend(m.constants.iter().chain(&m.variables).cloned());
    out.push(m);
    Ok(())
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
/// Java does, when the operator is infix or prefix, or when INSTANCE's ENABLED bookkeeping
/// names it in a way the rename cannot follow; check_one_definition then refuses the clash.
/// Returns the origins of the definitions that still share a name with another in one
/// module, which a scoped override cannot single out
fn rename_local_clashes(
    modules: &mut [Module],
    uses: &mut Uses,
    root: &str,
) -> HashSet<(String, String)> {
    let Uses {
        locals,
        declared,
        fresh,
        abstract_vars,
        instance_params,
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
                || n.assumes.iter().any(|a| pinst::mentions(a, x))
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
            if bodies[x].len() < 2 || declared.contains(x) || substitutes.contains(x) {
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
            // an infix or prefix operator is applied by its symbol, which renaming cannot reach;
            // ENABLED's scope is keyed by the module and name, which must stay one definition's
            if bundled::has_native(&om, &on)
                || !on.chars().all(|c| c.is_alphanumeric() || c == '_')
                || nested_reads(&owner, x)
                || twice(range)
                || fresh.contains_key(&(m.name.clone(), x.clone())) && twice(0..m.defs.len())
            {
                continue;
            }
            let y = format!("{x}__local_{owner}");
            if !bodies.contains_key(&y) && !declared.contains(&y) {
                todo.push((i, scope, j, y));
            }
        }
    }
    for (i, scope, j, y) in todo {
        let m = &mut modules[i];
        let x = m.defs[j].name.clone();
        let range = match &scope {
            Scope::Expansion(r) => r.clone(),
            Scope::Module => 0..m.defs.len(),
        };
        let renamed: std::result::Result<Vec<Rc<Def>>, String> = m.defs[range.clone()]
            .iter()
            .map(|d| {
                if d.params.iter().any(|p| *p == x || *p == y) {
                    return Err(format!("{} binds {x}", d.name));
                }
                Ok(Rc::new(Def {
                    name: if d.name == x {
                        y.clone()
                    } else {
                        d.name.clone()
                    },
                    params: d.params.clone(),
                    op_arity: d.op_arity.clone(),
                    body: rename(&d.body, &x, &y)?,
                }))
            })
            .collect();
        let assumes: std::result::Result<Vec<Ast>, String> = match scope {
            Scope::Module => m.assumes.iter().map(|a| rename(a, &x, &y)).collect(),
            Scope::Expansion(_) => Ok(m.assumes.clone()),
        };
        // a binder of the name leaves the clash for check_one_definition to refuse
        let (Ok(renamed), Ok(assumes)) = (renamed, assumes) else {
            continue;
        };
        m.defs.splice(range, renamed);
        m.assumes = assumes;
        // each definition of either name keeps its own origin, so a scoped override finds it;
        // the module's own definitions have none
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
            }
        }
        if let Some(n) = instance_params.remove(&(m.name.clone(), x.clone())) {
            instance_params.insert((m.name.clone(), y.clone()), n);
        }
        if let Some(set) = fresh.remove(&(m.name.clone(), x.clone())) {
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
    shared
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

/// Checks the ASSUMEs of the root module and of those it extends, as TLC does before it
/// computes a state (it skips those of instantiated modules). One that stages to FALSE is
/// refused; so is one that calls an operator TLC implements in Java the generator refuses,
/// and with `strict`, one that does not stage to a constant. Otherwise such an ASSUME is
/// left unchecked and named in the returned notes
fn check_assumes<'a>(g: &Gen<'a>, modules: &'a [Module], strict: bool) -> Result<Vec<String>> {
    // TLC computes its constant definitions before the ASSUMEs, so what they print, draw
    // and write comes first; one it cannot compute is computed at its use instead
    g.builtins.set_startup(true);
    for n in startup_defs(modules, g) {
        let _ = g.ev(&mut Cx::default(), &None, &Ast::Ident(n.to_string()));
    }
    g.builtins.set_startup(false);
    let mut notes = Vec::new();
    for (i, a) in modules.iter().flat_map(|m| &m.assumes).enumerate() {
        let mut cx = Cx::default();
        // TLC evaluates an ASSUME once, before any state, so what it prints, draws or sets
        // through TLC's Java operators stands
        let name = format!("ASSUME {}", i + 1);
        g.builtins.take_failed();
        g.builtins.enter(const_eval::FrameKind::Assume, &name);
        let v = g.ev(&mut cx, &None, a);
        g.builtins.leave(true, &name).map_err(|m| eyre!(m))?;
        let why = match v {
            // a check raised while staging is an error TLC would report if it were reached
            Ok(_) if !cx.checks.is_empty() => "it raises runtime checks".to_string(),
            Ok(V::C(CV::Bool(true))) => continue,
            Ok(V::C(CV::Bool(false))) => {
                // TLC printed and wrote what came before, and stops here
                g.builtins.stash_io();
                bail!("ASSUME {} is false", i + 1)
            }
            Ok(v) => format!("it is not a constant boolean: {v:?}"),
            Err(m) => m,
        };
        // TLC evaluates the Java, so an ASSUME it decides cannot be left unchecked, and one
        // whose Java fails fails in TLC too
        if strict || bundled::is_override_error(&why) || g.builtins.take_failed() {
            g.builtins.stash_io();
            bail!("ASSUME {}: {why}", i + 1);
        }
        notes.push(format!("ASSUME {} not checked: {why}", i + 1));
    }
    Ok(notes)
}

/// The definitions TLC computes before the ASSUMEs that print, draw, or read or write a file
/// through its Java, in module order. TLC evaluates every definition without parameters at
/// constant level once at startup and keeps its value; only those reaching such an operator
/// are evaluated here, as the others have the same value whenever they are computed, and a
/// read among them must come before a later definition's write to the same file. One that
/// reaches a variable, `TLCGet` or `TLCSet` is not at constant level, and TLC computes it at
/// each use
fn startup_defs<'a>(modules: &'a [Module], g: &Gen) -> Vec<&'a str> {
    const ACTS: &[&str] = &[
        "Print",
        "PrintT",
        "RandomElement",
        "JsonSerialize",
        "ndJsonSerialize",
        "CSVWrite",
        "IOSerialize",
        "Serialize",
        "JsonDeserialize",
        "ndJsonDeserialize",
    ];
    /// Whether the definition named `n` reaches an operator in ACTS, and whether it reaches
    /// one that is not at constant level
    fn reach(n: &str, g: &Gen, seen: &mut HashMap<String, (bool, bool)>) -> (bool, bool) {
        if let Some(r) = seen.get(n) {
            return *r;
        }
        let r = if ACTS.contains(&n) {
            (true, false)
        } else if matches!(n, "TLCGet" | "TLCSet") || g.vars.iter().any(|v| v == n) {
            (false, true)
        } else if let Some(d) = g.defs.get(n) {
            // a recursive definition reaches what it reaches without itself
            seen.insert(n.to_string(), (false, false));
            let mut names = BTreeSet::new();
            idents(&d.body, &mut names);
            names.iter().fold((false, false), |(a, s), m| {
                let (ma, ms) = reach(m, g, seen);
                (a || ma, s || ms)
            })
        } else {
            (false, false)
        };
        seen.insert(n.to_string(), r);
        r
    }
    fn idents<'b>(a: &'b Ast, out: &mut BTreeSet<&'b str>) {
        if let Ast::Ident(x) | Ast::Apply(x, _) = a {
            out.insert(x);
        }
        for c in warpspec_syntax::lower::children(a) {
            idents(c, out);
        }
    }
    let mut seen = HashMap::new();
    modules
        .iter()
        .flat_map(|m| &m.defs)
        .filter(|d| d.params.is_empty())
        // a definition a later module overrides is not the one TLC computes under its name
        .filter(|d| g.defs.get(&d.name).is_some_and(|x| std::ptr::eq(*x, &***d)))
        .filter(|d| reach(&d.name, g, &mut seen) == (true, false))
        .map(|d| d.name.as_str())
        .collect()
}

/// What each file an `--io-record` lists held before that run wrote it
fn read_io_record(p: &Path) -> Result<const_eval::Snapshot> {
    let text = std::fs::read_to_string(p).map_err(|e| eyre!("{}: {e}", p.display()))?;
    serde_json::from_str(&text).map_err(|e| eyre!("{}: {e}", p.display()))
}

/// Prints and writes what evaluating the constants printed and wrote, as TLC does before its
/// search, and records what the writes replaced for `--io-record`
fn perform_effects(args: &Args, io: &const_eval::Io) -> Result<()> {
    if args.no_effects {
        return Ok(());
    }
    let before = io.apply().map_err(|m| eyre!(m))?;
    if let Some(p) = &args.io_record {
        let text = serde_json::to_string(&before)?;
        std::fs::write(p, text).map_err(|e| eyre!("{}: {e}", p.display()))?;
    }
    Ok(())
}

/// Checks a cfg with no behavior, which TLC runs only to check the ASSUMEs: it names nothing
/// else to check, every constant has a value, and every instance loaded, since TLC stops on any
/// of these before the ASSUMEs
fn check_no_behavior(
    modules: &[Module],
    defs: &HashMap<String, &Def>,
    cfg: &cfg::Base,
    skipped: &[String],
) -> Result<()> {
    let listed = [
        ("INVARIANT", cfg.invariants.len()),
        ("PROPERTY", cfg.properties.len()),
        ("CONSTRAINT", cfg.constraints.len()),
        ("ACTION_CONSTRAINT", cfg.action_constraints.len()),
        ("SYMMETRY", usize::from(cfg.symmetry.is_some())),
    ];
    if let Some((what, _)) = listed.iter().find(|(_, n)| *n > 0) {
        bail!("the cfg names {what} but neither SPECIFICATION nor INIT and NEXT");
    }
    if let Some(m) = skipped.first() {
        bail!("INSTANCE {m} did not load or expand");
    }
    let given: BTreeSet<&str> = cfg
        .constants
        .iter()
        .map(|(n, _)| n.as_str())
        .chain(cfg.substitutions.iter().map(|(n, _)| n.as_str()))
        .collect();
    if let Some(c) = modules
        .iter()
        .flat_map(|m| &m.constants)
        .find(|c| !given.contains(c.as_str()))
    {
        bail!("constant {c} has no value in the cfg");
    }
    if let Some((x, y)) = cfg
        .substitutions
        .iter()
        .find(|(_, y)| !defs.contains_key(y.as_str()))
    {
        bail!("the cfg substitutes {y}, which is not defined, for {x}");
    }
    Ok(())
}

fn cfg_cv(v: &cfg::Value) -> CV {
    match v {
        cfg::Value::Int(i) => CV::Int(i64::from(*i)),
        cfg::Value::Str(s) => CV::Str(s.clone()),
        cfg::Value::Bool(b) => CV::Bool(*b),
        cfg::Value::Model(s) => CV::Model(s.clone()),
        cfg::Value::Set(xs) => CV::set(xs.iter().map(cfg_cv).collect()),
    }
}

/// What the generator learned, for the generated file's header
pub struct Report {
    pub spec: String,
    pub cfg: String,
    pub notes: Vec<String>,
    pub types: Vec<String>,
    /// What evaluating the constants printed, wrote and read (`const_eval`)
    pub io: const_eval::Io,
}

/// One unrolled action instance
pub struct Slot {
    pub label: String,
    pub cx: Cx,
    pub writes: Vec<(usize, u32, u32, String)>,
}

pub struct Model {
    pub layout: Layout,
    pub init: Vec<Vec<u64>>,
    pub init_generated: usize,
    pub slots: Vec<Slot>,
    /// Code for the CONSTRAINT conjuncts not turned into bounds, over `t`: statements, the
    /// constraint, and the checks its evaluation raised
    pub residual: Option<(Vec<String>, String, String)>,
    pub invariants: Invariants,
    pub check_deadlock: bool,
    /// source for `canon`, when the cfg names a SYMMETRY set
    pub canon: Option<String>,
    /// the liveness pass's atoms, fairness and tableaux (empty for a safety-only model)
    pub live: liveness::LiveCode,
}

/// The cfg's INVARIANTs, then its `[]P` PROPERTIES, staged over `s`: the shared statements,
/// then one entry per invariant in the order TLC checks them
pub struct Invariants {
    pub stmts: Vec<String>,
    pub each: Vec<Invariant>,
}

/// One invariant's code: its name in the cfg, its value, and the checks evaluating it raised
pub struct Invariant {
    pub name: String,
    pub holds: String,
    /// errors TLC raises too, such as a failed Assert
    pub errors: Vec<String>,
    /// values outside the state encoding, which TLC would have evaluated
    pub overflows: Vec<String>,
}

/// A bound on a state path: (path, is_len, lo, hi)
type BoundAtom = ((String, Vec<Step>), bool, Option<i64>, Option<i64>);

impl<'a> Gen<'a> {
    /// Whether `a` is a conjunction of `[]P` with each P a state predicate, collecting the Ps
    fn boxed_state_preds(&self, a: &'a Ast, out: &mut Vec<&'a Ast>) -> bool {
        fn temporal(a: &Ast) -> bool {
            matches!(
                a,
                Ast::Temporal(..) | Ast::BoxAction(..) | Ast::Prime(_) | Ast::Unchanged(_)
            ) || warpspec_syntax::lower::children(a)
                .into_iter()
                .any(temporal)
        }
        match a {
            Ast::And(xs) => xs.iter().all(|x| self.boxed_state_preds(x, out)),
            Ast::Temporal("[]", xs)
                if xs.len() == 1 && !temporal(&xs[0]) && self.is_primeless(&xs[0], &None) =>
            {
                out.push(&xs[0]);
                true
            }
            Ast::Ident(n)
                if !self.vars.contains(n)
                    && self
                        .defs
                        .get(n.as_str())
                        .is_some_and(|d| d.params.is_empty()) =>
            {
                self.boxed_state_preds(&self.defs[n.as_str()].body, out)
            }
            _ => false,
        }
    }

    /// Generators of a SYMMETRY set: `Permutations(S)` gives the adjacent transpositions of
    /// S, `\cup` joins, a name unfolds, and any other constant set lists the permutations
    fn sym_gens(
        &self,
        env: &Env<'a>,
        a: &'a Ast,
        out: &mut Vec<sym::Perm>,
    ) -> std::result::Result<(), String> {
        match a {
            Ast::Bin("\\cup", l, r) => {
                self.sym_gens(env, l, out)?;
                self.sym_gens(env, r, out)
            }
            Ast::Apply(p, args) if p == "Permutations" && args.len() == 1 => {
                match self.ev(&mut Cx::default(), env, &args[0])? {
                    V::C(s) => {
                        out.extend(sym::generators(&s.elems()?)?);
                        Ok(())
                    }
                    v => Err(format!("Permutations of a non-constant set {v:?}")),
                }
            }
            Ast::Ident(n)
                if stage::lookup(env, n).is_none()
                    && self
                        .defs
                        .get(n.as_str())
                        .is_some_and(|d| d.params.is_empty()) =>
            {
                self.sym_gens(env, &self.defs[n.as_str()].body, out)
            }
            _ => match self.ev(&mut Cx::default(), env, a)? {
                V::C(s) => {
                    for f in s.elems()? {
                        out.push(sym::from_fun(&f)?);
                    }
                    Ok(())
                }
                v => Err(format!("not a constant set of permutations: {v:?}")),
            },
        }
    }

    /// `x`, `x[k]...` or `x.f...` for a state variable x, with constant keys
    fn state_path(&self, env: &Env<'a>, a: &'a Ast) -> Option<(String, Vec<Step>)> {
        match a {
            Ast::Ident(v) if self.vars.contains(v) && stage::lookup(env, v).is_none() => {
                Some((v.clone(), vec![]))
            }
            Ast::App(f, args) if args.len() == 1 => {
                let (v, mut p) = self.state_path(env, f)?;
                let mut cx = Cx::default();
                match self.ev(&mut cx, env, &args[0]) {
                    Ok(V::C(k)) => {
                        p.push(Step::Key(k));
                        Some((v, p))
                    }
                    _ => None,
                }
            }
            Ast::Field(r, f) => {
                let (v, mut p) = self.state_path(env, r)?;
                p.push(Step::Field(f.clone()));
                Some((v, p))
            }
            _ => None,
        }
    }

    fn const_int(&self, env: &Env<'a>, a: &'a Ast) -> Option<i64> {
        let mut cx = Cx::default();
        match self.ev(&mut cx, env, a) {
            Ok(V::C(CV::Int(i))) => Some(i),
            _ => None,
        }
    }

    /// A bound `path op c` (or `c op path`, or on `Len(path)`) as (path, is_len, lo, hi)
    fn bound_atom(&self, env: &Env<'a>, a: &'a Ast) -> Option<BoundAtom> {
        let Ast::Bin(op, l, r) = a else { return None };
        let flip = |op: &str| match op {
            "<=" | "=<" | "\\leq" => ">=",
            "<" => ">",
            ">=" | "\\geq" => "<=",
            ">" => "<",
            _ => "",
        };
        let (side, op, c) = match (self.const_int(env, r), self.const_int(env, l)) {
            (Some(c), _) => (&**l, *op, c),
            (None, Some(c)) => (&**r, flip(op), c),
            _ => return None,
        };
        let (path, is_len) = match side {
            Ast::Apply(n, args) if n == "Len" && args.len() == 1 => {
                (self.state_path(env, &args[0])?, true)
            }
            _ => (self.state_path(env, side)?, false),
        };
        let (lo, hi) = match op {
            "<=" | "=<" | "\\leq" => (None, Some(c)),
            "<" => (None, Some(c - 1)),
            ">=" | "\\geq" => (Some(c), None),
            ">" => (Some(c + 1), None),
            _ => return None,
        };
        Some((path, is_len, lo, hi))
    }

    /// Tightens a type by one bound, from a CONSTRAINT or an invariant as `edge` says; false
    /// when the bound doesn't apply to it. At a tie the CONSTRAINT's bound wins, as a state
    /// past it is pruned rather than stopping the run
    fn apply_bound(
        types: &mut [(String, Ty)],
        (var, path): &(String, Vec<Step>),
        is_len: bool,
        lo: Option<i64>,
        hi: Option<i64>,
        edge: Edge,
    ) -> bool {
        let from_constraint = edge.is_constraint();
        let Some((_, t)) = types.iter_mut().find(|(n, _)| n == var) else {
            return false;
        };
        // a constraint on a field a variant record may lack stays a constraint, evaluated as
        // TLC evaluates it, rather than a bound that skips the values lacking the field
        if from_constraint && t.reads_variant(path) {
            return false;
        }
        let Ok(t) = t.at_mut(path) else { return false };
        match (t, is_len) {
            (Ty::Seq { cap, cap_c, .. }, true) => {
                let Some(h) = hi else { return false };
                if h < 0 {
                    return false;
                }
                if cap.is_none_or(|c| (h as usize) < c || ((h as usize) == c && from_constraint)) {
                    *cap = Some(h as usize);
                    *cap_c = from_constraint;
                }
                true
            }
            (
                Ty::Int {
                    lo: l,
                    hi: h,
                    lo_e,
                    hi_e,
                },
                false,
            ) => {
                // a bound guessed from Init's values gives way to any stated one
                if let Some(x) = lo
                    && (lo_e.is_guess() || l.is_none_or(|y| x > y || (x == y && from_constraint)))
                {
                    *l = Some(x);
                    *lo_e = edge.clone();
                }
                if let Some(x) = hi
                    && (hi_e.is_guess() || h.is_none_or(|y| x < y || (x == y && from_constraint)))
                {
                    *h = Some(x);
                    *hi_e = edge;
                }
                true
            }
            _ => false,
        }
    }
}

fn describe(t: &Ty) -> String {
    match t {
        Ty::Int { lo, hi, lo_e, hi_e } => format!(
            "{}{}..{}{}",
            if lo_e.is_constraint() { "[c]" } else { "" },
            lo.map_or("?".into(), |x| x.to_string()),
            hi.map_or("?".into(), |x| x.to_string()),
            if hi_e.is_constraint() { "[c]" } else { "" }
        ),
        Ty::Bool => "BOOLEAN".into(),
        Ty::Enum(u) => format!("enum of {}", u.len()),
        Ty::Rec(fs) => format!(
            "[{}]",
            fs.iter()
                .map(|(n, t)| format!("{n}: {}", describe(t)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Ty::Var { shapes, fields } => format!(
            "one of {} records [{}]",
            shapes.len(),
            fields
                .iter()
                .map(|(n, t)| format!("{n}: {}", describe(t)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Ty::Fun(kv) => {
            let first = kv.first().map(|(_, t)| describe(t)).unwrap_or_default();
            if kv.iter().all(|(_, t)| describe(t) == first) {
                format!("[{} keys -> {first}]", kv.len())
            } else {
                format!(
                    "[{}]",
                    kv.iter()
                        .map(|(k, t)| format!("{k}: {}", describe(t)))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        Ty::Set(u) => format!("subset of {} values", u.len()),
        Ty::Seq { elem, cap, cap_c } => format!(
            "Seq({}) cap {}{}",
            describe(elem),
            cap.map_or("?".into(), |c| c.to_string()),
            if *cap_c { "[c]" } else { "" }
        ),
        Ty::Map { keys, val } => format!(
            "function over a subset of {} keys -> {}",
            keys.len(),
            describe(val)
        ),
    }
}

/// Generates the model. `extra` widens the universes inferred from Init, and `reach` the
/// invariant integer bounds, by how far successors were staged to reach past them
/// and `promoted` gets the integer leaves typed as enums of the other values Next stores
fn compile(
    args: &Args,
    extra: &BTreeMap<String, BTreeSet<CV>>,
    reach: &BTreeMap<Rc<str>, Reach>,
    promoted: &mut BTreeSet<String>,
) -> Result<(Model, Report)> {
    cv::UNDECIDED_ORDER.with(|u| u.take());
    promoted.clear();
    let res = compile_staged(args, extra, reach, promoted).map_err(|e| {
        if promoted.is_empty() {
            e
        } else {
            Promoted {
                leaves: promoted.clone(),
                cause: e,
            }
            .into()
        }
    });
    // a set ordered apart from TLC may decide a CHOOSE, the order a set is ranged over, or
    // whether two forms of one set are equal, so neither the model nor an error such as a
    // false ASSUME would be TLC's
    if let Some(pair) = cv::UNDECIDED_ORDER.with(|u| u.take()) {
        bail!(
            "TLC orders the sets {pair} by their members, which are too many to list or held in two forms"
        );
    }
    res
}

/// The spec loaded and checked, and the cfg read, before anything is staged
struct Front {
    modules: Vec<Module>,
    uses: Uses,
    skipped: Vec<String>,
    cfg: cfg::Base,
    scoped_values: Vec<cfg::ScopedValue>,
    cdot: bool,
    /// The level SANY gave each definition in the root module's scope
    levels: HashMap<String, Level>,
    /// The order TLC sorts strings and model values in
    order: stage::TlcOrder,
}

/// Loads and checks `args.spec` and reads `args.cfg`, refusing what the generator does not
/// support in either
fn front(args: &Args) -> Result<Front> {
    let name = args.spec.file_stem().unwrap().to_string_lossy().to_string();
    let mut modules = Vec::new();
    let mut uses = Uses::default();
    let mut skipped = Vec::new();
    let mut sources = check_spec(args, &mut uses)?;
    load(&sources, &name, &mut modules, &mut uses, &mut skipped)?;
    check_identity(&modules, &uses.identity)?;
    let cdot = modules
        .iter()
        .flat_map(|m| &m.defs)
        .any(|d| writes_cdot(&d.body));
    let cfg::Cfg {
        base: cfg,
        scoped_values,
    } = cfg::parse(&args.cfg).map_err(|e| eyre!(e))?;
    // before the cfg's scoped overrides, which find a renamed definition by its origin and
    // then put the root module's names into it
    let shared = rename_local_clashes(&mut modules, &mut uses, &name);
    for (m, x, y) in &cfg.scoped_substitutions {
        if let Some((_, n)) = shared.iter().find(|(om, _)| om == m) {
            bail!(
                "CONSTANT {x} <-[{m}] {y}: a module holds {m}'s {n} and another of that name (a LOCAL definition), which the generator cannot tell apart"
            );
        }
        scope_subst(&mut modules, m, x, y)?;
    }
    for s in &scoped_values {
        // TLC lets the substitution override the value, in either order
        if cfg
            .scoped_substitutions
            .iter()
            .any(|(m, x, _)| *m == s.module && *x == s.name)
        {
            continue;
        }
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
        cfg::scope_value(&mut modules, &uses.instance_params, s).map_err(|e| eyre!(e))?;
    }
    // after the cfg's scoped overrides, which can tell apart two definitions that were alike
    check_one_definition(&modules)?;
    if cfg.view.is_some() {
        // TLC keeps the first state it reaches with each view, so which state stands for a
        // view, and what its successors and invariants give, depends on an exploration order
        // a parallel search does not reproduce
        bail!("VIEW is not supported");
    }

    let levels = std::mem::take(&mut sources.levels);
    let order = tlc_order(args, &sources);
    Ok(Front {
        modules,
        uses,
        skipped,
        cfg,
        scoped_values,
        cdot,
        levels,
        order,
    })
}

/// What the Java operators read from the command line: the seed, the I/O directory, the
/// files a first run found and the caller's environment
fn builtins_config(args: &Args, cfg: &cfg::Base) -> Result<const_eval::Config> {
    Ok(const_eval::Config {
        seed: args.seed,
        deadlock: cfg.check_deadlock,
        io_dir: args.io_dir.clone().unwrap_or_else(|| PathBuf::from(".")),
        replay: args.io_replay.as_deref().map(read_io_record).transpose()?,
        env: args
            .ioenv
            .iter()
            .map(|kv| match kv.split_once('=') {
                Some((k, v)) => (k.to_string(), Some(v.to_string())),
                None => (kv.clone(), None),
            })
            .collect(),
    })
}

/// The stager over `modules`, with the cfg's constants and substitutions
fn new_gen<'a>(
    modules: &'a [Module],
    uses: &mut Uses,
    cfg: &cfg::Base,
    scoped_values: &[cfg::ScopedValue],
    cdot: bool,
    order: stage::TlcOrder,
    builtins: const_eval::Builtins,
) -> Gen<'a> {
    let mut defs = HashMap::new();
    let mut vars = Vec::new();
    for m in modules {
        for d in &m.defs {
            defs.insert(d.name.clone(), &**d);
        }
        vars.extend(m.variables.iter().cloned());
    }
    let substituted: HashSet<&str> = cfg.substitutions.iter().map(|(x, _)| x.as_str()).collect();
    let scoped: HashSet<&str> = cfg
        .scoped_substitutions
        .iter()
        .map(|(m, _, _)| m.as_str())
        .chain(scoped_values.iter().map(|s| s.module.as_str()))
        .collect();
    let natives = bundled::natives(modules, &uses.builtin_text, &substituted, &scoped);
    // each final definition's fresh variables; a name two modules share is refused above
    let fresh_sets: HashMap<String, Rc<HashSet<String>>> = modules
        .iter()
        .flat_map(|md| {
            md.defs
                .iter()
                .map(move |d| (md.name.clone(), d.name.clone()))
        })
        .filter_map(|k| {
            let set = uses.fresh.get(&k)?;
            Some((k.1, Rc::new(set.iter().cloned().collect())))
        })
        .collect();
    let inst_scope = stage::instance_scopes(&defs, &fresh_sets);
    Gen {
        defs,
        natives,
        vars,
        consts: cfg
            .constants
            .iter()
            .map(|(n, v)| (n.clone(), cfg_cv(v)))
            .chain(
                scoped_values
                    .iter()
                    .map(|s| (cfg::value_name(&s.module, &s.name), cfg_cv(&s.value))),
            )
            .collect(),
        subst: cfg.substitutions.iter().cloned().collect(),
        abstract_vars: std::mem::take(&mut uses.abstract_vars),
        inst_scope,
        memo: Default::default(),
        uses: Default::default(),
        layout: None,
        tmp: Default::default(),
        reads: Default::default(),
        depth: Default::default(),
        rec_cache: Default::default(),
        ibounds: Default::default(),
        state_reads: Default::default(),
        cont: Default::default(),
        cdot,
        bits: Default::default(),
        order,
        stops: Default::default(),
        builtins,
    }
}

fn compile_staged(
    args: &Args,
    extra: &BTreeMap<String, BTreeSet<CV>>,
    reach: &BTreeMap<Rc<str>, Reach>,
    promoted: &mut BTreeSet<String>,
) -> Result<(Model, Report)> {
    let int_bits = args.int_bits.unwrap_or(DEFAULT_INT_BITS);
    let Front {
        modules,
        mut uses,
        skipped,
        cfg,
        scoped_values,
        cdot,
        levels,
        order,
    } = front(args)?;
    let mut g = new_gen(
        &modules,
        &mut uses,
        &cfg,
        &scoped_values,
        cdot,
        order,
        const_eval::Builtins::new(builtins_config(args, &cfg)?),
    );
    let e = |s: String| eyre!(s);
    let no_behavior = cfg.spec.is_none() && cfg.init.is_none() && cfg.next.is_none();
    let assume_notes = check_assumes(&g, &modules, no_behavior)?;
    let mut fair_src = Vec::new();
    let (init_ast, next_ast): (&Ast, &Ast) = match (&cfg.spec, &cfg.init, &cfg.next) {
        (Some(s), _, _) => {
            let (i, n, f) = g.spec_parts(s).map_err(e)?;
            fair_src = f;
            (i, n)
        }
        (None, Some(i), Some(n)) => (
            &g.defs.get(i.as_str()).ok_or(eyre!("no {i}"))?.body,
            &g.defs.get(n.as_str()).ok_or(eyre!("no {n}"))?.body,
        ),
        (None, None, None) if g.vars.is_empty() => {
            check_no_behavior(&modules, &g.defs, &cfg, &skipped)?;
            // with no variables and no behavior, TLC checks the ASSUMEs and finds no state
            let none: &'static Ast = Box::leak(Box::new(Ast::Bool(false)));
            (none, none)
        }
        _ => bail!("the cfg names neither SPECIFICATION nor INIT and NEXT"),
    };

    // a PROPERTY that is []P for a state predicate P is an invariant to TLC as well; the
    // rest is split by liveness.rs into initial predicates, action properties and temporal
    // formulas, all checked by the liveness pass
    let mut notes = assume_notes;
    let mut prop_invs: Vec<(String, &Ast, Env)> = Vec::new();
    let mut unchecked = Vec::new();
    let mut live = liveness::Live {
        fair_src,
        ..Default::default()
    };
    for n in &cfg.properties {
        let d = g.defs.get(n.as_str()).ok_or(eyre!("no property {n}"))?;
        let mut ps = Vec::new();
        if d.params.is_empty() && g.boxed_state_preds(&d.body, &mut ps) {
            notes.push(format!(
                "PROPERTY {n} is []P with P a state predicate, checked as an invariant"
            ));
            prop_invs.extend(ps.into_iter().map(|p| (n.clone(), p, None)));
        } else if args.skip_liveness {
            unchecked.push(n.clone());
        } else {
            if !d.params.is_empty() {
                bail!("PROPERTY {n} takes parameters");
            }
            live.property(&g, n, &d.body, &None).map_err(|m| {
                let m = if m.starts_with("PROPERTY ") {
                    m
                } else {
                    format!("PROPERTY {n}: {m}")
                };
                eyre!("{m} (--skip-liveness checks safety only)")
            })?;
        }
    }
    // TLC checks these conjuncts on initial states and steps that CONSTRAINT and
    // ACTION_CONSTRAINT prune, which the generated search never builds
    if let Some((n, _)) = live.inits.first()
        && !cfg.constraints.is_empty()
    {
        bail!(
            "PROPERTY {n}: an initial-state conjunct under CONSTRAINT is not supported (--skip-liveness checks safety only)"
        );
    }
    if let Some((n, _)) = live.actions.first()
        && !(cfg.constraints.is_empty() && cfg.action_constraints.is_empty())
    {
        bail!(
            "PROPERTY {n}: a [][A]_v conjunct under CONSTRAINT or ACTION_CONSTRAINT is not supported (--skip-liveness checks safety only)"
        );
    }
    for (n, p, env) in std::mem::take(&mut live.invs) {
        notes.push(format!(
            "PROPERTY {n} has a []P conjunct with P a state predicate, checked as an invariant"
        ));
        prop_invs.push((n, p, env));
    }
    if !unchecked.is_empty() {
        notes.push(format!(
            "SAFETY ONLY: PROPERTY {} not checked (--skip-liveness)",
            unchecked.join(", ")
        ));
    }

    // types from `v \in S` conjuncts of the invariants, then bounds
    let mut inv_conj = Vec::new();
    for n in &cfg.invariants {
        let d = g.defs.get(n.as_str()).ok_or(eyre!("no invariant {n}"))?;
        g.conjuncts(&d.body, &None, &mut inv_conj).map_err(e)?;
    }
    let mut types: Vec<(String, Ty)> = Vec::new();
    // Init's constant values, for variables TypeOK does not describe
    let mut init_vals: Option<HashMap<String, Vec<CV>>> = None;
    for v in &g.vars {
        let mut found = None;
        for (a, env) in &inv_conj {
            // a bare `v = e` invariant is a claim to check, not a type: its violation must
            // report as one, so `=` counts only inside a disjunction
            if matches!(a, Ast::Bin("=", ..)) {
                continue;
            }
            if let Some(s) = type_set(&g, env, v, a) {
                // a set with no encoding of its own, such as `Int \cup {NULL}`, leaves the
                // type to Init and Next, and the invariant is still checked as written
                match Ty::of_set(&s) {
                    Ok(t) => found = Some(t),
                    Err(_)
                        if let Some(t) = bounded_seq_subset(&g, &inv_conj, v, &s).map_err(e)? =>
                    {
                        notes.push(format!(
                            "{v}: SUBSET Seq(...) bounded by its members' lengths in an invariant"
                        ));
                        found = Some(t);
                    }
                    Err(m)
                        if matches!(&s, CV::Sym(x) if matches!(**x, cv::Sym::Cup(_) | cv::Sym::Diff(..)))
                            || m.contains("has no encoding of its own") =>
                    {
                        notes.push(format!("{v}: the invariant's set has no encoding ({m})"));
                        continue;
                    }
                    Err(m) => bail!("{v}: {m}"),
                }
                break;
            }
        }
        let t = match found {
            // the invariant claims the type, so a value outside it violates that invariant
            Some(mut t) => {
                t.claimed(v);
                t
            }
            None => {
                if init_vals.is_none() {
                    let brs = g.enumerate(init_ast, &None, Cx { init: true, ..Default::default() }).map_err(|m| eyre!("{v}: no TypeOK type, and Init does not enumerate before a layout: {m}"))?;
                    let mut m: HashMap<String, Vec<CV>> = HashMap::new();
                    for b in &brs {
                        for (n, x) in &b.assigns {
                            if let V::C(c) = x {
                                m.entry(n.clone()).or_default().push(c.clone());
                            }
                        }
                    }
                    init_vals = Some(m);
                }
                let vals = init_vals
                    .as_ref()
                    .unwrap()
                    .get(v)
                    .cloned()
                    .unwrap_or_default();
                let mut promote = Promotion {
                    stay: args.int_leaves.clone(),
                    made: BTreeSet::new(),
                };
                let t = Ty::infer(v, &vals, extra, args.int_bits, &mut promote).map_err(|m| eyre!("no `{v} \\in S` or `{v} \\subseteq S` conjunct in an invariant to take its type from, and inferring from Init failed: {m}"))?;
                promoted.extend(promote.made);
                notes.push(format!(
                    "{v}: type inferred from Init and widened from Next ({})",
                    describe(&t)
                ));
                t
            }
        };
        types.push((v.clone(), t));
    }
    let mut con_conj = Vec::new();
    for n in &cfg.constraints {
        let d = g.defs.get(n.as_str()).ok_or(eyre!("no constraint {n}"))?;
        g.conjuncts(&d.body, &None, &mut con_conj).map_err(e)?;
    }
    let mut residual = Vec::new();
    // TLC evaluates a constraint's conjuncts in order and stops at the first false one, so a
    // conjunct is a bound only while every one before it is: a bound after a residual conjunct
    // would prune a successor before TLC evaluates that conjunct on it, and narrow the types
    // it is staged under, hiding an error TLC raises there
    for (a, env) in &con_conj {
        if residual.is_empty()
            && let Some((path, is_len, lo, hi)) = g.bound_atom(env, a)
            && Gen::apply_bound(&mut types, &path, is_len, lo, hi, Edge::Constraint)
        {
            continue;
        }
        residual.push((*a, env.clone()));
    }
    for (a, env) in &inv_conj {
        if let Some((path, is_len, lo, hi)) = g.bound_atom(env, a) {
            let leaf = Edge::Invariant(leaf_name(&path).into());
            Gen::apply_bound(&mut types, &path, is_len, lo, hi, leaf);
        }
    }
    // Init's values, when Init enumerates before a layout, so an open integer bound covers them
    let init_cvs: HashMap<String, Vec<CV>> = match &init_vals {
        Some(m) => m.clone(),
        None => g
            .enumerate(
                init_ast,
                &None,
                Cx {
                    init: true,
                    ..Default::default()
                },
            )
            .map(|brs| {
                let mut m: HashMap<String, Vec<CV>> = HashMap::new();
                for b in &brs {
                    for (n, x) in &b.assigns {
                        if let V::C(c) = x {
                            m.entry(n.clone()).or_default().push(c.clone());
                        }
                    }
                }
                m
            })
            .unwrap_or_default(),
    };
    // while the invariant bounds are still claimed, so an initial state past one is encoded
    // and reported as the violation TLC reports, whatever the CONSTRAINT
    for (n, t) in &mut types {
        if let Some(vals) = init_cvs.get(n) {
            t.fit_init(int_bits, n, vals, &mut notes);
        }
    }
    // a CONSTRAINT conjunct checked at run time prunes a successor before its invariants
    // are checked, where TLC checks them first; a successor widened past an invariant bound
    // could then be pruned and its violation missed, so the bounds stay as written (or as
    // far as Init's values) and such a successor stops the run as an overflow
    if !residual.is_empty() {
        types.iter_mut().for_each(|(_, t)| t.unclaim());
    }
    for (n, t) in &mut types {
        t.close(int_bits, n, &mut notes).map_err(e)?;
        // after `close`, so the slack an open side gets still counts from the invariant's
        // bound rather than from past it
        t.widen(int_bits, reach, &mut notes);
    }
    let type_lines: Vec<String> = types
        .iter()
        .map(|(n, t)| format!("{n}: {}", describe(t)))
        .collect();
    g.layout = Some(Layout::build(&types).map_err(e)?);

    let canon = match &cfg.symmetry {
        None => None,
        Some(n) => {
            let d = g
                .defs
                .get(n.as_str())
                .ok_or(eyre!("no SYMMETRY definition {n}"))?;
            let mut gens = Vec::new();
            g.sym_gens(&None, &d.body, &mut gens)
                .map_err(|m| eyre!("SYMMETRY {n}: {m}"))?;
            let group = sym::group(&gens).map_err(e)?;
            notes.push(format!(
                "SYMMETRY {n}: fingerprints the least of each state's {} images",
                group.len() + 1
            ));
            Some(sym::canon_src(g.layout.as_ref().unwrap(), &group).map_err(e)?)
        }
    };

    // Init: constant, enumerated now
    let init_brs = g
        .enumerate(
            init_ast,
            &None,
            Cx {
                init: true,
                ..Default::default()
            },
        )
        .map_err(e)?;
    let mut init = Vec::new();
    // Init's branches can repeat a state, and Init is a set of states: kept once, in the
    // order first reached, so the search finds the same levels and a simulation picks each
    // initial state as often as any other
    let mut seen = HashSet::new();
    let lay = g.layout.as_ref().unwrap();
    for b in &init_brs {
        if !b.pre.is_empty() || !b.post.is_empty() {
            bail!("Init has a guard that is not constant");
        }
        let mut words = vec![0u64; lay.words];
        let mut cx = Cx {
            init: true,
            assigns: b.assigns.clone(),
            ..Default::default()
        };
        // an Init that fails an Assert or a range check is a TLC error, not a state
        if let Some((c, _)) = b.checks.first() {
            bail!("Init raises a check that may fail: {c}");
        }
        let mut ok = true;
        for c in &cfg.constraints {
            let d = g.defs[c.as_str()];
            match g.ev(&mut cx, &None, &d.body).map_err(e)? {
                V::C(CV::Bool(x)) => ok &= x,
                v => bail!("constraint {c} on an initial state is not constant: {v:?}"),
            }
        }
        if let Some((c, _)) = cx.checks.first() {
            bail!("a CONSTRAINT on an initial state raises a check that may fail: {c}");
        }
        for (n, _) in &lay.vars {
            if !matches!(b.assigns.get(n), Some(V::C(_))) {
                bail!("Init leaves {n} unassigned or not constant")
            }
        }
        // an initial state the CONSTRAINT prunes need not fit bounds the CONSTRAINT set, but
        // TLC still checks the invariants on it
        if !ok {
            let invs = cfg
                .invariants
                .iter()
                .map(|n| (n.clone(), &g.defs[n.as_str()].body, None))
                .chain(prop_invs.iter().cloned());
            for (n, p, env) in invs {
                let mut cx = Cx {
                    init: true,
                    assigns: b.assigns.clone(),
                    ..Default::default()
                };
                let held = g.ev(&mut cx, &env, p);
                if !matches!(held, Ok(V::C(CV::Bool(true)))) || !cx.checks.is_empty() {
                    bail!(
                        "invariant {n} may fail on an initial state the CONSTRAINT prunes, which TLC still checks"
                    );
                }
            }
            continue;
        }
        for (n, l) in &lay.vars {
            let Some(V::C(v)) = b.assigns.get(n) else {
                unreachable!()
            };
            g.pack_const(l, v, &mut words).map_err(e)?;
        }
        if seen.insert(words.clone()) {
            init.push(words);
        }
    }

    // Next: one slot per branch
    let mut cx = Cx::on("s");
    // TLC names Next's actions after the cfg's NEXT until it splits Next at another operator
    if let (None, Some(n)) = (&cfg.spec, &cfg.next) {
        cx.act.enter(n);
    }
    let brs = g.enumerate(next_ast, &None, cx).map_err(e)?;
    let mut slots = Vec::new();
    let mut incomplete = Vec::new();
    let mut failing = Vec::new();
    let mut probes = BTreeSet::new();
    for mut b in brs {
        // TLC raises an error before evaluating the guards after it, so an error that precedes
        // some of the branch's guards gets a slot of its own under only the guards before it
        let full = (b.pre.len(), b.post.len(), b.family.len());
        let mut at: BTreeMap<(usize, usize, usize), Vec<String>> = BTreeMap::new();
        for (ok, np, nq, nf) in &b.err_at {
            if b.dead || (*np, *nq, *nf) != full {
                at.entry((*np, *nq, *nf)).or_default().push(ok.clone());
            }
        }
        for ((np, nq, nf), oks) in at {
            let fkey: Vec<(String, String, String)> = b.family[..nf]
                .iter()
                .map(|l| (l.cur.clone(), l.has.clone(), l.next.clone()))
                .collect();
            let key = (
                b.pre[..np].to_vec(),
                b.post[..nq].to_vec(),
                fkey,
                oks.clone(),
            );
            if !probes.insert(key) {
                continue;
            }
            let mut p = b.clone();
            p.pre.truncate(np);
            p.post.truncate(nq);
            p.family.truncate(nf);
            p.checks = oks.into_iter().map(|c| (c, stage::Kind::Error)).collect();
            p.mult.clear();
            p.probe = true;
            // a family slot's guards over a loop level hold for some iterations only, so
            // they leave the enabled mask for the builder
            if !p.family.is_empty() {
                let (dep, pre): (Vec<String>, Vec<String>) = std::mem::take(&mut p.pre)
                    .into_iter()
                    .partition(|c| p.family.iter().any(|l| emit::reads(&p.stmts, c, &l.cur)));
                p.pre = pre;
                p.post.splice(0..0, dep);
            }
            slots.push(Slot {
                label: format!("{} (error before a later guard)", b.label.join(" ")),
                cx: p,
                writes: Vec::new(),
            });
        }
        if b.dead {
            continue;
        }
        let mut writes = Vec::new();
        let label = b.label.join(" ");
        let lay = g.layout.as_ref().unwrap();
        let mut missing = Vec::new();
        for (n, l) in &lay.vars {
            match b.assigns.get(n).cloned() {
                Some(v) => g.write_lay(&mut b, l, &v, &mut writes).map_err(e)?,
                None => missing.push(n.clone()),
            }
        }
        if b.ghost {
            // A's successor in `A \\cdot B`: generated, then dropped like a constrained state,
            // which also keeps it from being a deadlock; errors evaluating A come first
            writes.clear();
            b.checks.push(("false".into(), stage::Kind::Constrained));
        } else if let Some(m) = &b.failed {
            // TLC raises the error before the successor exists, so the slot writes nothing and
            // no ACTION_CONSTRAINT applies
            failing.push(format!("{label} ({m})"));
            writes.clear();
        } else if !missing.is_empty() {
            // TLC reports a successor that leaves a variable unspecified as an error, so the
            // slot stops the run once its guards hold, before any CONSTRAINT could prune it
            incomplete.push(format!("{label} ({})", missing.join(", ")));
            b.checks.clear();
            b.checks.push(("false".into(), stage::Kind::Overflow));
            writes.clear();
        } else {
            // an ACTION_CONSTRAINT prunes the transition as a CONSTRAINT prunes the state; its
            // unprimed variables are the source state's, even after a composition
            if b.over.take().is_some() {
                b.src = Some("s");
                b.memo.clear();
            }
            for n in &cfg.action_constraints {
                let d = g
                    .defs
                    .get(n.as_str())
                    .ok_or(eyre!("no action constraint {n}"))?;
                let r = g
                    .ev(&mut b, &None, &d.body)
                    .map_err(|m| eyre!("ACTION_CONSTRAINT {n}: {m}"))?;
                // an Assert in the constraint is already a Kind::Error check, which fires before
                // the pruning; encoding checks stay after it, since TLC has no encoding
                match r {
                    V::C(CV::Bool(true)) => {}
                    V::C(CV::Bool(false)) => {
                        b.checks.push(("false".into(), stage::Kind::Constrained))
                    }
                    V::B(c) => g.check(&mut b, c, stage::Kind::Constrained),
                    v => bail!("ACTION_CONSTRAINT {n} is not a boolean: {v:?}"),
                }
            }
        }
        // a family slot's guards over the subset it is at hold for some subsets only, so
        // they leave the enabled mask for the builder
        if !b.family.is_empty() {
            let (dep, pre): (Vec<String>, Vec<String>) = std::mem::take(&mut b.pre)
                .into_iter()
                .partition(|c| b.family.iter().any(|l| emit::reads(&b.stmts, c, &l.cur)));
            b.pre = pre;
            b.post.splice(0..0, dep);
        }
        slots.push(Slot {
            label,
            cx: b,
            writes,
        });
    }
    if !incomplete.is_empty() {
        notes.push(format!(
            "{} slots leave a variable unassigned and stop the run if enabled, as TLC does: {}",
            incomplete.len(),
            incomplete.join("; ")
        ));
    }
    if g.cdot {
        notes.push(
            "\\cdot follows TLC run with -Dtlc2.tool.impl.Tool.cdot=true; without it TLC reports an error"
                .into(),
        );
    }
    if !failing.is_empty() {
        notes.push(format!(
            "{} slots raise an evaluation error and stop the run if enabled, as TLC does: {}",
            failing.len(),
            failing.join("; ")
        ));
    }
    if !cfg.action_constraints.is_empty() {
        notes.push(format!(
            "ACTION_CONSTRAINT {} prunes transitions after they are generated",
            cfg.action_constraints.join(", ")
        ));
    }

    let residual = if residual.is_empty() {
        None
    } else {
        let mut cx = Cx::on("t");
        let mut parts = Vec::new();
        for (a, env) in &residual {
            match g.ev(&mut cx, env, a).map_err(e)? {
                V::C(CV::Bool(true)) => {}
                V::C(CV::Bool(false)) => parts.push("false".to_string()),
                V::B(c) => parts.push(c),
                v => bail!("constraint is not a boolean: {v:?}"),
            }
        }
        notes.push(format!(
            "{} CONSTRAINT conjuncts are checked on each successor, not as bounds",
            residual.len()
        ));
        // a check raised while evaluating the constraint stops the run, as TLC's error
        // would, rather than pruning the successor
        let ovf: Vec<String> = cx.checks.iter().map(|(c, _)| format!("({c})")).collect();
        let join = |xs: &[String]| {
            if xs.is_empty() {
                "true".to_string()
            } else {
                xs.join(" && ")
            }
        };
        Some((cx.stmts, join(&parts), join(&ovf)))
    };

    let mut cx = Cx::on("s");
    let mut each = Vec::new();
    let invs = cfg
        .invariants
        .iter()
        .map(|n| (n.clone(), &g.defs[n.as_str()].body, None))
        .chain(prop_invs.iter().cloned())
        .collect::<Vec<_>>();
    for (n, body, env) in invs {
        // the checks this invariant raises are its own, so a failed one names it; a value an
        // earlier invariant cached keeps that one's checks, which run first anyway
        let first = cx.checks.len();
        cx.check_floor = first;
        let value = match g.ev(&mut cx, &env, body) {
            // an error TLC raises evaluating it wherever it is checked, which stops the run
            // as TLC's does, after the invariants before it pass
            Err(m) if m.starts_with(cv::EVAL_ERROR) => {
                cx.checks.truncate(first);
                cx.checks.push(("false".into(), stage::Kind::Error));
                V::C(CV::Bool(true))
            }
            v => v.map_err(|m| eyre!("invariant {n}: {m}"))?,
        };
        let holds = match value {
            V::C(CV::Bool(true)) => "true".to_string(),
            V::C(CV::Bool(false)) => "false".to_string(),
            V::B(c) => c,
            v => bail!("invariant {n} is not a boolean: {v:?}"),
        };
        let (mut errors, mut overflows) = (Vec::new(), Vec::new());
        for (c, k) in &cx.checks[first..] {
            match k {
                stage::Kind::Error => errors.push(format!("({c})")),
                _ => overflows.push(format!("({c})")),
            }
        }
        each.push(Invariant {
            name: n,
            holds,
            errors,
            overflows,
        });
    }
    // a check raised while evaluating an invariant stops the run rather than passing silently:
    // a failed Assert as the error TLC reports, a value outside the encoding as an overflow
    if !cx.checks.is_empty() {
        notes.push(format!(
            "{} checks raised in the INVARIANTs stop the run if they fail",
            cx.checks.len()
        ));
    }
    let invariants = Invariants {
        stmts: cx.stmts,
        each,
    };

    let (live, live_notes) = live
        .lower(&g, canon.is_some())
        .map_err(|m| eyre!("{m} (--skip-liveness checks safety only)"))?;
    notes.extend(live_notes);

    // TLC counts the distinct initial states as generated (ModelChecker.java sets the count
    // to its fingerprint set's size after Init), while Init's branches can repeat a state, as
    // the disjuncts of a P => Q that both hold do
    let init_generated = init_brs
        .iter()
        .map(|b| {
            lay.vars
                .iter()
                .map(|(n, _)| format!("{:?}", b.assigns.get(n)))
                .collect::<Vec<_>>()
        })
        .collect::<BTreeSet<_>>()
        .len();
    // a POSTCONDITION changes no code either; TLC resolves its name before the run
    postcond::check_names(&g, &cfg.postconditions, &levels).map_err(e)?;
    // the ALIAS changes no code, but one the stager cannot fold is refused now rather than
    // when a trace is printed, tried on an initial state stepping to itself. What it gives
    // there, a `_format` included, is left to the trace's own steps, whose successors differ
    if let Some(n) = &cfg.alias {
        let a = alias::Alias::new(&g, n, &levels).map_err(e)?;
        let consts = |b: &Cx| -> Option<BTreeMap<String, CV>> {
            g.vars
                .iter()
                .map(|v| match b.assigns.get(v)? {
                    V::C(c) => Some((v.clone(), c.clone())),
                    _ => None,
                })
                .collect()
        };
        if let Some(s) = init_brs.iter().find_map(consts) {
            a.eval(&g, &s, &s).map_err(e)?;
        }
    }
    let model = Model {
        layout: g.layout.take().unwrap(),
        init,
        init_generated,
        slots,
        residual,
        invariants,
        check_deadlock: cfg.check_deadlock,
        canon,
        live,
    };
    notes.extend(g.builtins.take_notes());
    let report = Report {
        spec: args.spec.display().to_string(),
        cfg: args.cfg.display().to_string(),
        notes,
        types: type_lines,
        io: g.builtins.take_io(),
    };
    Ok((model, report))
}

/// The generation rounds never stopped widening an inferred universe, with `leaves` the
/// integer leaves typed as enums of the other values Next stores
#[derive(Debug)]
struct StillWidening {
    leaves: BTreeSet<String>,
}

impl std::fmt::Display for StillWidening {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("inferred types still widening after 64 rounds")
    }
}

impl std::error::Error for StillWidening {}

/// The order TLC interns names in: the cfg's string and model values, which TLC reads before
/// the spec, then the modules' identifiers and strings
fn tlc_order(args: &Args, sources: &Sources) -> stage::TlcOrder {
    fn values(v: &cfg::Value, out: &mut Vec<String>) {
        match v {
            cfg::Value::Str(s) | cfg::Value::Model(s) => out.push(s.clone()),
            cfg::Value::Set(xs) => xs.iter().for_each(|x| values(x, out)),
            cfg::Value::Int(_) | cfg::Value::Bool(_) => {}
        }
    }
    let mut names = Vec::new();
    if let Ok(c) = warpspec_syntax::cfg::parse_file(&args.cfg) {
        for k in &c.constants {
            match k {
                warpspec_syntax::cfg::Constant::Value { value, .. } => values(value, &mut names),
                warpspec_syntax::cfg::Constant::Point { args, value, .. } => {
                    args.iter().for_each(|a| values(a, &mut names));
                    values(value, &mut names);
                }
                _ => {}
            }
        }
    }
    stage::TlcOrder::new(names.into_iter().chain(sources.names.iter().cloned()))
}

/// Generation failed with `leaves`, integer leaves, typed as enums of the other values Next
/// stores
#[derive(Debug)]
struct Promoted {
    leaves: BTreeSet<String>,
    cause: color_eyre::eyre::Report,
}

impl std::fmt::Display for Promoted {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:#}", self.cause)
    }
}

impl std::error::Error for Promoted {}

/// Generates the model. A leaf Init gives integers that Next also gives a model value or a
/// string is typed as an enum of every value it stores, which only settles when Next's
/// arithmetic on it does: a counter guarded by `x < 3` adds `x + 1` for every member, since
/// staging does not see the guard. When the rounds never settle, or generation fails, say
/// because Next also stores an integer of a range too wide to list there, every such leaf
/// stays an integer, so storing a value of another kind there stops the run as an
/// overflow. Then each is typed as an enum again where the model still generates, so only
/// the leaves whose enum fails stay integers
fn generate(args: &Args) -> Result<(Model, Report)> {
    let first = match generate_rounds(args) {
        Err(e) => e,
        out => return out,
    };
    let (leaves, why) = if let Some(w) = first.downcast_ref::<StillWidening>() {
        (
            w.leaves.clone(),
            "typing them as enums kept widening".to_string(),
        )
    } else if let Some(p) = first.downcast_ref::<Promoted>() {
        (
            p.leaves.clone(),
            format!("typing them as enums failed: {p}"),
        )
    } else {
        return Err(first);
    };
    if leaves.is_empty() {
        return Err(first);
    }
    let with = |stay: &BTreeSet<String>| Args {
        int_leaves: args.int_leaves.union(stay).cloned().collect(),
        ..args.clone()
    };
    let mut stay = leaves.clone();
    let mut out = match generate_rounds(&with(&stay)) {
        Ok(out) => out,
        // the enum's own failure, which the leaves staying integers did not get past
        Err(e) => {
            return match first.downcast::<Promoted>() {
                Ok(p) => Err(p.cause),
                Err(_) => Err(e),
            };
        }
    };
    for leaf in &leaves {
        let mut fewer = stay.clone();
        fewer.remove(leaf);
        if let Ok(o) = generate_rounds(&with(&fewer)) {
            stay = fewer;
            out = o;
        }
    }
    let names: Vec<&str> = stay.iter().map(String::as_str).collect();
    out.1.notes.push(format!(
        "{}: integer leaves that Next also stores other kinds of values into stay integers, so storing one stops the run as an overflow: {why}",
        names.join(", ")
    ));
    Ok(out)
}

/// Generates the model, regenerating while inferred universes or invariant bounds widen
fn generate_rounds(args: &Args) -> Result<(Model, Report)> {
    // inferred universes grow until no successor stores a value outside them
    let mut extra: BTreeMap<String, BTreeSet<CV>> = BTreeMap::new();
    let mut round = 0;
    let none = BTreeMap::new();
    let mut promoted = BTreeSet::new();
    let out = loop {
        stage::WIDEN.with(|w| w.borrow_mut().clear());
        stage::REACH.with(|r| r.borrow_mut().clear());
        let res = compile(args, &extra, &none, &mut promoted);
        let mut grew = false;
        for (t, x) in stage::WIDEN.with(|w| w.take()) {
            grew |= extra.entry(t).or_default().insert(x);
        }
        if !grew {
            let reach = stage::REACH.with(|r| r.take());
            if reach.is_empty() || res.is_err() {
                break res?;
            }
            // staged with every invariant bound as written, which every explored state is
            // inside, the successors reach `reach` past them; generating again with the
            // bounds widened that far encodes those successors so their violation is
            // checked. A value such a successor stores into an inferred universe, as
            // `seen' = {s'[2]}` does, grows it as before. The wider bounds can still fail a
            // check the first run passed, such as a symmetry whose keys widened apart; then
            // the bounds stay as written, and a successor past one stops the run as an
            // overflow, as before widening
            let mut wide_extra = extra.clone();
            let mut wide_round = 0;
            let wide = loop {
                stage::WIDEN.with(|w| w.borrow_mut().clear());
                let out = compile(args, &wide_extra, &reach, &mut BTreeSet::new());
                let mut grew = false;
                for (t, x) in stage::WIDEN.with(|w| w.take()) {
                    grew |= wide_extra.entry(t).or_default().insert(x);
                }
                wide_round += 1;
                if out.is_err() || !grew || wide_round > 64 {
                    break out.and_then(|o| {
                        if grew {
                            bail!("inferred types still widening after 64 rounds")
                        } else {
                            Ok(o)
                        }
                    });
                }
            };
            break match wide {
                Ok(out) => out,
                Err(e) => {
                    let (model, mut report) = res?;
                    report.notes.push(format!(
                        "invariant bounds kept as written, so a successor past one stops the run as an overflow: widening them failed: {e}"
                    ));
                    (model, report)
                }
            };
        }
        round += 1;
        if round > 64 {
            return Err(StillWidening { leaves: promoted }.into());
        }
    };
    Ok(out)
}

/// `--eval-alias`: each step of the trace states in `input` printed through the cfg's ALIAS,
/// written to `args.out`
fn eval_alias(args: &Args, input: &Path) -> Result<()> {
    let Front {
        modules,
        mut uses,
        cfg,
        scoped_values,
        cdot,
        levels,
        order,
        ..
    } = front(args)?;
    let g = new_gen(
        &modules,
        &mut uses,
        &cfg,
        &scoped_values,
        cdot,
        order,
        const_eval::Builtins::new(builtins_config(args, &cfg)?),
    );
    let name = cfg
        .alias
        .as_deref()
        .ok_or_else(|| eyre!("{} names no ALIAS", args.cfg.display()))?;
    let a = alias::Alias::new(&g, name, &levels).map_err(|m| eyre!(m))?;
    let models = alias::model_values(&g);
    let req: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(input)?)?;
    let mut states = Vec::new();
    for s in req["states"]
        .as_array()
        .ok_or(eyre!("no states in {}", input.display()))?
    {
        let s = s.as_object().ok_or(eyre!("a state is not an object"))?;
        if s.len() != g.vars.len() || !g.vars.iter().all(|v| s.contains_key(v)) {
            bail!(
                "a trace state gives the variables {:?}, not the spec's {:?}",
                s.keys().collect::<Vec<_>>(),
                g.vars
            );
        }
        let mut vals = Vec::new();
        for v in &g.vars {
            let text = s[v]
                .as_str()
                .ok_or(eyre!("{v} is not given as TLA+ text"))?;
            vals.push((
                v.clone(),
                alias::parse_value(text, &models).map_err(|m| eyre!("{v}: {m}"))?,
            ));
        }
        states.push(vals);
    }
    let map = |i: usize| -> Result<BTreeMap<String, CV>> {
        Ok(states
            .get(i)
            .ok_or(eyre!("no state {i}"))?
            .iter()
            .cloned()
            .collect())
    };
    let mut steps = Vec::new();
    for st in req["steps"]
        .as_array()
        .ok_or(eyre!("no steps in {}", input.display()))?
    {
        let ix = |k: usize| -> Result<usize> {
            st.get(k)
                .and_then(serde_json::Value::as_u64)
                .map(|i| i as usize)
                .ok_or(eyre!("a step is not [state, next state]"))
        };
        let (cur, next) = (ix(0)?, ix(1)?);
        // a state the ALIAS cannot be folded on prints its variables, and the rest keep theirs
        let out = a.step(&g, &map(cur)?, &map(next)?, &states[cur]);
        steps.push(out);
    }
    std::fs::write(
        &args.out,
        serde_json::to_string(&serde_json::json!({"alias": a.name(), "steps": steps}))?,
    )?;
    Ok(())
}

/// `--eval-postcondition`: the cfg's POSTCONDITIONs evaluated after the run `input` describes,
/// written to `args.out`
fn eval_postcondition(args: &Args, input: &Path) -> Result<()> {
    let Front {
        modules,
        mut uses,
        cfg,
        scoped_values,
        cdot,
        order,
        ..
    } = front(args)?;
    let g = new_gen(
        &modules,
        &mut uses,
        &cfg,
        &scoped_values,
        cdot,
        order,
        const_eval::Builtins::new(builtins_config(args, &cfg)?),
    );
    g.builtins.set_post(postcond::read_run(
        input,
        &g,
        &args.spec,
        cfg.check_deadlock,
    )?);
    let out = postcond::eval_all(&g, &cfg.postconditions, &args.spec).map_err(|m| eyre!(m))?;
    std::fs::write(&args.out, serde_json::to_string(&out)?)?;
    Ok(())
}

/// Where `p` leads, to tell whether two paths name one file before either is written: the
/// file's canonical path when it exists, else its directory's joined with its name, so
/// `sub/../m.json` and `m.json` compare equal
fn file_identity(p: &Path) -> PathBuf {
    if let Ok(c) = p.canonicalize() {
        return c;
    }
    let dir = match p.parent() {
        Some(d) if !d.as_os_str().is_empty() => d,
        _ => Path::new("."),
    };
    match (dir.canonicalize(), p.file_name()) {
        (Ok(d), Some(name)) => d.join(name),
        _ => std::path::absolute(p).unwrap_or_else(|_| p.to_path_buf()),
    }
}

/// Removes an output an earlier run left at `p`, if there is one
fn remove_stale(p: &Path) -> Result<()> {
    match std::fs::remove_file(p) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
            bail!("remove the stale {}: {e}", p.display())
        }
        _ => Ok(()),
    }
}

/// Refuses outputs that would overwrite an input or each other, each `(flag, path)`
fn distinct_outputs(inputs: &[(&str, &Path)], outputs: &[(&str, &Path)]) -> Result<()> {
    for (i, (flag, path)) in outputs.iter().enumerate() {
        let id = file_identity(path);
        if let Some((other, _)) = inputs
            .iter()
            .chain(&outputs[..i])
            .find(|(_, p)| file_identity(p) == id)
        {
            bail!(
                "{flag} {} is the same file as {other}; give each output its own path",
                path.display()
            );
        }
    }
    Ok(())
}

/// The generator thread's stack. Staging recurses through several frames per nested operator
/// call, so a RECURSIVE operator `stage::MAX_CALL_DEPTH` levels deep needs far more than the
/// main thread's 8 MiB; the pages are only reserved until touched
const GEN_STACK: usize = 1 << 30;

/// Refuses a run whose outputs, the I/O record included, would overwrite SPEC, CFG or each
/// other
fn refuse_shared_outputs(args: &Args) -> Result<()> {
    let lowerings = lowerings(args);
    // a lowering writes its metadata beside its code
    let metas: Vec<PathBuf> = lowerings
        .iter()
        .map(|(_, p)| p.with_extension("json"))
        .collect();
    let mut outputs: Vec<(&str, &Path)> = vec![("OUT", args.out.as_path())];
    // the C lowering also writes the IR it was written from, which the CPU JIT loads
    let lirs: Vec<Option<PathBuf>> = lowerings
        .iter()
        .map(|(d, p)| (*d == Dialect::C).then(|| p.with_extension("lir")))
        .collect();
    for (((dialect, code), meta), lir) in lowerings.iter().zip(&metas).zip(&lirs) {
        let (flag, of_meta) = match dialect {
            Dialect::Msl => ("--emit-msl", "--emit-msl's metadata"),
            Dialect::Cuda => ("--emit-cuda", "--emit-cuda's metadata"),
            Dialect::C => ("--emit-c", "--emit-c's metadata"),
        };
        outputs.extend([(flag, code.as_path()), (of_meta, meta.as_path())]);
        if let Some(lir) = lir {
            outputs.push(("--emit-c's IR", lir.as_path()));
        }
    }
    outputs.extend(
        args.gpu_eligibility
            .as_deref()
            .map(|p| ("--gpu-eligibility", p)),
    );
    outputs.extend(args.io_record.as_deref().map(|p| ("--io-record", p)));
    distinct_outputs(&[("SPEC", &args.spec), ("CFG", &args.cfg)], &outputs)
}

fn main() -> Result<()> {
    color_eyre::install()?;
    let args = Args::parse();
    if let Some(input) = &args.eval_alias {
        distinct_outputs(
            &[
                ("SPEC", &args.spec),
                ("CFG", &args.cfg),
                ("--eval-alias", input),
            ],
            &[("OUT", &args.out)],
        )?;
        return eval_alias(&args, input);
    }
    if let Some(input) = &args.eval_postcondition {
        distinct_outputs(
            &[
                ("SPEC", &args.spec),
                ("CFG", &args.cfg),
                ("--eval-postcondition", input),
            ],
            &[("OUT", &args.out)],
        )?;
        return eval_postcondition(&args, input);
    }
    refuse_shared_outputs(&args)?;
    let lowerings = lowerings(&args);
    // the file lists one backend's blockers, so it cannot say which of two lowerings refused
    if args.gpu_eligibility.is_some() && lowerings.len() > 1 {
        bail!(
            "--gpu-eligibility lists one backend's blockers; pass one of --emit-msl, --emit-cuda and --emit-c"
        );
    }
    let worker = std::thread::Builder::new()
        .name("tla-gpu-gen".into())
        .stack_size(GEN_STACK)
        .spawn(move || run(&args))?;
    match worker.join() {
        Ok(r) => r,
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

/// Each GPU lowering asked for, with the path its code goes to
fn lowerings(args: &Args) -> Vec<(Dialect, &PathBuf)> {
    [
        (Dialect::Msl, &args.emit_msl),
        (Dialect::Cuda, &args.emit_cuda),
        (Dialect::C, &args.emit_c),
    ]
    .into_iter()
    .filter_map(|(d, p)| p.as_ref().map(|p| (d, p)))
    .collect()
}

fn run(args: &Args) -> Result<()> {
    let lowerings = lowerings(args);
    let (model, report) = generate(args).map_err(|e| {
        // TLC printed and wrote what the constants did before the ASSUME that failed
        if let Some(io) = const_eval::failed_io() {
            if !args.no_effects {
                for line in &io.printed {
                    eprintln!("print: {line}");
                }
            }
            if let Err(w) = perform_effects(args, &io) {
                eprintln!("note: {w}");
            }
        }
        // a refusal of an operator TLC evaluates for each state says where the spec calls it
        let msg = format!("{e}");
        match const_eval::refused_call(&msg).and_then(|op| locate::call_site(&args.spec, &op)) {
            Some(at) => eyre!("{msg} (at {at})"),
            None => e,
        }
    })?;
    // TLC prints and writes these before its search, once, so only the final round of
    // `generate` does
    perform_effects(args, &report.io)?;
    let src = emit::file(&model, &report);
    // past this size rustc takes many minutes or more; the usual cause is a set operation
    // over a runtime set that the prototype unrolls instead of lowering to a loop
    const MAX_BYTES: usize = 16 << 20;
    if src.len() > MAX_BYTES {
        // the liveness atoms restage the actions, so a model may fit without them
        let hint = if model.live.on() {
            " (--skip-liveness checks safety only)"
        } else {
            ""
        };
        bail!(
            "generated code is {} MB, over the {} MB limit: runtime set operations unroll per element{hint}",
            src.len() >> 20,
            MAX_BYTES >> 20
        );
    }
    std::fs::write(&args.out, &src)?;
    let spec_src = locate::Source::read(&args.spec);
    let name = args
        .out
        .file_stem()
        .map_or_else(|| "model".into(), |s| s.to_string_lossy());
    // each lowering's own blockers: what it refused or, when it lowered the model, the
    // PROPERTIES whose liveness pass that backend cannot run
    let mut refused: Vec<(Dialect, Vec<Blocker>)> = Vec::new();
    let described = (!lowerings.is_empty()).then(|| layout::describe(&model));
    for (dialect, path) in &lowerings {
        let described = described.as_ref().expect("described for every lowering");
        let lowered = match dialect {
            // a model library decodes its own counterexample states, so it needs the layout
            Dialect::C => match described {
                Ok(l) => warpspec_lir::lower_library(&src, &name, l),
                Err(e) => Err(Blocker::new(
                    Kind::UnsupportedConstruct,
                    format!(
                        "the state layout cannot be described for the model library's decoder: {e}"
                    ),
                    "none in the spec: report it with the spec",
                )),
            },
            d => warpspec_lir::lower_model(&src, &name, *d),
        };
        // a model the lowering refuses still checks on the CPU, and the blockers say why
        match lowered {
            Ok(low) => {
                std::fs::write(path, &low.code)?;
                // the IR only saves its readers a lowering, so a module the file cannot hold
                // leaves none, and they lower the Rust model themselves
                if *dialect == Dialect::C {
                    let lir = path.with_extension("lir");
                    match warpspec_lir::wire::to_string(&low.module, &src) {
                        Some(text) => std::fs::write(&lir, text)?,
                        None => remove_stale(&lir)?,
                    }
                }
                let mut meta = serde_json::to_value(&low.meta)?;
                // the state layout rides along, so a GPU backend decodes a counterexample
                // without compiling the Rust model's decoders; one the decoder cannot describe
                // costs only the GPU trace, never the GPU search
                match described
                    .as_ref()
                    .map_err(Clone::clone)
                    .and_then(|l| serde_json::to_value(l).map_err(|e| e.to_string()))
                {
                    Ok(l) => meta["layout"] = l,
                    Err(e) => meta["layout_error"] = e.into(),
                }
                std::fs::write(path.with_extension("json"), serde_json::to_string(&meta)?)?;
                let live = low.live_off.as_ref().map_or_else(Vec::new, |off| {
                    gpu::liveness(&model, spec_src.as_ref(), gpu::NoPass::Gpu(off))
                });
                refused.push((*dialect, live));
            }
            Err(b) => {
                // a caller that loads the paths must not find an earlier model's code there;
                // only the C lowering writes the IR, so only it removes a `.lir`
                let lir = (*dialect == Dialect::C).then(|| path.with_extension("lir"));
                for p in [path.to_path_buf(), path.with_extension("json")]
                    .into_iter()
                    .chain(lir)
                {
                    remove_stale(&p)?;
                }
                // a model library whose liveness atoms do not lower keeps the model off the
                // library, said once per PROPERTY; any other refusal stands alone, since the
                // liveness PROPERTIES would not lift it
                let bs = if *dialect == Dialect::C && b.kind == Kind::Liveness {
                    gpu::liveness(&model, spec_src.as_ref(), gpu::NoPass::Library(&b.reason))
                } else {
                    gpu::lowering(dialect.backend(), b, &model, spec_src.as_ref())
                };
                refused.push((*dialect, bs));
            }
        }
    }
    match &args.gpu_eligibility {
        Some(path) => {
            let mut blockers: Vec<Blocker> = refused.into_iter().flat_map(|(_, bs)| bs).collect();
            // with no lowering the backend is cuda-oxide, which has no liveness pass
            if lowerings.is_empty() {
                blockers = gpu::liveness(
                    &model,
                    spec_src.as_ref(),
                    gpu::NoPass::Gpu(&LiveOff::Backend),
                );
            }
            std::fs::write(
                path,
                serde_json::to_string(&serde_json::json!({ "blockers": blockers }))?,
            )?
        }
        None => {
            for (dialect, bs) in &refused {
                for b in bs {
                    eprintln!(
                        "note: the {} backend cannot check this model: {b}; {}",
                        dialect.backend(),
                        b.hint
                    );
                }
            }
        }
    }
    eprintln!(
        "{}: {} words, {} slots, {} initial states, deadlock check {}, {} liveness checks",
        args.out.display(),
        model.layout.words,
        model.slots.len(),
        model.init.len(),
        model.check_deadlock,
        model.live.checks.len()
    );
    for n in &report.notes {
        eprintln!("note: {n}");
    }
    // after the summary line, which tools read first
    if !args.no_effects {
        for line in &report.io.printed {
            eprintln!("print: {line}");
        }
    }
    for e in &report.io.effects {
        eprintln!("effects: {e}");
    }
    Ok(())
}

/// Applies the cfg's `x <-[M] y`: a definition of x that module M makes (directly or through an
/// INSTANCE of M) becomes y, and when M defines no x, such as a built-in Nat it reads, M's own
/// definitions read y wherever they name x
fn scope_subst(modules: &mut [Module], m: &str, x: &str, y: &str) -> Result<()> {
    use std::rc::Rc;
    use warpspec_syntax::lower::Def;
    // (module index, def index, name in its own module) of every definition M made
    let mut owned = Vec::new();
    for (i, md) in modules.iter().enumerate() {
        for (j, d) in md.defs.iter().enumerate() {
            match md.origins.get(&d.name) {
                Some((om, on)) if om == m => owned.push((i, j, on.clone())),
                None if md.name == m => owned.push((i, j, d.name.clone())),
                _ => {}
            }
        }
    }
    if owned.is_empty() {
        bail!("CONSTANT {x} <-[{m}] {y}: no module {m} is loaded");
    }
    let defines = owned.iter().any(|(_, _, n)| n == x);
    for (i, j, n) in owned {
        let d = modules[i].defs[j].clone();
        let body = if defines {
            if n != x {
                continue;
            }
            if d.params.iter().any(|p| p == y) {
                bail!("CONSTANT {x} <-[{m}] {y}: {} binds {y} itself", d.name);
            }
            if d.params.is_empty() {
                Ast::Ident(y.to_string())
            } else {
                Ast::Apply(
                    y.to_string(),
                    d.params.iter().map(|p| Ast::Ident(p.clone())).collect(),
                )
            }
        } else {
            if d.params.iter().any(|p| p == x || p == y) {
                bail!(
                    "CONSTANT {x} <-[{m}] {y}: {} binds {x} or {y} itself",
                    d.name
                );
            }
            rename(&d.body, x, y).map_err(|w| eyre!("CONSTANT {x} <-[{m}] {y}: {w}"))?
        };
        modules[i].defs[j] = Rc::new(Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body,
        });
    }
    Ok(())
}

/// `a` with every free use of the name x renamed y; a binder of x inside is refused, and so is
/// one of y, which would capture the y the cfg means
fn rename(a: &Ast, x: &str, y: &str) -> std::result::Result<Ast, String> {
    let named = |n: &str| n == x || n == y;
    let shadows = match a {
        Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => {
            bs.iter().any(|b| b.names.iter().any(|n| named(n)))
        }
        Ast::Choose(b, _) | Ast::SetFilter(b, _) => b.names.iter().any(|n| named(n)),
        Ast::Lambda(ps, _) => ps.iter().any(|p| named(p)),
        Ast::Let(ds, _) => ds
            .iter()
            .any(|d| named(&d.name) || d.params.iter().any(|p| named(p))),
        _ => false,
    };
    if shadows {
        return Err(format!(
            "a binder of {x} or {y} inside would change what it names"
        ));
    }
    let mut err = None;
    let out = match a {
        Ast::Ident(n) if n == x => Ast::Ident(y.to_string()),
        Ast::Apply(n, args) if n == x => Ast::Apply(
            y.to_string(),
            args.iter()
                .map(|e| {
                    rename(e, x, y).unwrap_or_else(|w| {
                        err.get_or_insert(w);
                        e.clone()
                    })
                })
                .collect(),
        ),
        _ => warpspec_syntax::lower::map_children(a, &mut |e| {
            rename(e, x, y).unwrap_or_else(|w| {
                err.get_or_insert(w);
                e.clone()
            })
        }),
    };
    match err {
        Some(w) => Err(w),
        None => Ok(out),
    }
}

/// The type of `v \in SUBSET Seq(S)` when invariant conjuncts `\A x \in v : Len(x) op k`
/// bound its members' lengths: a bitset over the sequences of S of those lengths. A member
/// outside them cannot be encoded and stops the run, as for any bound an invariant gives
fn bounded_seq_subset<'a>(
    g: &Gen<'a>,
    inv_conj: &[(&'a Ast, Env<'a>)],
    v: &str,
    s: &CV,
) -> std::result::Result<Option<Ty>, String> {
    let CV::Sym(sub) = s else { return Ok(None) };
    let cv::Sym::Subset(CV::Sym(seq)) = &**sub else {
        return Ok(None);
    };
    let cv::Sym::Seq(elem) = &**seq else {
        return Ok(None);
    };
    let (mut lo, mut hi) = (0i64, None::<i64>);
    for (a, env) in inv_conj {
        let Ast::Quant(true, bounds, body) = a else {
            continue;
        };
        let [b] = bounds.as_slice() else { continue };
        let ([x], false, Ast::Ident(set)) = (b.names.as_slice(), b.tuple, &b.set) else {
            continue;
        };
        if set != v || stage::lookup(env, v).is_some() {
            continue;
        }
        let Ast::Bin(op, l, r) = &**body else {
            continue;
        };
        let is_len = |a: &Ast| matches!(a, Ast::Apply(n, xs) if n == "Len" && matches!(xs.as_slice(), [Ast::Ident(y)] if y == x));
        let (op, k) = match (is_len(l), is_len(r)) {
            (true, false) => (*op, &**r),
            (false, true) => (
                match *op {
                    "<" => ">",
                    ">" => "<",
                    "<=" | "=<" | "\\leq" => ">=",
                    ">=" | "\\geq" => "<=",
                    o => o,
                },
                &**l,
            ),
            _ => continue,
        };
        let Ok(V::C(CV::Int(k))) = g.ev(&mut Cx::default(), env, k) else {
            continue;
        };
        let (l2, h2) = match op {
            "<" => (None, Some(k - 1)),
            "<=" | "=<" | "\\leq" => (None, Some(k)),
            ">" => (Some(k + 1), None),
            ">=" | "\\geq" => (Some(k), None),
            "=" => (Some(k), Some(k)),
            _ => continue,
        };
        lo = lo.max(l2.unwrap_or(0));
        hi = match (hi, h2) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
    }
    let Some(hi) = hi else { return Ok(None) };
    // every length up to hi is staged, so a bound past what a bitset can hold is refused first
    if hi > ty::MAX_SET_BITS as i64 {
        return Err(format!(
            "{v}: its members' lengths reach {hi}, past the {} a bitset can hold",
            ty::MAX_SET_BITS
        ));
    }
    let es = elem.elems()?;
    let mut all = Vec::new();
    let mut layer: Vec<Vec<CV>> = vec![vec![]];
    for n in 0..=hi {
        if n >= lo {
            all.extend(layer.iter().map(|t| CV::Tup(t.clone())));
        }
        if n == hi {
            break;
        }
        if all.len() > ty::MAX_SET_BITS || layer.len() * es.len() > ty::MAX_SET_BITS {
            return Err(format!(
                "{v}: the sequences its members' length bounds allow are over {} values",
                ty::MAX_SET_BITS
            ));
        }
        layer = layer
            .iter()
            .flat_map(|t| {
                es.iter().map(move |x| {
                    let mut t = t.clone();
                    t.push(x.clone());
                    t
                })
            })
            .collect();
    }
    Ty::of_set(&CV::Sym(Box::new(cv::Sym::Subset(CV::set(all))))).map(Some)
}

/// The name `Ty::claimed` gives the leaf at `path`
fn leaf_name((var, path): &(String, Vec<Step>)) -> String {
    let mut out = var.clone();
    for s in path {
        match s {
            Step::Key(k) => out.push_str(&format!("[{k}]")),
            Step::Field(f) => out.push_str(&format!(".{f}")),
        }
    }
    out
}

/// The constant set an invariant conjunct confines `v` to: `v \in S` gives S, `v \subseteq S`
/// gives SUBSET S, `v = e` gives {e}, and a disjunction of those gives their union
fn type_set<'a>(g: &Gen<'a>, env: &Env<'a>, v: &str, a: &'a Ast) -> Option<CV> {
    let is_v = |l: &Ast| matches!(l, Ast::Ident(x) if x == v);
    let mut cx = Cx::default();
    match a {
        Ast::Bin("\\in", l, r) if is_v(l) => match g.ev(&mut cx, env, r) {
            Ok(V::C(s)) => Some(s),
            _ => None,
        },
        Ast::Bin("\\subseteq", l, r) if is_v(l) => match g.ev(&mut cx, env, r) {
            Ok(V::C(s)) => Some(CV::Sym(Box::new(cv::Sym::Subset(s)))),
            _ => None,
        },
        Ast::Bin("=", l, r) if is_v(l) => match g.ev(&mut cx, env, r) {
            Ok(V::C(x)) => Some(CV::set(vec![x])),
            _ => None,
        },
        Ast::Or(xs) => {
            let mut out = Vec::new();
            for x in xs {
                // every disjunct must confine v, or the union is not a bound
                out.extend(type_set(g, env, v, x)?.elems().ok()?);
            }
            Some(CV::set(out))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{Args, Report, compile, distinct_outputs, generate, refuse_shared_outputs};
    use crate::ty::{Edge, Past, Reach, Ty};
    use clap::Parser;
    use std::collections::{BTreeMap, BTreeSet};
    use std::rc::Rc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// f[a] and f[b] get different integer encodings from the invariant, so permuting a and
    /// b can't copy bits between them; TLC counts 3/7/1 here, and copying gave 4/8/1
    #[test]
    fn symmetry_refuses_fields_with_different_encodings() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../specs/regress");
        let out = std::env::temp_dir().join("tla-gpu-gen-symbounds.rs");
        let args = Args::parse_from([
            "tla-gpu-gen",
            &format!("{dir}/SymBounds.tla"),
            &format!("{dir}/SymBounds.cfg"),
            out.to_str().unwrap(),
        ]);
        let err = compile(
            &args,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &mut BTreeSet::new(),
        )
        .err()
        .expect("SymBounds must be refused");
        assert!(
            format!("{err:?}").contains("its type differs from its symmetric image's"),
            "{err:?}"
        );
    }

    /// With Strict TRUE, the lemma G(Succ)!Grows fails for the graph with no edges, and TLC
    /// stops on the false ASSUME; with Strict FALSE it holds and TLC finds no state
    #[test]
    fn parameterized_instance_assume_is_staged() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../specs/regress");
        let run = |cfg: &str| {
            let out = std::env::temp_dir().join(format!("tla-gpu-gen-{cfg}.rs"));
            let args = Args::parse_from([
                "tla-gpu-gen",
                &format!("{dir}/ParamAssume.tla"),
                &format!("{dir}/{cfg}.cfg"),
                out.to_str().unwrap(),
            ]);
            compile(
                &args,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &mut BTreeSet::new(),
            )
        };
        let err = run("ParamAssumeFalse")
            .err()
            .expect("a false ASSUME must be refused");
        assert!(format!("{err:?}").contains("ASSUME 1 is false"), "{err:?}");
        let (model, _) = run("ParamAssume").expect("a true ASSUME generates");
        assert_eq!((model.init.len(), model.init_generated), (0, 0));
        assert!(model.slots.is_empty());
    }

    /// Init's overlapping disjuncts give each initial state once, in the order first reached,
    /// so a simulation picks each as often as any other
    #[test]
    fn init_keeps_each_state_once() {
        let dir = std::env::temp_dir().join(format!("tla-gpu-gen-initdup-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("InitDup.tla"),
            "---- MODULE InitDup ----\nEXTENDS Naturals\nVARIABLE x\nInit == (x \\in 0..1) \\/ (x \\in 1..2)\nNext == x' = x\n====\n",
        )
        .unwrap();
        std::fs::write(dir.join("InitDup.cfg"), "INIT Init\nNEXT Next\n").unwrap();
        let args = Args::parse_from([
            "tla-gpu-gen",
            dir.join("InitDup.tla").to_str().unwrap(),
            dir.join("InitDup.cfg").to_str().unwrap(),
            dir.join("out.rs").to_str().unwrap(),
        ]);
        let (model, _) = compile(
            &args,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &mut BTreeSet::new(),
        )
        .expect("InitDup generates");
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!((model.init.len(), model.init_generated), (3, 3));
        assert_eq!(
            model
                .init
                .iter()
                .collect::<std::collections::HashSet<_>>()
                .len(),
            3,
            "{:?}",
            model.init
        );
    }

    /// Specs SANY accepts that the tla-mc front end refused now generate: SanyFront has a proof
    /// after a named theorem, Bitwise's infix `|`, non-ASCII strings and a nested module, and a
    /// module may write `\\cdot` and define its own `\\oslash`, which `\\cdot` used to be read as
    #[test]
    fn specs_only_sany_reads_generate() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../specs/regress");
        let out = std::env::temp_dir().join("tla-gpu-gen-sanyfront.rs");
        let args = Args::parse_from([
            "tla-gpu-gen",
            &format!("{dir}/SanyFront.tla"),
            &format!("{dir}/SanyFront.cfg"),
            out.to_str().unwrap(),
        ]);
        let (model, report) = compile(
            &args,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &mut BTreeSet::new(),
        )
        .expect("SanyFront generates");
        assert_eq!(model.init.len(), 1);
        assert!(
            report.types.iter().any(|t| t == "tag: enum of 2"),
            "{:?}",
            report.types
        );
        let both = compile_main(
            "cdotoslash",
            &[(
                "Main",
                "EXTENDS Naturals\nVARIABLE x\na \\oslash b == a + b\nA == x' = x \\oslash 1\nInit == x = 0\nNext == x < 2 /\\ (A \\cdot A)",
            )],
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        assert!(both.is_ok(), "{both:?}");
    }

    /// The generator evaluates ASSUMEs, so each case compiles only if it reads the instance as
    /// TLC does; the wrong reading makes the ASSUME false
    #[test]
    fn nested_names_stay_apart() {
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let leaf = (
            "Leaf",
            "EXTENDS Naturals\nCONSTANTS a, b, C\nValue == a + C",
        );
        let middle = (
            "Middle",
            "CONSTANT C\nP(a, b) == INSTANCE Leaf\nOuter == P(2, 3)!Value",
        );
        let main = |want: u32| {
            format!(
                "VARIABLE x\nP(a) == INSTANCE Middle WITH C <- a\nASSUME P(1)!Outer = {want}\nInit == x = 0\nNext == UNCHANGED x"
            )
        };
        // TLC: C is the outer argument 1, so Outer is 2 + 1
        let right = compile_main("nestedparam", &[leaf, middle, ("Main", &main(3))], cfg);
        assert!(right.is_ok(), "{right:?}");
        let wrong = compile_main("nestedparam", &[leaf, middle, ("Main", &main(4))], cfg);
        assert!(wrong.is_err());
        // TLC reads ValB as 2, from B's own Inner
        let a = (
            "A",
            "---- MODULE Inner ----\nValue == 1\n====\nIA == INSTANCE Inner\nValA == IA!Value",
        );
        let b = (
            "B",
            "---- MODULE Inner ----\nValue == 2\n====\nIB == INSTANCE Inner\nValB == IB!Value",
        );
        let main = (
            "Main",
            "EXTENDS A, B\nVARIABLE x\nASSUME ValA = 1 /\\ ValB = 2\nInit == x = 0\nNext == UNCHANGED x",
        );
        let shared = compile_main("nestedname", &[a, b, main], cfg).unwrap_err();
        assert!(
            shared
                .to_string()
                .contains("two loaded modules are named Inner"),
            "{shared}"
        );
        // TLC: Inner's C is A's LOCAL C, 1, not Main's
        let a = (
            "A",
            "LOCAL C == 1\n---- MODULE Inner ----\nValue == C\n====",
        );
        let main = (
            "Main",
            "EXTENDS A\nVARIABLE x\nC == 2\nI == INSTANCE Inner\nASSUME I!Value = 1\nInit == x = 0\nNext == UNCHANGED x",
        );
        let local = compile_main("nestedlocal", &[a, main], cfg);
        let local = local.unwrap_err();
        assert!(
            local
                .to_string()
                .contains("C is defined in both A and Main"),
            "{local}"
        );
        // TLC: Nat is the nested module's {42}
        let main = (
            "Main",
            "---- MODULE Naturals ----\nNat == {42}\n====\nINSTANCE Naturals\nVARIABLE x\nASSUME 42 \\in Nat\nInit == x = 0\nNext == UNCHANGED x",
        );
        let standard = compile_main("nestednat", &[main], cfg).unwrap_err();
        assert!(
            standard
                .to_string()
                .contains("a nested module is named Naturals"),
            "{standard}"
        );
    }

    /// Writes `files` (module name, body) and the cfg into a fresh directory and compiles Main
    fn compile_main(case: &str, files: &[(&str, &str)], cfg: &str) -> color_eyre::Result<()> {
        compile_report(case, files, cfg).map(|_| ())
    }

    /// `compile_main`, keeping the report of what the generator inferred
    fn compile_report(case: &str, files: &[(&str, &str)], cfg: &str) -> color_eyre::Result<Report> {
        compile_model(case, files, cfg).map(|(_, report)| report)
    }

    /// `compile_main`, keeping the model and the report
    fn compile_model(
        case: &str,
        files: &[(&str, &str)],
        cfg: &str,
    ) -> color_eyre::Result<(crate::Model, Report)> {
        in_spec_dir(case, files, cfg, &[], |args| {
            compile(
                args,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &mut BTreeSet::new(),
            )
        })
    }

    /// The spec generated with these generator flags, every round as the binary runs them
    fn generate_with(
        case: &str,
        files: &[(&str, &str)],
        cfg: &str,
        flags: &[&str],
    ) -> color_eyre::Result<(crate::Model, Report)> {
        in_spec_dir(case, files, cfg, flags, generate)
    }

    /// `f` on the arguments for the spec of `files` and `cfg` with these flags, written into a
    /// fresh directory that is removed afterwards
    fn in_spec_dir<T>(
        case: &str,
        files: &[(&str, &str)],
        cfg: &str,
        flags: &[&str],
        f: impl FnOnce(&Args) -> T,
    ) -> T {
        // tests run in parallel and may reuse a case name, so each call gets its own directory
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("tla-gpu-gen-{case}-{}-{n}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (name, body) in files {
            let src = format!("---- MODULE {name} ----\n{body}\n====\n");
            std::fs::write(dir.join(format!("{name}.tla")), src).unwrap();
        }
        std::fs::write(dir.join("Main.cfg"), cfg).unwrap();
        let args = Args::parse_from(
            [
                "tla-gpu-gen",
                dir.join("Main.tla").to_str().unwrap(),
                dir.join("Main.cfg").to_str().unwrap(),
                dir.join("out.rs").to_str().unwrap(),
            ]
            .into_iter()
            .chain(flags.iter().copied()),
        );
        let r = f(&args);
        std::fs::remove_dir_all(&dir).unwrap();
        r
    }

    /// A case name, its modules (name, body), and its cfg
    type CfgCase<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str);

    /// A case name, its modules (name, body), its cfg, and what the refusal must mention
    type Case<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str, &'a str);

    /// Each Main here is one TLC v1.8.0 rejects or finds a false ASSUME in, where expanding the
    /// instance naively, or skipping a check, would let the model pass
    #[test]
    fn unsound_instances_and_assumes_are_refused() {
        let m = ("M", "EXTENDS Naturals\nCONSTANT k\nGet == k");
        let cases: &[Case] = &[
            // TLC: P takes one argument
            (
                "arity",
                &[("Main", "P(k) == INSTANCE M\nASSUME P(1, 2)!Get = 1"), m],
                "",
                "The operator P requires 1 arguments",
            ),
            // TLC: assumption false; a naive expansion calls the root's F instead of Inc
            (
                "opsubst",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals\nF(v) == v + 1\nInc(v) == v + 2\nP(k) == INSTANCE N WITH F <- Inc\nASSUME P(1)!Get = 2",
                    ),
                    ("N", "CONSTANTS k, F(_)\nGet == F(k)"),
                ],
                "",
                "P!Get",
            ),
            // TLC: assumption false; Parent's LOCAL Scale is not Child's
            (
                "local",
                &[
                    ("Main", "P(k) == INSTANCE Child\nASSUME P(0)!Value = 2"),
                    (
                        "Parent",
                        "EXTENDS Naturals\nCONSTANT k\nLOCAL Scale(v) == v + 1\nValue == Scale(k)",
                    ),
                    ("Child", "EXTENDS Parent, Naturals\nScale(v) == v + 2"),
                ],
                "",
                "P!Value",
            ),
            // TLC: assumption false; \oplus inside N is N's
            (
                "infix",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals\na \\oplus b == a + b\nP(k) == INSTANCE N\nASSUME P(1)!Get = 3",
                    ),
                    (
                        "N",
                        "EXTENDS Naturals\nCONSTANT k\na \\oplus b == a * b\nGet == k \\oplus 2",
                    ),
                ],
                "",
                "P!Get",
            ),
            // TLC: the assumption is false before any state is computed
            (
                "behavior",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE M\nASSUME FALSE\nInit == x = P(1)!Get\nNext == UNCHANGED x",
                    ),
                    m,
                ],
                "INIT Init\nNEXT Next\n",
                "ASSUME 1 is false",
            ),
            // TLC: Unused has no value
            (
                "unassigned",
                &[("Main", "CONSTANT Unused\nASSUME TRUE")],
                "",
                "constant Unused",
            ),
            // TLC: N's C has nothing to be substituted by
            (
                "implicit",
                &[
                    ("Main", "P(k) == INSTANCE N\nASSUME TRUE"),
                    ("N", "CONSTANTS k, C\nGet == C"),
                ],
                "",
                "Substitution missing for symbol C",
            ),
        ];
        for (case, files, cfg, want) in cases {
            let err = compile_main(case, files, cfg)
                .err()
                .unwrap_or_else(|| panic!("{case} must be refused"));
            assert!(format!("{err:?}").contains(want), "{case}: {err:?}");
        }
    }

    /// Each Main uses an operator TLC replaces with Java whose result the generator cannot
    /// reproduce, from a built-in module no --lib names; a definition placeholder such as
    /// `Trace == TRUE` would otherwise pass for TLC's value
    #[test]
    fn java_overrides_are_refused() {
        let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let cases: &[Case] = &[
            (
                "trace",
                &[(
                    "Main",
                    "EXTENDS Naturals, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == Trace # <<>>",
                )],
                behavior,
                "TLCExt!Trace",
            ),
            (
                "random",
                &[(
                    "Main",
                    "EXTENDS Naturals, Randomization\nVARIABLE x\nInit == x \\in RandomSubset(1, {1, 2})\nNext == x' = x\nInv == TRUE",
                )],
                behavior,
                "Randomization!RandomSubset",
            ),
            (
                "io",
                &[(
                    "Main",
                    "EXTENDS Naturals, IOUtils\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == IOExec(<<\"true\">>).exitValue = 0",
                )],
                behavior,
                "IOUtils!IOExec",
            ),
            // on constants SetToSeq is computed; on a runtime set the Java's order is not
            (
                "settoseq",
                &[(
                    "Main",
                    "EXTENDS Naturals, SequencesExt\nVARIABLE x, y\nInit == x = 0 /\\ y = <<0>>\nNext == x' = 1 - x /\\ y' = SetToSeq({x})\nInv == TRUE",
                )],
                behavior,
                "SequencesExt!SetToSeq",
            ),
            // TLC: the second call reuses the first's value, so Inv fails
            (
                "cache",
                &[(
                    "Main",
                    "EXTENDS Naturals, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == TLCCache(1, {}) # TLCCache(2, {})",
                )],
                behavior,
                "TLCExt!TLCCache",
            ),
            // TLC: the assumption is false before any state; an ASSUME the generator cannot
            // evaluate is otherwise only noted
            (
                "assume",
                &[(
                    "Main",
                    "EXTENDS FiniteSets, Randomization\nVARIABLE x\nASSUME Cardinality(RandomSubset(1, {1, 2})) = 0\nInit == x = 0\nNext == x' = x\nInv == TRUE",
                )],
                behavior,
                "Randomization!RandomSubset",
            ),
        ];
        for (case, files, cfg, want) in cases {
            let err = compile_main(case, files, cfg)
                .err()
                .unwrap_or_else(|| panic!("{case} must be refused"));
            let err = format!("{err:?}");
            assert!(
                err.contains(want) && err.contains("implemented by TLC in Java"),
                "{case}: {err}"
            );
        }
    }

    /// What TLC's Java computes for each state is refused naming the operator and where the
    /// spec calls it; a file write for a state stops the run where it is reached instead, so
    /// a model that never reaches it still generates
    #[test]
    fn java_operators_for_each_state_are_refused_or_stop_the_run() {
        let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let cases: &[Case] = &[
            (
                "level",
                &[(
                    "Main",
                    "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == TLCGet(\"level\") < 9",
                )],
                behavior,
                "TLCGet(\"level\") needs",
            ),
            (
                "register",
                &[(
                    "Main",
                    "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x /\\ TLCSet(1, x)\nInv == TRUE",
                )],
                behavior,
                "TLCSet needs",
            ),
            // TLC draws again for each state, so the generator draws only for a constant
            (
                "draw",
                &[(
                    "Main",
                    "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = RandomElement({0, 1})\nInv == TRUE",
                )],
                behavior,
                "RandomElement needs",
            ),
            (
                "draw-state",
                &[(
                    "Main",
                    "EXTENDS Naturals, TLC\nVARIABLE x\nPick == IF x = 0 THEN RandomElement({0, 1}) ELSE 1\nInit == x = 0\nNext == x' = Pick\nInv == TRUE",
                )],
                behavior,
                "each time TLC evaluates Pick",
            ),
            // TLC computes R once but evaluates it again at each use of the C it substitutes,
            // drawing again: 10 distinct states where `x' = R` gives 2
            (
                "draw-subst",
                &[(
                    "Main",
                    "EXTENDS Naturals, TLC\nCONSTANT C\nVARIABLE x\nR == RandomElement(1 .. 128)\nInit == x = 0\nNext == x' = C\nInv == TRUE",
                )],
                "CONSTANT C <- R\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
                "each time TLC evaluates C, which the cfg substitutes by R",
            ),
            (
                "time-state",
                &[(
                    "Main",
                    "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == IF x = 0 THEN JavaTime > 0 ELSE TRUE",
                )],
                behavior,
                "JavaTime needs",
            ),
        ];
        for (case, files, cfg, want) in cases {
            let err = compile_main(case, files, cfg)
                .err()
                .unwrap_or_else(|| panic!("{case} must be refused"));
            let err = format!("{err:?}");
            assert!(
                err.contains(want) && err.contains(crate::const_eval::PER_STATE),
                "{case}: {err}"
            );
        }
        // a constant drawn once, as TLC draws it, generates, as does an export the
        // invariant reaches only if Inv fails, which stops the run there
        let report = compile_report(
            "ok",
            &[(
                "Main",
                "EXTENDS Naturals, TLC, Json\nVARIABLE x\nStart == RandomElement({0, 1})\nInit == x = Start\nNext == x' = 1 - x\nInv == x \\in {0, 1} \\/ (JsonSerialize(\"t.json\", <<x>>) /\\ TLCSet(\"exit\", TRUE))",
            )],
            behavior,
        )
        .expect("generates");
        assert!(
            report
                .notes
                .iter()
                .any(|n| n.starts_with("Json!JsonSerialize for a state stops the run")),
            "{:?}",
            report.notes
        );
        assert!(report.io.writes.is_empty(), "{:?}", report.io.writes);
    }

    /// Json and CSV calls in the ASSUMEs read and write files once, after the last round of
    /// widening, and report it so a cached generation never stands in for them
    #[test]
    fn assume_file_operators_write_once_and_read_their_writes() {
        let dir = std::env::temp_dir().join(format!("tla-gpu-gen-io-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        // the writes name files by their canonical path, and the temp dir may be a link
        let dir = dir.canonicalize().unwrap();
        let data = dir.join("in.json");
        std::fs::write(&data, "{\"n\": 2, \"xs\": [1, 2]}").unwrap();
        let out = dir.join("out.json");
        let csv = dir.join("out.csv");
        let spec = format!(
            "EXTENDS Naturals, Json, CSV\nVARIABLE x\nIn == JsonDeserialize({:?})\nASSUME In = [n |-> 2, xs |-> <<1, 2>>]\nASSUME JsonSerialize({:?}, <<In.n, In.xs>>) /\\ JsonDeserialize({:?}) = <<2, <<1, 2>>>>\nASSUME CSVWrite(\"%1$s#%2$s\", <<In.n, {{3}}>>, {:?})\nInit == x \\in 1 .. In.n\nNext == x' = x\nInv == TRUE",
            data.display().to_string(),
            out.display().to_string(),
            out.display().to_string(),
            csv.display().to_string()
        );
        let report = compile_report(
            "io",
            &[("Main", spec.as_str())],
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .expect("generates");
        // nothing is written until the generator applies the final round's writes
        assert!(!out.exists() && !csv.exists());
        let before = report.io.apply().unwrap();
        assert_eq!(before.get(&out), Some(&Ok(None)));
        assert_eq!(std::fs::read_to_string(&out).unwrap(), "[2,[1,2]]");
        assert_eq!(std::fs::read_to_string(&csv).unwrap().trim_end(), "2#{3}");
        assert!(report.io.effects.iter().any(|e| e.starts_with("reads ")));
        assert!(report.io.effects.iter().any(|e| e.starts_with("writes ")));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Each Main follows what TLC does with the same spec (`specs/regress/JavaEffects.tla`
    /// checks the passing ones against it): constant definitions first, registers read at
    /// each use, an ASSUME whose Java fails is false, and what came before a false ASSUME
    /// stands
    #[test]
    fn startup_registers_and_failed_assumptions_follow_tlc() {
        let dir = std::env::temp_dir().join(format!("tla-gpu-gen-startup-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let dir = dir.canonicalize().unwrap();
        let out = dir.join("export.json").display().to_string();
        let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let report = compile_report(
            "startup",
            &[(
                "Main",
                &format!(
                    "EXTENDS Naturals, TLC, Json\nVARIABLE x\nExport == JsonSerialize({out:?}, <<1>>)\nP == PrintT(\"def P\")\nR == TLCGet(1)\nS == TLCSet(1, 7)\nASSUME PrintT(\"assume 1\")\nASSUME JsonDeserialize({out:?}) = <<1>>\nASSUME TLCSet(1, 1) /\\ R = 1 /\\ TLCSet(1, 2) /\\ R = 2\nASSUME S /\\ R = 7\nASSUME TLCSet(1, 3)\nASSUME S /\\ R = 7\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ TLCSet(\"exit\", FALSE)\nInv == PrintT(x) /\\ x < 9"
                ),
            )],
            behavior,
        )
        .expect("generates");
        assert_eq!(report.io.printed, ["\"def P\"", "\"assume 1\""]);
        assert_eq!(report.io.writes.len(), 1, "{:?}", report.io.writes);
        assert!(
            !report.notes.iter().any(|n| n.contains("stops the run")),
            "{:?}",
            report.notes
        );

        // a write inside a print still stops the run where it is reached
        let report = compile_report(
            "printwrite",
            &[(
                "Main",
                "EXTENDS Naturals, TLC, Json\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nInv == PrintT(x < 3 \\/ JsonSerialize(\"p.json\", <<x>>))",
            )],
            behavior,
        )
        .expect("generates");
        assert!(
            report
                .notes
                .iter()
                .any(|n| n.starts_with("Json!JsonSerialize for a state stops the run")),
            "{:?}",
            report.notes
        );

        // TLC exits 10 on each: a Java failure in an ASSUME is not an ASSUME left unchecked
        for (case, body) in [
            (
                "atoi",
                "EXTENDS Naturals, IOUtils\nVARIABLE x\nASSUME atoi(\"bad\") = 0",
            ),
            (
                "missing",
                "EXTENDS Naturals, Json\nVARIABLE x\nASSUME JsonDeserialize(\"/nonexistent/m.json\") = 1",
            ),
            (
                "sortrec",
                "EXTENDS Naturals, TLC\nVARIABLE x\nASSUME SortSeq([a |-> 1], <) = <<>>",
            ),
            (
                "csvdir",
                "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%s\", <<1>>, \"/nonexistent/c.csv\")",
            ),
            (
                "csvconv",
                "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%d\", <<1>>, \"c.csv\")",
            ),
            (
                "csvwidth",
                "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%99999999999999999999s\", <<1>>, \"c.csv\")",
            ),
            (
                "csvpad",
                "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%2000000000s\", <<1>>, \"c.csv\")",
            ),
            (
                "csvdot",
                "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%.s\", <<1>>, \"c.csv\")",
            ),
            (
                "sortint",
                "EXTENDS Naturals, TLC\nVARIABLE x\nASSUME SortSeq(<<2, 1>>, LAMBDA a, b: 1) = <<>>",
            ),
        ] {
            let spec = format!("{body}\nInit == x = 0\nNext == x' = x\nInv == TRUE");
            let err = compile_main(case, &[("Main", &spec)], behavior)
                .err()
                .unwrap_or_else(|| panic!("{case} must fail"));
            assert!(format!("{err}").starts_with("ASSUME 1: "), "{case}: {err}");
        }

        // TLC wrote the file before the false ASSUME
        let kept = dir.join("kept.json").display().to_string();
        let err = compile_main(
            "falseafter",
            &[(
                "Main",
                &format!("EXTENDS Naturals, Json\nVARIABLE x\nASSUME JsonSerialize({kept:?}, <<1>>)\nASSUME FALSE\nInit == x = 0\nNext == x' = x\nInv == TRUE"),
            )],
            behavior,
        )
        .expect_err("ASSUME 2 is false");
        assert_eq!(format!("{err}"), "ASSUME 2 is false");
        let io = crate::const_eval::failed_io().expect("the writes before it");
        assert_eq!(io.writes.len(), 1);
        assert_eq!(io.writes[0].path.display().to_string(), kept);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Each Main is one TLC v1.8.0 decides as the comment above it says
    #[test]
    fn draws_registers_and_paths_follow_tlc() {
        let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let dir = std::env::temp_dir().join(format!("tla-gpu-gen-draws-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("real/sub")).unwrap();
        let dir = dir.canonicalize().unwrap();
        let at = |name: &str| dir.join(name).display().to_string();

        // TLC draws R again at each use of C, so the two sides differ but for one draw in 128
        let err = compile_main(
            "drawtwice",
            &[(
                "Main",
                "EXTENDS Naturals, TLC\nCONSTANT C\nVARIABLE x\nR == RandomElement(1 .. 128)\nASSUME C = C\nInit == x = 0\nNext == x' = x\nInv == TRUE",
            )],
            &format!("CONSTANT C <- R\n{behavior}"),
        )
        .expect_err("the draws differ");
        assert_eq!(format!("{err}"), "ASSUME 1 is false");

        // R draws for itself, apart from Q, and each use of C evaluates R's body against Q's
        // value: TLC printed <<56, 34, 56, 56>> for <<C, R, C, Q>>
        let err = compile_main(
            "drawvia",
            &[(
                "Main",
                "EXTENDS Naturals, TLC\nCONSTANT C\nVARIABLE x\nQ == RandomElement(1 .. 128)\nR == Q\nASSUME C = C /\\ C = Q\nASSUME C = R\nInit == x = 0\nNext == x' = x\nInv == TRUE",
            )],
            &format!("CONSTANT C <- R\n{behavior}"),
        )
        .expect_err("R draws apart from Q");
        assert_eq!(format!("{err}"), "ASSUME 2 is false");

        // the same two hops away, where TLC printed <<380, 877, 380, 380>> for <<C, R, P, Q>>,
        // and C read for each state is Q's value, which TLC checks as one state
        let hops = "EXTENDS Naturals, TLC\nCONSTANT C\nVARIABLE x\nQ == RandomElement(1 .. 128)\nP == Q\nR == P\nASSUME C = C /\\ C = P /\\ C = Q";
        let cfg = format!("CONSTANT C <- R\n{behavior}");
        let err = compile_main(
            "drawhops",
            &[(
                "Main",
                &format!("{hops}\nASSUME C = R\nInit == x = 0\nNext == x' = x\nInv == TRUE"),
            )],
            &cfg,
        )
        .expect_err("R draws apart from P and Q");
        assert_eq!(format!("{err}"), "ASSUME 2 is false");
        compile_main(
            "drawstate",
            &[(
                "Main",
                &format!("{hops}\nInit == x = C\nNext == x' = C\nInv == x = Q"),
            )],
            &cfg,
        )
        .expect("C is Q's value in every state");

        // a constant read before a constant write to the same file reads what was there
        let file = at("old.json");
        std::fs::write(&file, "[1]").unwrap();
        compile_main(
            "readfirst",
            &[(
                "Main",
                &format!(
                    "EXTENDS Naturals, Json\nVARIABLE x\nOld == JsonDeserialize({file:?})\nNew == JsonSerialize({file:?}, <<2>>)\nASSUME Old = <<1>>\nInit == x = 0\nNext == x' = x\nInv == TRUE"
                ),
            )],
            behavior,
        )
        .expect("Old reads [1]");

        // a comparator reading a register sorts by the register's value at each call
        compile_main(
            "sortreg",
            &[(
                "Main",
                "EXTENDS Naturals, TLC\nVARIABLE x\nCmp(a, b) == IF TLCGet(1) = 0 THEN a < b ELSE a > b\nASSUME TLCSet(1, 0) /\\ SortSeq(<<2, 1>>, Cmp) = <<1, 2>> /\\ TLCSet(1, 1) /\\ SortSeq(<<2, 1>>, Cmp) = <<2, 1>>\nInit == x = 0\nNext == x' = x\nInv == TRUE",
            )],
            behavior,
        )
        .expect("each sort reads its register");

        #[cfg(unix)]
        {
            // `..` after a link leaves the link's target, and after a directory a write makes it
            // leaves that directory
            std::fs::write(dir.join("real/data.json"), "[3]").unwrap();
            std::os::unix::fs::symlink(dir.join("real/sub"), dir.join("link")).unwrap();
            let report = compile_report(
                "links",
                &[(
                    "Main",
                    &format!(
                        "EXTENDS Naturals, Json, CSV\nVARIABLE x\nASSUME JsonDeserialize({linked:?}) = <<3>>\nASSUME JsonSerialize({made:?}, <<1>>) /\\ CSVWrite(\"%s\", <<1>>, {back:?})\nInit == x = 0\nNext == x' = x\nInv == TRUE",
                        linked = at("link/../data.json"),
                        made = at("new/a.json"),
                        back = at("new/../c.csv"),
                    ),
                )],
                behavior,
            )
            .expect("both resolve");
            let written: Vec<_> = report.io.writes.iter().map(|w| w.path.clone()).collect();
            assert_eq!(written, [dir.join("new/a.json"), dir.join("c.csv")]);
        }

        // a file the run could not read still takes its write, and a replay reads the error
        let bin = dir.join("bin.json");
        std::fs::write(&bin, [0xff, 0xfe]).unwrap();
        let report = compile_report(
            "binary",
            &[(
                "Main",
                &format!(
                    "EXTENDS Naturals, Json\nVARIABLE x\nASSUME JsonSerialize({:?}, <<1>>)\nInit == x = 0\nNext == x' = x\nInv == TRUE",
                    bin.display().to_string()
                ),
            )],
            behavior,
        )
        .expect("generates");
        let before = report.io.apply().expect("the write goes ahead");
        assert!(matches!(before.get(&bin), Some(Err(_))), "{before:?}");
        assert_eq!(std::fs::read_to_string(&bin).unwrap(), "[1]");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A second run over the same inputs, such as the C lowering of a model a GPU check hands
    /// to the CPU, reads the files as the first run found them, not as it left them
    #[test]
    fn a_replayed_run_reads_what_the_first_run_read() {
        let dir = std::env::temp_dir().join(format!("tla-gpu-gen-replay-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let data = dir.join("d.json");
        std::fs::write(&data, "[0]").unwrap();
        let spec = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, Json\nVARIABLE x\nASSUME JsonDeserialize({d:?}) = <<0>>\nASSUME JsonSerialize({d:?}, <<1>>)\nASSUME JsonDeserialize({d:?}) = <<1>>\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n",
            d = data.display().to_string()
        );
        std::fs::write(dir.join("Main.tla"), spec).unwrap();
        std::fs::write(
            dir.join("Main.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .unwrap();
        let record = dir.join("io.json");
        let run = |extra: &[&str]| {
            let mut argv = vec![
                "tla-gpu-gen".to_string(),
                dir.join("Main.tla").display().to_string(),
                dir.join("Main.cfg").display().to_string(),
                dir.join("out.rs").display().to_string(),
            ];
            argv.extend(extra.iter().map(|s| s.to_string()));
            let args = Args::parse_from(argv);
            compile(
                &args,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &mut BTreeSet::new(),
            )
            .map(|(_, r)| r)
        };
        let first = run(&[]).expect("the first run passes");
        let before = first.io.apply().unwrap();
        std::fs::write(&record, serde_json::to_string(&before).unwrap()).unwrap();
        assert_eq!(std::fs::read_to_string(&data).unwrap(), "[1]");
        // the file now holds the first run's write, which ASSUME 1 would read
        assert!(run(&["--no-effects"]).is_err());
        run(&["--no-effects", "--io-replay", record.to_str().unwrap()])
            .expect("the replayed run passes");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Each Main is one where the generator's single namespace, or a check it skipped, would
    /// read a definition other than the one TLC v1.8.0 uses, or pass a value TLC stops on
    #[test]
    fn hidden_definitions_and_bad_domains_are_refused() {
        let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let cases: &[Case] = &[
            // TLC: Half calls DyadicRationals' LOCAL Reduce, so Inv fails
            (
                "localreduce",
                &[(
                    "Main",
                    "EXTENDS Naturals, DyadicRationals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nReduce(r) == [num |-> 0, den |-> 1]\nInv == Half(One) = Zero",
                )],
                behavior,
                "Reduce is defined in both DyadicRationals and Main",
            ),
            // TLC: the instance's F is Lib's LOCAL one, so Inv fails
            (
                "identity",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals, Lib\nVARIABLE x\nInit == x = 0\nNext == x' = x\nF(z) == 10\nInv == Value = 10",
                    ),
                    (
                        "Lib",
                        "LOCAL F(z) == 7\nLOCAL I == INSTANCE Base WITH F <- F\nValue == I!FromBase(0)",
                    ),
                    ("Base", "CONSTANT F(_)\nFromBase(n) == F(n)"),
                ],
                behavior,
                "F <- F",
            ),
            // TLC: comparing the domain 0 with a set is an error
            (
                "domain",
                &[(
                    "Main",
                    "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == ~([i \\in {1} |-> 1] \\in [x -> {1}])",
                )],
                behavior,
                "may not be a set",
            ),
        ];
        for (case, files, cfg, want) in cases {
            let err = compile_main(case, files, cfg)
                .err()
                .unwrap_or_else(|| panic!("{case} must be refused"));
            assert!(format!("{err:?}").contains(want), "{case}: {err:?}");
        }
    }

    /// Stateful parameterized instances and `X = [M]v` cfg values the generator cannot model
    /// as TLC does are refused, never checked some other way
    #[test]
    fn stateful_instances_and_scoped_values_it_cannot_model_are_refused() {
        let behavior = "INIT Init\nNEXT Next\n";
        let c = (
            "C",
            "EXTENDS Naturals\nVARIABLE ctr\nInit == ctr = 0\nInc == ctr < 2 /\\ ctr' = ctr + 1\nFair == WF_ctr(Inc)",
        );
        let cases: &[Case] = &[
            // the parameter would stand for C's variable, which ENABLED primes as C's own
            (
                "paramvar",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(ctr) == INSTANCE C\nInit == x = 0\nNext == P(x)!Inc",
                    ),
                    c,
                ],
                behavior,
                "P!Inc",
            ),
            // a variable stands for a state function, never x'
            (
                "primedsub",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- x'\nInit == x = 0\nNext == P(1)!Inc",
                    ),
                    c,
                ],
                behavior,
                "Level error in instantiating module 'C'",
            ),
            // TLC primes ctr under C's ENABLED as a variable of its own
            (
                "enabled",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals\nVARIABLE x\nP(k) == INSTANCE C WITH ctr <- k\nInit == x = 0\nNext == P(x)!Inc\nSpec == Init /\\ [][Next]_x\nLive == P(x)!Fair",
                    ),
                    c,
                ],
                "SPECIFICATION Spec\nPROPERTY Live\n",
                "under ENABLED of a parameterized instance is not supported",
            ),
            (
                "nodef",
                &[
                    (
                        "Main",
                        "VARIABLE x\nI == INSTANCE N\nInit == x = I!Get\nNext == UNCHANGED x",
                    ),
                    ("N", "Get == 1"),
                ],
                "CONSTANT Nope = [N]v\nINIT Init\nNEXT Next\n",
                "no loaded module N defines Nope",
            ),
            (
                "args",
                &[
                    (
                        "Main",
                        "VARIABLE x\nI == INSTANCE N\nInit == x = I!Get(1)\nNext == UNCHANGED x",
                    ),
                    ("N", "Get(a) == a"),
                ],
                "CONSTANT Get = [N]v\nINIT Init\nNEXT Next\n",
                "I!Get takes arguments",
            ),
            // TLC primes C's variables under C's ENABLED as variables of their own, where
            // substituting both by x' would make CanGo false
            (
                "enabledinv",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE D WITH c <- k, d <- k\nInit == x = 0\nNext == UNCHANGED x\nInv == P(x)!CanGo",
                    ),
                    (
                        "D",
                        "VARIABLES c, d\nStep == c' = 1 /\\ d' = 2\nCanGo == ENABLED Step",
                    ),
                ],
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
                "under ENABLED of a parameterized instance is not supported",
            ),
            // TLC: semantic error, x' is action-level
            (
                "viadef",
                &[
                    (
                        "Main",
                        "VARIABLE x\nBad == x'\nP(k) == INSTANCE C WITH ctr <- Bad\nInit == x = 0\nNext == x' = 0 /\\ P(1)!Inc",
                    ),
                    c,
                ],
                behavior,
                "Level error in instantiating module 'C'",
            ),
            // TLC: semantic error, nothing substitutes C's v
            (
                "implicitvar",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE E WITH c <- k\nInit == x = P(1)!Read\nNext == UNCHANGED x",
                    ),
                    ("E", "VARIABLES c, v\nRead == c"),
                ],
                behavior,
                "Substitution missing for symbol v",
            ),
            // TLC: semantic error, the parameter redeclares Main's x
            (
                "shadow",
                &[
                    (
                        "Main",
                        "VARIABLES x, y\nP(y) == INSTANCE C WITH ctr <- y\nInit == x = 0 /\\ y = 0\nNext == P(x)!Inc /\\ UNCHANGED y",
                    ),
                    c,
                ],
                behavior,
                "Multiply-defined symbol 'y'",
            ),
            // the value tells A's LOCAL Val apart from B's, which one namespace cannot
            (
                "local",
                &[
                    (
                        "Main",
                        "EXTENDS A, B\nVARIABLE x\nInit == x = Read\nNext == UNCHANGED x",
                    ),
                    ("A", "LOCAL Val == 0\nRead == Val"),
                    ("B", "Val == 0"),
                ],
                "CONSTANT Val = [A]1\nINIT Init\nNEXT Next\n",
                "Val is defined in both A and B",
            ),
            // TLC: semantic errors even though nothing uses P
            (
                "unusedlevel",
                &[
                    (
                        "Main",
                        "VARIABLE x\nBad == x'\nP(k) == INSTANCE C WITH ctr <- Bad\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    c,
                ],
                behavior,
                "Level error in instantiating module 'C'",
            ),
            (
                "implicitlevel",
                &[
                    (
                        "Main",
                        "VARIABLE x\nctr == x'\nP(k) == INSTANCE C\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    c,
                ],
                behavior,
                "Level error in instantiating module 'C'",
            ),
            (
                "unusedmissing",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE E WITH c <- k\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    ("E", "VARIABLES c, v\nRead == c"),
                ],
                behavior,
                "Substitution missing for symbol v",
            ),
            (
                "dupparam",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k, k) == INSTANCE C WITH ctr <- k\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    c,
                ],
                behavior,
                "Multiply-defined symbol 'k'",
            ),
            (
                "dupinst",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- k\nP(k, q) == INSTANCE C WITH ctr <- k\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    c,
                ],
                behavior,
                "Multiply-defined symbol 'P",
            ),
            // TLC gives M's Val, which M takes from N, the value
            (
                "inherited",
                &[
                    (
                        "Main",
                        "EXTENDS M\nVARIABLE x\nInit == x = Val\nNext == UNCHANGED x",
                    ),
                    ("M", "EXTENDS N"),
                    ("N", "Val == 0"),
                ],
                "CONSTANT Val = [M]1\nINIT Init\nNEXT Next\n",
                "M does not define Val itself",
            ),
            (
                "dupwith",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- 0, ctr <- 1\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    c,
                ],
                behavior,
                "Multiple substitutions for symbol 'ctr'",
            ),
            (
                "badtarget",
                &[
                    (
                        "Main",
                        "VARIABLE x\nI == INSTANCE C WITH nope <- x, ctr <- x\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    c,
                ],
                behavior,
                "Identifier 'nope' is not a legal target of a substitution",
            ),
            (
                "cdot",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- (TRUE \\cdot TRUE)\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    c,
                ],
                behavior,
                "Level error in instantiating module 'C'",
            ),
            (
                "plainparam",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE C WITH ctr <- k\nP == INSTANCE C WITH ctr <- 0\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    c,
                ],
                behavior,
                "Multiply-defined symbol 'P",
            ),
            // TLC rejects N, though Main never uses its instance of it
            (
                "nestedmissing",
                &[
                    (
                        "Main",
                        "VARIABLE x\nP(k) == INSTANCE N\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    ("N", "INSTANCE C"),
                    c,
                ],
                behavior,
                "module N at line 2, col 1 to line 2, col 10: Substitution missing for symbol ctr",
            ),
            (
                "arity",
                &[
                    (
                        "Main",
                        "VARIABLE x\nctr(k) == k\nP(k) == INSTANCE C\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    c,
                ],
                behavior,
                "Wrong number of arguments (0) given to operator 'ctr'",
            ),
            // B's INSTANCE sees only B's names, not those of A, which Main also extends
            (
                "sibling",
                &[
                    (
                        "Main",
                        "EXTENDS A, B\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x",
                    ),
                    ("A", "ctr == 0"),
                    ("B", "I == INSTANCE C"),
                    c,
                ],
                behavior,
                "module B at line 2, col 1 to line 2, col 15: Substitution missing for symbol ctr",
            ),
        ];
        for (case, files, cfg, want) in cases {
            let err = compile_main(case, files, cfg)
                .err()
                .unwrap_or_else(|| panic!("{case} must be refused"));
            assert!(format!("{err:?}").contains(want), "{case}: {err:?}");
        }
    }

    /// A union of record sets types its members as one variant record, while any other union
    /// that mixes in an infinite set leaves the type to be inferred from Init, as before
    #[test]
    fn unions_type_records_as_variants_and_others_from_init() {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
        let msgs = compile_report(
            "unionrecs",
            &[(
                "Main",
                "EXTENDS Naturals\nVARIABLE m\nMsg == [t : {\"a\"}] \\cup [t : {\"b\"}, q : Nat]\nInit == m = [t |-> \"a\"]\nNext == m' = IF m.t = \"a\" THEN [t |-> \"b\", q |-> 2] ELSE [t |-> \"a\"]\nTypeOK == m \\in Msg",
            )],
            cfg,
        )
        .expect("a union of record sets is a variant record");
        assert!(
            msgs.types.iter().any(|t| t.contains("one of 2 records")),
            "{:?}",
            msgs.types
        );
        let buf = compile_report(
            "unionint",
            &[(
                "Main",
                "EXTENDS Integers\nVARIABLE b\nInit == b = [i \\in 1..2 |-> \"none\"]\nNext == b' = [b EXCEPT ![1] = \"none\"]\nTypeOK == b \\in [1..2 -> {\"none\"} \\cup Int]",
            )],
            cfg,
        )
        .expect("a union with Int falls back to Init's values");
        assert!(
            buf.notes
                .iter()
                .any(|n| n.contains("b: the invariant's set has no encoding")),
            "{:?}",
            buf.notes
        );
    }

    /// A variant record tested against what TLC stops on is refused rather than given a value
    /// TLC never computes, while an invariant that raises TLC's error in every state raises it
    /// on the first, after the invariants before it
    #[test]
    fn variant_records_refuse_what_tlc_stops_on() {
        let main = |extra: &str, inv: &str| {
            format!(
                "EXTENDS Naturals, TLC\nCONSTANT P\nVARIABLES m, d\nTypeOK == m \\in [q : Nat] \\cup [who : P]\nInit == m = [q |-> 0] /\\ d = {{\"q\"}}\nNext == m' = [who |-> CHOOSE p \\in P : TRUE] /\\ d' = d\n{extra}\nInv == {inv}"
            )
        };
        let cfg = "CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
        let cases = [
            // TLC: comparing a record with an integer is an error, in every state
            (
                "varint",
                main("", "m /= 0"),
                cfg.to_string(),
                None,
            ),
            // TLC: testing a record for membership in Nat is an error
            (
                "varnat",
                main("", "m \\notin Nat"),
                cfg.to_string(),
                Some("membership of a record whose fields vary"),
            ),
            // TLC: [q |-> 0] is in [d -> Nat] while d = {"q"}
            (
                "varfuncset",
                main("", "m \\in [d -> Nat] \\/ m.who \\in P"),
                cfg.to_string(),
                Some("membership of a record whose fields vary"),
            ),
            // TLC: comparing a record with a Boolean is an error, which the arm for Booleans
            // must not take as unequal
            (
                "varbool",
                main("", "m # (d = {})"),
                cfg.to_string(),
                None,
            ),
            // TLC: comparing a record with a typed model value is an error
            (
                "vartyped",
                main("", "m # (CHOOSE p \\in P : TRUE)"),
                cfg.replace("{p1, p2}", "{a_1, a_2}"),
                None,
            ),
            // TLC types a model value by its first character whatever that is
            (
                "vardigit",
                main("", "m # (CHOOSE p \\in P : TRUE)"),
                cfg.replace("{p1, p2}", "{1_x, 2_x}"),
                None,
            ),
            // TLC: tests "val" \in Nat, its error, before it reaches the names x and z
            (
                "varsetorder",
                "EXTENDS Naturals\nVARIABLES m, s\nTypeOK == m \\in [a : {\"val\"}, x : Nat] \\cup [a : {\"val\"}, y : BOOLEAN]\nInit == m \\in {[a |-> \"val\", x |-> 0], [a |-> \"val\", y |-> TRUE]} /\\ s = {0}\nNext == UNCHANGED <<m, s>>\nInv == m \\notin [a : Nat, z : s]".to_string(),
                cfg.to_string(),
                None,
            ),
        ];
        for (case, body, cfg, refusal) in cases {
            let out = compile_model(case, &[("Main", &body)], &cfg);
            match refusal {
                Some(want) => {
                    let err = out
                        .err()
                        .unwrap_or_else(|| panic!("{case} must be refused"));
                    assert!(format!("{err:?}").contains(want), "{case}: {err:?}");
                }
                // Inv, checked after TypeOK, raises the error whatever the state
                None => {
                    let (model, _) = out.unwrap_or_else(|e| panic!("{case}: {e:?}"));
                    let inv = &model.invariants.each[1];
                    assert_eq!(inv.name, "Inv", "{case}");
                    assert_eq!(inv.errors, ["(false)"], "{case}");
                }
            }
        }
    }

    /// `{E \in SUBSET Y : \A e \in E : P}` becomes `SUBSET {e \in Y : P}` only when P cannot
    /// read E and is a Boolean that raises nothing on each member of Y, so any other predicate
    /// still has to enumerate the subsets
    #[test]
    fn subset_filter_reads_only_members() {
        let cfg = "INIT Init\nNEXT Next\n";
        let main = |pred: &str| {
            format!(
                "EXTENDS Naturals, TLC\nVARIABLE s\nInit == s \\in {{E \\in SUBSET (1..21) : \\A e \\in E : {pred}}}\nNext == s' = s"
            )
        };
        compile_main("subsetmembers", &[("Main", &main("e % 7 = 0"))], cfg)
            .expect("a predicate on members is SUBSET of the members that satisfy it");
        // TLC: a membership test evaluates P only on the members of the set tested, so an
        // error P raises on some other member of Y is never reached; and a predicate that
        // is not a Boolean is TLC's error, not a false one
        for (case, pred) in [
            ("subsetwhole", "e \\in E"),
            ("subsetassert", "Assert(e # 2, \"e = 2\")"),
            ("subsetint", "e"),
        ] {
            let err = compile_main(case, &[("Main", &main(pred))], cfg)
                .expect_err("only a Boolean predicate on members that raises nothing is rewritten");
            assert!(
                format!("{err:?}").contains("too large to enumerate"),
                "{case}: {err:?}"
            );
        }
        // P reads s', which Next fixes to 1 and Other to 2, so the filter is not one value
        let prime = "EXTENDS Naturals, FiniteSets\nVARIABLE s\nF == {E \\in SUBSET (1..21) : \\A e \\in E : e = s'}\nInit == s = 0\nOther == s' = 2 /\\ {2} \\in F\nNext == s' = 1 /\\ Cardinality(F) = 2 /\\ ENABLED Other\nInv == s = 0";
        let err = compile_main(
            "subsetprime",
            &[("Main", prime)],
            &format!("{cfg}INVARIANT Inv\n"),
        )
        .expect_err("a predicate that reads the state is not rewritten");
        assert!(
            format!("{err:?}").contains("too large to enumerate"),
            "subsetprime: {err:?}"
        );
        // the Assert on member 2 raises the check an earlier Assert raised, which merges
        // into it rather than adding one
        let merged = "EXTENDS Naturals, TLC, FiniteSets\nVARIABLE s\nInit == s = 0\nNext == s' = s\nInv == /\\ IF s = 1 THEN Assert(FALSE, \"earlier\") ELSE TRUE\n       /\\ Cardinality({E \\in SUBSET (1..21) : \\A e \\in E : Assert(e # 2, \"e = 2\") /\\ e = 1}) = 2";
        let err = compile_main(
            "subsetmerged",
            &[("Main", merged)],
            &format!("{cfg}INVARIANT Inv\n"),
        )
        .expect_err("a check merged into an earlier one is still raised");
        assert!(
            format!("{err:?}").contains("too large to enumerate"),
            "subsetmerged: {err:?}"
        );
    }

    /// One powerset is one value whichever way it is reached: listed by SUBSET, by a filter
    /// or by listing its members, and held as SUBSET past 12 members of its base
    #[test]
    fn powersets_take_one_form() {
        let main = r#"EXTENDS Naturals, FiniteSets
ASSUME Cardinality({SUBSET {1}, {{}, {1}}}) = 1
ASSUME {E \in SUBSET (1..13) : TRUE} = SUBSET (1..13)
ASSUME Cardinality({{E \in SUBSET (1..13) : TRUE}, SUBSET (1..13)}) = 1
ASSUME (SUBSET {1}) \in SUBSET SUBSET {1, 2}
ASSUME Cardinality({{E \in SUBSET [a : 1..21] : \A e \in E : e.a = 1}, SUBSET [a : {1}]}) = 1
ASSUME (SUBSET (1..13)) \in SUBSET {E \in SUBSET (1..21) : \A e \in E : e <= 13}"#;
        let ok = compile_main("powersets", &[("Main", main)], "");
        assert!(ok.is_ok(), "{ok:?}");
        let wrong = compile_main(
            "powersetsdiffer",
            &[(
                "Main",
                "EXTENDS Naturals\nASSUME SUBSET (1..13) = SUBSET (1..14)",
            )],
            "",
        );
        assert!(
            format!("{:?}", wrong.err()).contains("ASSUME 1 is false"),
            "different powersets must differ"
        );
    }

    /// CommunityModules and TLCExt load from the generator itself when no --lib is given, and
    /// a module of the same name in the spec's directory replaces the built-in one
    #[test]
    fn built_in_modules_load_and_the_spec_directory_wins() {
        let bundled = compile_main(
            "bundled",
            &[(
                "Main",
                "EXTENDS Naturals, FiniteSetsExt, Functions, DyadicRationals, TLCExt\nASSUME Max({1, 3}) = 3\nASSUME Half(One) = [num |-> 1, den |-> 2]\nASSUME TLCNoOp(2) = 2",
            )],
            "",
        );
        assert!(bundled.is_ok(), "{bundled:?}");
        let own = compile_main(
            "own",
            &[
                ("Main", "EXTENDS Functions\nASSUME Marker = 7"),
                ("Functions", "Marker == 7"),
            ],
            "",
        );
        assert!(own.is_ok(), "{own:?}");
        let missing = compile_main(
            "missing",
            &[("Main", "EXTENDS NoSuchModule\nASSUME TRUE")],
            "",
        );
        let err = format!("{:?}", missing.expect_err("an unknown module is refused"));
        assert!(
            err.contains("cannot find source file for module NoSuchModule"),
            "{err}"
        );
    }

    /// The types each InvBound fixture generates with: every invariant bound Next or Init
    /// steps past is widened so the violating state is encoded, and only those bounds
    fn fixture_types(name: &str) -> Vec<String> {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../specs/regress");
        let out = std::env::temp_dir().join(format!("tla-gpu-gen-{name}.rs"));
        let args = Args::parse_from([
            "tla-gpu-gen",
            &format!("{dir}/{name}.tla"),
            &format!("{dir}/{name}.cfg"),
            out.to_str().unwrap(),
        ]);
        generate(&args).expect(name).1.types
    }

    #[test]
    fn invariant_bounds_widen_to_what_next_reaches() {
        // x < 2 and x \in 0..1 with x' = x + 1 under x < 3: one step reaches 2
        assert_eq!(fixture_types("InvBoundLt"), ["x: 0..2"]);
        assert_eq!(fixture_types("InvBoundIn"), ["x: 0..2"]);
        // x' \in 0..3 reaches 3 from any state
        assert_eq!(fixture_types("InvBoundLe"), ["x: 0..3"]);
        // x \in Nat decremented reaches -1, keeping the 31 values of slack above 0; f[1] <= 1
        // incremented reaches 2, while f[2], which Next leaves alone, keeps TypeOK's 0..3
        assert_eq!(
            fixture_types("InvBoundNat"),
            ["x: -1..31", "f: [1: 0..2, 2: 0..3]"]
        );
        // an initial state past the bound widens it to that state, and Next adds nothing
        assert_eq!(fixture_types("InvBoundInit"), ["x: 0..5"]);
    }

    #[test]
    fn bounds_next_stays_inside_are_not_widened() {
        // (x + 1) % 4 stays in TypeOK's 0..3
        assert_eq!(fixture_types("InvBoundKept"), ["x: 0..3"]);
    }

    #[test]
    fn invariant_bounds_widen_past_a_looser_constraint() {
        // TLC checks invariants on a successor before pruning it, so x' = 3, past Inv's
        // x <= 1 and CONSTRAINT x <= 2 alike, is encoded and reported as violating Inv
        assert_eq!(fixture_types("InvBoundCon"), ["x: 0..3"]);
        // x + 1 reaches 2, inside CONSTRAINT x <= 5
        assert_eq!(fixture_types("InvBoundConViol"), ["x: 0..2"]);
    }

    #[test]
    fn invariant_bounds_stay_under_a_runtime_constraint() {
        // x \in 0..2 stays a runtime CONSTRAINT predicate, which prunes before invariants
        // are checked, so widening Inv's x <= 1 would let it hide x = 3's violation
        assert_eq!(fixture_types("InvBoundConPred"), ["x: 0..1"]);
    }

    #[test]
    fn a_widened_successor_grows_inferred_universes() {
        // s'[2] = 3 lies past TypeOK's 0..2, and seen' = {s'[2]} stores it in the same step,
        // so seen's universe grows from 0..2 to 0..3
        assert_eq!(
            fixture_types("InvBoundSeen"),
            ["s: Seq(0..3) cap 2[c]", "seen: subset of 4 values"]
        );
    }

    #[test]
    fn sequence_elements_widen_only_within_their_bits() {
        let int = |lo, hi| Ty::Int {
            lo: Some(lo),
            hi: Some(hi),
            lo_e: Edge::Invariant("s[_]".into()),
            hi_e: Edge::Invariant("s[_]".into()),
        };
        let seq = |elem| Ty::Seq {
            elem: Box::new(elem),
            cap: Some(3),
            cap_c: true,
        };
        let reach = BTreeMap::from([(
            Rc::from("s[_]"),
            Reach {
                below: None,
                above: Some(Past::To(3)),
            },
        )]);
        // 0..2 and 0..3 both take 2 bits
        let mut t = seq(int(0, 2));
        t.widen(5, &reach, &mut Vec::new());
        assert_eq!(t, seq(int(0, 3)));
        // 0..1 takes 1 bit and 0..3 would take 2
        let mut t = seq(int(0, 1));
        t.widen(5, &reach, &mut Vec::new());
        assert_eq!(t, seq(int(0, 1)));
    }

    /// CHOOSE and set equality follow TLC's value order, which puts smaller tuples, sets,
    /// records and functions first and makes a function on strings a record: each ASSUME of
    /// `tlc` holds in TLC, and `lex` expects the pick lexicographic order would give
    #[test]
    fn choose_follows_tlc_value_order() {
        let tlc = compile_main(
            "tlcorder",
            &[(
                "Main",
                r#"EXTENDS FiniteSets, Naturals
ASSUME (CHOOSE t \in {<<0, 0>>, <<1>>} : TRUE) = <<1>>
ASSUME (CHOOSE E \in SUBSET {1, 2} : 2 \in E) = {2}
ASSUME (CHOOSE r \in {[a |-> 0, b |-> 0], [z |-> 1]} : TRUE) = [z |-> 1]
ASSUME (CHOOSE f \in {[i \in {2, 3} |-> 0], [i \in {5} |-> 0]} : TRUE) = [i \in {5} |-> 0]
ASSUME (CHOOSE f \in {<<0, 0>>, [i \in {7} |-> 0]} : TRUE) = [i \in {7} |-> 0]
ASSUME [a |-> 0] = [i \in {"a"} |-> 0]
ASSUME Cardinality({[a |-> 0], [i \in {"a"} |-> 0]}) = 1
ASSUME Cardinality({[{} -> Nat], [{1} -> {0, 1}]} \cup {{<<0>>, <<1>>, <<2>>}, [{} -> Nat]}) = 3
ASSUME (CHOOSE S \in {{<<0>>}, [{} -> Nat], [{1} -> {0, 1}]} : TRUE) = {<<>>}"#,
            )],
            "",
        );
        assert!(tlc.is_ok(), "{tlc:?}");
        let lex = compile_main(
            "lexorder",
            &[(
                "Main",
                r#"ASSUME (CHOOSE E \in SUBSET {1, 2} : 2 \in E) = {1, 2}"#,
            )],
            "",
        );
        let err = format!(
            "{:?}",
            lex.expect_err("the lexicographic pick is not TLC's")
        );
        assert!(err.contains("ASSUME 1 is false"), "{err}");
        // TLC orders these by members this order cannot see: sets of one size too large to
        // list, and one set in two forms
        for (name, body) in [
            (
                "large",
                r#"ASSUME (CHOOSE S \in {(1..512) \X (1..256), (2..257) \X (1..512)} : TRUE) # {}"#,
            ),
            (
                "forms",
                r#"ASSUME <<{0} \X {0}>> \in {<<{<<0, 0>>}>>, <<{<<1, 1>>, <<2, 2>>}>>}"#,
            ),
        ] {
            let err = format!(
                "{:?}",
                compile_main(name, &[("Main", &format!("EXTENDS Naturals\n{body}"))], "")
                    .expect_err("the order is not TLC's")
            );
            assert!(err.contains("TLC orders the sets"), "{name}: {err}");
        }
    }

    /// Each Main defines a name that a LOCAL definition elsewhere also has; TLC v1.8.0 finds
    /// every ASSUME true, which holds only if each use reads its own scope's definition
    #[test]
    fn local_definitions_are_renamed_within_their_scope() {
        let lib = (
            "Lib",
            "EXTENDS Naturals\nLOCAL Step(n) == n + 2\nLOCAL Cap == 6\nBump(n) == IF Step(n) > Cap THEN 0 ELSE Step(n)",
        );
        let cases: &[(&str, &[(&str, &str)])] = &[
            // Lib's LOCALs, which only Lib sees, in the module Main extends
            (
                "extends",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals, Lib\nStep(n) == n + 1\nCap == 3\nASSUME Bump(5) = 0 /\\ Bump(3) = 5 /\\ Step(3) = 4 /\\ Cap = 3",
                    ),
                    lib,
                ],
            ),
            // the same, through an unnamed INSTANCE in Main itself
            (
                "instance",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals\nINSTANCE Lib\nStep(n) == n + 1\nCap == 3\nASSUME Bump(5) = 0 /\\ Bump(3) = 5 /\\ Step(3) = 4 /\\ Cap = 3",
                    ),
                    lib,
                ],
            ),
            // a Cap that Mid's LOCAL INSTANCE brings in, which Main does not see
            (
                "localinstance",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals, Mid\nCap == 3\nASSUME Wrap(4) = 5 /\\ Wrap(5) = 0 /\\ Cap = 3",
                    ),
                    (
                        "Mid",
                        "EXTENDS Naturals\nLOCAL INSTANCE Caps\nWrap(n) == IF n + 1 > Cap THEN 0 ELSE n + 1",
                    ),
                    ("Caps", "Cap == 5"),
                ],
            ),
            // a WITH expression is Main's, so its Step is Main's, not Sub's LOCAL Step
            (
                "with",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals\nStep == 5\nINSTANCE Sub WITH c <- Step\nASSUME Val = 6 /\\ Step = 5",
                    ),
                    (
                        "Sub",
                        "EXTENDS Naturals\nCONSTANT c\nLOCAL Step == 1\nVal == c + Step",
                    ),
                ],
            ),
            // the instance's LOCAL Pick is not the Pick Main's ASSUME reads, even when the
            // instance brings all of Main's definitions
            (
                "assume",
                &[
                    (
                        "Main",
                        "EXTENDS Outer\nINSTANCE Inner\nASSUME Pick = 9 /\\ Read = 1",
                    ),
                    ("Outer", "Pick == 9"),
                    ("Inner", "LOCAL Pick == 1\nRead == Pick"),
                ],
            ),
            // the bundled Bags' LOCAL Sum, beside a Sum of Main's own, as in Huang
            (
                "bags",
                &[(
                    "Main",
                    "EXTENDS Naturals, Bags\nSum(a, b) == a + b\nASSUME Sum(1, 2) = 3 /\\ BagCardinality(SetToBag({1, 2, 3})) = 3",
                )],
            ),
        ];
        for (case, files) in cases {
            let r = compile_main(case, files, "");
            assert!(r.is_ok(), "{case}: {r:?}");
        }
        // with a cfg's scoped overrides, which find a renamed definition by where it was written
        let with_cfg: &[CfgCase] = &[
            // TLC: true; the substituted Cap is Main's, not Lib's LOCAL Cap
            (
                "scopedcfg",
                &[
                    ("Main", "EXTENDS Naturals, Lib\nCap == 4\nASSUME Use = 4"),
                    (
                        "Lib",
                        "EXTENDS Naturals\nLOCAL Cap == 6\nLimit == 3\nUse == Limit + 0 * Cap",
                    ),
                ],
                "CONSTANT Limit <- [Lib] Cap\n",
            ),
            // TLC: true; the value is Lib's LOCAL Pick's, beside Main's own Pick and Other's
            (
                "scopedvalue",
                &[
                    (
                        "Main",
                        "EXTENDS Other\nINSTANCE Lib\nPick == 9\nASSUME Read = 2 /\\ Pick = 9 /\\ OtherPick = 3",
                    ),
                    ("Lib", "LOCAL Pick == 1\nRead == Pick"),
                    ("Other", "LOCAL Pick == 3\nOtherPick == Pick"),
                ],
                "CONSTANT Pick = [Lib]2\n",
            ),
            // TLC: true; the value is B's LOCAL Pick's alone, though A's has the same name
            (
                "scopedtwo",
                &[
                    (
                        "Main",
                        "EXTENDS Global\nINSTANCE A\nINSTANCE B\nASSUME ReadA = 1 /\\ ReadB = 3 /\\ Other = 9",
                    ),
                    ("Global", "Pick == 9\nOther == 7"),
                    ("A", "LOCAL Pick == 1\nReadA == Pick"),
                    ("B", "LOCAL Pick == 2\nReadB == Pick"),
                ],
                "CONSTANT Pick = [B]3\nCONSTANT Other <- [Global] Pick\n",
            ),
        ];
        for (case, files, cfg) in with_cfg {
            let r = compile_main(case, files, cfg);
            assert!(r.is_ok(), "{case}: {r:?}");
        }
    }

    /// Clashes the generator cannot rename apart, which it refuses rather than read as one
    #[test]
    fn local_clashes_that_cannot_be_renamed_are_refused() {
        let cases: &[Case] = &[
            // TLC: true; Lib, which Mid instantiates, binds a Step of its own, so renaming
            // Mid's LOCAL Step throughout Mid would capture it
            (
                "binder",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals, Mid\nStep(n) == n + 1\nASSUME Bump(1) = 3 /\\ Step(1) = 2",
                    ),
                    (
                        "Mid",
                        "EXTENDS Naturals\nLOCAL Step(n) == n + 2\nINSTANCE Lib\nBump(n) == Step(n)",
                    ),
                    ("Lib", "Any == \\E Step \\in {1} : Step = 1"),
                ],
                "",
                "Step is defined in both Mid and Main",
            ),
            // TLC: Step is defined twice in Main, through the INSTANCE and by Main
            (
                "twice",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals\nINSTANCE Lib\nStep(n) == n + 1\nASSUME Step(1) = 2",
                    ),
                    ("Lib", "EXTENDS Naturals\nStep(n) == n + 2"),
                ],
                "",
                "Operator Step already defined or declared",
            ),
            // TLC: true; Lib's LOCAL ++ is applied by its symbol, which a rename cannot reach
            (
                "localinfix",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals, Lib\na ++ b == a + b\nASSUME Val = 13 /\\ 1 ++ 2 = 3",
                    ),
                    (
                        "Lib",
                        "EXTENDS Naturals\nLOCAL a ++ b == a + b + 10\nVal == 1 ++ 2",
                    ),
                ],
                "",
                "++ is defined in both Lib and Main",
            ),
            // TLC: true; Mid's constant Pick, which the WITH substitutes, is no LOCAL of Inner's,
            // but the expansion would put 5 in Inner's uses of its LOCAL Pick
            (
                "withconstant",
                &[
                    ("Main", "INSTANCE Mid WITH Pick <- 5\nASSUME Read = 1"),
                    ("Mid", "CONSTANT Pick\nINSTANCE Inner\nMidRead == Pick"),
                    ("Inner", "LOCAL Pick == 1\nRead == Pick"),
                ],
                "",
                "Pick is declared by Mid and defined by a module it instantiates",
            ),
            // TLC: true; A's and B's LOCAL Picks are alike, so stay one definition, which a
            // value for B's alone cannot single out
            (
                "scopedalike",
                &[
                    (
                        "Main",
                        "INSTANCE A\nINSTANCE B\nASSUME ReadA = 1 /\\ ReadB = 3",
                    ),
                    ("A", "LOCAL Pick == 1\nReadA == Pick"),
                    ("B", "LOCAL Pick == 1\nReadB == Pick"),
                ],
                "CONSTANT Pick = [B]3\n",
                "a module holds B's Pick and another of that name",
            ),
        ];
        for (case, files, cfg, want) in cases {
            let err = compile_main(case, files, cfg).expect_err(case);
            let err = format!("{err:?}");
            assert!(err.contains(want), "{case}: {err}");
        }
    }

    /// A sequence of 12 10-bit elements fits two words; one of 13 needs more than 128 bits
    #[test]
    fn sequences_wider_than_two_words_are_refused() {
        let main = |k: u32| {
            format!(
                "EXTENDS Naturals, Sequences\nVARIABLE s\nTypeOK == s \\in Seq(0..1023) /\\ Len(s) <= {k}\nInit == s = <<>>\nNext == Len(s) < {k} /\\ s' = Append(s, 1023)"
            )
        };
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
        let fits = compile_main("wide12", &[("Main", &main(12))], cfg);
        assert!(fits.is_ok(), "{fits:?}");
        let err = compile_main("wide13", &[("Main", &main(13))], cfg)
            .expect_err("a 134-bit sequence is refused");
        assert!(
            format!("{err:?}").contains("a sequence of 134 bits does not fit 128 bits"),
            "{err:?}"
        );
        // a function whose domain is not 1..n is no sequence, though its values would fit one
        let off = compile_main(
            "offdomain",
            &[(
                "Main",
                "EXTENDS Naturals, Sequences\nVARIABLE s\nTypeOK == s \\in Seq(0..1023) /\\ Len(s) <= 12\nInit == s = [i \\in 2..13 |-> 1023]\nNext == UNCHANGED s",
            )],
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        )
        .expect_err("a function on 2..13 is refused");
        assert!(format!("{off:?}").contains("does not fit Seq"), "{off:?}");
        // an unbounded sequence that is another's element stays in one word, as it must
        let nested = compile_report(
            "nested",
            &[(
                "Main",
                "EXTENDS Naturals, Sequences\nVARIABLE s\nTypeOK == s \\in Seq(Seq(0..1023)) /\\ Len(s) <= 1\nInit == s = <<>>\nNext == s' = IF Len(s) = 0 THEN << <<1023>> >> ELSE <<>>",
            )],
            cfg,
        )
        .expect("a nested sequence generates");
        assert!(
            nested
                .notes
                .iter()
                .any(|n| n.contains("s[_]: no length bound; encoded up to length 6")),
            "{:?}",
            nested.notes
        );
    }
    /// The I/O record is an output, so it may not name the spec it records the run of
    #[test]
    fn refuses_an_io_record_over_the_spec() {
        let dir = std::env::temp_dir().join(format!("ws-record-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let spec = dir.join("Spec.tla");
        std::fs::write(&spec, "").unwrap();
        let path = |name: &str| dir.join(name).display().to_string();
        let args = |record: &str| {
            Args::parse_from([
                "tla-gpu-gen".to_string(),
                path("Spec.tla"),
                path("Spec.cfg"),
                path("m.rs"),
                "--io-record".into(),
                record.to_string(),
            ])
        };
        let err = refuse_shared_outputs(&args(&path("Spec.tla"))).unwrap_err();
        assert!(
            err.to_string().starts_with("--io-record ")
                && err.to_string().contains("is the same file as SPEC"),
            "{err}"
        );
        refuse_shared_outputs(&args(&path("io.json"))).expect("a path of its own passes");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// An integer Next steps below its Init values gets the `2^N - 1` values of room an
    /// explicit `--int-bits N` promises past those values on each side, above the greatest too
    #[test]
    fn int_bits_room_is_past_each_side_of_init() {
        let body = "EXTENDS Integers\nVARIABLE x\nInit == x \\in {0, 1}\nNext == \\/ x = 0 /\\ x' = -1\n        \\/ x = 1 /\\ x' = 4\n        \\/ x \\in {-1, 4} /\\ UNCHANGED x";
        let (_, report) = generate_with(
            "introom",
            &[("Main", body)],
            "INIT Init\nNEXT Next\n",
            &["--int-bits", "2"],
        )
        .unwrap();
        assert!(
            report.types.iter().any(|t| t == "x: -3..4"),
            "{:?}",
            report.types
        );
    }

    /// A recursive operator that never bottoms out is refused at the call depth limit, also in
    /// the conjuncts an invariant splits into, rather than overflowing the stack
    #[test]
    fn unbounded_recursion_is_refused() {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let cases = [
            // an invariant's conjuncts through a call
            "RECURSIVE R(_)\nR(n) == R(n + 1)\nInit == x = 0\nNext == UNCHANGED x\nInv == R(0)",
            // an invariant's conjuncts through a definition without parameters
            "RECURSIVE R\nR == R\nInit == x = 0\nNext == UNCHANGED x\nInv == R",
            // the actions Next splits into
            "RECURSIVE R(_)\nR(n) == x' = x /\\ R(n)\nInit == x = 0\nNext == R(0)\nInv == TRUE",
            // a definition without parameters inside an expression
            "RECURSIVE R\nR == IF x = 0 THEN R ELSE TRUE\nInit == x = 0\nNext == UNCHANGED x\nInv == R",
        ];
        for body in cases {
            let err = std::thread::Builder::new()
                .stack_size(crate::GEN_STACK)
                .spawn(move || {
                    compile_main(
                        "reclimit",
                        &[("Main", &format!("EXTENDS Integers\nVARIABLE x\n{body}"))],
                        cfg,
                    )
                    .expect_err("R never bottoms out")
                    .to_string()
                })
                .unwrap()
                .join()
                .unwrap();
            assert!(err.contains("R: calls nest past 4096"), "{body}: {err}");
        }
    }

    /// Outputs that reach an input or each other through `..` are refused before anything is
    /// written, and distinct ones pass
    #[test]
    fn refuses_outputs_that_name_one_file() {
        let dir = std::env::temp_dir().join(format!("ws-outputs-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("sub")).unwrap();
        let spec = dir.join("Spec.tla");
        std::fs::write(&spec, "").unwrap();
        let cfg = dir.join("Spec.cfg");
        let inputs = [("SPEC", spec.as_path()), ("CFG", cfg.as_path())];
        let via_sub = |name: &str| dir.join("sub").join("..").join(name);

        let over_spec = via_sub("Spec.tla");
        let err = distinct_outputs(&inputs, &[("--gpu-eligibility", &over_spec)]).unwrap_err();
        assert!(
            err.to_string().contains("is the same file as SPEC"),
            "{err}"
        );

        // neither file exists yet, so only their directories resolve
        let (json, elig) = (dir.join("m.json"), via_sub("m.json"));
        let err = distinct_outputs(
            &inputs,
            &[
                ("--emit-msl's metadata", &json),
                ("--gpu-eligibility", &elig),
            ],
        )
        .unwrap_err();
        assert!(
            err.to_string().contains("--gpu-eligibility")
                && err.to_string().contains("--emit-msl's metadata"),
            "{err}"
        );

        let (out, gpu) = (dir.join("m.rs"), via_sub("gpu.json"));
        distinct_outputs(&inputs, &[("OUT", &out), ("--gpu-eligibility", &gpu)]).unwrap();
        let _ = std::fs::remove_dir_all(&dir);
    }
}
