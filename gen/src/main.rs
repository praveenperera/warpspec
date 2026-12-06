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
mod cbor;
mod cfg;
mod const_eval;
mod cv;
mod emit;
mod explain;
mod gpu;
mod layout;
mod liveness;
mod locate;
mod meta;
mod pinst;
mod postcondition;
mod rt;
mod shadow;
mod stage;
mod sym;
mod text;
mod ty;

use clap::Parser as _;
use color_eyre::eyre::{Result, bail, eyre};
use cv::{CV, EVAL_ERROR};
use shadow::Loaded;
use stage::{Cx, Env, Gen, V};
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use ty::{Edge, Layout, Promotion, Reach, Step, Ty};
use warpspec_lir::gpu::{Blocker, Kind};
use warpspec_lir::{Dialect, LiveOff};
use warpspec_modules::Standard;
use warpspec_syntax::lower::{Assume, Ast, Def, Module};
use warpspec_syntax::resolved::Level;
use warpspec_syntax::{Library, SearchDir, check_file};
use warpspec_trace::gen_meta::{GenFailure, InitCut, Site as MetaSite, Summary};

#[derive(Clone, clap::Parser)]
#[command(version)]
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
    /// TLC's integers: an integer whose type and constraints leave a side open is encoded
    /// out to TLC's 32-bit bound on that side (`--int-bits 32`, kept within TLC's range), or
    /// with 16, 8 or the default bits of room when that cannot be staged, and an integer
    /// overflow TLC raises in an action is checked as the model runs even where no guard
    /// precedes it
    #[arg(long, conflicts_with = "int_bits")]
    tlc_ints: bool,
    /// Words for a sequence whose type and constraints give no length bound: it holds as
    /// many elements as that many 64-bit words fit, 1 to 16. When not given, one word, or
    /// two when one holds fewer than 8 elements
    #[arg(long, value_parser = clap::value_parser!(u32).range(1..=16))]
    seq_words: Option<u32>,
    /// A sequence a CONSTRAINT's `Len(s) <= k` caps holds k + 1 elements, so a successor the
    /// CONSTRAINT prunes keeps the element TLC reads on it, and the CONSTRAINT is checked on
    /// each successor rather than as the sequence's bound
    #[arg(long)]
    seq_cap_room: bool,
    /// Write what the run tells warpspec here as typed JSON (`warpspec_trace::gen_meta`):
    /// first the contract it is read under (`warpspec_trace::GENERATOR_CONTRACT`), then,
    /// once the run ends, its notes, prints, effects, overflow sites, actions and failure
    #[arg(long, hide = true, value_name = "PATH")]
    meta_out: Option<PathBuf>,
    /// Extra directories to look for EXTENDS modules in, before the built-in CommunityModules
    #[arg(long)]
    lib: Vec<PathBuf>,
    /// Directories to look for EXTENDS modules in before the spec's own directory, as TLC
    /// looks in its working directory first
    #[arg(long, value_name = "DIR")]
    lib_first: Vec<PathBuf>,
    /// Check safety only: PROPERTY entries other than `[]P` are left unchecked instead of
    /// lowered for the liveness pass; the model's header and the generator's output name them
    #[arg(long)]
    skip_liveness: bool,
    /// Keep every initial state, without VIEW deduplication or early stops on failing checks,
    /// so that a conformance check (`warpspec conform`) can match any state Init allows
    #[arg(long)]
    all_init: bool,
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
    /// Also lower the model for the CPU runner's Cranelift JIT, which checks it with no rustc:
    /// writes the IR to this .lir file, liveness atoms and the checks of pruned states included,
    /// so the JIT never parses the Rust model again, and its metadata and state layout beside
    /// it as .json, unless the lowering refuses the model, which
    /// --gpu-eligibility then says why. The path must end in .lir, where the JIT looks for
    /// the IR beside the .json
    #[arg(long, value_parser = lir_path)]
    emit_lir: Option<PathBuf>,
    /// Write what keeps the model off the GPU here, as `{"blockers": [...]}` (warpspec-lir's
    /// `gpu::Blocker`s): PROPERTIES that need the liveness pass and, with one of --emit-msl,
    /// --emit-cuda or --emit-lir, what that lowering refused; an empty list when nothing does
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
    /// Evaluate the constants without writing the files their IOUtils, CBOR, CSV and Json
    /// operators write, starting the processes IOUtils starts, or printing what they print,
    /// for a second run over inputs a first run already did that for, or a run whose model may
    /// be set aside: a process the --io-replay record does not hold is an error rather than
    /// run, and the `effects:` lines still name what it skipped
    #[arg(long)]
    no_effects: bool,
    /// After performing the file writes, record here what a second run needs to see what
    /// this one saw, as a JSON object of `files` (each written file's bytes before this run
    /// wrote it, null when it did not exist), `ran` (each process's exit value and output),
    /// `seen` (each file read, as the read found it, by the processes run before it),
    /// `probed` (each lookup of a directory, link or permission that resolving or checking
    /// a path made, likewise) and `times` (each `JavaTime` read, by the frame that read it).
    /// With --no-effects, `files` is empty, as the run wrote nothing
    #[arg(long)]
    io_record: Option<PathBuf>,
    /// Read files and process results from an `--io-record`, as they were for that run, so a
    /// second run over the same inputs sees what the first saw; a part the record leaves
    /// out is empty, so `{}` replays a run that wrote, ran and read nothing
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
    /// Variables held as handles into the model's interned arena (`Ty::Dyn`), each with why
    /// no packed type holds it; set for variables whose packed type fails (see
    /// `generate_interned`)
    #[arg(skip)]
    dyn_vars: BTreeMap<String, String>,
    /// Why the model computes temporaries in the interned arena, when a runtime set has no
    /// packed type but no variable stores it; set by `generate_interned`
    #[arg(skip)]
    arena_temps: Option<String>,
    /// Walk an action-level `\E` over a runtime set of more than `WITNESS_ELEMS` members in a
    /// loop rather than unrolling up to `FAMILY_ELEMS` of them; set when the unrolled code is
    /// over the size limit (see `run`)
    #[arg(skip)]
    member_loops: bool,
    /// Inferred universes, by tag, held to the integer room Init gives them (see `cv::IntRoom`
    /// and `stage::PAST_ROOM`); set by `generate_rounds`
    #[arg(skip)]
    held_rooms: BTreeSet<String>,
    /// Instead of generating a model, print counterexample states through the cfg's ALIAS:
    /// reads `{"states": [{var: TLA+ text}], "steps": [[state, next state]]}` from this file
    /// and writes each step's aliased state to OUT as `{"alias", "steps": [...]}`
    #[arg(long, conflicts_with_all = ["emit_msl", "emit_cuda", "emit_lir", "gpu_eligibility"])]
    eval_alias: Option<PathBuf>,
    /// Instead of generating a model, find the error TLC raises at a counterexample's last
    /// state: reads `{"state": {var: TLA+ text}, "site": "next" | "invariant", "invariant":
    /// name}` from this file and writes `{"error", "refused"}` to OUT (see `explain.rs`)
    #[arg(long, conflicts_with_all = ["emit_msl", "emit_cuda", "emit_lir", "gpu_eligibility", "eval_alias"])]
    explain_error: Option<PathBuf>,
    /// Instead of generating a model, evaluate the cfg's POSTCONDITIONs over a finished run:
    /// reads `{"mode", "counters", "stats", "missing", "counterexample": {"states", "actions"}}`
    /// from this file and writes each POSTCONDITION's outcome, in cfg order up to the first
    /// that does not hold, to OUT as `{"results": [...], "printed": [...]}`
    #[arg(long, conflicts_with_all = ["emit_msl", "emit_cuda", "emit_lir", "gpu_eligibility", "eval_alias", "explain_error"])]
    eval_postcondition: Option<PathBuf>,
    /// Also write `successors_inline`, `successors` with the emit code at every slot, which only
    /// the drivers' `--inline` ablation runs; without it that name calls `successors`, which
    /// keeps a large model's file, and the CPU JIT's parse of it, to the code a check runs
    #[arg(long)]
    inline: bool,
}

/// How `Rejected::Init` starts for a check TLC makes as it computes the initial states, such as
/// a constant invariant, whose evaluation raises an error
const INIT_EVAL_ERROR: &str = "Evaluating the initial states failed";

/// The `--int-bits` an integer with an unbounded side gets when the flag is not given
pub(crate) const DEFAULT_INT_BITS: u32 = 5;

/// Modules TLC builds in and the TLAPS proof modules, which are never lowered here; a local
/// copy of one is accepted only where `shadow::Loaded` finds nothing the generator would ignore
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

/// Operators of the modules in `STANDARD`, which a cfg may replace though no source here
/// defines them
const STANDARD_OPS: &[&str] = &[
    "Nat",
    "Int",
    "Real",
    "Infinity",
    "Seq",
    "Len",
    "Head",
    "Tail",
    "Append",
    "SubSeq",
    "SelectSeq",
    "Cardinality",
    "IsFiniteSet",
    "Print",
    "PrintT",
    "Assert",
    "JavaTime",
    "TLCGet",
    "TLCSet",
    "Permutations",
    "SortSeq",
    "RandomElement",
    "Any",
    "ToString",
    "TLCEval",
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

/// A spec or cfg that TLC rejects too. The generator exits with TLC's exit code for it, so the
/// CLI reports it as TLC does
#[derive(Debug)]
pub enum Rejected {
    /// SANY rejects the spec, or a module it needs cannot be read: TLC's exit 150
    Spec(String),
    /// The cfg does not parse, or names what the spec does not define: TLC's exit 151
    Config(String),
    /// `--tlc-ints`: a numeral outside TLC's 32-bit integers, in a loaded module or the cfg,
    /// which TLC fails on before it computes a state: its exit 255
    TooBig { numeral: String, in_cfg: bool },
    /// Evaluating Init, or a check TLC makes as it computes the initial states, raises an error
    /// TLC raises too, such as a false Assert or a division by zero: TLC's exit 75
    Init(String),
    /// An ASSUME is false, or evaluating it fails as TLC's evaluation does
    Assumption(String),
}

impl Rejected {
    /// TLC's exit code for the rejection
    fn exit_code(&self) -> i32 {
        match self {
            Self::Spec(_) => 150,
            Self::Config(_) => 151,
            Self::TooBig { .. } => 255,
            Self::Init(_) => 75,
            Self::Assumption(_) => 1,
        }
    }

    /// The failure warpspec reads from the `--meta-out` record
    fn failure(&self) -> GenFailure {
        match self {
            Self::Spec(m) => GenFailure::Spec(m.clone()),
            Self::Config(m) => GenFailure::Config(m.clone()),
            Self::TooBig { numeral, in_cfg } => GenFailure::TooBig {
                numeral: numeral.clone(),
                in_cfg: *in_cfg,
            },
            Self::Init(m) => GenFailure::Init(m.clone()),
            Self::Assumption(m) => GenFailure::Assumption(m.clone()),
        }
    }
}

impl std::fmt::Display for Rejected {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Spec(m) | Self::Config(m) | Self::Init(m) | Self::Assumption(m) => f.write_str(m),
            Self::TooBig { numeral, in_cfg } => {
                let place = if *in_cfg { " in the cfg" } else { "" };
                write!(f, "{TOO_BIG}{place}: {numeral}")
            }
        }
    }
}

impl std::error::Error for Rejected {}

/// TLC's words for a numeral outside its 32-bit integers
pub const TOO_BIG: &str = "TLC can't handle a number this big";

/// `--tlc-ints`: the first numeral of `m`, or of a module nested in it, outside TLC's 32-bit
/// integers; a numeral is never negative, as `-` is an operator
fn too_big(m: &Module) -> Option<i64> {
    fn walk(a: &Ast) -> Option<i64> {
        match a {
            Ast::Num(n) if i32::try_from(*n).is_err() => Some(*n),
            _ => warpspec_syntax::lower::children(a)
                .into_iter()
                .find_map(walk),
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
        .or_else(|| m.inner.iter().find_map(too_big))
}

/// The error enumerating Init gave: TLC's evaluation error when it is one TLC raises too,
/// otherwise what the generator could not lower, under `context`
fn init_failed(context: &str, m: String) -> color_eyre::Report {
    match crate::cv::eval_message(&m) {
        Some(why) => init_eval_error(why),
        None => eyre!("{context}{m}"),
    }
}

/// How TLC's error evaluating Init is worded, before why it failed
/// The end of the note on a slot whose branch count can pass `stage::MULT_MAX`, which the
/// runner's overflow hint looks for
const BRANCH_COUNT_NOTE: &str =
    "which a run cannot count, so reaching that stops it as an encoding overflow";

const INIT_FAILED: &str = "Evaluating Init failed: ";

/// Records prints collected in `start` into `builtins` before returning an early Init error
fn flush_init_prints(builtins: &const_eval::Builtins, start: &[rt::Start]) {
    for x in start {
        if let rt::StartKind::Print(parts) = &x.what {
            builtins.record_print(parts.join("  "));
        }
    }
}

/// TLC's error evaluating Init, for `why`
fn init_eval_error(why: &str) -> color_eyre::Report {
    Rejected::Init(format!("{INIT_FAILED}{why}")).into()
}

/// Where TLC stops computing the initial states, after the last of `Model::init`
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InitStop {
    /// Evaluating the cfg's VIEW of the next initial state fails
    View,
    /// The next branch of Init raises TLC's error, worded as the run reports it
    Eval(String),
    /// Evaluating a CONSTRAINT on the next initial state raises TLC's error, worded as the run
    /// reports it; unlike an Init branch error, TLC's `-dfid` and `-simulate` check earlier
    /// initial states before stopping on it
    Constraint(String),
}

/// A cfg that names what the spec does not define, or that does not parse
pub fn config_error(message: impl Into<String>) -> color_eyre::Report {
    Rejected::Config(message.into()).into()
}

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
    /// per module read from a copy that is not the built-in text, the operators TLC
    /// replaces with Java that the copy may define otherwise (`bundled::java_differs`)
    java_differs: HashMap<String, Vec<&'static str>>,
    /// (module, x) for each `INSTANCE .. WITH x <- x` a module writes, where x must mean
    /// that module's own x
    identity: Vec<(String, String)>,
    /// the LOCAL scoping of each loaded module, instantiated ones included
    locals: HashMap<String, Locals>,
    /// every constant and variable a loaded module declares, instantiated ones included
    declared: HashSet<String>,
    /// the definitions of the `STANDARD` modules the spec loads, which are evaluated natively
    /// rather than lowered, so a cfg substitution for one still names a definition
    standard_defs: HashSet<String>,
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
    /// The `STANDARD` modules the spec loads, lowered for their names and parameters only:
    /// their operators are evaluated natively, which a named instance's `I!Op` calls
    standard: HashMap<String, Module>,
}

/// The module search library for `args`: `--lib-first`, the spec's directory, `--lib`, then
/// the built-in modules
fn spec_library(args: &Args) -> Library {
    warpspec_modules::add_to(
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
    )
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
        standard: HashMap::new(),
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
                    uses.standard_defs
                        .extend(m.defs.iter().map(|d| d.name.clone()));
                    sources.standard.insert(file.name.to_string(), m);
                }
                continue;
            }
            Loaded::Ignored(why) => bail!("{shown}: {why}"),
        }
        if bundled::is_builtin_text(&file.name, &file.text) {
            uses.builtin_text.insert(file.name.to_string());
        }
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
    // Check every loaded Java-backed module (top-level and nested, local and built-in) against
    // its full resolved transitive import closure so a changed EXTENDS/INSTANCE or modified
    // imported helper cannot silently diverge from TLC's Java override
    let standard: HashSet<&str> = STANDARD.iter().copied().collect();
    for name in sources.modules.keys() {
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
        None => bail!("module {name} not found"),
    };
    let params: HashMap<String, Vec<String>> = m
        .instances
        .iter()
        .filter(|i| !i.params.is_empty())
        .map(|i| (i.name.clone(), i.params.clone()))
        .collect();
    bundled::refuse_overrides(&mut m);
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
        let mut inst = inst;
        let mut group = Vec::new();
        // an INSTANCE the model never uses may fail to lower or expand; skip it then, as SANY
        // has already checked the spec
        if let Err(e) = load(sources, &inst.module, &mut group, uses, skipped) {
            if e.downcast_ref::<NotLowered>().is_none() {
                return Err(e);
            }
            meta::note(format!("INSTANCE {} not loaded: {e}", inst.module));
            skipped.push(inst.module.clone());
            continue;
        }
        if !inst.name.is_empty() {
            for g in &mut group {
                bundled::refuse_qualified_natives(g, &uses.builtin_text);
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
        let renamed = rename_local_clashes(&mut group, uses, &inst.module).renamed;
        // a parameter that names a variable of M is that variable's substitution
        let ps = match params.get(&inst.name) {
            Some(ps) => match pinst::variable_params(&inst, ps, &group) {
                Ok((with_vars, ps)) => {
                    inst = with_vars;
                    Some(ps)
                }
                Err(e) => {
                    meta::note(format!("INSTANCE {} not expanded: {e}", inst.module));
                    skipped.push(inst.module.clone());
                    continue;
                }
            },
            None => None,
        };
        let own = ps.as_deref().unwrap_or(&[]);
        uses.identity.extend(
            inst.subs
                .iter()
                .filter(|(x, e)| matches!(e, Ast::Ident(y) if y == x))
                .map(|(x, _)| (m.name.clone(), x.clone())),
        );
        let expanded = match &ps {
            Some(ps) => pinst::expand(&inst, ps, &group),
            None => pinst::check_group(&inst, &group)
                .and_then(|()| warpspec_syntax::lower::expand(&inst, &group)),
        };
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
                // the standard modules' operators, which no expansion copies, are the
                // instance's too
                if !prefix.is_empty() && ps.is_none() {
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
                meta::note(format!("INSTANCE {} not expanded: {e}", inst.module));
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
            false => Rc::new(warpspec_syntax::lower::resolve_def_symbols(d, &user)),
        })
        .collect();
    for a in &mut m.assumes {
        a.expr = warpspec_syntax::lower::resolve_symbols(&a.expr, &user);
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
            (Some((name, m)), _) => {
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
fn standard_alias(name: String, d: &Def) -> Rc<Def> {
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
    Rc::new(Def {
        name,
        params,
        op_arity: d.op_arity.clone(),
        body,
    })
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
/// INSTANCE's group
fn rename_local_clashes(modules: &mut [Module], uses: &mut Uses, root: &str) -> LocalRenames {
    let Uses {
        locals,
        declared,
        fresh,
        abstract_vars,
        instance_params,
        standard_defs,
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
            let clashes = bodies[x].len() > 1 || standard_defs.contains(x);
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
            if bundled::has_native(&om, &on)
                || nested_reads(&owner, x)
                || twice(range)
                || fresh.contains_key(&(m.name.clone(), x.clone())) && twice(0..m.defs.len())
            {
                continue;
            }
            let y = format!("{x}__local_{owner}");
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
        let renamed: std::result::Result<Vec<Rc<Def>>, String> = m.defs[range.clone()]
            .iter()
            .zip(range.clone())
            .map(|(d, k)| {
                if !reads(k) {
                    return Ok(d.clone());
                }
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
        let assumes: std::result::Result<Vec<Assume>, String> = match scope {
            Scope::Module => m
                .assumes
                .iter()
                .map(|a| {
                    Ok(Assume {
                        expr: rename(&a.expr, &x, &y)?,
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
        m.defs.splice(range, renamed);
        m.assumes = assumes;
        renamed_names.insert((m.name.clone(), x.clone()));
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

/// Checks that the spec defines every operator the cfg names, as TLC does while it reads the
/// cfg, before it evaluates any ASSUME
fn check_cfg_names(g: &Gen, cfg: &cfg::Base) -> Result<()> {
    let mut named: Vec<(&str, &String)> = Vec::new();
    for (what, ns) in [
        ("SPECIFICATION", cfg.spec.as_slice()),
        ("INIT", cfg.init.as_slice()),
        ("NEXT", cfg.next.as_slice()),
        ("PROPERTY", &cfg.properties[..]),
        ("INVARIANT", &cfg.invariants[..]),
        ("CONSTRAINT", &cfg.constraints[..]),
        ("ACTION_CONSTRAINT", &cfg.action_constraints[..]),
        ("SYMMETRY", cfg.symmetry.as_slice()),
        ("POSTCONDITION", &cfg.postconditions[..]),
    ] {
        named.extend(ns.iter().map(|n| (what, n)));
    }
    match named.into_iter().find(|(_, n)| g.cfg_def(n).is_none()) {
        Some((what, n)) => Err(config_error(format!(
            "the {what} {n} named in the cfg is not defined in the spec"
        ))),
        None => Ok(()),
    }
}

/// The cfg's invariants and constraints as names, which `checked` hands out for one TLC
/// computes once at startup
fn checked_names(cfg: &cfg::Base) -> HashMap<String, Ast> {
    cfg.invariants
        .iter()
        .chain(&cfg.constraints)
        .chain(&cfg.action_constraints)
        .map(|n| (n.clone(), Ast::Ident(n.clone())))
        .collect()
}

/// What is evaluated to check the cfg's invariant or constraint `n`: its name when TLC
/// computes it once at startup (`Gen::startup`), so its value is read and what it printed is
/// not printed again for each state, else its body; none for an undefined one
fn checked<'a>(g: &Gen<'a>, named: &'a HashMap<String, Ast>, n: &str) -> Option<&'a Ast> {
    if g.startup.iter().any(|s| s == n) {
        return named.get(n);
    }
    g.cfg_def(n).map(|d| &d.body)
}

/// What evaluating a constant-level definition once, as TLC does at startup, gives
enum Startup {
    /// Its value
    Value(CV),
    /// TLC's error evaluating it, as a suffix for the message that reports it
    Error(String),
    /// A value the generator does not hold as a constant, left to the search
    Unknown,
}

fn startup_value(g: &Gen, body: &Ast) -> Startup {
    let mut cx = Cx::default();
    match g.ev(&mut cx, &None, body) {
        Err(m) if m.starts_with(EVAL_ERROR) => Startup::Error(format!(": {}", cv::unmarked(&m))),
        // a constant's guards fold away, so an error check that is simply false, such as
        // `Assert(FALSE, msg)`'s, is one TLC raises evaluating it
        _ if cx.checks.iter().any(|(c, k)| c == "false" && k.raises()) => {
            Startup::Error(String::new())
        }
        Ok(V::C(c)) if cx.checks.is_empty() => Startup::Value(c),
        _ => Startup::Unknown,
    }
}

/// The body of definition `r` when TLC computes it once at startup as a constant: it has no
/// parameters and its level is constant. TLC decides that by a bound on the level that counts
/// every argument (`reach`), so `Inv == Range(<<x>>) # {0}` is evaluated on states though
/// SANY finds it constant when Range ignores its argument
fn startup_constant<'a>(g: &Gen<'a>, levels: &HashMap<String, Level>, r: &str) -> Option<&'a Ast> {
    let d = g.defs.get(r)?;
    (levels.get(r) == Some(&Level::Constant)
        && d.params.is_empty()
        && !reach(r, g, &mut HashMap::new()).1)
        .then_some(&d.body)
}

/// Whether the cfg's INVARIANT or PROPERTY `n` is a constant-level definition, which TLC
/// evaluates once at startup rather than on states
fn constant_check<'a>(
    g: &Gen<'a>,
    levels: &HashMap<String, Level>,
    constants: &HashSet<&str>,
    n: &str,
) -> Option<&'a Ast> {
    if constants.contains(n) {
        return None;
    }
    startup_constant(g, levels, g.subst.get(n).map_or(n, String::as_str))
}

/// Refuses a constant-level INVARIANT or PROPERTY whose value is not TRUE, as TLC does once,
/// at startup, before it computes any state ("The invariant of Inv is equal to FALSE")
fn check_constant_checks(
    g: &Gen,
    cfg: &cfg::Base,
    levels: &HashMap<String, Level>,
    constants: &HashSet<&str>,
) -> Result<()> {
    for (what, names) in [
        ("invariant", &cfg.invariants),
        ("property", &cfg.properties),
    ] {
        for n in names {
            // TLC checks at startup only a definition the cfg names; a constant replaced by
            // one is checked on every state
            let Some(body) = constant_check(g, levels, constants, n) else {
                continue;
            };
            match startup_value(g, body) {
                // a value that is no Boolean fails TLC's evaluation of the check instead,
                // which the initial states' check reports as TLC does
                Startup::Value(c) if c == CV::Bool(false) => {
                    return Err(config_error(format!("The {what} of {n} is equal to {c}")));
                }
                // TLC raises the error evaluating it at startup, before any successor
                Startup::Error(m) => {
                    return Err(Rejected::Init(format!(
                        "{INIT_EVAL_ERROR}: evaluating the {what} {n} raises TLC's error{m}"
                    ))
                    .into());
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// Checks the ASSUMEs of the root module and of those it extends, as TLC does before it
/// computes a state (it skips those of instantiated modules). One that stages to FALSE is
/// refused with TLC's words; so is one whose evaluation fails as TLC's does. Any other ASSUME
/// the generator cannot evaluate, such as one calling an operator TLC implements in Java that
/// the generator does not reproduce, refuses the model as unsupported, since a search that ran
/// without it could pass where TLC fails
fn check_assumes<'a>(g: &Gen<'a>, modules: &'a [Module]) -> Result<()> {
    // TLC computes its constant definitions before the ASSUMEs, so what they print, draw
    // and write comes first
    startup_pass(g);
    for m in modules {
        for a in &m.assumes {
            let at = format!("{} of module {}", a.range, m.name);
            let mut cx = Cx::default();
            // TLC evaluates an ASSUME once, before any state, so what it prints, draws or sets
            // through TLC's Java operators stands
            let name = format!("ASSUME at {at}");
            g.builtins.take_failed();
            g.builtins.enter(const_eval::FrameKind::Assume, &name);
            let v = g.ev(&mut cx, &None, &a.expr);
            g.builtins.leave(true, &name).map_err(|m| eyre!(m))?;
            // an ASSUME is constant, so every guard folds away and an error check that is
            // simply false, such as `Assert(FALSE, msg)`'s, is one TLC raises evaluating it,
            // whatever the staging met after it
            if cx.checks.iter().any(|(c, k)| c == "false" && k.raises()) {
                return Err(Rejected::Assumption(format!(
                    "ASSUME at {at}: evaluating it fails (a false Assert or an evaluation error)"
                ))
                .into());
            }
            let why = match v {
                // a check raised while staging is an error TLC would report if it were reached
                Ok(_) if !cx.checks.is_empty() => "it raises runtime checks".to_string(),
                Ok(V::C(CV::Bool(true))) => continue,
                // TLC's words
                Ok(V::C(CV::Bool(false))) => {
                    return Err(Rejected::Assumption(format!("Assumption {at} is false")).into());
                }
                // a constant TLC evaluates and finds no Boolean
                Ok(V::C(c)) => {
                    return Err(Rejected::Assumption(format!(
                        "ASSUME at {at}: its value {c} is not a Boolean"
                    ))
                    .into());
                }
                Ok(v) => format!("it is not a constant boolean: {v:?}"),
                Err(m) => m,
            };
            // one whose Java fails fails in TLC too, and so does one whose evaluation fails as
            // TLC's does; one calling Java the generator does not reproduce is TLC's to decide,
            // so it is refused below rather than reported as TLC's failure
            if why.starts_with(EVAL_ERROR) || g.builtins.take_failed() {
                return Err(Rejected::Assumption(format!("ASSUME at {at}: {why}")).into());
            }
            // not TLC's error, so no `Rejected::Assumption`, which warpspec reports as TLC's
            // exit 10; leaving it unchecked would let a FALSE one pass, and no corpus model
            // relies on one the generator cannot evaluate
            bail!(
                "unsupported: the generator cannot evaluate the ASSUME at {at} ({why}), and TLC \
                 checks every ASSUME before any state, so the check stops rather than pass \
                 without it; rewrite it as a constant expression the generator evaluates, or \
                 check it with TLC"
            );
        }
    }
    Ok(())
}

/// Computes the definitions TLC computes once at startup (`Gen::startup`), so each keeps the
/// value it has then; one it cannot compute is computed at its use instead
fn startup_pass(g: &Gen) {
    g.builtins.set_startup(true);
    alias::eval_startup(g);
    // a definition the shaped pass evaluated is computed once here, as TLC computes it once
    for n in &g.startup {
        if !g.startup_done.borrow().contains_key(n) {
            let _ = g.ev(&mut Cx::default(), &None, &Ast::Ident(n.clone()));
        }
    }
    g.builtins.set_startup(false);
}

/// For an evaluation after the check (ALIAS, POSTCONDITION, `--explain-error`): computes
/// the definitions TLC computed at startup and then its ASSUMEs as the check's generation
/// did, reading files as its `--io-replay` record says they were, so a definition keeps the
/// value TLC gave it rather than one read after the check's own writes. The pass reads the
/// clock and each process's result from the record and never starts a process, as TLC did
/// both once, before its search; one the record lacks stops the evaluation. What the pass
/// printed and wrote is left out of the returned mark's [`const_eval::Io::since`]; the
/// evaluation that follows still sees those writes, an ASSUME's included, when it reads the
/// file
pub(crate) fn replay_startup<'a>(
    g: &mut Gen<'a>,
    modules: &'a [Module],
) -> Result<const_eval::IoMark> {
    g.startup = startup_defs(modules, g)
        .into_iter()
        .map(String::from)
        .collect();
    g.builtins.set_replay(const_eval::Replay::Startup);
    // the check passed its ASSUMEs, so only what they did outside the spec matters here
    let _ = check_assumes(g, modules);
    if let Some(m) = g.builtins.set_replay(const_eval::Replay::AfterCheck) {
        bail!("{m}");
    }
    Ok(g.builtins.io_mark())
}

/// The operators that print, draw, or read or write a file through TLC's Java
const ACTS: &[&str] = &[
    "Print",
    "PrintT",
    "RandomElement",
    "JavaTime",
    "JsonSerialize",
    "ndJsonSerialize",
    "CSVWrite",
    "IOSerialize",
    "Serialize",
    "JsonDeserialize",
    "ndJsonDeserialize",
    "Deserialize",
    "CSVWriteRecord",
    "CSVRead",
    "CSVRecords",
    "CBORSerialize",
    "CBORDeserialize",
    "SVGSerialize",
    "RandomSubset",
    "RandomSetOfSubsets",
    "TestRandomSetOfSubsets",
];

/// Whether the definition named `n` reaches an operator in ACTS, and whether it reaches
/// one that is not at constant level, as TLC bounds a level (`getLevelBound`): through every
/// name its body and its calls' arguments use, whether or not the callee reads them, and
/// through a prime, UNCHANGED, `\cdot`, ENABLED or temporal form, which TLC counts above
/// constant level even on a constant
fn reach(n: &str, g: &Gen, seen: &mut HashMap<String, (bool, bool)>) -> (bool, bool) {
    if let Some(r) = seen.get(n) {
        return *r;
    }
    // a standard module is never lowered, so its operator is TLC's own only where no
    // definition of that name is in scope: without EXTENDS TLC, a spec may define TLCGet
    let tlcs = !(STANDARD_OPS.contains(&n) && g.defs.contains_key(n));
    let r = if g.vars.iter().any(|v| v == n) || tlcs && matches!(n, "TLCGet" | "TLCSet") {
        (false, true)
    } else if tlcs && ACTS.contains(&n) {
        (true, false)
    } else if let Some(d) = g.defs.get(n) {
        // a recursive definition reaches what it reaches without itself
        seen.insert(n.to_string(), (false, false));
        let mut names = BTreeSet::new();
        let raised = idents(&d.body, &mut names);
        names.iter().fold((false, raised), |(a, s), m| {
            let (ma, ms) = reach(m, g, seen);
            (a || ma, s || ms)
        })
    } else {
        (false, false)
    };
    seen.insert(n.to_string(), r);
    r
}

/// The names `a` uses, as identifiers or operators it applies, and whether it holds a form
/// whose level TLC counts above constant whatever its operands are
fn idents<'b>(a: &'b Ast, out: &mut BTreeSet<&'b str>) -> bool {
    let mut raised = match a {
        Ast::Ident(x) | Ast::Apply(x, _) => {
            out.insert(x);
            false
        }
        Ast::Prime(_) | Ast::Unchanged(_) | Ast::BoxAction(..) | Ast::Temporal(..) => true,
        Ast::Bin(op, ..) => *op == act::CDOT,
        _ => false,
    };
    for c in warpspec_syntax::lower::children(a) {
        raised |= idents(c, out);
    }
    raised
}

/// The definitions TLC computes before the ASSUMEs that print, draw, or read or write a file
/// through its Java, in module order. TLC evaluates every definition without parameters at
/// constant level once at startup and keeps its value; only those reaching such an operator
/// are evaluated here, as the others have the same value whenever they are computed, and a
/// read among them must come before a later definition's write to the same file. One that
/// reaches a variable, `TLCGet` or `TLCSet` is not at constant level, and TLC computes it at
/// each use
fn startup_defs<'a>(modules: &'a [Module], g: &Gen) -> Vec<&'a str> {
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

/// What the run an `--io-record` lists saw: each file it wrote as it was before, and what each process it ran gave
fn read_io_record(p: &Path) -> Result<const_eval::Record> {
    let text = std::fs::read_to_string(p).map_err(|e| eyre!("{}: {e}", p.display()))?;
    const_eval::Record::from_json(&text).map_err(|e| eyre!("{}: {e}", p.display()))
}

/// Prints and writes what evaluating the constants printed and wrote, as TLC does before its
/// search, and records what the writes replaced for `--io-record`. With `--no-effects` it
/// writes nothing but the record of what the run read, which an evaluation after the check
/// replays
fn perform_effects(args: &Args, io: &const_eval::Io) -> Result<()> {
    let before = if args.no_effects {
        io.reads()
    } else {
        io.apply().map_err(|m| eyre!(m))?
    };
    if let Some(p) = &args.io_record {
        let text = before.to_json().map_err(|m| eyre!(m))?;
        std::fs::write(p, text).map_err(|e| eyre!("{}: {e}", p.display()))?;
    }
    Ok(())
}

/// Names what evaluating the constants read, printed or wrote, with `--no-effects` too,
/// which skips the prints and writes: a caller that ran this generation to see the model
/// learns it cannot stand for one that performs them. A run that stops before naming them
/// leaves them unknown in the `--meta-out` record
fn report_effects(io: Option<&const_eval::Io>) {
    meta::effects(io.map_or(&[], |io| &io.effects));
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
        return Err(config_error(format!(
            "the cfg names {what} but neither SPECIFICATION nor INIT and NEXT"
        )));
    }
    if let Some(m) = skipped.first() {
        bail!("INSTANCE {m} did not load or expand");
    }
    check_constants(modules, defs, cfg)
}

/// Checks that the cfg gives every constant of the root module and the modules it extends a
/// value, a replacement or a table, and replaces only by definitions, as TLC requires before
/// it checks anything
fn check_constants(
    modules: &[Module],
    defs: &HashMap<String, &Def>,
    cfg: &cfg::Base,
) -> Result<()> {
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
        return Err(config_error(format!(
            "constant {c} has no value in the cfg"
        )));
    }
    // TLC replaces only a constant or a definition, not a variable or a name it cannot find;
    // an operator symbol, such as `+`, is left to the standard modules TLC builds in
    let declared = |n: &str| {
        // a variable is never replaced, whatever standard operator it is named after
        !modules.iter().any(|m| m.variables.iter().any(|v| v == n))
            && (defs.contains_key(n)
                || modules.iter().any(|m| m.constants.iter().any(|c| c == n))
                || STANDARD_OPS.contains(&n)
                || !n.chars().all(|c| c.is_alphanumeric() || c == '_'))
    };
    if let Some((x, _)) = cfg.substitutions.iter().find(|(x, _)| !declared(x)) {
        return Err(config_error(format!(
            "the cfg replaces {x}, which the spec neither declares as a constant nor defines, and TLC refuses that (\"the identifier {x} does not appear in the specification\")"
        )));
    }
    if let Some((x, y)) = cfg
        .substitutions
        .iter()
        .find(|(_, y)| !defs.contains_key(y.as_str()))
    {
        let variable = modules.iter().any(|m| m.variables.contains(y));
        return Err(config_error(if variable {
            format!("the cfg substitutes the variable {y} for {x}, which TLC refuses as undefined")
        } else {
            format!("the cfg substitutes {y}, which is not defined, for {x}")
        }));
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
        cfg::Value::Tuple(xs) => CV::Tup(xs.iter().map(cfg_cv).collect()),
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
    /// Next's actions in the order TLC's coverage lists them, those no slot takes among them
    pub actions: Vec<String>,
}

/// One unrolled action instance
pub struct Slot {
    pub label: String,
    pub cx: Cx,
    pub writes: Vec<(usize, u32, u32, String)>,
    /// What TLC still checks on the successor when CONSTRAINT or ACTION_CONSTRAINT prunes it;
    /// None for a slot whose successor is never pruned or has nothing to check
    pub pruned: Option<Pruned>,
    /// The CONSTRAINT conjuncts not compiled into bounds, staged over the successor's values
    /// before they are packed; None where they hold on every successor the slot builds
    pub constraint: Option<SlotConstraint>,
    /// Where the ACTION_CONSTRAINT's checks start in `cx.checks`: TLC evaluates it only on a
    /// successor the CONSTRAINT keeps, so its errors come after the CONSTRAINT's pruning
    pub ac_from: usize,
    /// The successor as a trace shows it, for a slot with no `pruned` checks whose CONSTRAINT
    /// or ACTION_CONSTRAINT may raise an error on it: TLC generated it, so its trace ends there
    pub raised: Option<Shown>,
}

/// A successor's value of each variable as a trace prints it, every runtime set literal placed
/// in a universe so its members print once and in order, or why it cannot be printed, with the
/// statements that compute them
pub struct Shown {
    pub vars: BTreeMap<String, Result<V, String>>,
    pub stmts: Vec<stage::Stmt>,
}

/// What one bound did to the type it bounds
#[derive(Clone, Copy, PartialEq, Eq)]
enum Applied {
    /// It doesn't apply to the type, and stays a conjunct the run evaluates
    No,
    /// It sizes the type, which holds no value past it
    Bound,
    /// It sizes the type with room past it, and stays a conjunct the run evaluates on a value
    /// in that room
    Checked,
}

/// The residual CONSTRAINT on one slot's successor, over the values the slot computes, so a
/// value the constraint prunes need not fit the layout, as TLC needs no encoding for it
pub struct SlotConstraint {
    /// The checks evaluating the constraint raised, in order, each of which stops the run when
    /// it fails, as TLC's error would, with the kind of error it raises
    pub checks: Vec<(String, stage::Kind)>,
    /// The constraint itself
    pub holds: String,
}

/// The checks TLC makes on a successor that CONSTRAINT or ACTION_CONSTRAINT prunes, which it
/// counts as generated but never explores: the invariants on the state and each `[][A]_v`
/// conjunct on the transition. They are staged over the values the slot computes for the
/// successor rather than over its packed form, since a value past a CONSTRAINT bound need not
/// fit the layout
pub struct Pruned {
    /// The slot's statements, then those these checks add
    pub stmts: Vec<stage::Stmt>,
    /// The invariants, then the `[]P` properties, in `INVARIANT_NAMES` order
    pub invs: Vec<Invariant>,
    /// Each `[][A]_v` conjunct, in `live::ACTION` order: its value and the checks that must
    /// hold for it to be defined, each with the kind of error its failure raises
    pub actions: Vec<(String, Vec<(String, stage::Kind)>)>,
    /// The successor's value of each variable as a trace prints it, every runtime set literal
    /// placed in a universe so its members print once and in order, or why it cannot be
    /// printed, which costs only a trace ending in this successor
    pub shown: BTreeMap<String, Result<V, String>>,
    /// `stmts`, then those `shown` adds, which only the trace module runs
    pub shown_stmts: Vec<stage::Stmt>,
}

impl Pruned {
    /// Whether a check it makes on slot `sl`'s pruned successor may fail
    pub fn may_fail(&self, sl: &Slot) -> bool {
        sl.cx
            .checks
            .iter()
            .any(|(_, k)| *k == stage::Kind::Truncated)
            || self
                .invs
                .iter()
                .any(|i| i.holds != "true" || !i.errors.is_empty() || !i.overflows.is_empty())
            || self
                .actions
                .iter()
                .any(|(h, oks)| h != "true" || !oks.is_empty())
    }
}

/// A check TLC makes on an initial state the CONSTRAINT prunes, which fails on it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitFail {
    /// The invariant at this index of `INVARIANT_NAMES` is false, or with `error` raises
    /// TLC's error evaluating it
    Invariant { at: usize, error: bool },
    /// The PROPERTY's state-predicate conjunct at this index of `live::INIT` is false, or with
    /// `error` raises TLC's error evaluating it
    Property { at: usize, error: bool },
}

/// Which of the model's lists holds an initial state: `INIT`, the states the CONSTRAINT
/// keeps, or `INIT_PRUNED`, the ones it prunes that fail a check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitClass {
    Kept,
    Pruned,
}

/// What TLC's checks of one initial state find, in its order: the invariants, then the
/// PROPERTIES' initial-state conjuncts
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InitChecked {
    Holds,
    Fails(InitFail),
    /// A check the generator cannot settle on the state, which the run makes instead;
    /// `property` is true when a PROPERTY's initial predicate was the unsettled check
    Undecided {
        property: bool,
    },
}

/// One initial state's checks to settle. `start` is where a state the CONSTRAINT prunes,
/// which only the generator checks, leaves what the checks print and set; a kept state's
/// checks run again in the model, so the generator keeps none of their effects
struct InitCheck<'g, 'a, 's> {
    g: &'g Gen<'a>,
    assigns: &'g BTreeMap<String, V>,
    invariants: &'g [(String, &'a Ast, Env<'a>)],
    live: &'g liveness::Live<'a>,
    start: Option<&'s mut Vec<rt::Start>>,
}

/// TLC's checks of one initial state, in its order. A state the CONSTRAINT prunes must be
/// settled, so a check the generator cannot evaluate to a constant stops the generation; on
/// a kept state it is [`InitChecked::Undecided`], as is one that reads or sets TLC's
/// registers, which the run reads as it checks the state, or one whose evaluation would
/// print, read or write a file through TLC's Java a second time
/// How Init handles VIEW deduplication and early stops on failing checks
#[derive(Clone, Copy, PartialEq, Eq)]
enum InitPolicy {
    /// TLC search order: deduplicate by VIEW and cut Init after the first state whose check
    /// stops TLC
    Search,
    /// Complete initial-state list (`--all-init`, for `conform`): keep every initial state
    /// regardless of VIEW collisions or failing checks on earlier initial states
    Complete,
}

/// Where the generator stops reading Init's branches
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InitEnd {
    /// Every branch is read
    All,
    /// At this branch, which raises TLC's error
    Raised(usize),
    /// At this state, whose CONSTRAINT raises TLC's error; `constraint_error` is whether an
    /// invariant could fail or run effects on this state (which `--simulate` checks first)
    ConstraintRaised { at: InitAt, constraint_error: bool },
    /// Before state `next`, after the one whose invariant TLC's search stops on;
    /// `constrained` is whether the CONSTRAINT made effects on that state
    Violated { next: InitAt, constrained: bool },
}

/// An initial state among Init's branches: the `member`th of those branch `branch` stands for
/// (`Cx::init_states`), or the end of the branch's states where `member` is their count
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct InitAt {
    branch: usize,
    member: usize,
}

impl InitAt {
    /// Drops the branches and members from this state on, which TLC never evaluates
    fn keep_before(self, brs: &mut Vec<Cx>) {
        brs.truncate(self.branch + 1);
        if self.member == 0 {
            brs.truncate(self.branch);
            return;
        }
        if let Some(Cx {
            init_members: Some((_, members)),
            ..
        }) = brs.get_mut(self.branch)
            && self.member < members.len()
        {
            *members = Rc::new(members[..self.member].to_vec());
        }
    }
}

/// TLC's error an Init branch raises, where Init is constant and a check that fails is a
/// constant false one; None for a branch without checks, and an error for a check that may
/// fail, which the generator cannot settle
fn init_branch_raises(b: &Cx) -> Result<Option<String>> {
    let Some((c, _)) = b.checks.first() else {
        return Ok(None);
    };
    let raised = b.checks.iter().find_map(|(c, k)| match k {
        stage::Kind::Assert if c == "false" => {
            Some("the first argument of Assert evaluated to FALSE")
        }
        stage::Kind::Error(_) if c == "false" => Some(
            b.failed
                .as_deref()
                .unwrap_or("an evaluation error, such as a function applied outside its domain"),
        ),
        _ => None,
    });
    match raised {
        Some(why) => Ok(Some(why.to_string())),
        None => bail!("Init raises a check that may fail: {c}"),
    }
}

fn init_checks(c: InitCheck<'_, '_, '_>) -> Result<InitChecked> {
    let InitCheck {
        g,
        assigns,
        invariants,
        live,
        start,
    } = c;
    let kept = start.is_none();
    let effects = std::cell::RefCell::new(Vec::new());
    let mut acts = HashMap::new();
    // whether the check fails on the state: Some(true) where evaluating it raises TLC's
    // error, which a value that is no Boolean is too; None in the outer Option where the
    // generator cannot tell on a kept state
    let fails = |what: &str, env: &Env<'_>, p: &Ast| -> Result<Option<Option<bool>>> {
        let mut cx = Cx {
            init: true,
            when: rt::When::InitState,
            assigns: assigns.clone(),
            ..Default::default()
        };
        let held = if kept {
            let (held, used) = g.rt.probe(|| g.ev(&mut cx, env, p));
            if used {
                return Ok(None);
            }
            held
        } else {
            let held = g.ev(&mut cx, env, p);
            effects.borrow_mut().append(&mut cx.effects.take_start());
            held
        };
        // the state's values are constants, so a check that is simply false, such as a
        // failed Assert's, is one TLC raises evaluating it
        let raised = cx.checks.iter().any(|(c, k)| c == "false" && k.raises());
        let verdict = match held {
            _ if raised => Some(true),
            Ok(V::C(CV::Bool(x))) if cx.checks.is_empty() => (!x).then_some(false),
            Ok(V::C(_)) if cx.checks.is_empty() => Some(true),
            Err(m) if m.starts_with(EVAL_ERROR) => Some(true),
            _ if kept => return Ok(None),
            Ok(v) => bail!(
                "{what} on an initial state the CONSTRAINT prunes, which TLC checks, is not a constant boolean: {v:?}"
            ),
            Err(m) => {
                bail!("{what} on an initial state the CONSTRAINT prunes, which TLC checks: {m}")
            }
        };
        // where a kept state's check raises an error, the order TLC meets its parts in, which
        // the generator does not know, can decide it: the model stops the run there as an
        // overflow, or TLC holds where this evaluation raised, so the run settles it. A false
        // check raises nothing, and is false in any order
        Ok(Some(match verdict {
            Some(true) if kept => return Ok(None),
            f => f,
        }))
    };
    // a kept state's check that calls TLC's Java would run it here and again in the model
    let mut java = |p: &Ast| {
        let mut names = BTreeSet::new();
        idents(p, &mut names);
        names.iter().any(|n| reach(n, g, &mut acts).0)
    };
    let mut fail = None;
    for (i, (n, p, env)) in invariants.iter().enumerate() {
        if kept && java(p) {
            return Ok(InitChecked::Undecided { property: false });
        }
        match fails(&format!("invariant {n}"), env, p)? {
            None => return Ok(InitChecked::Undecided { property: false }),
            Some(Some(error)) => {
                fail = Some(InitFail::Invariant { at: i, error });
                break;
            }
            Some(None) => {}
        }
    }
    if fail.is_none() {
        for (k, (n, a)) in live.inits.iter().enumerate() {
            let at = &live.state[*a];
            if kept && java(at.ast) {
                return Ok(InitChecked::Undecided { property: true });
            }
            match fails(&format!("PROPERTY {n}"), &at.env, at.ast)? {
                None => return Ok(InitChecked::Undecided { property: true }),
                Some(Some(error)) => {
                    fail = Some(InitFail::Property { at: k, error });
                    break;
                }
                Some(None) => {}
            }
        }
    }
    if let Some(start) = start {
        start.append(&mut effects.into_inner());
    }
    Ok(fail.map_or(InitChecked::Holds, InitChecked::Fails))
}

/// Where TLC's checks of Init's states stop, as the generator finds them in Init order: TLC
/// checks each state as Init finds it and stops at the first failure, before Init prints or
/// raises anything for a later state. The run checks the states it is given after Init's
/// prints, kept ones before pruned ones, invariants before PROPERTIES, so the generator cuts
/// Init's states at the first that fails an invariant, leaving that one failure last; marks
/// a PROPERTY that fails before it, which the searches that check PROPERTIES report first;
/// and refuses an order the run cannot keep
#[derive(Default)]
struct InitOrder {
    /// The first state with a PROPERTY conjunct that fails while its invariants hold, and
    /// how many of the effects the run replays came before its checks ended
    property: Option<(InitClass, usize)>,
    /// How many effects came before the first state whose checks the generator could not
    /// settle ended, and whether that unsettled check was a PROPERTY's initial predicate
    undecided: Option<(usize, bool)>,
    /// Whether a state failed after one the generator could not settle
    failed_after_undecided: bool,
    /// How many initial states (kept or pruned) may fail an invariant, as far as the
    /// generator can tell
    seeds_may_fail: usize,
}

impl InitOrder {
    /// Records that a state in `class` fails `f`, with `effects` effects so far; true where
    /// TLC stops at it whatever the run checks, which is where the states are cut
    fn met(&mut self, f: InitFail, class: InitClass, effects: usize) -> bool {
        self.failed_after_undecided |= self.undecided.is_some();
        match f {
            InitFail::Invariant { .. } => true,
            InitFail::Property { .. } => {
                self.property.get_or_insert((class, effects));
                false
            }
        }
    }

    /// Records a state whose checks the generator could not settle, with `effects` effects
    /// so far; `property` is true when a PROPERTY's initial predicate was the unsettled check
    fn undecided(&mut self, effects: usize, property: bool) {
        self.undecided.get_or_insert((effects, property));
    }

    /// Records an initial state (kept or pruned) which `may` fail an invariant
    fn seed_may_fail(&mut self, may: bool) {
        self.seeds_may_fail += usize::from(may);
    }

    /// Where the first PROPERTY failure comes before every invariant failure, once all of
    /// Init's states up to the cut, with `effects` effects, are seen; `properties` where the
    /// model checks PROPERTIES' initial conjuncts. An order the run cannot keep stops the
    /// generation
    fn settle(self, effects: usize, properties: bool) -> Result<InitSettled> {
        // a search that checks the PROPERTIES stops at the first failing one, before the
        // effects of the states after it, which the run replays as it starts
        if let Some((_, before)) = self.property
            && effects > before
        {
            bail!(
                "unsupported: a PROPERTY's initial predicate fails on an initial state, and \
                 Init or the CONSTRAINT prints or sets TLC's registers on a later one: TLC's \
                 search stops before those effects, which the run replays as it starts; check \
                 it with TLC, or with --skip-liveness"
            );
        }
        if let Some((before, prop)) = self.undecided {
            if effects > before {
                if prop {
                    bail!(
                        "unsupported: a PROPERTY's initial predicate the generator cannot \
                         evaluate on an initial state may fail there, and Init or the \
                         CONSTRAINT prints or sets TLC's registers on a later one: TLC stops \
                         before those effects if it fails, and the run replays them as it \
                         starts; check it with TLC, or with --skip-liveness"
                    );
                }
                bail!(
                    "unsupported: an invariant the generator cannot evaluate on an initial state \
                     may fail there, and Init or the CONSTRAINT prints or sets TLC's registers \
                     on a later one: TLC stops before those effects if it fails, and the run \
                     replays them as it starts; check it with TLC"
                );
            }
            // the run checks every invariant before any PROPERTY, so a PROPERTY failing on
            // the unsettled state would come after a later state's failure
            if properties && self.failed_after_undecided {
                bail!(
                    "unsupported: a PROPERTY's initial predicate the generator cannot evaluate \
                     on an initial state may fail there, before a later initial state fails a \
                     check: the run checks every invariant before any PROPERTY, where TLC \
                     checks each state's in turn; check it with TLC, or with --skip-liveness"
                );
            }
        }
        Ok(InitSettled {
            property_first: self.property.map(|(class, _)| class),
            unsettled_seeds: self.seeds_may_fail > 1,
        })
    }
}

/// What [`InitOrder::settle`] leaves the model to say
struct InitSettled {
    /// [`Model::init_property_first`]
    property_first: Option<InitClass>,
    /// [`Model::init_unsettled_seeds`]
    unsettled_seeds: bool,
}

pub struct Model {
    pub layout: Layout,
    pub init: Vec<Vec<u64>>,
    pub init_generated: usize,
    /// The initial states the CONSTRAINT prunes that fail a check TLC makes on them: which
    /// check, and the state's values in layout order, for the counterexample trace
    pub init_pruned: Vec<(InitFail, Vec<CV>)>,
    /// Which list holds the first initial state with a PROPERTY conjunct that fails, where
    /// that comes before every initial state that fails an invariant: TLC's search stops
    /// there, while its simulation, which checks no PROPERTY on the initial states, goes on
    /// to the later ones the model keeps
    pub init_property_first: Option<InitClass>,
    /// What Init's states leave out where they end at the first that fails an invariant
    pub init_cut: InitCut,
    /// Whether more than one initial state (kept or pruned) may fail an invariant, which
    /// the generator could not settle (under SYMMETRY, or a check it cannot evaluate): the
    /// run must check them in Init order, which the GPU searches, ranking a level's
    /// failures by invariant, do not
    pub init_unsettled_seeds: bool,
    pub slots: Vec<Slot>,
    pub invariants: Invariants,
    /// The cfg's CONSTRAINT and ACTION_CONSTRAINT operators, in its order, each with its
    /// keyword
    pub constraints: Vec<(&'static str, String)>,
    pub check_deadlock: bool,
    /// source for `canon`, when the cfg names a SYMMETRY set
    pub canon: Option<String>,
    /// the cfg's VIEW, which `fingerprint` hashes in place of the state
    pub view: Option<ViewCode>,
    /// where TLC stops computing the initial states after the last of `init`
    pub init_error: Option<InitStop>,
    /// the liveness pass's atoms, fairness and tableaux (empty for a safety-only model)
    pub live: liveness::LiveCode,
    /// For a model with a variable holding interned handles: the constants its arena is
    /// seeded with and the tables it looks handles up in
    pub intern: Option<stage::dynv::Prelude>,
    /// The variables held as interned handles, each with why no packed type holds it, which
    /// keep the model off the GPU
    pub interned: Vec<(String, String)>,
    /// what TLC's runtime operators need, for a model that runs them as the search does
    pub rt: Option<rt::RtModel>,
    /// whether `successors_inline` is the ablation (`--inline`) rather than `successors`
    pub inline: bool,
    /// the generators of the SYMMETRY group `canon` reduces by, empty without one
    pub sym_gens: Vec<sym::Perm>,
    /// The sparse-set helpers the model's code calls, recorded as their calls were staged
    pub sparse: stage::SparseHelpers,
    /// The overflow sites the slots' checks name, `stage::SiteId(i + 1)` for entry i
    pub sites: Vec<stage::Site>,
    /// The helpers on sequences wider than two words the staged code calls, which the
    /// model's file defines with those its emission adds
    pub word_helpers: stage::WordHelpers,
    /// Whether some slot's primeless forks can count one successor past `stage::MULT_MAX`,
    /// whose copy `successors` checks before raising the count's overflow
    pub wide_forks: bool,
    /// whether an action unrolled an `\E` over more than `stage::WITNESS_ELEMS` members, which
    /// `Args::member_loops` would walk in a loop instead
    pub unrolled_members: bool,
    /// Whether some loop level walks a powerset through the `subset_next` helper, which
    /// the model's file then defines
    pub subset_walk: bool,
}

/// The cfg's VIEW staged over `s`: the statements, the checks evaluating it raised (joined, or
/// `true`), and the writes packing its value into words of its own, laid out by `lay`
pub struct ViewCode {
    /// The definition the cfg's VIEW names, after substitution
    pub name: String,
    pub stmts: Vec<stage::Stmt>,
    pub ok: String,
    pub writes: Vec<(usize, u32, u32, String)>,
    pub words: usize,
    /// whether the view packs into one word whose top bit is free, so `fmix` over it is a
    /// bijection that never gives 0, as for a one-word state
    pub one_word: bool,
    pub lay: ty::Lay,
}

/// The cfg's INVARIANTs, then its `[]P` PROPERTIES, staged over `s`: the shared statements,
/// then one entry per invariant in the order TLC checks them
pub struct Invariants {
    pub stmts: Vec<stage::Stmt>,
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

/// What a bound on a state path bounds
#[derive(Clone, Copy, PartialEq)]
enum Measure {
    /// the integer at the path
    Value,
    /// `Len` of the sequence at the path
    Len,
    /// `Cardinality` of the set at the path
    Card,
}

/// A bound on a state path: (path, what it bounds, lo, hi)
type BoundAtom = ((String, Vec<Step>), Measure, Option<i64>, Option<i64>);

impl<'a> Gen<'a> {
    /// Whether `a` is a conjunction of `[]P` with each P a state predicate, collecting the Ps
    fn boxed_state_preds(&self, a: &'a Ast, out: &mut Vec<&'a Ast>) -> bool {
        match a {
            Ast::And(xs) => xs.iter().all(|x| self.boxed_state_preds(x, out)),
            Ast::Temporal("[]", xs) if xs.len() == 1 => {
                // [][]P is []P, which TLC checks as an invariant too, also through a name
                // such as `Q == []P` in `[]Q`
                let x = self.unfold(&xs[0]);
                if matches!(x, Ast::Temporal("[]", _)) {
                    return self.boxed_state_preds(x, out);
                }
                if self.temporal(x) || !self.is_primeless(&xs[0], &None) {
                    return false;
                }
                out.push(&xs[0]);
                true
            }
            Ast::Ident(_) => {
                let x = self.unfold(a);
                !std::ptr::eq(x, a) && self.boxed_state_preds(x, out)
            }
            _ => false,
        }
    }

    /// `a` with the name of an operator without parameters replaced by its definition, or by
    /// the definition the cfg puts in its place (`Q <- R`), until it is no such name
    fn unfold(&self, a: &'a Ast) -> &'a Ast {
        let mut a = a;
        // a bound, since a definition may name itself only through RECURSIVE, which needs
        // parameters, but a cycle must not hang the generator
        for _ in 0..64 {
            match a {
                Ast::Ident(n) if !self.vars.contains(n) => {
                    let n = self.subst.get(n).map_or(n.as_str(), String::as_str);
                    match self.defs.get(n) {
                        Some(d) if d.params.is_empty() => a = &d.body,
                        _ => break,
                    }
                }
                _ => break,
            }
        }
        a
    }

    /// Whether `a`, looking through the definitions of operators without parameters, holds a
    /// temporal operator, an action or a prime
    fn temporal(&self, a: &'a Ast) -> bool {
        // each definition is looked through once, as names may share definitions
        fn go<'a>(g: &Gen<'a>, a: &'a Ast, seen: &mut HashSet<*const Ast>) -> bool {
            let a = g.unfold(a);
            if !seen.insert(a) {
                return false;
            }
            matches!(
                a,
                Ast::Temporal(..) | Ast::BoxAction(..) | Ast::Prime(_) | Ast::Unchanged(_)
            ) || warpspec_syntax::lower::children(a)
                .into_iter()
                .any(|c| go(g, c, seen))
        }
        go(self, a, &mut HashSet::new())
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

    /// Whether `a` is TRUE in every state, so as a CONSTRAINT conjunct it neither prunes nor errs
    fn const_true(&self, env: &Env<'a>, a: &'a Ast) -> bool {
        let mut cx = Cx::default();
        matches!(self.ev(&mut cx, env, a), Ok(V::C(CV::Bool(true))))
    }

    /// A bound `path op c` (or `c op path`, or on `Len(path)` or `Cardinality(path)`) as
    /// (path, what it bounds, lo, hi)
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
                (self.state_path(env, &args[0])?, Measure::Len)
            }
            Ast::Apply(n, args) if n == "Cardinality" && args.len() == 1 => {
                (self.state_path(env, &args[0])?, Measure::Card)
            }
            _ => (self.state_path(env, side)?, Measure::Value),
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

    /// Tightens a type by one bound, from a CONSTRAINT or an invariant as `edge` says. At a
    /// tie the CONSTRAINT's bound wins, as a state past it is pruned rather than stopping the
    /// run. Under `cap_room` a CONSTRAINT's length bound gives the sequence room for one
    /// element more and stays a conjunct
    fn apply_bound(
        types: &mut [(String, Ty)],
        (var, path): &(String, Vec<Step>),
        is_len: Measure,
        (lo, hi): (Option<i64>, Option<i64>),
        edge: Edge,
        cap_room: bool,
    ) -> Applied {
        let from_constraint = edge.is_constraint();
        let Some((_, t)) = types.iter_mut().find(|(n, _)| n == var) else {
            return Applied::No;
        };
        // a constraint on a field a variant record may lack stays a constraint, evaluated as
        // TLC evaluates it, rather than a bound that skips the values lacking the field
        if from_constraint && t.reads_variant(path) {
            return Applied::No;
        }
        let Ok(t) = t.at_mut(path) else {
            return Applied::No;
        };
        match (t, is_len) {
            (Ty::Seq { elem, cap, cap_c }, Measure::Len) => {
                let Some(h) = hi else { return Applied::No };
                if h < 0 {
                    return Applied::No;
                }
                // an invariant's bound leaves room for one element more, as a sparse set's
                // does below, so a successor that grows past it is encoded and reported as
                // violating it rather than stopping the run as an overflow. Where that room
                // alone would push the sequence past what the encoding holds, the bound itself
                // is the cap, and such a successor stops the run as an overflow. A sequence the
                // invariant keeps empty gets no room either: room would type elements no state
                // holds, which a SYMMETRY must then map (specs/regress/SymEmptySeq.tla)
                let wide = |n: usize| {
                    elem.width().is_ok_and(|w| {
                        (n as u64)
                            .checked_mul(u64::from(w))
                            .and_then(|b| b.checked_add(u64::from(ty::clog2(n as u128 + 1))))
                            .is_none_or(|b| b > u64::from(ty::MAX_SEQ_BITS))
                    })
                };
                // with room for one element past a CONSTRAINT's cap, a successor the CONSTRAINT
                // prunes is staged whole, so what TLC checks on it reads every element; the
                // CONSTRAINT is then evaluated on it, as a sparse set's is
                let cap_room = from_constraint && cap_room;
                let h = h as usize;
                // a bound past any sequence the encoding holds, such as `Len(s) <= 2^30`,
                // gives no cap: the sequence is encoded as one without a bound, which a longer
                // value overflows and widens, and the bound stays a check. A smaller bound too
                // wide for 16 words is the cap, and the layout refuses it
                if h > ty::MAX_SEQ_LEN {
                    return Applied::No;
                }
                let room = if cap_room {
                    h + 1
                } else if from_constraint || h == 0 || wide(h + 1) {
                    h
                } else {
                    h + 1
                };
                if cap.is_none_or(|c| room < c || (room == c && from_constraint)) {
                    *cap = Some(room);
                    *cap_c = from_constraint;
                }
                if cap_room {
                    Applied::Checked
                } else {
                    Applied::Bound
                }
            }
            // the bound leaves room for one member more, so a successor that grows past it is
            // encoded: an invariant's bound reports it as violated, and a CONSTRAINT's stays a
            // conjunct evaluated on it, after the invariants TLC checks on every successor. A
            // successor past even that room stops the run as an overflow, never pruned unseen
            (Ty::Sparse { cap, .. }, Measure::Card) => {
                let Some(h) = hi else { return Applied::No };
                if h < 0 {
                    return Applied::No;
                }
                let room = h as usize + 1;
                if cap.is_none_or(|c| room < c) {
                    *cap = Some(room);
                }
                if from_constraint {
                    Applied::Checked
                } else {
                    Applied::Bound
                }
            }
            (
                Ty::Int {
                    lo: l,
                    hi: h,
                    lo_e,
                    hi_e,
                },
                Measure::Value,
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
                Applied::Bound
            }
            _ => Applied::No,
        }
    }
}

fn describe(t: &Ty) -> String {
    match t {
        Ty::Dyn => "interned handle (any value)".into(),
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
        Ty::Var { shapes, fields } => {
            let (atoms, recs): (Vec<&CV>, Vec<&CV>) =
                shapes.list.iter().partition(|sh| ty::is_atom_shape(sh));
            let recs = format!(
                "one of {} records [{}]",
                recs.len(),
                fields
                    .iter()
                    .map(|(n, t)| format!("{n}: {}", describe(t)))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            if atoms.is_empty() {
                recs
            } else {
                let atoms: Vec<String> = atoms.iter().map(|a| a.to_string()).collect();
                format!("{recs} or {}", atoms.join(", "))
            }
        }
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
        Ty::Sparse { elem, cap } => format!(
            "sparse set of {} cap {}",
            describe(elem),
            cap.map_or("?".into(), |c| c.to_string())
        ),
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
    stage::SITES.with(|t| *t.borrow_mut() = Default::default());
    stage::reset_word_helpers();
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
    /// The definition the cfg's VIEW names (through a `<-`) as its module wrote it: TLC
    /// takes the view's body from there, past the cfg's module-scoped overrides
    view_written: Option<Rc<Def>>,
    /// The order TLC sorts strings and model values in
    order: stage::TlcOrder,
    /// The constant function each cfg table `F(a, b) = v` became, by its constant's name
    tables: Vec<(String, CV)>,
}

/// Loads and checks `args.spec` and reads `args.cfg`, refusing what the generator does not
/// support in either
fn front(args: &Args) -> Result<Front> {
    let name = args.spec.file_stem().unwrap().to_string_lossy().to_string();
    let mut modules = Vec::new();
    let mut uses = Uses::default();
    let mut skipped = Vec::new();
    // TLC reads the cfg before it parses the spec, so a malformed cfg is reported first
    let parsed = cfg::parse(&args.cfg, args.tlc_ints)?;
    let mut sources = check_spec(args, &mut uses)?;
    let cfg::Cfg {
        base: mut cfg,
        scoped_values,
    } = parsed.lower()?;
    load(&sources, &name, &mut modules, &mut uses, &mut skipped)?;
    check_identity(&modules, &uses.identity)?;
    let cdot = modules
        .iter()
        .flat_map(|m| &m.defs)
        .any(|d| writes_cdot(&d.body));
    // before the cfg's scoped overrides, which find a renamed definition by its origin and
    // then put the root module's names into it
    let shared = rename_local_clashes(&mut modules, &mut uses, &name).shared;
    let view_written = cfg.view.as_ref().and_then(|n| {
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
    });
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
    // a PROPERTY or INVARIANT naming a declared constant the cfg gives a value, rather than
    // a definition: TLC checks it once, at startup, ignoring one equal to TRUE and refusing
    // any other value. A `<-` for the constant wins over its value, and the name is then
    // checked on every state like a definition; a value for a name the spec does not declare
    // leaves the name undefined
    for (what, names) in [
        ("property", &mut cfg.properties),
        ("invariant", &mut cfg.invariants),
    ] {
        let mut refused = None;
        names.retain(|n| {
            let declared = modules.iter().any(|m| m.constants.iter().any(|c| c == n));
            if !declared || cfg.substitutions.iter().any(|(x, _)| x == n) {
                return true;
            }
            match cfg.constants.iter().find(|(c, _)| c == n) {
                Some((_, cfg::Value::Bool(true))) => false,
                Some((_, v)) => {
                    refused.get_or_insert_with(|| format!("The {what} of {n} is equal to {v}"));
                    true
                }
                None => true,
            }
        });
        if let Some(m) = refused {
            return Err(config_error(m));
        }
    }
    // `x <- FALSE` and the like name a built-in operator, which a definition stands for
    for (x, y) in &mut cfg.substitutions {
        if let Some(def) = cfg::install_builtin_subst(&mut modules, x, y) {
            *y = def;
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
            let key = CV::Tup(args.iter().map(cfg_cv).collect());
            (key, cfg_cv(v))
        });
        // the sort is stable and keeps the first of equal keys, so the first entry wins, as in TLC
        tables.push((cfg::table_name(&t.name), CV::fun(graph.collect())));
        cfg.substitutions.push((t.name, def));
    }
    // after the cfg's scoped overrides, which can tell apart two definitions that were alike
    check_one_definition(&modules)?;
    if let (Some(v), Some(s)) = (&cfg.view, &cfg.symmetry) {
        // TLC hashes the view of the least state of each orbit in its own value order, while
        // `canon` takes the least packed image, so the two can collapse different orbits
        bail!(
            "VIEW {v} together with SYMMETRY {s} is not supported: TLC fingerprints the view of each orbit's least state in its value order, which the generator's symmetry reduction does not reproduce"
        );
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
        view_written,
        order,
        tables,
    })
}

/// What the Java operators read from the command line: the seed, the I/O directory, the
/// files a first run found and the caller's environment
fn builtins_config(
    args: &Args,
    cfg: &cfg::Base,
    scoped: &[cfg::ScopedValue],
) -> Result<const_eval::Config> {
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
        models: cfg_models(cfg, scoped),
        effects: if args.no_effects {
            const_eval::Effects::Withhold
        } else {
            const_eval::Effects::Perform
        },
    })
}

/// The model values a cfg's constants, scoped values (`X = [M]v`) and operator tables name
fn cfg_models(cfg: &cfg::Base, scoped: &[cfg::ScopedValue]) -> BTreeSet<String> {
    fn walk(v: &cfg::Value, out: &mut BTreeSet<String>) {
        match v {
            cfg::Value::Model(m) => {
                out.insert(m.clone());
            }
            cfg::Value::Set(xs) | cfg::Value::Tuple(xs) => xs.iter().for_each(|x| walk(x, out)),
            cfg::Value::Int(_) | cfg::Value::Str(_) | cfg::Value::Bool(_) => {}
        }
    }
    let mut out = BTreeSet::new();
    for (_, v) in &cfg.constants {
        walk(v, &mut out);
    }
    for s in scoped {
        walk(&s.value, &mut out);
    }
    for t in &cfg.tables {
        for (args, v) in &t.rows {
            args.iter().chain([v]).for_each(|x| walk(x, &mut out));
        }
    }
    out
}

/// The values a cfg gives beyond its plain constants
struct CfgValues<'c> {
    /// `X = [M]v`, a value for module M's definition X
    scoped: &'c [cfg::ScopedValue],
    /// The constant function each table `F(a, b) = v` became, by its constant's name
    tables: Vec<(String, CV)>,
}

/// The stager over `modules`, with the cfg's constants and substitutions
fn new_gen<'a>(
    modules: &'a [Module],
    uses: &mut Uses,
    cfg: &cfg::Base,
    values: CfgValues<'_>,
    cdot: bool,
    order: stage::TlcOrder,
    builtins: const_eval::Builtins,
) -> Gen<'a> {
    let CfgValues {
        scoped: scoped_values,
        tables,
    } = values;
    // the arena interns constants in TLC's order of names, which `order` is about to own
    let seeds = std::cell::RefCell::new(stage::dynv::Seeds::new(&order));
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
    let evaluated = bundled::builtins(modules, &uses.builtin_text);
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
        action_unroll: stage::FAMILY_ELEMS,
        unrolled_members: std::cell::Cell::new(false),
        subset_walk: std::cell::Cell::new(false),
        branch_cap: std::cell::Cell::new(usize::MAX),
        over_cap: std::cell::Cell::new(false),
        unroll_sites: Default::default(),
        natives,
        evaluated,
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
            .chain(tables)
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
        h_rec: Default::default(),
        rec_cache: Default::default(),
        rec: Default::default(),
        folds: Default::default(),
        ibounds: Default::default(),
        card_bounds: Default::default(),
        intervals: Default::default(),
        range_spaces: Default::default(),
        state_reads: Default::default(),
        guarded_code: Default::default(),
        resolving: Default::default(),
        subst_cycle: Default::default(),
        actions: Default::default(),
        dead_actions: Default::default(),
        quiet_sets: Default::default(),
        cont: Default::default(),
        cdot,
        bits: Default::default(),
        rt: Default::default(),
        order,
        stops: Default::default(),
        builtins,
        seeds,
        sparse: Default::default(),
        startup: Vec::new(),
        startup_done: Default::default(),
        known: Default::default(),
        tlc_ints: false,
    }
}

/// Each variable's constant values over the initial states Init's branches `brs` stand for
fn init_values(brs: &[Cx]) -> HashMap<&str, Vec<&CV>> {
    let mut m: HashMap<&str, Vec<&CV>> = HashMap::new();
    for b in brs {
        for (n, x) in &b.assigns {
            if let V::C(c) = x {
                m.entry(n).or_default().push(c);
            }
        }
        if let Some((v, ms)) = &b.init_members {
            m.entry(v).or_default().extend(ms.iter());
        }
    }
    m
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
        view_written,
        order,
        tables,
    } = front(args)?;
    let named = checked_names(&cfg);
    let mut g = new_gen(
        &modules,
        &mut uses,
        &cfg,
        CfgValues {
            scoped: &scoped_values,
            tables,
        },
        cdot,
        order.clone(),
        const_eval::Builtins::new(builtins_config(args, &cfg, &scoped_values)?, order),
    );
    g.tlc_ints = args.tlc_ints;
    if args.member_loops {
        g.action_unroll = stage::WITNESS_ELEMS;
    }
    check_constants(&modules, &g.defs, &cfg)?;
    let e = |s: String| eyre!(s);
    // TLC refuses the conflict while it reads the cfg, before it evaluates any ASSUME
    if cfg.spec.is_some() && (cfg.init.is_some() || cfg.next.is_some()) {
        return Err(config_error(
            "the cfg names SPECIFICATION and INIT or NEXT, where TLC takes one or the other",
        ));
    }
    check_cfg_names(&g, &cfg)?;
    // the cfg names the root module's scope: its constants and those of the modules it
    // extends, not those only a named instance declares
    let root_constants: HashSet<&str> = modules
        .iter()
        .flat_map(|m| &m.constants)
        .map(String::as_str)
        .collect();
    check_substitutions(&g, &cfg.substitutions, &root_constants, &uses.standard_defs)?;
    // a SPECIFICATION over no variables has no state to compute, so TLC only checks the
    // ASSUMEs, as it does with no behavior at all
    let stateless = g.vars.is_empty() && cfg.spec.is_some();
    g.startup = startup_defs(&modules, &g)
        .into_iter()
        .map(String::from)
        .collect();
    // what the constants print and write from here on stands should the round fail
    let io = const_eval::KeepIo::new(&g.builtins);
    check_assumes(&g, &modules)?;
    check_substitutes(&g, &cfg.substitutions, &root_constants)?;
    check_constant_checks(&g, &cfg, &levels, &root_constants)?;
    // TLC's registers keep what the ASSUMEs set, so Init and the search start from them
    for (i, v) in g.builtins.int_registers() {
        g.rt.seed(i, &v);
    }
    let mut fair_src = Vec::new();
    let undefined = |what: &str, n: &str| {
        config_error(format!(
            "the {what} {n} named in the cfg is not defined in the spec"
        ))
    };
    let (init_ast, next_ast): (&Ast, &Ast) = match (&cfg.spec, &cfg.init, &cfg.next) {
        (Some(s), _, _) => {
            if !g.defs.contains_key(s.as_str()) {
                return Err(undefined("SPECIFICATION", s));
            }
            // TLC computes a constant SPECIFICATION as it computes the initial states, and
            // refuses it with its value
            let r = g.subst.get(s.as_str()).map_or(s.as_str(), String::as_str);
            if let Some(body) = startup_constant(&g, &levels, r) {
                match startup_value(&g, body) {
                    Startup::Value(v) => {
                        return Err(config_error(format!("The value of {s} is equal to {v}")));
                    }
                    Startup::Error(m) => {
                        return Err(Rejected::Init(format!(
                            "{INIT_EVAL_ERROR}: evaluating the SPECIFICATION {s} raises TLC's error{m}"
                        ))
                        .into());
                    }
                    Startup::Unknown => {}
                }
            }
            // with no variables TLC drops Init as a constant, so a PROPERTY it checks on
            // behaviors finds no initial predicate; one that is constant and TRUE it dropped
            // at startup
            let on_behaviors = |n: &&String| {
                constant_check(&g, &levels, &root_constants, n)
                    .is_none_or(|b| !matches!(startup_value(&g, b), Startup::Value(CV::Bool(true))))
            };
            if stateless && cfg.properties.iter().any(|n| on_behaviors(&n)) {
                return Err(config_error(
                    "The configuration file did not specify the initial state predicate",
                ));
            }
            let (i, n, f) = g.spec_parts(s).map_err(e)?;
            fair_src = f;
            match i {
                _ if stateless => {
                    let none: &'static Ast = Box::leak(Box::new(Ast::Bool(false)));
                    (none, none)
                }
                Some(i) => (i, n),
                None => {
                    return Err(config_error(
                        "The configuration file did not specify the initial state predicate",
                    ));
                }
            }
        }
        (None, Some(i), Some(n)) => (
            &g.defs
                .get(i.as_str())
                .ok_or_else(|| undefined("INIT", i))?
                .body,
            &g.defs
                .get(n.as_str())
                .ok_or_else(|| undefined("NEXT", n))?
                .body,
        ),
        (None, None, None) if g.vars.is_empty() => {
            check_no_behavior(&modules, &g.defs, &cfg, &skipped)?;
            // with no variables and no behavior, TLC checks the ASSUMEs and finds no state
            let none: &'static Ast = Box::leak(Box::new(Ast::Bool(false)));
            (none, none)
        }
        _ => {
            return Err(config_error(
                "the cfg names neither SPECIFICATION nor INIT and NEXT",
            ));
        }
    };

    // a PROPERTY that is []P for a state predicate P is an invariant to TLC as well; the
    // rest is split by liveness.rs into initial predicates, action properties and temporal
    // formulas, all checked by the liveness pass
    let mut notes = Vec::new();
    let mut prop_invs: Vec<(String, &Ast, Env)> = Vec::new();
    let mut unchecked = Vec::new();
    let mut live = liveness::Live {
        fair_src,
        ..Default::default()
    };
    for n in &cfg.properties {
        let d = g.cfg_def(n).ok_or_else(|| undefined("PROPERTY", n))?;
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
        let d = g.cfg_def(n).ok_or_else(|| undefined("INVARIANT", n))?;
        g.conjuncts(&d.body, &None, &mut inv_conj).map_err(e)?;
    }
    let mut types: Vec<(String, Ty)> = Vec::new();
    // the types inferred from Init's values, which a stored value of another shape widens
    let mut inferred: HashMap<String, Ty> = HashMap::new();
    // Init's constant values, for variables TypeOK does not describe
    let mut init_vals: Option<HashMap<String, Vec<CV>>> = None;
    if let Some(why) = &args.arena_temps {
        notes.push(format!(
            "the model computes values in its interned arena, so it runs on the CPU only: {why}"
        ));
    }
    for v in &g.vars {
        if let Some(why) = args.dyn_vars.get(v) {
            notes.push(format!(
                "{v}: held as handles into the model's interned arena, so the model runs on the CPU only: {why}"
            ));
            types.push((v.clone(), Ty::Dyn));
            continue;
        }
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
                    Err(_)
                        if let Some(t) = bounded_rec_subset(&g, &inv_conj, v, &s).map_err(e)? =>
                    {
                        notes.push(format!(
                            "{v}: SUBSET of a record set bounded by its members' integer fields in an invariant"
                        ));
                        found = Some(t);
                    }
                    Err(m)
                        if matches!(&s, CV::Sym(x) if matches!(**x, cv::Sym::Cup(_) | cv::Sym::Diff(..) | cv::Sym::Any))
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
                if typed_by_key(&g, &inv_conj, v, &mut t) {
                    notes.push(format!(
                        "{v}: the value at a key narrowed by an invariant's `{v}[k] \\in S` or `{v}[k] \\subseteq S`"
                    ));
                }
                t
            }
            None => {
                if init_vals.is_none() {
                    g.rt.restart();
                    let brs = g.enumerate(init_ast, &None, Cx { init: true, when: rt::When::Init, ..Default::default() }).map_err(|m| init_failed(&format!("{v}: no TypeOK type, and Init does not enumerate before a layout: "), m))?;
                    // with no state to take a type from, TLC stops on Init's first error
                    if let Some(why) = brs
                        .iter()
                        .map(|b| b.failed.as_deref())
                        .collect::<Option<Vec<_>>>()
                        .and_then(|f| f.first().copied())
                    {
                        return Err(init_eval_error(why));
                    }
                    init_vals = Some(
                        init_values(&brs)
                            .into_iter()
                            .map(|(n, vs)| (n.to_string(), vs.into_iter().cloned().collect()))
                            .collect(),
                    );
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
                    held: args.held_rooms.clone(),
                };
                let mut t = Ty::infer(v, &vals, extra, args.int_bits, &mut promote).map_err(|m| eyre!("no `{v} \\in S` or `{v} \\subseteq S` conjunct in an invariant to take its type from, and inferring from Init failed: {m}"))?;
                promoted.extend(promote.made);
                if typed_by_key(&g, &inv_conj, v, &mut t) {
                    notes.push(format!(
                        "{v}: the value at a key typed by an invariant's `{v}[k] \\in S` or `{v}[k] \\subseteq S`"
                    ));
                }
                notes.push(format!(
                    "{v}: type inferred from Init and widened from Next ({})",
                    describe(&t)
                ));
                inferred.insert(v.clone(), t.clone());
                t
            }
        };
        let mut t = t;
        t.sparsify(v).map_err(e)?;
        if t.holds_sparse() {
            stage::SPARSIFIED.with(|s| s.borrow_mut().insert(v.clone()));
        }
        types.push((v.clone(), t));
    }
    let mut con_conj = Vec::new();
    for n in &cfg.constraints {
        let c = checked(&g, &named, n).ok_or_else(|| undefined("CONSTRAINT", n))?;
        g.conjuncts(c, &None, &mut con_conj).map_err(e)?;
    }
    let mut residual = Vec::new();
    // whether a CONSTRAINT conjunct became a bound, which prunes a successor in its slot
    let mut con_bounds = false;
    // TLC evaluates a constraint's conjuncts in order and stops at the first false one, so a
    // conjunct is a bound only while every one before it is: a bound after a residual conjunct
    // would prune a successor before TLC evaluates that conjunct on it, and narrow the types
    // it is staged under, hiding an error TLC raises there. A bound that sizes its type and
    // stays a conjunct raises no error, so the bounds after it still apply
    let mut opaque = false;
    for (a, env) in &con_conj {
        if g.const_true(env, a) {
            continue;
        }
        let applied = match g.bound_atom(env, a) {
            Some((path, is_len, lo, hi)) if !opaque => Gen::apply_bound(
                &mut types,
                &path,
                is_len,
                (lo, hi),
                Edge::Constraint,
                args.seq_cap_room,
            ),
            _ => Applied::No,
        };
        match applied {
            Applied::Bound => con_bounds = true,
            Applied::Checked => residual.push((*a, env.clone())),
            Applied::No => {
                opaque = true;
                residual.push((*a, env.clone()));
            }
        }
    }
    for (a, env) in &inv_conj {
        if let Some((path, is_len, lo, hi)) = g.bound_atom(env, a) {
            let leaf = Edge::Invariant(leaf_name(&path).into());
            Gen::apply_bound(&mut types, &path, is_len, (lo, hi), leaf, false);
        }
    }
    // Init's values, when Init enumerates before a layout, so an open integer bound covers
    // them; read from its branches, as a copy would hold millions of initial states twice
    let early_brs = match &init_vals {
        Some(_) => Vec::new(),
        None => g
            .enumerate(
                init_ast,
                &None,
                Cx {
                    init: true,
                    when: {
                        g.rt.restart();
                        rt::When::Init
                    },
                    ..Default::default()
                },
            )
            .unwrap_or_default(),
    };
    let init_cvs: HashMap<&str, Vec<&CV>> = match &init_vals {
        Some(m) => m
            .iter()
            .map(|(n, vs)| (n.as_str(), vs.iter().collect()))
            .collect(),
        None => init_values(&early_brs),
    };
    // while the invariant bounds are still claimed, so an initial state past one is encoded
    // and reported as the violation TLC reports, whatever the CONSTRAINT
    for (n, t) in &mut types {
        if let Some(vals) = init_cvs.get(n.as_str()) {
            t.fit_init(int_bits, n, vals, &mut notes);
        }
    }
    // Init is enumerated again below, once the layout is known
    drop(init_cvs);
    drop(early_brs);
    // a CONSTRAINT conjunct checked at run time prunes a successor before its invariants
    // are checked, where TLC checks them first; a successor widened past an invariant bound
    // could then be pruned and its violation missed, so the bounds stay as written (or as
    // far as Init's values) and such a successor stops the run as an overflow
    if !residual.is_empty() {
        types.iter_mut().for_each(|(_, t)| t.unclaim());
    }
    for (n, t) in &mut types {
        t.close(int_bits, args.seq_words, n, &mut notes)
            .map_err(e)?;
        // after `close`, so the slack an open side gets still counts from the invariant's
        // bound rather than from past it
        t.widen(int_bits, reach, &mut notes);
    }
    let mut type_lines: Vec<String> = types
        .iter()
        .map(|(n, t)| format!("{n}: {}", describe(t)))
        .collect();
    let mut layout = Layout::build(&types).map_err(e)?;
    layout.arena_temps = args.arena_temps.clone();
    g.layout = Some(layout);

    // the cfg's VIEW, staged over `s` once the state's layout is known
    let view_def = match &cfg.view {
        None => None,
        Some(n) => {
            // the cfg's `n <- m` makes m the view, as TLC evaluates it; `check_substitutions`
            // refuses a chain of them
            let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
            // a variable is no definition, and TLC refuses it as the view too
            let d = g.defs.get(r).ok_or(eyre!(
                "VIEW {n}: the view function is not defined in the specification"
            ))?;
            // a module-scoped override (`<-[M]`) of the view's own definition does not reach
            // TLC's view, which takes the body as the module wrote it
            let written = view_written
                .as_deref()
                .filter(|w| !std::ptr::eq(*w, *d) && w.params.is_empty())
                // a cfg value is the view's value, which TLC rejects as a constant
                .filter(|_| !g.consts.contains_key(r));
            let d = written.unwrap_or(d);
            if !d.params.is_empty() {
                bail!("VIEW {n} takes arguments");
            }
            // TLC replaces each constant definition by its value before it looks the view up,
            // and rejects a value, but leaves a numeral or string literal a definition, and
            // `n <- m` binds n to m's definition, which that replacement never reaches
            let kept = !g.consts.contains_key(r)
                && (r != n.as_str() || matches!(d.body, Ast::Num(_) | Ast::Str(_)));
            // staged by name, so a cfg value or substitution for it applies as anywhere else,
            // unless a scoped override replaced the body TLC takes
            let body: &'static Ast = Box::leak(Box::new(match written {
                Some(w) => w.body.clone(),
                None => Ast::Ident(n.clone()),
            }));
            Some((n.as_str(), body, kept))
        }
    };
    let view = match view_def {
        None => None,
        Some((n, body, kept)) => {
            let (code, line) =
                view_code(&g, n, body, kept, (int_bits, args.seq_words), &mut notes)?;
            type_lines.push(line);
            notes.push(format!(
                "VIEW {n}: states are fingerprinted by their view, so the first state found with each view stands for it, as in TLC; where states with one view differ in their successors, invariants or deadlock, which one is kept, and so the counts and verdict, depends on the exploration order, which follows TLC's with one worker on the CPU but not with several threads or on the GPU, which fix no order"
            ));
            Some(code)
        }
    };

    let mut sym_gens = Vec::new();
    let canon = match &cfg.symmetry {
        None => None,
        Some(n) => {
            let d = g
                .defs
                .get(n.as_str())
                .ok_or_else(|| undefined("SYMMETRY", n))?;
            let mut gens = Vec::new();
            g.sym_gens(&None, &d.body, &mut gens)
                .map_err(|m| eyre!("SYMMETRY {n}: {m}"))?;
            let c = sym::canon(g.layout.as_ref().unwrap(), &gens).map_err(e)?;
            notes.push(match c.walk {
                sym::Walk::Whole { order } => format!(
                    "SYMMETRY {n}: fingerprints the least of each state's {order} images"
                ),
                sym::Walk::Factored { .. } => format!(
                    "SYMMETRY {n}: fingerprints the least of each state's {} images, found factor by factor over {} images, as its symmetry sets meet in no variable",
                    c.walk.order(),
                    c.walk.images()
                ),
            });
            sym_gens = gens;
            Some(c.src)
        }
    };

    // the cfg's INVARIANTs, then its `[]P` PROPERTIES, in the order TLC checks them
    let inv_list: Vec<(String, &Ast, Env)> = cfg
        .invariants
        .iter()
        .map(|n| (n.clone(), checked(&g, &named, n).unwrap(), None))
        .chain(prop_invs.iter().cloned())
        .collect();

    // Init: constant, enumerated now
    g.rt.restart();
    let reads_before_init = g.rt.reads();
    let init_brs = g
        .enumerate(
            init_ast,
            &None,
            Cx {
                init: true,
                when: rt::When::Init,
                ..Default::default()
            },
        )
        .map_err(|m| init_failed("", m))?;
    // what Init printed and set, each once though branches share it, then what the CONSTRAINT
    // and invariants evaluated on its states did, which the model replays as a run starts
    let mut start: Vec<rt::Start> = Vec::new();
    let mut started = BTreeSet::new();
    let mut init = Vec::new();
    let mut init_pruned = Vec::new();
    // Init's branches can repeat a state, and Init is a set of states: kept once, in the
    // order first reached, so the search finds the same levels and a simulation picks each
    // initial state as often as any other. One branch repeats none, as the members of the set
    // its last conjunct ranges over are distinct, so a set of millions is not held twice
    let mut seen = HashSet::new();
    let one_branch = init_brs.iter().filter(|b| !b.dead).count() == 1;
    let lay = g.layout.as_ref().unwrap();
    // the packed views of the initial states kept so far, and whether TLC stops on the view
    // of the state after them
    let mut init_views: HashSet<Vec<u64>> = HashSet::new();
    let mut init_error = None;
    let init_reads = g.rt.reads() > reads_before_init;
    let sets_before_checks = g.rt.sets();
    // TLC checks each initial state's CONSTRAINT and invariants as Init finds it, so they read
    // the registers as Init's effects up to that state and the checks before it left them
    g.rt.restart();
    // where the generator stops reading Init's branches
    let init_policy = if args.all_init {
        InitPolicy::Complete
    } else {
        InitPolicy::Search
    };
    let mut end = InitEnd::All;
    // where TLC's checks of Init's states stop, as far as the generator can tell
    let mut order = InitOrder::default();
    // whether some initial state was not packed into `init`: pruned, dropped for its view,
    // or past the one whose view stops the run
    let mut unpacked = false;
    'brs: for (i, b) in init_brs.iter().enumerate() {
        if !b.pre.is_empty() || !b.post.is_empty() {
            bail!("Init has a guard that is not constant");
        }
        for x in b.effects.start() {
            if started.insert(x.id) {
                g.rt.replay(x);
                start.push(x.clone());
            }
        }
        // an Init that fails an Assert or a range check is a TLC error, not a state; Init is
        // constant, so a check that fails is constant false. TLC stops on it where no initial
        // state came before it, since an earlier one's failed invariant would be reported first
        if let Some(why) = init_branch_raises(b)? {
            if init.is_empty() && init_pruned.is_empty() {
                flush_init_prints(&g.builtins, &start);
                return Err(init_eval_error(&why));
            }
            // TLC checks each initial state as Init finds it, so the run checks the states
            // before this branch and then stops on its error, as TLC's -continue does after
            // their violations
            notes.push(
                "Init raises TLC's error after its first initial states, so the run checks those and then stops on it, as TLC does".to_string(),
            );
            init_error = Some(InitStop::Eval(format!("{INIT_FAILED}{why}")));
            end = InitEnd::Raised(i);
            break;
        }
        // a branch false after its effects ran is no state, though TLC ran them
        if b.dead {
            if !b.err_at.is_empty() {
                bail!("Init raises a check that may fail before a false conjunct");
            }
            continue;
        }
        for (j, assigns) in b.init_states().enumerate() {
            let assigns = assigns.as_ref();
            let mut words = vec![0u64; lay.words];
            let mut cx = Cx {
                init: true,
                when: rt::When::InitState,
                assigns: assigns.clone(),
                ..Default::default()
            };
            let mut ok = true;
            // TLC's error evaluating a CONSTRAINT on this state, which ends Init as one Init
            // raises
            let mut raised = None;
            for c in &cfg.constraints {
                // TLC stops at the first CONSTRAINT that is false, so the ones after it never
                // fail
                if !ok {
                    break;
                }
                match g.ev(&mut cx, &None, checked(&g, &named, c).unwrap()) {
                    Ok(V::C(CV::Bool(x))) => ok &= x,
                    Err(m) => match crate::cv::eval_message(&m) {
                        Some(why) => {
                            raised = Some(why.to_string());
                            break;
                        }
                        None => return Err(e(m)),
                    },
                    Ok(v) => bail!("constraint {c} on an initial state is not constant: {v:?}"),
                }
                // the state is constant, so a check left is a false one, raised where it raises
                if let Some((_, k)) = cx.checks.iter().find(|(c, k)| c == "false" && k.raises()) {
                    raised = Some(
                        match k {
                            stage::Kind::Assert => {
                                "the first argument of Assert evaluated to FALSE"
                            }
                            _ => {
                                "an evaluation error, such as a function applied outside its domain"
                            }
                        }
                        .to_string(),
                    );
                    break;
                }
            }
            let mut constrained = cx.effects.take_start();
            let made_effects = !constrained.is_empty();
            start.append(&mut constrained);
            if let Some(why) = raised {
                // TLC's --simulate checks a state's invariants before its CONSTRAINT, so if an
                // invariant could fail or run effects on this state, a BFS-ordered CONSTRAINT
                // error would hide that violation in --simulate
                let constraint_error = !inv_list.is_empty() && {
                    let all_const = lay
                        .vars
                        .iter()
                        .all(|(n, _)| matches!(assigns.get(n), Some(V::C(_))));
                    if !all_const {
                        true
                    } else {
                        let empty_live = liveness::Live::default();
                        !matches!(
                            init_checks(InitCheck {
                                g: &g,
                                assigns,
                                invariants: &inv_list,
                                live: &empty_live,
                                start: None,
                            }),
                            Ok(InitChecked::Holds)
                        )
                    }
                };
                if init.is_empty() && init_pruned.is_empty() {
                    let mut cut = InitCut {
                        constraint_error,
                        ..InitCut::default()
                    };
                    for later in &init_brs[i + 1..] {
                        cut.later_init |= later
                            .effects
                            .start()
                            .iter()
                            .any(|x| !started.contains(&x.id));
                        match init_branch_raises(later) {
                            Ok(None) if later.dead && later.err_at.is_empty() => {}
                            Ok(None) => {}
                            _ => {
                                cut.later_init = true;
                                break;
                            }
                        }
                    }
                    if cut != InitCut::default() {
                        meta::init_cut(cut);
                    }
                    flush_init_prints(&g.builtins, &start);
                    return Err(init_eval_error(&why));
                }
                // as an Init branch that raises after the first initial states
                notes.push(
                    "a CONSTRAINT raises TLC's error on an initial state after the first, so the run checks those and then stops on it, as TLC does".to_string(),
                );
                init_error = Some(InitStop::Constraint(format!("{INIT_FAILED}{why}")));
                end = InitEnd::ConstraintRaised {
                    at: InitAt {
                        branch: i,
                        member: j,
                    },
                    constraint_error,
                };
                break 'brs;
            }
            if let Some((c, _)) = cx.checks.first() {
                bail!("a CONSTRAINT on an initial state raises a check that may fail: {c}");
            }
            for (n, _) in &lay.vars {
                if !matches!(assigns.get(n), Some(V::C(_))) {
                    bail!("Init leaves {n} unassigned or not constant")
                }
            }
            // an initial state the CONSTRAINT prunes need not fit bounds the CONSTRAINT set,
            // but TLC still checks the invariants and the PROPERTIES' initial-state conjuncts
            // on it, so the first that fails is recorded for the run to report; `--all-init`
            // keeps the full initial-state list without cutting Init on earlier failures
            if !ok {
                unpacked = true;
                if init_policy == InitPolicy::Search {
                    let checked = init_checks(InitCheck {
                        g: &g,
                        assigns,
                        invariants: &inv_list,
                        live: &live,
                        start: Some(&mut start),
                    })?;
                    if let InitChecked::Fails(f) = checked {
                        let vals = lay
                            .vars
                            .iter()
                            .map(|(n, _)| match assigns.get(n) {
                                Some(V::C(c)) => c.clone(),
                                _ => unreachable!("checked constant above"),
                            })
                            .collect();
                        init_pruned.push((f, vals));
                        let stops = order.met(f, InitClass::Pruned, start.len());
                        order.seed_may_fail(stops);
                        if stops {
                            end = InitEnd::Violated {
                                next: InitAt {
                                    branch: i,
                                    member: j + 1,
                                },
                                constrained: made_effects,
                            };
                            break 'brs;
                        }
                    }
                }
                continue;
            }
            // TLC fingerprints an initial state the CONSTRAINT keeps, so it evaluates the view
            // there, and keeps only the first state found with each view; `--all-init` keeps
            // them all, as a log may start in any of them
            if let (Some((n, body, _)), Some(vc), InitPolicy::Search) =
                (view_def, &view, init_policy)
            {
                let mut cx = Cx {
                    init: true,
                    assigns: assigns.clone(),
                    ..Default::default()
                };
                // on an initial state every check is constant, so one left is one that fails,
                // such as a false Assert
                let ev = match g.ev(&mut cx, &None, body) {
                    _ if vc.ok == "false" => Err(cv::eval_error("it fails on every state".into())),
                    Ok(V::C(_)) if !cx.checks.is_empty() => {
                        Err(cv::eval_error(format!("a check fails: {}", cx.checks[0].0)))
                    }
                    r => r,
                };
                match ev {
                    Ok(V::C(v)) => {
                        let mut vw = vec![0u64; vc.words];
                        g.pack_const(&vc.lay, &v, &mut vw)
                            .map_err(|m| eyre!("VIEW {n} of an initial state: {m}"))?;
                        if !init_views.insert(vw) {
                            unpacked = true;
                            continue;
                        }
                    }
                    // TLC stops here, once the initial states before this one are checked
                    Err(m) if m.starts_with(cv::EVAL_ERROR) => {
                        notes.push(format!(
                            "VIEW {n}: evaluating it on an initial state fails ({}), so the run stops there, as TLC does",
                            cv::unmarked(&m)
                        ));
                        init_error = Some(InitStop::View);
                        unpacked = true;
                        break 'brs;
                    }
                    Err(m) => bail!("VIEW {n} of an initial state: {m}"),
                    Ok(v) => bail!("VIEW {n} of an initial state is not constant: {v:?}"),
                }
            }
            for (n, l) in &lay.vars {
                let Some(V::C(v)) = assigns.get(n) else {
                    unreachable!()
                };
                g.pack_const(l, v, &mut words).map_err(e)?;
            }
            if one_branch || seen.insert(words.clone()) {
                init.push(words);
                // TLC checks the state as Init finds it, before the next, which the run cannot
                // do in its place where the next prints or fails, so the generator settles it
                // now; `--all-init` skips this cut so `conform` sees every initial state
                if init_policy == InitPolicy::Search {
                    let checked = init_checks(InitCheck {
                        g: &g,
                        assigns,
                        invariants: &inv_list,
                        live: &live,
                        start: None,
                    })?;
                    let stops = match checked {
                        InitChecked::Holds => false,
                        // under SYMMETRY TLC skips a state whose fingerprint an earlier one has,
                        // which only the model computes, so the run settles whether TLC checks
                        // this one
                        InitChecked::Fails(f) if cfg.symmetry.is_some() => {
                            order.undecided(start.len(), matches!(f, InitFail::Property { .. }));
                            order.seed_may_fail(matches!(f, InitFail::Invariant { .. }));
                            false
                        }
                        InitChecked::Fails(f) => {
                            let stops = order.met(f, InitClass::Kept, start.len());
                            order.seed_may_fail(stops);
                            stops
                        }
                        InitChecked::Undecided { property } => {
                            order.undecided(start.len(), property);
                            order.seed_may_fail(!property);
                            false
                        }
                    };
                    if stops {
                        end = InitEnd::Violated {
                            next: InitAt {
                                branch: i,
                                member: j + 1,
                            },
                            constrained: made_effects,
                        };
                        break 'brs;
                    }
                }
            }
        }
    }
    let InitSettled {
        property_first: init_property_first,
        unsettled_seeds: init_unsettled_seeds,
    } = order.settle(start.len(), !live.inits.is_empty())?;
    // what stopping on an invariant left out. TLC's search never evaluates the later
    // branches, but its -continue goes on to them, and its -dfid and -simulate compute all of
    // Init, with its effects and errors, before they check the first state. The first later
    // branch that raises TLC's error is kept as Init's error, which the run reports after the
    // states' checks as TLC's search does, or before them where TLC computes Init first
    let mut init_cut = InitCut::default();
    match end {
        InitEnd::Violated { next, constrained } => {
            init_cut.constraint_effects = constrained;
            // the members of its branch after the state TLC stops on are later states too
            init_cut.later_states = next.member < init_brs[next.branch].init_count();
            for b in &init_brs[next.branch + 1..] {
                init_cut.later_init |= b.effects.start().iter().any(|x| !started.contains(&x.id));
                match init_branch_raises(b) {
                    Ok(Some(why)) => {
                        notes.push(
                            "Init raises TLC's error after its first initial states, so the run checks those and then stops on it, as TLC does".to_string(),
                        );
                        init_error = Some(InitStop::Eval(format!("{INIT_FAILED}{why}")));
                        break;
                    }
                    Ok(None) if b.dead && b.err_at.is_empty() => {}
                    Ok(None) if !b.dead => init_cut.later_states = true,
                    // a check that may fail, which only a run that goes on to the branch meets
                    _ => {
                        init_cut.later_states = true;
                        init_cut.later_init = true;
                        break;
                    }
                }
            }
        }
        InitEnd::ConstraintRaised {
            at,
            constraint_error,
        } => {
            init_cut.constraint_error = constraint_error;
            for b in &init_brs[at.branch + 1..] {
                init_cut.later_init |= b.effects.start().iter().any(|x| !started.contains(&x.id));
                match init_branch_raises(b) {
                    Ok(None) if b.dead && b.err_at.is_empty() => {}
                    Ok(None) => {}
                    _ => {
                        init_cut.later_init = true;
                        break;
                    }
                }
            }
        }
        InitEnd::All | InitEnd::Raised(_) => {}
    }
    // TLC never evaluates the branches from the one that raised its error, or after the
    // state whose invariant it stops on
    let mut init_brs = init_brs;
    match end {
        InitEnd::Raised(branch) => init_brs.truncate(branch),
        InitEnd::ConstraintRaised { at, .. } | InitEnd::Violated { next: at, .. } => {
            at.keep_before(&mut init_brs)
        }
        InitEnd::All => {}
    }

    // Init is evaluated whole before the checks of its states, where TLC evaluates the
    // CONSTRAINT on each state before it finds the next, or before a later branch of Init
    // turns out false
    let several_inits = init_brs.iter().map(Cx::init_count).sum::<usize>() > 1;
    // the kept states' invariants are staged below, and may write too
    let init_checks_set = g.rt.sets() > sets_before_checks;
    let init_brs: Vec<Cx> = init_brs.into_iter().filter(|b| !b.dead).collect();
    let init_sets = start
        .iter()
        .any(|x| matches!(x.what, rt::StartKind::Set(..)));

    // which invariants run TLC's operators on a successor, which its slot's checks of a pruned
    // successor cannot, and whether the CONSTRAINT or one of them does, so the residual
    // CONSTRAINT is staged on the packed successor, where its effects and theirs run in the
    // order TLC runs them, rather than on each slot's values
    let prunes = !residual.is_empty() || !cfg.action_constraints.is_empty() || g.cdot;
    let inv_rt: Vec<bool> = inv_list
        .iter()
        .map(|(_, body, env)| {
            prunes
                && g.rt
                    .probe(|| {
                        let mut cx = Cx::on("s");
                        cx.when = rt::When::Successor;
                        let _ = g.ev(&mut cx, env, body);
                    })
                    .1
        })
        .collect();
    let rt_checks = !residual.is_empty()
        && (inv_rt.iter().any(|&x| x)
            || g.rt.probe(|| stage_rt_constraint(&g, &residual, false)).1);
    if rt_checks && !cfg.action_constraints.is_empty() {
        bail!(
            "an ACTION_CONSTRAINT with a CONSTRAINT or invariant that runs TLC's TLCGet, TLCSet, \
             Print or PrintT is not supported: the CONSTRAINT then runs after the \
             ACTION_CONSTRAINT, where TLC runs it first"
        );
    }

    // Next: one slot per branch
    let mut cx = Cx::on("s");
    cx.when = rt::When::Next;
    // TLC names Next's actions after the cfg's NEXT until it splits Next at another operator
    if let (None, Some(n)) = (&cfg.spec, &cfg.next) {
        cx.act.enter(n);
    }
    g.actions.borrow_mut().clear();
    g.dead_actions.borrow_mut().clear();
    g.note_action(&cx);
    let brs = g.enumerate(next_ast, &None, cx).map_err(e)?;
    // no family loop level may span multiple slots, as each slot walks its loop in full before
    // the next slot runs
    {
        let mut seen_levels: std::collections::HashSet<usize> = Default::default();
        for b in &brs {
            for l in &b.family {
                if !seen_levels.insert(l.id) {
                    bail!(
                        "internal error: a runtime loop level was split across multiple action slots"
                    );
                }
            }
        }
    }
    let actions = g.actions.take();
    let dead_actions = g.dead_actions.take();
    let mut slots = Vec::new();
    let mut incomplete = Vec::new();
    let mut failing = Vec::new();
    let mut probes = BTreeSet::new();
    for mut b in brs {
        // TLC raises an error before evaluating the guards after it, so an error that precedes
        // some of the branch's guards gets a slot of its own under only the guards before it
        let full = (b.pre.len(), b.post.len(), b.family.len());
        let mut at: BTreeMap<(usize, usize, usize), Vec<(String, stage::Kind)>> = BTreeMap::new();
        for (ok, np, nq, nf, k) in &b.err_at {
            if b.dead || (*np, *nq, *nf) != full {
                at.entry((*np, *nq, *nf))
                    .or_default()
                    .push((ok.clone(), k.stopping()));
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
                oks.iter().map(|(c, _)| c.clone()).collect::<Vec<_>>(),
            );
            if !probes.insert(key) {
                continue;
            }
            let mut p = b.clone();
            p.pre.truncate(np);
            p.post.truncate(nq);
            p.family.truncate(nf);
            p.checks = oks;
            p.mult.clear();
            p.probe = true;
            // the branch's own slot runs its effects, after the guards that come before them
            p.effects.clear_run();
            // a family slot's guards over a loop level hold for some iterations only, so
            // they leave the enabled mask for the builder
            if !p.family.is_empty() {
                let (dep, pre): (Vec<String>, Vec<String>) = std::mem::take(&mut p.pre)
                    .into_iter()
                    .partition(|c| p.family.iter().any(|l| emit::reads(&p.stmts, c, &l.cur)));
                p.pre = pre;
                p.post.splice(0..0, dep);
            }
            let ac_from = p.checks.len();
            slots.push(Slot {
                label: format!("{} (error before a later guard)", b.label.join(" ")),
                cx: p,
                writes: Vec::new(),
                pruned: None,
                constraint: None,
                ac_from,
                raised: None,
            });
        }
        if b.dead {
            // the effects TLC evaluated before the guard that never holds still happen, in a
            // slot that builds no successor
            if !b.effects.run().is_empty() {
                let mut p = b;
                p.checks.clear();
                p.mult.clear();
                p.probe = true;
                let ac_from = p.checks.len();
                slots.push(Slot {
                    label: format!("{} (effects before a false guard)", p.label.join(" ")),
                    cx: p,
                    writes: Vec::new(),
                    pruned: None,
                    constraint: None,
                    ac_from,
                    raised: None,
                });
            }
            continue;
        }
        let mut writes = Vec::new();
        let label = b.label.join(" ");
        let lay = g.layout.as_ref().unwrap();
        // only a successor that is built can be pruned and checked
        let mut builds = false;
        let mut constraint = None;
        let mut ac_from = None;
        let mut missing = Vec::new();
        for (n, l) in &lay.vars {
            // a packed variable given a value read from the arena takes values its inferred
            // type never saw, so it is held in the arena too
            if let Some(v) = b.assigns.get(n)
                && !l.holds_dyn()
                && stage::Gen::holds_h(v)
            {
                stage::DYN_WANT.with(|w| {
                    w.borrow_mut().entry(n.clone()).or_insert_with(|| {
                        "Next stores values read from the interned arena into it".into()
                    });
                });
            }
            match b.assigns.get(n).cloned() {
                Some(v) => {
                    if let Some(t) = inferred.get(n) {
                        g.want_shape(n, t, &v);
                    }
                    stage::STORE.with(|s| *s.borrow_mut() = Some(n.as_str().into()));
                    let wrote = g.write_lay(&mut b, l, &v, &mut writes);
                    stage::STORE.with(|s| *s.borrow_mut() = None);
                    wrote.map_err(e)?
                }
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
            let k = stage::overflow(stage::Why::Value, "Next", "a value for every variable");
            b.checks.push(("false".into(), k));
            writes.clear();
        } else {
            // an ACTION_CONSTRAINT prunes the transition as a CONSTRAINT prunes the state; its
            // unprimed variables are the source state's, even after a composition
            if b.over.take().is_some() {
                b.src = Some("s");
                b.memo.clear();
            }
            builds = true;
            if !rt_checks {
                constraint = stage_constraint(&g, &mut b, &residual)
                    .map_err(|m| eyre!("{label}: CONSTRAINT: {m}"))?;
            }
            // the ACTION_CONSTRAINT's checks stay apart from Next's, as they run later
            ac_from = Some(b.checks.len());
            b.check_floor = b.checks.len();
            // TLC evaluates the ACTION_CONSTRAINTs in order and stops at the first that is false
            // or fails, so each one's checks hold only where the ones before it do
            let conds = b.conds.len();
            let effects_from = b.effects.run().len();
            for n in &cfg.action_constraints {
                let c = checked(&g, &named, n).ok_or_else(|| undefined("ACTION_CONSTRAINT", n))?;
                // an Assert in the constraint is already a Kind::Error check, which fires before
                // the pruning; encoding checks stay after it, since TLC has no encoding
                match g.ev(&mut b, &None, c) {
                    Ok(V::C(CV::Bool(true))) => {}
                    Ok(V::C(CV::Bool(false))) => {
                        b.checks.push(("false".into(), stage::Kind::Constrained));
                        break;
                    }
                    Ok(V::B(c)) => {
                        g.check(&mut b, c.clone(), stage::Kind::Constrained);
                        b.conds.push(c);
                    }
                    Ok(v) => bail!("ACTION_CONSTRAINT {n} is not a boolean: {v:?}"),
                    // the step's values are known here, so an error TLC raises on them can be
                    // found while staging; it stops the run where the ones before it hold
                    Err(m) if m.starts_with(EVAL_ERROR) => {
                        g.check(&mut b, "false".into(), stage::Kind::Error(cv::raise_of(&m)));
                        break;
                    }
                    Err(m) => bail!("ACTION_CONSTRAINT {n}: {m}"),
                }
            }
            b.conds.truncate(conds);
            // its effects run as the slot builds, before the CONSTRAINT can prune, where TLC
            // evaluates it only on a successor the CONSTRAINT keeps
            if b.effects.run().len() > effects_from && !cfg.constraints.is_empty() {
                bail!(
                    "an ACTION_CONSTRAINT that runs TLC's TLCSet, Print or PrintT beside a \
                     CONSTRAINT is not supported: TLC runs it only on a successor the \
                     CONSTRAINT keeps"
                );
            }
        }
        // the CONSTRAINT staged on the packed successor may prune whatever the slot builds
        let prunable = rt_checks
            || constraint.as_ref().is_some_and(|c| c.holds != "true")
            || b.checks.iter().any(|(_, k)| k.prunes());
        // an invariant that runs TLC's operators is left out of the checks, so with only
        // those there is nothing to check
        let checks = inv_rt.iter().any(|&rt| !rt) || !live.actions.is_empty();
        let pruned = if builds && prunable && checks {
            Some(
                stage_pruned(&g, &b, &inv_list, &inv_rt, &live)
                    .map_err(|m| eyre!("{label}: {m}"))?,
            )
        } else {
            None
        };
        // a family slot's guards over the subset it is at hold for some subsets only, so
        // they leave the enabled mask for the builder
        if !b.family.is_empty() {
            let (dep, pre): (Vec<String>, Vec<String>) = std::mem::take(&mut b.pre)
                .into_iter()
                .partition(|c| b.family.iter().any(|l| emit::reads(&b.stmts, c, &l.cur)));
            b.pre = pre;
            b.post.splice(0..0, dep);
        }
        let ac_from = ac_from.unwrap_or(b.checks.len());
        // an error the CONSTRAINT or ACTION_CONSTRAINT raises comes on a successor TLC
        // generated, which its trace shows; a family slot's depends on its cursor
        let raises_generated = rt_checks
            || constraint
                .as_ref()
                .is_some_and(|c| c.checks.iter().any(|(_, k)| k.raises()))
            || b.checks[ac_from..].iter().any(|(_, k)| k.raises());
        let raised = (builds && pruned.is_none() && b.family.is_empty() && raises_generated)
            .then(|| stage_shown(&g, &b));
        slots.push(Slot {
            label,
            cx: b,
            writes,
            pruned,
            constraint,
            ac_from,
            raised,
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

    if !residual.is_empty() {
        notes.push(format!(
            "{} CONSTRAINT conjuncts are checked on each successor, not as bounds",
            residual.len()
        ));
    }
    let rt_constraint = if rt_checks {
        // conjuncts that run no effects and read no register stay staged apart, as they
        // always were; a register read may fail where an earlier conjunct prunes the state
        let reads = g.rt.reads();
        let (mut cx, parts) = match stage_rt_constraint(&g, &residual, false)? {
            (cx, _) if !cx.effects.run().is_empty() || g.rt.reads() > reads => {
                stage_rt_constraint(&g, &residual, true)?
            }
            r => r,
        };
        // a check raised while evaluating the constraint stops the run, as TLC's error
        // would, rather than pruning the successor
        let ovf: Vec<(String, stage::Kind)> = cx
            .checks
            .iter()
            .map(|(c, k)| (format!("({c})"), *k))
            .collect();
        let expr = if parts.is_empty() {
            "true".to_string()
        } else {
            parts.join(" && ")
        };
        let effects = cx.effects.take_run();
        Some(rt::RtConstraint {
            stmts: cx.stmts,
            holds: expr,
            checks: ovf,
            effects,
        })
    } else {
        None
    };

    let mut cx = Cx::on("s");
    cx.when = rt::When::Successor;
    let mut each = Vec::new();
    let mut invariant_effects = Vec::new();
    let reads_before_invariants = g.rt.reads();
    let sets_before_invariants = g.rt.sets();
    for (n, body, env) in inv_list {
        // the checks this invariant raises are its own, so a failed one names it; a value an
        // earlier invariant cached keeps that one's checks, which run first anyway
        let first = cx.checks.len();
        cx.check_floor = first;
        let errs = cx.err_at.len();
        let effects_from = cx.effects.run().len();
        let value = match g.ev(&mut cx, &env, body) {
            // an error TLC raises evaluating it wherever it is checked, which stops the run
            // as TLC's does, after the invariants before it pass
            Err(m) if m.starts_with(cv::EVAL_ERROR) => {
                cx.checks.truncate(first);
                cx.err_at.truncate(errs);
                cx.checks
                    .push(("false".into(), stage::Kind::Error(stage::Raise::Core)));
                V::C(CV::Bool(true))
            }
            v => v.map_err(|m| eyre!("invariant {n}: {m}"))?,
        };
        let holds = match value {
            V::C(CV::Bool(true)) => "true".to_string(),
            V::C(CV::Bool(false)) => "false".to_string(),
            V::B(c) => c,
            // TLC expects a Boolean and stops with an evaluation error on the first state
            // it checks, as for an error raised evaluating it
            v if !stage::may_be_bool(&v) => {
                cx.checks.truncate(first);
                cx.err_at.truncate(errs);
                cx.checks
                    .push(("false".into(), stage::Kind::Error(stage::Raise::Core)));
                "true".to_string()
            }
            v => bail!("invariant {n} is not a boolean: {v:?}"),
        };
        let (mut errors, mut overflows) = (Vec::new(), Vec::new());
        for (c, k) in &cx.checks[first..] {
            match k {
                stage::Kind::Error(_) | stage::Kind::Assert => errors.push(format!("({c})")),
                _ => overflows.push(format!("({c})")),
            }
        }
        invariant_effects.push(cx.effects.run()[effects_from..].to_vec());
        each.push(Invariant {
            name: n,
            holds,
            errors,
            overflows,
        });
    }
    if init_reads && (init_checks_set || g.rt.sets() > sets_before_invariants) {
        bail!(
            "Init reads a register that the CONSTRAINT or an invariant writes: TLC evaluates \
             those checks on each initial state before it finds the next, which is not \
             supported"
        );
    }
    // the run checks the initial states' invariants after it has replayed all of Init's
    // effects, where TLC checks each state's as Init finds it
    if several_inits && init_sets && g.rt.reads() > reads_before_invariants {
        bail!(
            "an invariant reads a register that Init or the checks of its states write, and \
             Init has several states: TLC checks each initial state's invariants before it \
             finds the next, which is not supported"
        );
    }
    // a successor the CONSTRAINT or ACTION_CONSTRAINT prunes has its invariants checked over
    // the values its slot computes, which leaves out one that runs TLC's operators there; so
    // one that runs them and may fail is refused
    if (!residual.is_empty() || !cfg.action_constraints.is_empty())
        && let Some(i) = each.iter().zip(&inv_rt).find_map(|(i, &rt)| {
            let may_fail = i.holds != "true" || !i.errors.is_empty() || !i.overflows.is_empty();
            (rt && may_fail).then_some(i)
        })
    {
        let by = if residual.is_empty() {
            "ACTION_CONSTRAINT"
        } else {
            "CONSTRAINT"
        };
        bail!(
            "invariant {} runs TLC's TLCGet, TLCSet, Print or PrintT and may fail on a \
             successor the {by} prunes, where TLC checks it and warpspec does not yet",
            i.name
        );
    }
    // TLC checks the invariants on every successor a CONSTRAINT bound or an ACTION_CONSTRAINT
    // prunes, which its slot drops before they run, so their effects would go missing there
    if (con_bounds || !cfg.action_constraints.is_empty())
        && let Some((i, _)) = each
            .iter()
            .zip(&invariant_effects)
            .find(|(_, fx)| !fx.is_empty())
    {
        let by = if con_bounds {
            "a CONSTRAINT bound"
        } else {
            "the ACTION_CONSTRAINT"
        };
        bail!(
            "invariant {} runs TLC's TLCSet, Print or PrintT, which TLC also runs on a successor \
             {by} prunes, where warpspec does not yet",
            i.name
        );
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
    // TLC checks them over the views' graph, with the first state found for each view standing
    // for it: its predicates and ENABLED are that state's, and its steps go to the views of
    // its own successors. The host's graph is keyed by `fingerprint`, which hashes the view,
    // so it is that graph, and a cycle in it need not be one of the behaviors'
    if let (Some(n), true) = (&cfg.view, live.on()) {
        notes.push(format!(
            "VIEW {n} with temporal PROPERTIES: as in TLC, the liveness graph has a node per view, standing for the first state found with it, whose successors are its edges; a cycle there need not be one of any behavior, and which state stands for a view, so the verdict, can depend on the exploration order"
        ));
    }
    notes.extend(live_notes);

    let ops = g.rt.ops();
    // a model that reads the registers as it runs starts from what the ASSUMEs set
    if !ops.is_empty() {
        start.splice(0..0, g.rt.seeded());
    }
    let rt = (!ops.is_empty() || !start.is_empty()).then(|| rt::RtModel {
        start,
        one_worker: g.rt.writes(),
        ops: ops.clone(),
        constraint: rt_constraint,
        invariants: invariant_effects,
    });
    if rt.is_some() && live.on() {
        bail!(
            "{} with liveness PROPERTIES is not supported: the liveness pass explores the state graph again (--skip-liveness checks safety only)",
            rt::names(&ops)
        );
    }
    if let Some(r) = &rt {
        notes.push(format!(
            "{} run as the CPU explores states, as TLC runs them{}",
            rt::names(&r.ops),
            if r.one_worker { ", on one worker" } else { "" }
        ));
    }

    // TLC counts the distinct initial states as generated (ModelChecker.java sets the count
    // to its fingerprint set's size after Init), while Init's branches can repeat a state, as
    // the disjuncts of a P => Q that both hold do
    // the states packed into `init` are those distinct states, as their encoding keeps
    // distinct values apart, unless some were not packed
    let init_generated = if unpacked {
        init_brs
            .iter()
            .flat_map(Cx::init_states)
            .map(|a| {
                lay.vars
                    .iter()
                    .map(|(n, _)| format!("{:?}", a.get(n)))
                    .collect::<Vec<_>>()
            })
            .collect::<BTreeSet<_>>()
            .len()
    } else {
        init.len()
    };
    let pruned_slots = slots.iter().filter(|s| s.pruned.is_some()).count();
    if pruned_slots > 0 {
        notes.push(format!(
            "{pruned_slots} slots check the invariants{} on the successors CONSTRAINT or ACTION_CONSTRAINT prune, as TLC does",
            if live.actions.is_empty() { "" } else { " and [][A]_v conjuncts" }
        ));
    }
    // TLC counts each copy of a successor a primeless fork generates, which `build` packs
    // only up to MULT_MAX
    let wide: BTreeSet<&str> = slots
        .iter()
        .filter(|s| {
            let most = s.cx.mult.iter().fold(1i64, |m, v| {
                m.saturating_mul(g.irange(v).map_or(stage::MULT_CAP, |(_, hi)| hi))
            });
            most > stage::MULT_MAX
        })
        .map(|s| s.cx.act.name.as_deref().unwrap_or("Next"))
        .collect();
    let wide_forks = !wide.is_empty();
    for action in wide {
        notes.push(format!(
            "{action}: its primeless forks may generate one successor more than {} times, {BRANCH_COUNT_NOTE}",
            stage::MULT_MAX
        ));
    }
    for s in &slots {
        let shown = match (&s.pruned, &s.raised) {
            (Some(p), _) => &p.shown,
            (None, Some(r)) => &r.vars,
            (None, None) => continue,
        };
        for (n, v) in shown {
            if let Err(m) = v {
                notes.push(format!(
                    "{}: a counterexample trace ending in a successor it builds and CONSTRAINT or ACTION_CONSTRAINT prunes cannot print {n} ({m}); the check itself still runs",
                    s.label
                ));
            }
        }
    }
    // the ALIAS changes no code, but one the stager cannot fold is refused now rather than
    // when a trace is printed, tried on an initial state stepping to itself. What it gives
    // there, a `_format` included, is left to the trace's own steps, whose successors differ
    if let Some(n) = &cfg.alias {
        let a = alias::Alias::new(&g, n, &levels).map_err(e)?;
        let consts = |a: &BTreeMap<String, V>| -> Option<BTreeMap<String, CV>> {
            g.vars
                .iter()
                .map(|v| match a.get(v)? {
                    V::C(c) => Some((v.clone(), c.clone())),
                    _ => None,
                })
                .collect()
        };
        if let Some(s) = init_brs
            .iter()
            .flat_map(Cx::init_states)
            .find_map(|a| consts(&a))
        {
            // the behavior TLCExt's Trace gives there is that one state
            let state = CV::rec(s.iter().map(|(k, v)| (k.clone(), v.clone())).collect());
            g.builtins.set_trace(Some(const_eval::Behavior {
                states: std::rc::Rc::from([state]),
                span: 0..1,
            }));
            let tried = a.eval(&g, &s, &s);
            g.builtins.set_trace(None);
            tried.map_err(e)?;
        }
    }
    let layout = g.layout.take().unwrap();
    let intern = if layout.uses_arena() {
        Some(g.seeds.take().prelude())
    } else {
        None
    };
    let interned = layout
        .vars
        .iter()
        .filter(|(_, l)| l.holds_dyn())
        .map(|(n, _)| (n.clone(), args.dyn_vars.get(n).cloned().unwrap_or_default()))
        .collect();
    let model = Model {
        intern,
        interned,
        layout,
        init,
        init_pruned,
        init_property_first,
        init_cut,
        init_unsettled_seeds,
        init_generated,
        slots,
        invariants,
        constraints: (cfg.constraints.iter().map(|c| ("CONSTRAINT", c.clone())))
            .chain(
                cfg.action_constraints
                    .iter()
                    .map(|c| ("ACTION_CONSTRAINT", c.clone())),
            )
            .collect(),
        check_deadlock: cfg.check_deadlock,
        canon,
        view,
        init_error,
        live,
        rt,
        inline: args.inline,
        sym_gens,
        sparse: g.sparse.take(),
        sites: stage::SITES.with(|t| t.borrow().0.clone()),
        word_helpers: stage::take_word_helpers(),
        wide_forks,
        unrolled_members: g.unrolled_members.get(),
        subset_walk: g.subset_walk.get(),
    };
    notes.extend(g.builtins.take_notes());
    let report = Report {
        spec: args.spec.display().to_string(),
        cfg: args.cfg.display().to_string(),
        notes,
        types: type_lines,
        io: io.done(),
        // TLC lists an action that names a successor, or one a guard proves false; an operator
        // that only wraps others, Next among them, names neither
        actions: actions
            .into_iter()
            .filter(|a| {
                dead_actions.contains(a)
                    || model.slots.iter().any(|s| {
                        s.cx.act
                            .name
                            .as_deref()
                            .map(|n| n.split_once('(').map_or(n, |(b, _)| b))
                            == Some(a.as_str())
                    })
            })
            .collect(),
    };
    Ok((model, report))
}

/// The residual CONSTRAINT conjuncts on the successor branch `b` builds, staged over the values
/// it computes, which need not fit the layout: TLC evaluates the CONSTRAINT on the successor
/// before the ACTION_CONSTRAINT and needs no encoding for a value it prunes. Its statements join
/// the branch's; None when the conjuncts hold on every such successor and raise no check
fn stage_constraint<'a>(
    g: &Gen<'a>,
    b: &mut Cx,
    residual: &[(&'a Ast, Env<'a>)],
) -> Result<Option<SlotConstraint>, String> {
    if residual.is_empty() {
        return Ok(None);
    }
    let mut cx = Cx {
        src: b.src,
        stmts: b.stmts.clone(),
        assigns: b.assigns.clone(),
        primed: true,
        no_family: true,
        ..Default::default()
    };
    // TLC evaluates the conjuncts in order and stops at the first that is false or fails,
    // so each one's checks hold only where the ones before it do
    let mut parts = Vec::new();
    for (a, env) in residual {
        match g.ev(&mut cx, env, a) {
            Ok(V::C(CV::Bool(true))) => {}
            Ok(V::C(CV::Bool(false))) => {
                parts.push("false".to_string());
                break;
            }
            Ok(V::B(c)) => {
                cx.conds.push(c.clone());
                parts.push(c);
            }
            Ok(v) => return Err(format!("constraint is not a boolean: {v:?}")),
            // the successor's values are known here, so an error TLC raises on them can be
            // found while staging; it still stops the run only where the conjuncts before it hold
            Err(m) if m.starts_with(EVAL_ERROR) => {
                g.check(
                    &mut cx,
                    "false".into(),
                    stage::Kind::Error(cv::raise_of(&m)),
                );
                break;
            }
            Err(m) => return Err(m),
        }
    }
    let checks: Vec<(String, stage::Kind)> = cx
        .checks
        .iter()
        .map(|(c, k)| (format!("({c})"), *k))
        .collect();
    if parts.is_empty() && checks.is_empty() {
        return Ok(None);
    }
    b.stmts = cx.stmts;
    Ok(Some(SlotConstraint {
        checks,
        holds: if parts.is_empty() {
            "true".to_string()
        } else {
            parts.join(" && ")
        },
    }))
}

/// The residual CONSTRAINT on the packed successor `t`, where TLC's operators it runs see the
/// registers as the successor's slot left them; with `short`, a conjunct's effects run only
/// where the conjuncts before it hold, as TLC stops at the first false one
fn stage_rt_constraint<'a>(
    g: &Gen<'a>,
    residual: &[(&'a Ast, Env<'a>)],
    short: bool,
) -> Result<(Cx, Vec<String>)> {
    let e = |m: String| eyre!(m);
    let mut cx = Cx::on("t");
    cx.when = rt::When::Successor;
    let mut parts = Vec::new();
    let mut acc = V::C(CV::Bool(true));
    for (a, env) in residual {
        // TLC stops at the first false conjunct, so a later one's effects need the earlier
        // ones to hold
        let v = if short {
            let v = g.ev_reached(&mut cx, env, &acc, true, a).map_err(e)?;
            let v = v.unwrap_or(V::C(CV::Bool(false)));
            acc = g.and(&mut cx, acc, v.clone()).map_err(e)?;
            v
        } else {
            g.ev(&mut cx, env, a).map_err(e)?
        };
        match v {
            V::C(CV::Bool(true)) => {}
            V::C(CV::Bool(false)) => parts.push("false".to_string()),
            V::B(c) => parts.push(c),
            v => bail!("constraint is not a boolean: {v:?}"),
        }
        if matches!(acc, V::C(CV::Bool(false))) {
            break;
        }
    }
    Ok((cx, parts))
}

/// Stages what TLC checks on the successor slot `b` builds when CONSTRAINT or ACTION_CONSTRAINT
/// prunes it: each invariant read over the successor's values as the slot computes them
/// (`Inv'`), then each `[][A]_v` conjunct on the step to it
fn stage_pruned<'a>(
    g: &Gen<'a>,
    b: &Cx,
    invs: &[(String, &'a Ast, Env<'a>)],
    inv_rt: &[bool],
    live: &liveness::Live<'a>,
) -> Result<Pruned> {
    let mut cx = Cx {
        src: b.src,
        stmts: b.stmts.clone(),
        assigns: b.assigns.clone(),
        primed: true,
        no_family: true,
        ..Default::default()
    };
    let mut each = Vec::new();
    for ((n, body, env), &rt) in invs.iter().zip(inv_rt) {
        // one that runs TLC's operators is left to them, and refused where it may fail
        if rt {
            each.push(Invariant {
                name: n.clone(),
                holds: "true".into(),
                errors: Vec::new(),
                overflows: Vec::new(),
            });
            continue;
        }
        let first = cx.checks.len();
        cx.check_floor = first;
        // a value that is no Boolean is an error TLC raises evaluating the invariant
        let value = match g.ev(&mut cx, env, body) {
            Ok(v) if !stage::may_be_bool(&v) => Err(cv::eval_error(
                "TLC expected a boolean value, but did not find one".into(),
            )),
            r => r,
        };
        let holds = match value {
            Ok(V::C(CV::Bool(x))) => x.to_string(),
            Ok(V::B(c)) => c,
            Ok(v) => bail!("invariant {n} is not a boolean: {v:?}"),
            // the successor's values are known here, so an error TLC raises evaluating this
            // invariant on them can be found while staging; the invariants before it are
            // checked first, and TLC evaluates none after it
            Err(m) if m.starts_with(EVAL_ERROR) => {
                cx.checks.truncate(first);
                each.push(Invariant {
                    name: n.clone(),
                    holds: "true".into(),
                    errors: vec!["(false)".into()],
                    overflows: Vec::new(),
                });
                break;
            }
            Err(m) => bail!(
                "invariant {n} on a successor CONSTRAINT or ACTION_CONSTRAINT prunes, which TLC checks: {m}"
            ),
        };
        let (mut errors, mut overflows) = (Vec::new(), Vec::new());
        for (c, k) in &cx.checks[first..] {
            match k {
                stage::Kind::Error(_) | stage::Kind::Assert => errors.push(format!("({c})")),
                _ => overflows.push(format!("({c})")),
            }
        }
        each.push(Invariant {
            name: n.clone(),
            holds,
            errors,
            overflows,
        });
    }
    cx.primed = false;
    let mut seen: std::collections::HashSet<stage::Stmt> = cx.stmts.iter().cloned().collect();
    let mut actions = Vec::new();
    for (n, k) in &live.actions {
        let base = Cx {
            src: b.src,
            assigns: b.assigns.clone(),
            no_family: true,
            live: true,
            ..Default::default()
        };
        let a = liveness::implied_step(g, &live.step[*k], base, &mut cx, &mut seen).map_err(
            |m| eyre!("PROPERTY {n} on a transition CONSTRAINT or ACTION_CONSTRAINT prunes, which TLC checks: {m}"),
        )?;
        actions.push(a);
    }
    let stmts = cx.stmts.clone();
    let mut shown = BTreeMap::new();
    for (n, v) in &b.assigns {
        let at = cx.stmts.len();
        let v = show(g, &mut cx, v);
        if v.is_err() {
            cx.stmts.truncate(at);
        }
        shown.insert(n.clone(), v);
    }
    Ok(Pruned {
        stmts,
        invs: each,
        actions,
        shown,
        shown_stmts: cx.stmts,
    })
}

/// The successor slot `b` builds, as a trace shows it ([`Shown`])
fn stage_shown(g: &Gen, b: &Cx) -> Shown {
    let mut cx = Cx {
        src: b.src,
        stmts: b.stmts.clone(),
        assigns: b.assigns.clone(),
        no_family: true,
        ..Default::default()
    };
    let mut vars = BTreeMap::new();
    for (n, v) in &b.assigns {
        let at = cx.stmts.len();
        let v = show(g, &mut cx, v);
        if v.is_err() {
            cx.stmts.truncate(at);
        }
        vars.insert(n.clone(), v);
    }
    Shown {
        vars,
        stmts: cx.stmts,
    }
}

/// Why `show` gives no value for a set kept as sparse slots
const SPARSE_UNSHOWN: &str = "a set of runtime members kept as sparse slots";

/// `v` with each runtime set literal or described set inside it as a bitset over a universe,
/// which the trace decoders print like a stored set
fn show(g: &Gen, cx: &mut Cx, v: &V) -> cv::R<V> {
    Ok(match v {
        // the trace decoders list a set over a universe, which a set too large for one is not
        V::Elems(_) | V::X(_) => match g.materialize(cx, v)? {
            V::Sparse(..) => return Err(SPARSE_UNSHOWN.into()),
            m => m,
        },
        V::Sparse(..) => return Err(SPARSE_UNSHOWN.into()),
        // its domain's members are known only at run time, so the decoders have no shape for it
        V::RtFun(..) => return Err("a function over a runtime set".into()),
        // its domain varies, and the decoders read a function's keys from its type
        V::Map { .. } => return Err("a function whose domain varies".into()),
        V::Rec(fs) => V::Rec(
            fs.iter()
                .map(|(n, x)| Ok((n.clone(), show(g, cx, x)?)))
                .collect::<cv::R<_>>()?,
        ),
        V::Fun(kv) => V::Fun(
            kv.iter()
                .map(|(k, x)| Ok((k.clone(), show(g, cx, x)?)))
                .collect::<cv::R<_>>()?,
        ),
        V::Var(u, c, fs) => V::Var(
            u.clone(),
            c.clone(),
            fs.iter()
                .map(|(n, x)| Ok((n.clone(), show(g, cx, x)?)))
                .collect::<cv::R<_>>()?,
        ),
        V::Tup(xs) => V::Tup(xs.iter().map(|x| show(g, cx, x)).collect::<cv::R<_>>()?),
        _ => v.clone(),
    })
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
            cfg::Value::Set(xs) | cfg::Value::Tuple(xs) => xs.iter().for_each(|x| values(x, out)),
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

/// Generates the model, under `--tlc-ints` with the widest room for open-sided integers that
/// stages
fn generate(args: &Args) -> Result<(Model, Report)> {
    if !args.tlc_ints {
        return generate_leaves(args);
    }
    // TLC's whole range stages unless a value of an open-sided integer is stored where its
    // universe is listed (a sequence or set of them), which takes too many values to list;
    // a narrower room keeps the spec checkable, and a value past it stops the check as the
    // encoding's overflow, as it would without the flag
    let full = match generate_leaves(args) {
        Err(e) if !format!("{e:#}").contains(EVAL_ERROR) => e,
        out => return out,
    };
    let with = |int_bits| Args {
        int_bits,
        ..args.clone()
    };
    let mut out = generate_leaves(&with(None))?;
    let mut bits = DEFAULT_INT_BITS;
    for b in [16, 8] {
        if let Ok(o) = generate_leaves(&with(Some(b))) {
            (out, bits) = (o, b);
            break;
        }
    }
    out.1.notes.push(format!(
        "--tlc-ints: an integer with an open side gets {bits} bits of room past its known side rather than TLC's whole range, which could not be staged ({full}), so a value past that room stops the check as an encoding overflow"
    ));
    Ok(out)
}

/// The size past which rustc takes many minutes or more; the usual cause is a set operation
/// over a runtime set that the prototype unrolls instead of lowering to a loop
const MAX_BYTES: usize = 16 << 20;

/// Generates the model and its code with leaves of many records and untyped model values,
/// such as a variable that starts at `NULL` and later holds records, typed as variant
/// records, which do not unroll per value. Should that generation fail, as on an operation a
/// variant record does not take, it is made again with those leaves typed as enums, which
/// take every operation on constants
fn generate_nullable(args: &Args) -> Result<(Model, Report, String)> {
    ty::NULLABLE_RECORDS.set(ty::Nullable::Variant);
    let first = generate_interned(args);
    if first.is_ok() || ty::NULLABLE_RECORDS.get() != ty::Nullable::Used {
        return first;
    }
    ty::NULLABLE_RECORDS.set(ty::Nullable::Enum);
    let out = generate_interned(args);
    ty::NULLABLE_RECORDS.set(ty::Nullable::Variant);
    let (model, mut report, src) = out?;
    if let Err(e) = first {
        report.notes.push(format!(
            "variables of NULL or many records are enums, as typed as variant records the model failed to generate: {e}"
        ));
    }
    Ok((model, report, src))
}

/// Generates the model and its code, holding a variable as interned handles (`Ty::Dyn`)
/// where no packed type holds its values: a set over a universe too wide for a bitset, a set
/// Next stores values with no small listing into, or sets whose unrolled code passes
/// `MAX_BYTES`. Each such variable is found by one failed or flagged generation and typed
/// again, so a model with none generates exactly as before
fn generate_interned(args: &Args) -> Result<(Model, Report, String)> {
    /// The most variables typed as interned handles one after another
    const MAX_DYN: usize = 64;
    let mut args = args.clone();
    const_eval::begin_generation();
    // the failure that made the sparse variables interned, reported if the model still fails
    let mut sparse_err: Option<(Vec<String>, color_eyre::eyre::Report)> = None;
    // why an action's `\E` over many members walks them in a loop, noted on the result
    let mut loops_why: Option<String> = None;
    let loops_note = |why: &str| {
        format!(
            "an action's \\E over a runtime set of more than {} members walks them in a loop, as unrolling them {why}",
            stage::WITNESS_ELEMS
        )
    };
    loop {
        stage::DYN_WANT.with(|w| w.borrow_mut().clear());
        stage::SPARSIFIED.with(|s| s.borrow_mut().clear());
        let res = generate(&args);
        let wanted = stage::DYN_WANT.with(|w| w.take());
        let sparse = stage::SPARSIFIED.with(|s| s.take());
        let mut grew = false;
        for (v, why) in wanted {
            if let Entry::Vacant(e) = args.dyn_vars.entry(v) {
                e.insert(why);
                grew = true;
            }
        }
        let err = match res {
            Ok(mut out) if !grew => {
                if let Some(why) = &loops_why {
                    out.1.notes.push(loops_note(why));
                }
                let src = emit::file(&out.0, &out.1);
                if src.len() <= MAX_BYTES {
                    return Ok((out.0, out.1, src));
                }
                // unrolling an action's `\E` over a set's members folds each one, which is
                // smaller than a loop for most models, but not where each member's branch is
                // large; a packed loop is tried before any variable is interned
                if !args.member_loops && out.0.unrolled_members {
                    args.member_loops = true;
                    loops_why = Some(format!("is over the {} MB limit", MAX_BYTES >> 20));
                    continue;
                }
                // the code unrolls a set operation per element of a wide set: held as a
                // handle, the set is looped over at run time instead
                let widest = out
                    .0
                    .layout
                    .vars
                    .iter()
                    .filter(|(n, l)| !args.dyn_vars.contains_key(n) && l.set_bits() > 64)
                    .max_by_key(|(_, l)| l.set_bits());
                if let Some((v, l)) = widest {
                    let why = format!(
                        "its sets range over {} values, and the generated code unrolled per value is {} MB, over the {} MB limit",
                        l.set_bits(),
                        src.len() >> 20,
                        MAX_BYTES >> 20
                    );
                    args.dyn_vars.insert(v.clone(), why);
                    continue;
                }
                // a sparse set's operations unroll per slot and member field instead
                if sparse.is_empty() {
                    return Ok((out.0, out.1, src));
                }
                for v in sparse {
                    let why = format!(
                        "its sets range over more than {} values, and the generated code unrolled per slot of the sparse set that packs them is {} MB, over the {} MB limit",
                        ty::MAX_SET_BITS,
                        src.len() >> 20,
                        MAX_BYTES >> 20
                    );
                    args.dyn_vars.insert(v, why);
                }
                continue;
            }
            Ok(_) => None,
            Err(e) => Some(e),
        };
        if let Some(e) = err {
            if grew {
                // a variable flagged during the failed run may be what failed it
            } else if !args.member_loops && format!("{e}").contains("temporaries") {
                // staging an action's `\E` per member can pass the limit where a loop stays
                // within it
                args.member_loops = true;
                loops_why = Some(format!("passes {} temporaries", stage::MAX_TEMPS));
            } else if let Some((v, why)) = dyn_candidate(&format!("{e:#}"))
                && !args.dyn_vars.contains_key(&v)
            {
                args.dyn_vars.insert(v, why);
            } else if args.arena_temps.is_none()
                && let Some(why) = temp_candidate(&format!("{e:#}"))
            {
                args.arena_temps = Some(why);
            } else if sparse_err.is_none() && !sparse.is_empty() {
                // a sparse set packs a wide set statically but supports fewer operations: held
                // as handles, the variables take every operation the arena has
                for v in &sparse {
                    args.dyn_vars.entry(v.clone()).or_insert_with(|| {
                        format!(
                            "{v}: its sets range over more than {} values, and the sparse set that packs them does not support every operation the model applies to it",
                            ty::MAX_SET_BITS
                        )
                    });
                }
                sparse_err = Some((sparse.into_iter().collect(), e));
            } else if let Some((vars, first)) = sparse_err {
                return Err(first.wrap_err(format!(
                    "the model does not generate with {} held as interned handles either: {e:#}",
                    vars.join(", ")
                )));
            } else {
                return Err(e);
            }
        }
        if args.dyn_vars.len() > MAX_DYN {
            bail!("more than {MAX_DYN} variables need interned handles");
        }
    }
}

/// The reason a generation error gives for a runtime set no packed type holds, when the
/// model can compute it in the interned arena instead
fn temp_candidate(msg: &str) -> Option<String> {
    const TEMP: [&str; 3] = [
        "a set literal whose runtime elements have no known range",
        "on set literals with runtime elements",
        "SUBSET of a runtime set of up to",
    ];
    let line = msg.lines().find(|l| TEMP.iter().any(|w| l.contains(w)))?;
    // the reason up to the value it quotes, which can run to pages
    let line = line
        .trim()
        .trim_start_matches(|c: char| c.is_ascii_digit() || c == ':')
        .trim();
    Some(line.split(": Elems(").next().unwrap_or(line).to_string())
}

/// The variable a generation error says no packed type holds, with why, when it is one an
/// interned handle holds instead
fn dyn_candidate(msg: &str) -> Option<(String, String)> {
    const WIDE: [&str; 5] = [
        "is too wide to pack as a bitset",
        "keys is too wide to pack",
        "leave no room for one in a word",
        "is too wide for a bitset",
        "SYMMETRY permutes the members of a sparse set",
    ];
    let line = msg.lines().find(|l| WIDE.iter().any(|w| l.contains(w)))?;
    let line = line
        .trim()
        .trim_start_matches(|c: char| c.is_ascii_digit() || c == ':' || c == ' ');
    let (path, why) = line.split_once(": ")?;
    let var: String = path
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    (!var.is_empty()).then(|| (var, format!("{path}: {why}")))
}

/// Generates the model. A leaf Init gives integers that Next also gives a model value or a
/// string is typed as an enum of every value it stores, which only settles when Next's
/// arithmetic on it does: a counter guarded by `x < 3` adds `x + 1` for every member, since
/// staging does not see the guard. When the rounds never settle, or generation fails, say
/// because Next also stores an integer of a range too wide to list there, every such leaf
/// stays an integer, so storing a value of another kind there stops the run as an
/// overflow. Then each is typed as an enum again where the model still generates, so only
/// the leaves whose enum fails stay integers
fn generate_leaves(args: &Args) -> Result<(Model, Report)> {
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

/// The least and greatest integers `xs` hold
fn int_extent<'x>(xs: impl Iterator<Item = &'x CV>) -> Option<(i64, i64)> {
    xs.filter_map(CV::int_extent)
        .reduce(|(a, b), (c, d)| (a.min(c), b.max(d)))
}

/// The inferred universes widened past their integer room across generation rounds (see
/// `stage::PAST_ROOM`)
#[derive(Default)]
struct Rooms {
    /// The values that widened each universe past its room, dropped if it is held there
    past: BTreeMap<String, BTreeSet<CV>>,
    /// The values that widened each universe past its room under the current invariant
    /// bounds, which a round's values creep on from
    phase: BTreeMap<String, BTreeSet<CV>>,
    /// The rounds under the current invariant bounds in which each universe widened past its
    /// room
    rounds: BTreeMap<String, usize>,
    /// The rounds under the current invariant bounds in which each universe crept on past
    /// its room
    creeps: BTreeMap<String, usize>,
}

impl Rooms {
    /// Starts the rounds under widened invariant bounds: a value listed from a widened
    /// integer's range reaches past the ones before by as much as the bound widened, which is
    /// no creep from the universe's own members, so creeping and rounds count afresh
    fn widened_bounds(&mut self) {
        self.phase.clear();
        self.rounds.clear();
        self.creeps.clear();
    }

    /// Widens `extra` by the round's `stage::WIDEN` requests and takes its `stage::PAST_ROOM`
    /// ones, holding each universe that keeps creeping on past its room, or widened past it
    /// too many rounds, to the room in `args` and dropping its values past the room from
    /// `extra`: whether a universe grew or was newly held, so the round must run again
    fn settle(&mut self, args: &mut Args, extra: &mut BTreeMap<String, BTreeSet<CV>>) -> bool {
        // a value another universe widened to hold in an earlier round is a copy of one a
        // variable may hold, as `dst' = src` stores a round after `src` widens, rather than
        // one listed from a runtime integer's range; a value only another variable's Init
        // gives, or one two universes reach in the same round, is listed
        let copied = |t: &str, x: &CV| extra.iter().any(|(w, xs)| w != t && xs.contains(x));
        let mut wider: BTreeMap<String, (Vec<CV>, i64)> = BTreeMap::new();
        for (t, x, slack) in stage::PAST_ROOM.with(|p| p.take()) {
            if !copied(&t, &x) {
                wider.entry(t).or_insert((Vec::new(), slack)).0.push(x);
            }
        }
        let mut grew = false;
        for (t, x) in stage::WIDEN.with(|w| w.take()) {
            grew |= extra.entry(t).or_default().insert(x);
        }
        for (t, (xs, slack)) in wider {
            let before = self.phase.get(&t).and_then(|p| int_extent(p.iter()));
            let creeps = match (before, int_extent(xs.iter())) {
                (Some((pl, ph)), Some((nl, nh))) => {
                    (ph < nh && nh - ph <= slack) || (nl < pl && pl - nl <= slack)
                }
                _ => false,
            };
            self.phase
                .entry(t.clone())
                .or_default()
                .extend(xs.iter().cloned());
            self.past.entry(t.clone()).or_default().extend(xs);
            let crept = self.creeps.entry(t.clone()).or_insert(0);
            *crept += usize::from(creeps);
            let n = self.rounds.entry(t.clone()).or_insert(0);
            *n += 1;
            if (*crept >= stage::CREEP_ROUNDS || *n > stage::PAST_ROOM_ROUNDS)
                && args.held_rooms.insert(t.clone())
            {
                if let (Some(e), Some(p)) = (extra.get_mut(&t), self.past.get(&t)) {
                    e.retain(|x| !p.contains(x));
                }
                grew = true;
            }
        }
        grew
    }
}

/// Generates the model, regenerating while inferred universes or invariant bounds widen
fn generate_rounds(args: &Args) -> Result<(Model, Report)> {
    // inferred universes grow until no successor stores a value outside them
    let mut extra: BTreeMap<String, BTreeSet<CV>> = BTreeMap::new();
    let mut round = 0;
    let none = BTreeMap::new();
    let mut promoted = BTreeSet::new();
    let mut args = args.clone();
    let mut rooms = Rooms::default();
    let out = loop {
        stage::WIDEN.with(|w| w.borrow_mut().clear());
        stage::REACH.with(|r| r.borrow_mut().clear());
        stage::PAST_ROOM.with(|p| p.borrow_mut().clear());
        let res = compile(&args, &extra, &none, &mut promoted);
        let grew = rooms.settle(&mut args, &mut extra);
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
            rooms.widened_bounds();
            let wide = loop {
                stage::WIDEN.with(|w| w.borrow_mut().clear());
                stage::PAST_ROOM.with(|p| p.borrow_mut().clear());
                let out = compile(&args, &wide_extra, &reach, &mut BTreeSet::new());
                // a successor past a widened bound can store into a universe past its room too
                let grew = rooms.settle(&mut args, &mut wide_extra);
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
        tables,
        ..
    } = front(args)?;
    let mut g = new_gen(
        &modules,
        &mut uses,
        &cfg,
        CfgValues {
            scoped: &scoped_values,
            tables,
        },
        cdot,
        order.clone(),
        const_eval::Builtins::new(builtins_config(args, &cfg, &scoped_values)?, order),
    );
    replay_startup(&mut g, &modules)?;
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
    // each state as Trace holds it, made once for every step that reads it
    let records: std::rc::Rc<[CV]> = states.iter().map(|s| CV::rec(s.clone())).collect();
    let mut steps = Vec::new();
    for st in req["steps"]
        .as_array()
        .ok_or(eyre!("no steps in {}", input.display()))?
    {
        let ix = |k: usize| -> Result<usize> {
            st.get(k)
                .and_then(serde_json::Value::as_u64)
                .map(|i| i as usize)
                .ok_or(eyre!("a step is not [state, next state, first state]"))
        };
        let (cur, next) = (ix(0)?, ix(1)?);
        // TLCExt's Trace is the behavior up to this state, from the first state of its trace
        let first = ix(2).unwrap_or(cur);
        if first > cur || cur >= records.len() {
            bail!("a step's trace starts after its state");
        }
        g.builtins.set_trace(Some(const_eval::Behavior {
            states: records.clone(),
            span: first..cur + 1,
        }));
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

/// Which file a path names, to tell whether two paths name one file before either is written
#[derive(Debug)]
struct FileId {
    /// The file's canonical path when it exists, else its directory's joined with its name,
    /// so `sub/../m.json` and `m.json` compare equal
    path: PathBuf,
    /// The existing file's device and inode, which two hard links to it share though their
    /// paths differ; None for a path with no file yet, which no other path can link to, and
    /// on a platform without inodes
    node: Option<(u64, u64)>,
}

impl PartialEq for FileId {
    fn eq(&self, other: &Self) -> bool {
        match (self.node, other.node) {
            (Some(a), Some(b)) => a == b,
            _ => self.path == other.path,
        }
    }
}

/// Where `p` leads ([`FileId`])
fn file_identity(p: &Path) -> FileId {
    #[cfg(unix)]
    let node = {
        use std::os::unix::fs::MetadataExt;
        std::fs::metadata(p).ok().map(|m| (m.dev(), m.ino()))
    };
    #[cfg(not(unix))]
    let node = None;
    if let Ok(path) = p.canonicalize() {
        return FileId { path, node };
    }
    // follow a dangling symlink so a link pointing at a searched module path (e.g. Naturals.tla)
    // compares equal to that target path
    let resolved;
    let target = match std::fs::read_link(p) {
        Ok(link) => {
            resolved = if link.is_absolute() {
                link
            } else {
                p.parent().map_or(link.clone(), |d| d.join(link))
            };
            resolved.as_path()
        }
        Err(_) => p,
    };
    let dir = match target.parent() {
        Some(d) if !d.as_os_str().is_empty() => d,
        _ => Path::new("."),
    };
    let path = match (dir.canonicalize(), target.file_name()) {
        (Ok(d), Some(name)) => d.join(name),
        _ => std::path::absolute(target).unwrap_or_else(|_| target.to_path_buf()),
    };
    FileId { path, node }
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
pub(crate) const GEN_STACK: usize = 1 << 30;

/// Every file the command line names to read, each `(flag, path)`: SPEC, CFG, the
/// `--io-replay` record and an evaluation's request
fn inputs(args: &Args) -> Vec<(&'static str, &Path)> {
    let read = [
        ("--io-replay", &args.io_replay),
        ("--explain-error", &args.explain_error),
        ("--eval-postcondition", &args.eval_postcondition),
        ("--eval-alias", &args.eval_alias),
    ];
    let mut inputs: Vec<(&str, &Path)> = vec![("SPEC", &args.spec), ("CFG", &args.cfg)];
    inputs.extend(
        read.into_iter()
            .filter_map(|(flag, p)| Some((flag, p.as_deref()?))),
    );
    inputs
}

/// All resolved on-disk imported modules for `args.spec` when at least one checked path
/// already exists on disk (a nonexistent output path cannot alias an existing module file)
fn existing_module_inputs(args: &Args, paths: &[&Path]) -> Vec<PathBuf> {
    if !paths.iter().any(|p| std::fs::symlink_metadata(p).is_ok()) {
        return Vec::new();
    }
    warpspec_syntax::resolved_paths(&args.spec, &spec_library(args))
}

/// Refuses a run, a generation or an evaluation after the check, whose outputs would
/// overwrite one of its [`inputs`], any resolved imported module, or each other
fn refuse_shared_outputs(args: &Args) -> Result<()> {
    with_outputs(args, |outputs| {
        let paths: Vec<&Path> = outputs.iter().map(|(_, p)| *p).collect();
        let modules = existing_module_inputs(args, &paths);
        let mut all_inputs = inputs(args);
        all_inputs.extend(modules.iter().map(|p| ("imported module", p.as_path())));
        distinct_outputs(&all_inputs, outputs)
    })
}

/// All module search-path locations for `args.spec` that `--meta-out` could either overwrite
/// or shadow by creating a new `.tla` file before the loader runs
fn meta_module_inputs(args: &Args, meta: &Path) -> Vec<PathBuf> {
    let exists = std::fs::symlink_metadata(meta).is_ok();
    let is_tla = meta
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("tla"));
    if !exists && !is_tla {
        return Vec::new();
    }
    warpspec_syntax::searched_paths(&args.spec, &spec_library(args))
}

/// Refuses a `--meta-out` that is the same file as an input, an imported module (or a search
/// path where creating it would shadow an imported module), or another output: the record is
/// opened first, so warpspec reads it even from a run that crashes, and opening it replaces
/// or creates the file before the loader runs
fn refuse_shared_meta(args: &Args, meta: &Path) -> Result<()> {
    let modules = meta_module_inputs(args, meta);
    with_outputs(args, |outputs| {
        let mut others = inputs(args);
        others.extend(modules.iter().map(|p| ("imported module", p.as_path())));
        others.extend_from_slice(outputs);
        distinct_outputs(&others, &[("--meta-out", meta)])
    })
}

/// `f` of every output the command line names, each `(flag, path)`
fn with_outputs<R>(args: &Args, f: impl FnOnce(&[(&str, &Path)]) -> R) -> R {
    let lowerings = lowerings(args);
    // a lowering writes its metadata beside its code
    let metas: Vec<PathBuf> = lowerings
        .iter()
        .map(|(_, p)| p.with_extension("json"))
        .collect();
    let mut outputs: Vec<(&str, &Path)> = vec![("OUT", args.out.as_path())];
    for ((target, code), meta) in lowerings.iter().zip(&metas) {
        let (flag, of_meta) = match target {
            Target::Gpu(Dialect::Msl) => ("--emit-msl", "--emit-msl's metadata"),
            Target::Gpu(Dialect::Cuda) => ("--emit-cuda", "--emit-cuda's metadata"),
            Target::Cpu => ("--emit-lir", "--emit-lir's metadata"),
        };
        outputs.extend([(flag, code.as_path()), (of_meta, meta.as_path())]);
    }
    outputs.extend(
        args.gpu_eligibility
            .as_deref()
            .map(|p| ("--gpu-eligibility", p)),
    );
    outputs.extend(args.io_record.as_deref().map(|p| ("--io-record", p)));
    f(&outputs)
}

fn main() -> Result<()> {
    color_eyre::install()?;
    let args = Args::parse();
    // first, so warpspec reads the contract even from a run that crashes
    if let Some(p) = &args.meta_out {
        refuse_shared_meta(&args, p)?;
        meta::start(p)?;
    }
    let out = dispatch(args);
    let failure = out
        .as_ref()
        .err()
        .map(|e| match e.downcast_ref::<Rejected>() {
            Some(r) => r.failure(),
            None => GenFailure::Other(cv::unmarked(&format!("{e:#}"))),
        });
    meta::finish(failure)?;
    if let Err(e) = &out
        && let Some(rejected) = e.downcast_ref::<Rejected>()
    {
        // printed as returning the error prints it, with TLC's exit code
        eprintln!("Error: {e:?}");
        std::process::exit(rejected.exit_code());
    }
    out
}

/// Checks the command line's outputs, then generates on a thread with `GEN_STACK` of stack
fn dispatch(mut args: Args) -> Result<()> {
    // TLC's integers are 32-bit, so an open side gets as many bits, clamped to TLC's range
    if args.tlc_ints {
        args.int_bits = Some(32);
    }
    // the same check for a generation and each evaluation after the check, so none of them
    // writes over what it reads, its --io-replay record or imported modules included
    refuse_shared_outputs(&args)?;
    if let Some(input) = &args.explain_error {
        return explain::explain_error(&args, input);
    }
    if let Some(input) = &args.eval_postcondition {
        let args = args.clone();
        let input = input.clone();
        // staging recurses deeply, as when generating
        let worker = std::thread::Builder::new()
            .name("tla-gpu-gen".into())
            .stack_size(GEN_STACK)
            .spawn(move || postcondition::evaluate(&args, &input))?;
        return match worker.join() {
            Ok(r) => r,
            Err(panic) => std::panic::resume_unwind(panic),
        };
    }
    if let Some(input) = &args.eval_alias {
        return eval_alias(&args, input);
    }
    let lowerings = lowerings(&args);
    // the file lists one backend's blockers, so it cannot say which of two lowerings refused
    if args.gpu_eligibility.is_some() && lowerings.len() > 1 {
        bail!(
            "--gpu-eligibility lists one backend's blockers; pass one of --emit-msl, --emit-cuda and --emit-lir"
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

/// Parses `--emit-lir`'s path, which must end in .lir: the JIT finds the IR by swapping the
/// description's .json for .lir, so IR written under another extension would never be read
fn lir_path(s: &str) -> std::result::Result<PathBuf, String> {
    let p = PathBuf::from(s);
    match p.extension() {
        Some(e) if e == "lir" => Ok(p),
        _ => Err(format!(
            "{s} does not end in .lir, where the JIT looks for the IR beside its .json description"
        )),
    }
}

/// What a lowering is for: a GPU backend's dialect, or the CPU runner's JIT
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Target {
    Gpu(Dialect),
    Cpu,
}

impl Target {
    /// The backend that runs the lowering, as notes name it
    fn backend(self) -> &'static str {
        match self {
            Target::Gpu(d) => d.backend(),
            Target::Cpu => "zero-rustc CPU",
        }
    }
}

/// Each lowering asked for, with the path its code or IR goes to
fn lowerings(args: &Args) -> Vec<(Target, &PathBuf)> {
    [
        (Target::Gpu(Dialect::Msl), &args.emit_msl),
        (Target::Gpu(Dialect::Cuda), &args.emit_cuda),
        (Target::Cpu, &args.emit_lir),
    ]
    .into_iter()
    .filter_map(|(d, p)| p.as_ref().map(|p| (d, p)))
    .collect()
}

fn run(args: &Args) -> Result<()> {
    let lowerings = lowerings(args);
    let (model, report, src) = generate_nullable(args).map_err(|e| {
        // TLC printed and wrote what the constants did before the ASSUME that failed
        let io = const_eval::failed_io();
        if let Some(io) = &io {
            if !args.no_effects {
                for line in &io.printed {
                    meta::print(line);
                }
            }
            if let Err(w) = perform_effects(args, io) {
                meta::note(format!("{w}"));
            }
        }
        report_effects(io.as_ref());
        // a refusal of an operator TLC evaluates for each state says where the spec calls it
        let msg = format!("{e}");
        if let Some(at) =
            const_eval::refused_call(&msg).and_then(|op| locate::call_site(&args.spec, &op))
        {
            return eyre!("{msg} (at {at})");
        }
        // recursion the generator cannot stage says where the operator is defined
        match const_eval::refused_recursion(&msg)
            .and_then(|op| locate::Source::read(&args.spec)?.definition(&op))
        {
            Some(at) => eyre!("{msg} (defined at {at})"),
            None => e,
        }
    })?;
    // before the writes and the size check, either of which may fail the run
    report_effects(Some(&report.io));
    // TLC prints and writes these before its search, once, so only the final round of
    // `generate` does
    perform_effects(args, &report.io)?;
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
    let mut refused: Vec<(Target, Vec<Blocker>)> = Vec::new();
    let described = (!lowerings.is_empty()).then(|| layout::describe(&model));
    let held = gpu::interned(&model, spec_src.as_ref());
    for (target, path) in &lowerings {
        // a caller that loads the paths must not find an earlier model's code there
        let stale = || -> Result<()> {
            for p in [path.to_path_buf(), path.with_extension("json")] {
                remove_stale(&p)?;
            }
            Ok(())
        };
        // a GPU kernel has no arena to read handles from, so nothing lowers there; the CPU
        // lowering refuses through `layout::describe`
        if !held.is_empty() && matches!(target, Target::Gpu(_)) {
            stale()?;
            refused.push((*target, held.clone()));
            continue;
        }
        // TLC's runtime operators run on the CPU only, the JIT among the lowered backends
        if let (Some(r), Target::Gpu(dialect)) = (&model.rt, target) {
            stale()?;
            refused.push((*target, rt::blockers(&r.ops, &args.spec, dialect.backend())));
            continue;
        }
        let described = described.as_ref().expect("described for every lowering");
        // only the Rust model stops at `INIT_ERROR` and refuses the modes a VIEW breaks
        if let Some(b) = gpu::view(&model, spec_src.as_ref(), *target) {
            stale()?;
            refused.push((*target, vec![b]));
            continue;
        }
        if let (Target::Gpu(_), Some(b)) = (target, gpu::init_raises(&model)) {
            stale()?;
            refused.push((*target, vec![b]));
            continue;
        }
        if let (Target::Gpu(_), Some(b)) = (target, gpu::init_seeds(&model)) {
            stale()?;
            refused.push((*target, vec![b]));
            continue;
        }
        if let (Target::Gpu(_), Some(b)) = (target, gpu::asserts(&model)) {
            stale()?;
            refused.push((*target, vec![b]));
            continue;
        }
        if let (Target::Gpu(_), Some(b)) = (target, gpu::raises_generated(&model)) {
            stale()?;
            refused.push((*target, vec![b]));
            continue;
        }
        let blockers = match target {
            Target::Gpu(dialect) => lower_gpu(
                &src,
                &name,
                *dialect,
                path,
                described,
                &model,
                spec_src.as_ref(),
            )?,
            Target::Cpu => lower_cpu(&src, &name, path, described, &model, spec_src.as_ref())?,
        };
        refused.push((*target, blockers));
    }
    match &args.gpu_eligibility {
        Some(path) => {
            let mut blockers: Vec<Blocker> = refused.into_iter().flat_map(|(_, bs)| bs).collect();
            // with no lowering the backend is cuda-oxide, which has no liveness pass and, as
            // built, checks no pruned state
            if lowerings.is_empty() {
                blockers = held.clone();
                blockers.extend(gpu::liveness(
                    &model,
                    spec_src.as_ref(),
                    gpu::NoPass::Gpu(&LiveOff::Backend, "CUDA"),
                ));
                blockers.extend(gpu::oxide_pruned_checks(&model, spec_src.as_ref()));
                blockers.extend(gpu::asserts(&model));
                blockers.extend(gpu::raises_generated(&model));
                blockers.extend(gpu::init_raises(&model));
                blockers.extend(gpu::init_seeds(&model));
                if let Some(r) = &model.rt {
                    blockers.extend(rt::blockers(&r.ops, &args.spec, "CUDA"));
                }
            }
            std::fs::write(
                path,
                serde_json::to_string(&serde_json::json!({ "blockers": blockers }))?,
            )?
        }
        None => {
            for (target, bs) in &refused {
                for b in bs {
                    meta::note(format!(
                        "the {} backend cannot check this model: {b}; {}",
                        target.backend(),
                        b.hint
                    ));
                }
            }
        }
    }
    // each overflow site a slot's `build` may leave in t[0], which a run that stops on an
    // overflow reports and `warpspec check` reads to widen the encoding
    meta::sites(
        model
            .sites
            .iter()
            .enumerate()
            .map(|(i, site)| MetaSite {
                id: i as u64 + 1,
                kind: site.why.kind(),
                at: site.at.clone(),
                detail: site.detail.clone(),
            })
            .collect(),
    );
    meta::summary(
        &args.out,
        Summary {
            words: model.layout.words as u64,
            slots: model.slots.len() as u64,
            initial_states: model.init.len() as u64,
            deadlock: model.check_deadlock,
            liveness_checks: model.live.checks.len() as u64,
        },
    );
    for n in &report.notes {
        meta::note(n.clone());
    }
    if let Some(u) = &model.live.under_symmetry {
        meta::symmetry_liveness(u);
    }
    if !args.no_effects {
        for line in &report.io.printed {
            meta::print(line);
        }
    }
    meta::actions(&report.actions);
    if model.init_cut != InitCut::default() {
        meta::init_cut(model.init_cut);
    }
    Ok(())
}

/// Writes the GPU lowering of the generated Rust `src` to `dialect` at `path`, its metadata
/// and the state layout `described` beside it as .json, and gives its blockers: what the
/// lowering refused or, when it lowered the model, the PROPERTIES whose liveness pass that
/// backend cannot run
fn lower_gpu(
    src: &str,
    name: &str,
    dialect: Dialect,
    path: &Path,
    described: &std::result::Result<warpspec_trace::Layout, String>,
    model: &Model,
    spec_src: Option<&locate::Source>,
) -> Result<Vec<Blocker>> {
    // a model the lowering refuses still checks on the CPU, and the blockers say why
    match warpspec_lir::lower_model(src, name, dialect) {
        Ok(low) => {
            std::fs::write(path, &low.code)?;
            let mut meta = serde_json::to_value(&low.meta)?;
            // the state layout rides along, so a GPU backend decodes a counterexample without
            // compiling the Rust model's decoders; one the decoder cannot describe costs only
            // the GPU trace, never the GPU search
            match described
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|l| serde_json::to_value(l).map_err(|e| e.to_string()))
            {
                Ok(l) => meta["layout"] = l,
                Err(e) => meta["layout_error"] = e.into(),
            }
            std::fs::write(path.with_extension("json"), serde_json::to_string(&meta)?)?;
            Ok(low.live_off.as_ref().map_or_else(Vec::new, |off| {
                gpu::liveness(model, spec_src, gpu::NoPass::Gpu(off, dialect.backend()))
            }))
        }
        Err(b) => {
            // a caller that loads the paths must not find an earlier model's code there
            for p in [path.to_path_buf(), path.with_extension("json")] {
                remove_stale(&p)?;
            }
            Ok(gpu::lowering(dialect.backend(), b, model, spec_src))
        }
    }
}

/// Writes the CPU lowering of the generated Rust `src` at `path`: its IR there, which only
/// saves the JIT a lowering (with its liveness atoms and its checks of pruned states), and its metadata and the state layout `described` beside it as
/// .json, which the JIT reads for everything but the code; gives its blockers, which send the
/// model to the rustc runner
fn lower_cpu(
    src: &str,
    name: &str,
    path: &Path,
    described: &std::result::Result<warpspec_trace::Layout, String>,
    model: &Model,
    spec_src: Option<&locate::Source>,
) -> Result<Vec<Blocker>> {
    let meta_path = path.with_extension("json");
    // the drivers decode counterexample states by the layout, so the CPU needs one
    let lowered = described
        .as_ref()
        .map_err(|e| {
            Blocker::new(
                Kind::UnsupportedConstruct,
                format!("the state layout cannot be described for the CPU runner's decoder: {e}"),
                "none in the spec: report it with the spec",
            )
        })
        .and_then(|layout| {
            let low = warpspec_lir::lower_cpu(src, name)?;
            if layout.words() != low.meta.words {
                return Err(Blocker::new(
                    Kind::UnsupportedConstruct,
                    format!(
                        "a {}-word state layout for {}-word states",
                        layout.words(),
                        low.meta.words
                    ),
                    "none in the spec: report it with the spec",
                ));
            }
            Ok((low, layout))
        });
    match lowered {
        Ok((low, layout)) => {
            // the JIT runs a model that checks pruned states with those checks, which the
            // lowering above leaves out; a module the file cannot hold, or a lowering with the
            // checks that fails, leaves none, and the JIT lowers the Rust model itself
            let checking;
            let module = if low.module.meta.pruned_checks {
                checking = warpspec_lir::rust::lower_checking_pruned(src).ok();
                checking.as_ref()
            } else {
                Some(&low.module)
            };
            // optimized here once, so the JIT compiles it without optimizing on each check
            let module = module.map(warpspec_lir::opt::optimize_lowered);
            match module.and_then(|m| warpspec_lir::wire::to_string(&m, src)) {
                Some(text) => std::fs::write(path, text)?,
                None => remove_stale(path)?,
            }
            let mut meta = serde_json::to_value(&low.meta)?;
            meta["layout"] = serde_json::to_value(layout)?;
            std::fs::write(&meta_path, serde_json::to_string(&meta)?)?;
            Ok(Vec::new())
        }
        Err(b) => {
            // a caller that loads the paths must not find an earlier model's lowering there
            for p in [path, meta_path.as_path()] {
                remove_stale(p)?;
            }
            // liveness atoms the lowering cannot translate keep the model off the JIT, said
            // once per PROPERTY; any other refusal stands alone, since the liveness
            // PROPERTIES would not lift it
            Ok(if b.kind == Kind::Liveness {
                gpu::liveness(model, spec_src, gpu::NoPass::Cpu(&b.reason))
            } else {
                gpu::lowering(Target::Cpu.backend(), b, model, spec_src)
            })
        }
    }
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
        let is_len = |a: &Ast| matches!(a, Ast::Apply(n, xs) if n == "Len" && matches!(xs.as_slice(), [Ast::Ident(y)] if y == x));
        let Some((l2, h2)) = int_bound(g, env, body, is_len) else {
            continue;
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

/// Types the value at each key of `v`, whose type `t` Init's functions on one domain gave, by
/// invariant conjuncts `v[k] \in S`, such as the ones `\A x \in D : v[x] \in S` unrolls to:
/// that value is in S in every explored state, as `v \in [D -> S]` would claim, while the
/// domain stays the one Init gave, so a step that changes it still stops the run as an
/// overflow. Whether any key was typed
fn typed_by_key<'a>(g: &Gen<'a>, inv_conj: &[(&'a Ast, Env<'a>)], v: &str, t: &mut Ty) -> bool {
    let Ty::Fun(kv) = t else { return false };
    let mut typed = false;
    for (a, env) in inv_conj {
        let Ast::Bin(op @ ("\\in" | "\\subseteq"), l, r) = a else {
            continue;
        };
        let Ast::App(f, args) = &**l else { continue };
        let ([k], Ast::Ident(n)) = (args.as_slice(), &**f) else {
            continue;
        };
        if n != v || stage::lookup(env, v).is_some() {
            continue;
        }
        let mut cx = Cx::default();
        let (Ok(V::C(k)), Ok(V::C(s))) = (g.ev(&mut cx, env, k), g.ev(&mut cx, env, r)) else {
            continue;
        };
        let s = match *op {
            "\\subseteq" => CV::Sym(Box::new(cv::Sym::Subset(s))),
            _ => s,
        };
        // a set with no encoding of its own leaves the value to Init and Next, as for `v \in S`
        let (Some((_, kt)), Ok(mut st)) = (kv.iter_mut().find(|(d, _)| *d == k), Ty::of_set(&s))
        else {
            continue;
        };
        st.claimed(&format!("{v}[{k}]"));
        *kt = st;
        typed = true;
    }
    typed
}

/// The bounds comparison `a` gives the term `is_t` picks out, `t op k` or `k op t` with `k` a
/// constant integer: a lower bound, an upper bound, or both
fn int_bound<'a>(
    g: &Gen<'a>,
    env: &Env<'a>,
    a: &'a Ast,
    is_t: impl Fn(&Ast) -> bool,
) -> Option<(Option<i64>, Option<i64>)> {
    let Ast::Bin(op, l, r) = a else { return None };
    let (op, k) = match (is_t(l), is_t(r)) {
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
        _ => return None,
    };
    let Ok(V::C(CV::Int(k))) = g.ev(&mut Cx::default(), env, k) else {
        return None;
    };
    Some(match op {
        "<" => (None, Some(k - 1)),
        "<=" | "=<" | "\\leq" => (None, Some(k)),
        ">" => (Some(k + 1), None),
        ">=" | "\\geq" => (Some(k), None),
        "=" => (Some(k), Some(k)),
        _ => return None,
    })
}

/// The type of `v \in SUBSET [f1 : S1, ...]` with some `Si` Int or Nat, when invariant
/// conjuncts `\A x \in v : lo <= x.fi /\ x.fi <= hi` bound each such field: a bitset over the
/// records whose fields lie in those bounds. A member outside them cannot be encoded and stops
/// the run, as for any bound an invariant gives
fn bounded_rec_subset<'a>(
    g: &Gen<'a>,
    inv_conj: &[(&'a Ast, Env<'a>)],
    v: &str,
    s: &CV,
) -> std::result::Result<Option<Ty>, String> {
    let CV::Sym(sub) = s else { return Ok(None) };
    let cv::Sym::Subset(CV::Sym(rs)) = &**sub else {
        return Ok(None);
    };
    let cv::Sym::RecSet(fields) = &**rs else {
        return Ok(None);
    };
    // each unbounded integer field with the bounds found for it so far
    let mut bounds: BTreeMap<&str, (Option<i64>, Option<i64>)> = BTreeMap::new();
    for (f, set) in fields {
        match set {
            CV::Sym(x) if matches!(**x, cv::Sym::Int) => {
                bounds.insert(f, (None, None));
            }
            CV::Sym(x) if matches!(**x, cv::Sym::Nat) => {
                bounds.insert(f, (Some(0), None));
            }
            _ => {}
        }
    }
    if bounds.is_empty() {
        return Ok(None);
    }
    for (a, env) in inv_conj {
        let Ast::Quant(true, qb, body) = a else {
            continue;
        };
        let [b] = qb.as_slice() else { continue };
        let ([x], false, Ast::Ident(set)) = (b.names.as_slice(), b.tuple, &b.set) else {
            continue;
        };
        if set != v || stage::lookup(env, v).is_some() {
            continue;
        }
        let atoms: Vec<&Ast> = match &**body {
            Ast::And(xs) => xs.iter().collect(),
            e => vec![e],
        };
        for atom in atoms {
            for (f, (lo, hi)) in bounds.iter_mut() {
                let is_field = |a: &Ast| matches!(a, Ast::Field(r, n) if n == f && matches!(&**r, Ast::Ident(y) if y == x));
                let Some((l2, h2)) = int_bound(g, env, atom, is_field) else {
                    continue;
                };
                *lo = match (*lo, l2) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    (a, b) => a.or(b),
                };
                *hi = match (*hi, h2) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                };
            }
        }
    }
    let mut listed = Vec::new();
    for (f, set) in fields {
        listed.push((
            f.clone(),
            match bounds.get(f.as_str()) {
                None => set.clone(),
                Some((Some(lo), Some(hi))) => {
                    if hi - lo >= ty::MAX_SET_BITS as i64 {
                        return Err(format!(
                            "{v}: its members' field {f} spans {lo}..{hi}, past the {} values a bitset can hold",
                            ty::MAX_SET_BITS
                        ));
                    }
                    CV::set((*lo..=*hi).map(CV::Int).collect())
                }
                Some(_) => return Ok(None),
            },
        ));
    }
    let base = CV::Sym(Box::new(cv::Sym::RecSet(listed)));
    Ty::of_set(&CV::Sym(Box::new(cv::Sym::Subset(base)))).map(Some)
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

/// The layout name of the VIEW's value, which no TLA+ variable can take
const VIEW_PATH: &str = "(VIEW)";

/// Refuses the cfg substitutions TLC refuses by their names: one for a name that is neither
/// one of the root module's `constants` nor a definition it sees; a name on both sides of a
/// `<-`, in any order, which a chain or a cycle needs; a variable as the replacement; and two
/// definitions that take different numbers of arguments
fn check_substitutions(
    g: &Gen,
    subs: &[(String, String)],
    constants: &HashSet<&str>,
    standard_defs: &HashSet<String>,
) -> Result<()> {
    // neither a variable nor a constant only a named instance declares is in the root's scope
    let known =
        |x: &str| constants.contains(x) || g.defs.contains_key(x) || standard_defs.contains(x);
    if let Some((x, _)) = subs.iter().find(|(x, _)| !known(x)) {
        bail!(
            "the cfg substitutes for {x}, which the spec neither declares nor defines, and TLC refuses that (\"the identifier {x} does not appear in the specification\")"
        );
    }
    let replaced: HashSet<&str> = subs.iter().map(|(x, _)| x.as_str()).collect();
    if let Some((_, y)) = subs.iter().find(|(_, y)| replaced.contains(y.as_str())) {
        bail!(
            "the cfg substitutes {y} for a name and a name for {y}, which TLC refuses (\"the identifier {y} appears on the right-hand side of a <- after already appearing on the left-hand side of one\")"
        );
    }
    if let Some((x, y)) = subs.iter().find(|(_, y)| g.vars.contains(y)) {
        bail!("the cfg substitutes the variable {y} for {x}, which TLC refuses as undefined");
    }
    let arity = |n: &str| g.defs.get(n).map(|d| d.params.len());
    if let Some((x, y)) = subs
        .iter()
        .find(|(x, y)| matches!((arity(x), arity(y)), (Some(a), Some(b)) if a != b))
    {
        bail!(
            "the cfg substitutes {y} for {x}, which take different numbers of arguments, and TLC refuses that (\"substitutes for {x} with {y} of different number of arguments\")"
        );
    }
    Ok(())
}

/// Refuses the cfg substitutions TLC refuses by their replacement's value: for a declared
/// CONSTANT, a replacement whose evaluation reads a variable, unless the cfg gives the
/// replacement a value, and a replacement that refers back to the name it replaces, on which
/// TLC overflows its stack. It runs once the startup definitions and the ASSUMEs have
/// evaluated, so what it computes, and the generator memoizes, sees what their file writes
/// and register sets left
fn check_substitutes(g: &Gen, subs: &[(String, String)], constants: &HashSet<&str>) -> Result<()> {
    for (x, y) in subs {
        let Some(d) = g.defs.get(y.as_str()).filter(|d| d.params.is_empty()) else {
            continue;
        };
        // a replacement the cfg gives a value is that value, whatever its body
        if g.consts.contains_key(y.as_str()) {
            continue;
        }
        let before = g.state_reads.get();
        let failed = g.ev(&mut Cx::default(), &None, &d.body).is_err();
        if g.subst_cycle.get() {
            bail!(
                "the cfg substitutes {y} for {x}, and {y} refers back to {x} through the cfg's substitutions, on which TLC overflows its stack"
            );
        }
        // TLC fails only where its evaluation reaches a variable, so `IF TRUE THEN 2 ELSE x`
        // and `ENABLED TRUE` stand, and an evaluation error of another kind is not this one
        if constants.contains(x.as_str()) && failed && g.state_reads.get() > before {
            bail!(
                "the cfg substitutes {y}, which is not a constant, for the constant {x}, which TLC refuses (\"substitutes constant {x} with non-constant {y}\")"
            );
        }
    }
    Ok(())
}

/// Whether `a` is above SANY's constant level, through the definitions it names: it reads a
/// variable, or primes, `UNCHANGED`, `[A]_v`, `\cdot`, `ENABLED` or a temporal operator raise
/// it. TLC evaluates a constant-level definition once at startup and leaves the others be
fn above_constant(g: &Gen, a: &Ast, seen: &mut HashSet<usize>) -> bool {
    match a {
        Ast::Prime(_) | Ast::Unchanged(_) | Ast::BoxAction(..) | Ast::Temporal(..) => return true,
        Ast::Bin(op, ..) if *op == act::CDOT => return true,
        _ => {}
    }
    if warpspec_syntax::lower::children(a)
        .into_iter()
        .any(|c| above_constant(g, c, seen))
    {
        return true;
    }
    let (Ast::Ident(n) | Ast::Apply(n, _)) = a else {
        return false;
    };
    let n = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
    if g.consts.contains_key(n) {
        return false;
    }
    if g.vars.iter().any(|v| v == n) {
        return true;
    }
    match g.defs.get(n) {
        Some(d) if seen.insert(&d.body as *const Ast as usize) => above_constant(g, &d.body, seen),
        _ => false,
    }
}

/// The view of `n` when it fails on every state, which TLC reports only once it fingerprints
/// a state the constraints keep: such a state fails `view_ok`, and the one bit is never read
fn failing_view(n: &str, why: &str, notes: &mut Vec<String>) -> Result<(ViewCode, String)> {
    notes.push(format!(
        "VIEW {n}: evaluating it fails on every state ({why})"
    ));
    let t = Ty::Bool;
    let line = format!("VIEW {n}: {}", describe(&t));
    let mut layout =
        Layout::build(&[(VIEW_PATH.to_string(), t)]).map_err(|m| eyre!("VIEW {n}: {m}"))?;
    let (_, lay) = layout.vars.pop().expect("the view's one layout entry");
    Ok((
        ViewCode {
            name: n.to_string(),
            stmts: Vec::new(),
            ok: "false".into(),
            writes: Vec::new(),
            words: 1,
            one_word: true,
            lay,
        },
        line,
    ))
}

/// The cfg's VIEW `n`, defined as `body`, staged over `s` and packed into words of its own,
/// with its type's line for the generated file's header. The type is the one `Gen::view_ty`
/// derives from the staged value, so every view a state can have is encoded and none widens.
/// `kept` is whether TLC keeps the view a definition rather than its constant value: a
/// numeral or string literal, or a definition the cfg substitutes for `n`, which TLC accepts
/// even when it is constant-level
fn view_code<'a>(
    g: &Gen<'a>,
    n: &str,
    body: &'a Ast,
    kept: bool,
    (int_bits, seq_words): (u32, Option<u32>),
    notes: &mut Vec<String>,
) -> Result<(ViewCode, String)> {
    let mut cx = Cx::on("s");
    let v = match g.ev(&mut cx, &None, body) {
        // TLC evaluates a constant-level view once, at startup, and rejects it when that
        // succeeds; one whose evaluation or normalization fails, such as {<<1>>, <<TRUE>>},
        // stays an expression, failing per state, and `ENABLED` lifts a view above that level
        Ok(V::C(c)) if Gen::unnormalizable(&c) => {
            return failing_view(n, "TLC cannot normalize its value", notes);
        }
        Ok(V::C(_))
            if !kept && cx.checks.is_empty() && !above_constant(g, body, &mut HashSet::new()) =>
        {
            bail!(
                "VIEW {n} is a constant, and TLC rejects such a view (\"The view function {n} cannot be a constant\")"
            );
        }
        Ok(v) if Gen::fingerprint_fails(&v) => {
            return failing_view(n, "TLC cannot fingerprint its value", notes);
        }
        Ok(v) => v,
        Err(m) if m.starts_with(cv::EVAL_ERROR) => {
            return failing_view(n, &cv::unmarked(&m), notes);
        }
        Err(m) => bail!("VIEW {n}: {m}"),
    };
    let mut t = g.view_ty(&v).ok_or(eyre!(
        "VIEW {n}: its value has no packed type to fingerprint"
    ))?;
    // TLC raises the error on just the states holding such a set; `view_ok` does not check it
    if Gen::ty_may_fail(&t) {
        bail!(
            "VIEW {n}: its value can be a set of values TLC cannot order, such as {{TRUE, 1}}, which TLC fails to fingerprint on the states holding one; such a view is not supported"
        );
    }
    t.close(int_bits, seq_words, VIEW_PATH, notes)
        .map_err(|m| eyre!("VIEW {n}: {m}"))?;
    let line = format!("VIEW {n}: {}", describe(&t));
    let mut layout =
        Layout::build(&[(VIEW_PATH.to_string(), t)]).map_err(|m| eyre!("VIEW {n}: {m}"))?;
    let (words, one_word) = (layout.words, layout.words == 1 && layout.used_bits(0) < 64);
    let (_, mut lay) = layout.vars.pop().expect("the view's one layout entry");
    // leaf ids past the state's, so `write_lay` never takes a view leaf for the state leaf a
    // value was read from and skips writing it
    let mut ps = Vec::new();
    for (_, l) in &g.layout.as_ref().expect("the state's layout").vars {
        l.positions(&mut ps);
    }
    lay.shift_ids(ps.iter().map(|p| p.id + 1).max().unwrap_or(0));
    let mut writes = Vec::new();
    g.write_lay(&mut cx, &lay, &v, &mut writes)
        .map_err(|m| eyre!("VIEW {n}: {m}"))?;
    // any check failing is an error TLC raises evaluating the view, or a value its encoding
    // cannot hold; either stops the run
    let ok: Vec<String> = cx.checks.iter().map(|(c, _)| format!("({c})")).collect();
    Ok((
        ViewCode {
            name: n.to_string(),
            stmts: cx.stmts,
            ok: if ok.is_empty() {
                "true".into()
            } else {
                ok.join(" && ")
            },
            writes,
            words,
            one_word,
            lay,
        },
        line,
    ))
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
    use super::{
        Args, InitClass, InitCut, InitFail, InitStop, Report, compile, distinct_outputs, emit,
        generate, gpu, refuse_shared_meta, refuse_shared_outputs, rt,
    };
    use crate::ty::{Edge, Past, Reach, Ty};
    use clap::Parser;
    use std::collections::{BTreeMap, BTreeSet};
    use std::rc::Rc;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use warpspec_lir::Dialect;

    /// --emit-lir takes only a .lir path, where the JIT looks for the IR beside the .json
    #[test]
    fn emit_lir_requires_the_lir_extension() {
        let parse = |p: &str| {
            Args::try_parse_from(["tla-gpu-gen", "S.tla", "S.cfg", "out.rs", "--emit-lir", p])
        };
        let args = parse("cpu.lir").expect("a .lir path parses");
        assert_eq!(args.emit_lir, Some(std::path::PathBuf::from("cpu.lir")));
        for bad in ["cpu.ir", "cpu", "cpu.lir.json"] {
            let Err(err) = parse(bad) else {
                panic!("{bad} parsed")
            };
            let err = err.to_string();
            assert!(err.contains("does not end in .lir"), "{bad}: {err}");
        }
    }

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
        assert!(
            format!("{err:?}").contains(
                "Assumption line 8, col 8 to line 8, col 58 of module ParamAssume is false"
            ),
            "{err:?}"
        );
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

    /// TLC checks each initial state's CONSTRAINT, invariants and PROPERTY conjuncts before it
    /// finds the next, and stops at the first failure: the generator settles that order, so
    /// the model ends Init's states at the first that fails an invariant, keeps none of the
    /// later states' prints, and marks a PROPERTY that fails before it. A model with none of
    /// these writes no constant for them, so its code, and its checkpoints' identity, stay
    /// what they were
    #[test]
    fn init_order_is_settled_in_tlcs_order() {
        let model = |case: &str, body: &str, cfg: &str| {
            let (m, r) = compile_model(case, &[("Main", body)], cfg).expect(case);
            let src = emit::file(&m, &r);
            (m, src)
        };
        let prints = |m: &crate::Model| {
            m.rt.as_ref().map_or(0, |r| {
                r.start
                    .iter()
                    .filter(|x| matches!(x.what, rt::StartKind::Print(_)))
                    .count()
            })
        };
        let cfg = |rest: &str| format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{rest}");
        let base = "EXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in 0..2\nNext == UNCHANGED x\n";
        let cut = |later_states, later_init, constraint_effects| InitCut {
            later_states,
            later_init,
            constraint_effects,
            constraint_error: false,
        };

        // the CONSTRAINT prunes x = 0, which fails B first, so x = 1's failure of A is never
        // reached: the pruned state ends Init's states
        let (m, src) = model(
            "init-pruned-first",
            &format!(
                "{base}Keep == CASE x = 0 -> FALSE [] x = 1 -> TRUE [] OTHER -> Assert(FALSE, \"late\")\nA == x # 1\nB == x # 0"
            ),
            &cfg("CONSTRAINT Keep\nINVARIANTS A B\n"),
        );
        assert!(m.init.is_empty(), "{:?}", m.init);
        assert_eq!(m.init_pruned.len(), 1);
        assert_eq!(
            m.init_pruned[0].0,
            InitFail::Invariant {
                at: 1,
                error: false
            }
        );
        assert_eq!(m.init_error, None);
        assert_eq!(m.init_cut, cut(true, false, false));
        assert!(!src.contains("INIT_CONSTRAINT_ERROR"), "{src}");

        // x = 0 fails Inv, so neither later state prints in the CONSTRAINT
        let (m, _) = model(
            "init-early-print",
            &format!(
                "{base}Keep == PrintT(x) /\\ (IF x = 2 THEN Assert(FALSE, \"late\") ELSE TRUE)\nInv == x # 0"
            ),
            &cfg("CONSTRAINT Keep\nINVARIANT Inv\n"),
        );
        assert_eq!((m.init.len(), prints(&m)), (1, 1));
        // TLC's simulation checks x = 0's invariant before its CONSTRAINT, and never prints
        assert_eq!(m.init_cut, cut(true, false, true));

        // Early fails on x = 0 before Inv fails on x = 1: the search stops on Early, while a
        // simulation, which checks no PROPERTY on Init's states, goes on to x = 1
        let (m, src) = model(
            "init-property-first",
            &format!(
                "{base}Keep == IF x = 2 THEN Assert(FALSE, \"late\") ELSE TRUE\nEarly == x # 0\nInv == x # 1"
            ),
            &cfg("CONSTRAINT Keep\nPROPERTY Early\nINVARIANT Inv\n"),
        );
        assert_eq!((m.init.len(), m.init_cut), (2, cut(true, false, false)));
        assert_eq!(m.init_property_first, Some(InitClass::Kept));
        assert!(
            src.contains("pub const INIT_PROPERTY_FIRST: u32 = 1;"),
            "{src}"
        );

        // nothing fails before the CONSTRAINT's error on x = 2, which TLC reports in its words
        let (m, src) = model(
            "init-constraint-error",
            &format!(
                "{base}Keep == IF x = 2 THEN Assert(FALSE, \"l\u{e9}te\") ELSE TRUE\nInv == TRUE"
            ),
            &cfg("CONSTRAINT Keep\nINVARIANT Inv\n"),
        );
        assert_eq!((m.init.len(), m.init_cut), (2, InitCut::default()));
        assert!(
            matches!(m.init_error, Some(InitStop::Constraint(_))),
            "{:?}",
            m.init_error
        );
        let line = src
            .lines()
            .find(|l| l.starts_with("pub const INIT_CONSTRAINT_ERROR"))
            .expect("the constant");
        assert!(line.contains("Evaluating Init failed"), "{line}");
        assert!(line.is_ascii(), "{line}");

        // TLC's simulation computes all of Init, printing in the branch the search never
        // reaches, before it checks x = 0
        let (m, _) = model(
            "init-later-print",
            "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0 \\/ (PrintT(\"late\") /\\ x = 1)\nNext == UNCHANGED x\nInv == x # 0",
            &cfg("INVARIANT Inv\n"),
        );
        assert_eq!((m.init.len(), prints(&m)), (1, 0));
        assert_eq!(m.init_cut, cut(true, true, false));

        // x = 0 fails Inv before the branch that raises TLC's error: the search stops on Inv,
        // while -continue, -dfid and -simulate meet the error, which the model keeps
        let (m, _) = model(
            "init-fault-order",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0 \\/ x = (1 \\div 0)\nNext == UNCHANGED x\nInv == x # 0",
            &cfg("INVARIANT Inv\n"),
        );
        assert_eq!(m.init.len(), 1);
        assert!(
            matches!(m.init_error, Some(InitStop::Eval(_))),
            "{:?}",
            m.init_error
        );
        assert_eq!(m.init_cut, cut(false, false, false));

        // an unchanged model writes none of the constants
        let (m, src) = model(
            "init-unchanged",
            &format!("{base}Inv == x \\in 0..2"),
            &cfg("INVARIANT Inv\n"),
        );
        assert_eq!(
            (m.init.len(), m.init_cut, m.init_property_first),
            (3, InitCut::default(), None)
        );
        assert!(!src.contains("INIT_CONSTRAINT_ERROR"), "{src}");
        assert!(!src.contains("INIT_PROPERTY_FIRST"), "{src}");

        // a later state that prints after a PROPERTY failed is a print TLC's search never
        // makes but its simulation does, which one model cannot give both
        let Err(err) = compile_model(
            "init-property-then-print",
            &[("Main", &format!("{base}Keep == PrintT(x)\nEarly == x # 0"))],
            &cfg("CONSTRAINT Keep\nPROPERTY Early\n"),
        ) else {
            panic!("a PROPERTY failing before a later state prints is refused");
        };
        assert!(format!("{err:?}").contains("--skip-liveness"), "{err:?}");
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

    /// A local copy of a standard module the generator evaluates natively is refused unless
    /// it is the built-in text, and a local proof module is refused when it holds anything TLC
    /// evaluates or the generator would read as a standard operator; TLC loads the copy
    #[test]
    fn local_standard_and_proof_module_copies_are_refused_unless_skippable() {
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let nat = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x";
        let tlaps = "EXTENDS TLAPS\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x";
        let refused = [
            (
                "Naturals",
                "Nat == {0}\na + b == 0",
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1",
                "Naturals.tla: local copy of standard module Naturals differs from the built-in one",
            ),
            (
                "Naturals",
                "ASSUME FALSE",
                nat,
                "local copy of standard module Naturals differs",
            ),
            (
                "Sequences",
                "Len(s) == 7",
                "EXTENDS Sequences\nVARIABLE x\nInit == x = Len(<<>>)\nNext == UNCHANGED x",
                "local copy of standard module Sequences differs",
            ),
            (
                "TLC",
                "PrintT(v) == FALSE",
                "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x",
                "local copy of standard module TLC differs",
            ),
            (
                "TLAPS",
                "ASSUME FALSE",
                tlaps,
                "TLAPS.tla: local proof module TLAPS contains an ASSUME, which the generator skips",
            ),
            (
                "TLAPS",
                "AXIOM FALSE",
                tlaps,
                "local proof module TLAPS contains an ASSUME",
            ),
            (
                "NaturalsInduction",
                "ASSUME FALSE",
                "EXTENDS NaturalsInduction\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x",
                "local proof module NaturalsInduction contains an ASSUME",
            ),
            (
                "TLAPS",
                "Len(s) == 999",
                tlaps,
                "local proof module TLAPS defines Len, which shadows an operator the generator evaluates itself",
            ),
            (
                "TLAPS",
                "Range(s) == {0}",
                "EXTENDS TLAPS\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == Range(<<1>>) # {0}",
                "local proof module TLAPS defines Range, which shadows an operator the generator evaluates itself",
            ),
            (
                "TLAPS",
                "EXTENDS TLC\nHello == PrintT(\"hi\")",
                tlaps,
                "local proof module TLAPS EXTENDS TLC, and TLC evaluates its definitions at startup",
            ),
            (
                "TLAPS",
                "a + b == 0",
                "EXTENDS TLAPS\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1",
                "local proof module TLAPS defines operator +, which the generator only evaluates as a standard operator",
            ),
            (
                "TLAPS",
                "INSTANCE Helper",
                tlaps,
                "local proof module TLAPS contains an INSTANCE, which the generator skips",
            ),
            (
                "TLAPS",
                "H == INSTANCE Helper",
                tlaps,
                "local proof module TLAPS contains an INSTANCE",
            ),
            (
                "TLAPS",
                "EXTENDS Helper",
                tlaps,
                "local proof module TLAPS EXTENDS Helper, which the generator skips",
            ),
            (
                "TLAPS",
                "---- MODULE Inner ----\nASSUME FALSE\n====",
                tlaps,
                "local proof module TLAPS contains a nested module, which the generator skips",
            ),
            (
                "TLAPS",
                "CONSTANT C",
                tlaps,
                "local proof module TLAPS declares C, which the generator skips",
            ),
            (
                "TLAPS",
                "VARIABLE y",
                tlaps,
                "local proof module TLAPS declares y",
            ),
        ];
        for (module, body, main, message) in refused {
            let err = compile_main(
                "local-copy",
                &[(module, body), ("Helper", "ASSUME FALSE"), ("Main", main)],
                cfg,
            )
            .expect_err(message)
            .to_string();
            assert!(err.contains(message), "{module} {body:?}: {err}");
        }
        // a theorem-only proof module holds nothing TLC evaluates
        compile_main(
            "local-theorems",
            &[
                ("TLAPS", "THEOREM T == TRUE = TRUE\nOBVIOUS\nZenon == TRUE"),
                ("Main", tlaps),
            ],
            cfg,
        )
        .expect("a theorem-only local proof module compiles");
        // the built-in text on disk, as is or with CRLF line endings, is the built-in module;
        // any other change to its whitespace is refused, as it may move a junction's bullets
        let naturals = warpspec_syntax::standard_source("Naturals").unwrap();
        let tlaps_text = warpspec_modules::source("TLAPS").unwrap();
        let copies = [
            ("Naturals", naturals.to_string(), nat, true),
            ("Naturals", naturals.replace('\n', "\r\n"), nat, true),
            ("Naturals", naturals.replacen('\n', " \n", 1), nat, false),
            ("TLAPS", tlaps_text.to_string(), tlaps, true),
        ];
        for (module, text, main, accepted) in copies {
            let res = in_spec_dir("copy", &[("Main", main)], cfg, &[], |args| {
                let dir = args.spec.parent().unwrap();
                std::fs::write(dir.join(format!("{module}.tla")), &text).unwrap();
                compile(
                    args,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    &mut BTreeSet::new(),
                )
            });
            match res {
                Ok(_) => assert!(accepted, "{module} {text:?} compiled"),
                Err(e) => assert!(
                    !accepted
                        && e.to_string()
                            .contains("local copy of standard module Naturals differs"),
                    "{module}: {e}"
                ),
            }
        }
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

    /// TLC fingerprints a state by its VIEW: the view is hashed in `fingerprint` from words of
    /// its own, so the state keeps the words it has without a VIEW, Init keeps the first state
    /// with each view, and an error evaluating the view stops the run where TLC stops
    #[test]
    fn view_fingerprints_the_view_without_state_words() {
        let main = "EXTENDS Naturals, Sequences\nVARIABLES x, tag, hist\nInit == x \\in 0..2 /\\ tag \\in {\"a\", \"b\"} /\\ hist = <<>>\nNext == x < 3 /\\ x' = x + 1 /\\ UNCHANGED tag /\\ hist' = Append(hist, x)\nW == [i \\in 0..2 |-> i * 10]\nPlain == x\nPicky == W[x]\nPair == <<x, {x, 3 - x}, [k |-> tag]>>";
        let cfg = |view: &str| format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{view}");
        let (base, _) = compile_model("view-none", &[("Main", main)], &cfg("")).unwrap();
        assert!(crate::gpu::view(&base, None, crate::Target::Cpu).is_none());
        for v in ["Plain", "Picky", "Pair"] {
            let (m, r) =
                compile_model("view", &[("Main", main)], &cfg(&format!("VIEW {v}\n"))).unwrap();
            assert_eq!(
                m.layout.words, base.layout.words,
                "{v}: the state takes no view words"
            );
            let vc = m.view.as_ref().expect("a VIEW model has view code");
            assert!(!vc.writes.is_empty(), "{v}: the view packs some bits");
            // every lowering leaves the VIEW to the Rust model, naming it
            for t in [
                crate::Target::Gpu(Dialect::Msl),
                crate::Target::Gpu(Dialect::Cuda),
                crate::Target::Cpu,
            ] {
                let b = crate::gpu::view(&m, None, t).expect("a lowering refuses a VIEW model");
                assert_eq!(b.subject.map(|s| s.name), Some(v.to_string()));
            }
            assert!(
                r.notes.iter().any(|n| n.contains("exploration order")),
                "{v}"
            );
            // six initial states, three views
            assert_eq!((base.init.len(), base.init_generated), (6, 6));
            let kept = if v == "Pair" { 6 } else { 3 };
            assert_eq!(
                (
                    m.init.len(),
                    m.init_generated,
                    m.init_error == Some(crate::InitStop::View)
                ),
                (kept, 6, false),
                "{v}"
            );
            let src = emit::file(&m, &r);
            assert!(src.contains("let mut view = [0u64;"), "{v}");
            // W[x] fails at x = 3, which the build checks before the successor is kept
            if v == "Picky" {
                assert!(src.contains("if !view_ok(t)"), "{v}");
                assert!(vc.ok.contains("<= 2"), "{v}: {}", vc.ok);
            }
        }
        // TLC stops on the first initial state whose view fails, after checking those before
        let init_fail = main.replace("x \\in 0..2", "x \\in {1, 2, 3, 0}");
        let (m, _) =
            compile_model("view-init", &[("Main", &init_fail)], &cfg("VIEW Picky\n")).unwrap();
        assert_eq!(m.init_error, Some(crate::InitStop::View));
        // the set is enumerated in value order, so x = 0, 1 and 2 come before x = 3
        assert_eq!(m.init.len(), 3);
        // and in TLC's value order, which takes strings by when TLC interned each, so a VIEW
        // every state shares keeps the first written, whatever its text
        let strings = "VARIABLE x\nInit == x \\in {\"zz_kept\", \"aa_dropped\"}\nNext == UNCHANGED x\nV == 0\nInv == x # \"aa_dropped\"";
        let cfg_strings = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let (all, _) =
            compile_model("view-init-strings", &[("Main", strings)], cfg_strings).unwrap();
        let (m, _) = compile_model(
            "view-init-strings",
            &[("Main", strings)],
            &format!("{cfg_strings}VIEW V\n"),
        )
        .unwrap();
        // x packs as its code in the enum, which lists the strings by their text: "aa_dropped"
        // is 0 and "zz_kept" 1
        assert_eq!(all.init, [[1], [0]], "x = \"zz_kept\" comes first");
        assert_eq!(m.init_generated, 2);
        assert_eq!(m.init, [[1]], "the VIEW keeps x = \"zz_kept\"");
    }

    /// The view TLC evaluates is the cfg's substitute for it, and one that fails, or that TLC
    /// cannot fingerprint, stops the run at the first state the constraints keep
    /// TLC refuses a name on both sides of a `<-`, in any order, a variable as the
    /// replacement, and a replacement above constant level for a declared CONSTANT
    #[test]
    fn substitutions_follow_tlcs_cfg_rules() {
        let main = "EXTENDS Naturals, TLC\nCONSTANT C\nVARIABLE x\nInit == x \\in 0..2\nNext == x < 3 /\\ x' = x + 1\nPass == x\nTwo == 1 + 1\nUses == C >= 0\nA == x\nB == x\nIfTrue == IF TRUE THEN 2 ELSE x\nIfX == IF x = 0 THEN 2 ELSE 3\nEnTrue == ENABLED TRUE\nI == INSTANCE Param WITH D <- 0, Missing <- 0\nD == x + 1\nShown == PrintT(x)\nPrinted == Print(x, 2)\nBack == C\nArg(p) == p";
        // constants only the named instance declares, one of them a root definition too
        let param = "CONSTANT D, Missing\nPD == <<D, Missing>>";
        let run = |rest: &str| {
            let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{rest}");
            compile_model("subst", &[("Main", main), ("Param", param)], &cfg).map(|_| ())
        };
        let both = "appears on the right-hand side of a <- after already appearing";
        let cases = [
            (
                "CONSTANT C = 1\nCONSTANT A <- B\nCONSTANT B <- Pass\nVIEW A\n",
                both,
            ),
            (
                "CONSTANT C = 1\nCONSTANT B <- Pass\nCONSTANT A <- B\nINVARIANT Uses\n",
                both,
            ),
            (
                "CONSTANT C = 1\nCONSTANT A <- B\nCONSTANT B <- A\nVIEW A\n",
                both,
            ),
            ("CONSTANT C = 1\nCONSTANT A <- A\n", both),
            ("CONSTANT C <- x\nINVARIANT Uses\n", "the variable x"),
            ("CONSTANT C <- Pass\nVIEW C\n", "non-constant Pass"),
            ("CONSTANT C <- Pass\nINVARIANT Uses\n", "non-constant Pass"),
            ("CONSTANT C <- IfX\nINVARIANT Uses\n", "non-constant IfX"),
            (
                "CONSTANT C = 1\nCONSTANT Missing <- Pass\nVIEW Missing\n",
                "the identifier Missing does not appear in the specification",
            ),
            (
                "CONSTANT C = 1\nCONSTANT Missing <- Pass\n",
                "the identifier Missing does not appear in the specification",
            ),
            (
                "CONSTANT C = 1\nCONSTANT x <- Two\n",
                "the identifier x does not appear in the specification",
            ),
            // TLC evaluates what Print and PrintT print
            (
                "CONSTANT C <- Shown\nINVARIANT Uses\n",
                "non-constant Shown",
            ),
            (
                "CONSTANT C <- Printed\nINVARIANT Uses\n",
                "non-constant Printed",
            ),
            ("CONSTANT C <- Back\n", "Back refers back to C"),
            (
                "CONSTANT C = 1\nCONSTANT Arg <- Two\n",
                "substitutes for Arg with Two of different number of arguments",
            ),
            (
                "CONSTANT C = 1\nVIEW Arg\nCONSTANT Arg <- Pass\n",
                "substitutes for Arg with Pass of different number of arguments",
            ),
        ];
        for (rest, want) in cases {
            let err = run(rest).expect_err(rest);
            assert!(format!("{err:?}").contains(want), "{rest}: {err:?}");
        }
        // TLC evaluates the replacement, so a branch it never takes and ENABLED stand
        for ok in [
            "CONSTANT C <- Two\nINVARIANT Uses\n",
            "CONSTANT C <- IfTrue\nINVARIANT Uses\n",
            "CONSTANT C <- EnTrue\n",
            // the root's D is a definition, whatever the instance declares
            "CONSTANT C = 1\nCONSTANT D <- Two\n",
            // a replacement with a cfg value is that value
            "CONSTANT C <- Pass\nCONSTANT Pass = 0\nINVARIANT Uses\n",
        ] {
            run(ok).unwrap_or_else(|e| panic!("{ok}: {e:?}"));
        }
    }

    #[test]
    fn view_takes_the_body_its_module_wrote() {
        let main = "EXTENDS Sub\nInit == x \\in 0..2\nNext == x < 3 /\\ x' = x + 1";
        let sub = "EXTENDS Naturals\nVARIABLE x\nViewOp == x\nRep == x \\div 2";
        let kept = |rest: &str| {
            let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW ViewOp\n{rest}");
            let (m, _) = compile_model("scoped", &[("Main", main), ("Sub", sub)], &cfg).unwrap();
            m.init.len()
        };
        // TLC's view stays x past a module-scoped override, and takes Rep through `<-`
        assert_eq!(kept("CONSTANT ViewOp <-[Sub] Rep\n"), 3);
        assert_eq!(kept("CONSTANT ViewOp <- Rep\n"), 2);
        // a cfg value is the view's value, which TLC rejects as a constant
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW ViewOp\nCONSTANT ViewOp <-[Sub] Rep\nCONSTANT ViewOp = 0\n";
        let Err(err) = compile_model("scoped", &[("Main", main), ("Sub", sub)], cfg) else {
            panic!("a VIEW with a cfg value is refused");
        };
        assert!(
            format!("{err:?}").contains("cannot be a constant"),
            "{err:?}"
        );
    }

    #[test]
    fn view_errors_and_substitutions_follow_tlc() {
        let main = "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in 0..2\nNext == x < 3 /\\ x' = x + 1\nZero == 0\nPass == x\nNatPair == <<x, Nat>>\nMixed == {TRUE, x}\nPicky == Assert(x < 2, \"bad view\")\nDivZero == 1 \\div 0\nLow == x < 5\nNone == x > 5\nSometimes == IF x = 0 THEN {TRUE} ELSE {TRUE, 1}\nTups == IF x = 0 THEN {<<1>>} ELSE {<<1>>, <<TRUE>>}\nTupRec == IF x = 0 THEN {<<1>>} ELSE {<<1>>, [a |-> 1]}\nNatOnly == Nat\nSeven == 7\nYes == TRUE\nWord == \"w\"\nSum == 1 + 1\nFn == [i \\in 1..2 |-> i]\nEnTrue == ENABLED TRUE\nMixedConst == {TRUE, 1}\nNestConst == {<<1>>, <<TRUE>>}\nRecConst == {[a |-> 1], [a |-> TRUE]}\nTupFirst == {<<0, 1>>, <<1, TRUE>>}\nRecFirst == {[a |-> 0, b |-> 1], [a |-> 1, b |-> TRUE]}\nTupLen == {<<1>>, <<TRUE, 1>>}\nTupThree == {<<0, TRUE>>, <<1, 1>>, <<1, TRUE>>}\nRecLast == {[a |-> 1, b |-> 0], [a |-> TRUE, b |-> 1]}\nShown == IF PrintT(1 \\div x) THEN x ELSE 0";
        let cfg = |rest: &str| format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{rest}");
        let run = |rest: &str| {
            compile_model("view-err", &[("Main", main)], &cfg(rest))
                .unwrap()
                .0
        };
        // (cfg, initial states kept, init error, the view fails everywhere)
        let cases = [
            ("VIEW Zero\nCONSTANT Zero <- Pass\n", 3, false, false),
            // TLC keeps a numeral or string literal a definition, so every state has one view
            ("VIEW Zero\n", 1, false, false),
            ("VIEW Word\n", 1, false, false),
            ("VIEW Pass\nCONSTANT Pass <- Zero\n", 1, false, false),
            // `n <- m` binds the view to m's definition, which TLC never replaces by its value
            ("VIEW Pass\nCONSTANT Pass <- Sum\n", 1, false, false),
            ("VIEW Pass\nCONSTANT Pass <- Yes\n", 1, false, false),
            ("VIEW Pass\nCONSTANT Pass <- Fn\n", 1, false, false),
            ("VIEW Pass\nCONSTANT Pass <- NatOnly\n", 0, true, true),
            ("VIEW Pass\nCONSTANT Pass <- DivZero\n", 0, true, true),
            // ENABLED lifts it above constant level, so TLC never evaluates it ahead
            ("VIEW EnTrue\n", 1, false, false),
            // TLC fails to normalize it ahead, so it stays a definition and fails per state
            ("VIEW MixedConst\n", 0, true, true),
            ("VIEW NestConst\n", 0, true, true),
            ("VIEW RecConst\n", 0, true, true),
            ("VIEW TupThree\n", 0, true, true),
            ("VIEW RecLast\n", 0, true, true),
            // TLC evaluates what PrintT prints, so x = 0 fails
            ("VIEW Shown\n", 0, true, false),
            ("VIEW NatPair\n", 0, true, true),
            ("VIEW Mixed\n", 0, true, true),
            // the view is TRUE wherever it holds, so x = 0 stands for x = 1, and x = 2 fails
            ("VIEW Picky\n", 1, true, false),
            ("VIEW DivZero\nCONSTRAINT Low\n", 0, true, true),
            // TLC never fingerprints a state when the constraint keeps none
            ("VIEW DivZero\nCONSTRAINT None\n", 0, false, true),
        ];
        for (rest, kept, init_error, fails) in cases {
            let m = run(rest);
            let vc = m.view.as_ref().expect("a VIEW model has view code");
            assert_eq!(
                (
                    m.init.len(),
                    m.init_error == Some(crate::InitStop::View),
                    vc.ok == "false"
                ),
                (kept, init_error, fails),
                "{rest}"
            );
        }
        // TLC fails only on the states whose view holds both TRUE and 1, and compares tuples'
        // contents and functions' domains, which the generator refuses rather than models
        for v in ["Sometimes", "Tups", "TupRec"] {
            let Err(err) =
                compile_model("view-err", &[("Main", main)], &cfg(&format!("VIEW {v}\n")))
            else {
                panic!("{v}: a view that can be a set TLC cannot order is refused");
            };
            assert!(
                format!("{err:?}").contains("TLC cannot order"),
                "{v}: {err:?}"
            );
        }
        // TLC rejects a constant-level view once it evaluates, as a constant, except
        // a numeral or string literal, which it never evaluates ahead, or a substitute for the
        // view; a substitute with a cfg value is that value
        for v in [
            "NatOnly",
            "Yes",
            "Sum",
            "Seven\nCONSTANT Seven = 7",
            "Pass\nCONSTANT Pass <- Seven\nCONSTANT Seven = 7",
            // TLC stops comparing two tuples or records at their first difference
            "TupFirst",
            "RecFirst",
            "TupLen",
        ] {
            let Err(err) =
                compile_model("view-err", &[("Main", main)], &cfg(&format!("VIEW {v}\n")))
            else {
                panic!("{v}: a constant view is refused");
            };
            assert!(
                format!("{err:?}").contains("cannot be a constant"),
                "{v}: {err:?}"
            );
        }
        // a typed model value compares with no integer
        let typed = format!("{main}\nCONSTANT A\nTyped == {{A, x}}");
        let (m, _) = compile_model(
            "view-err",
            &[("Main", &typed)],
            &cfg("VIEW Typed\nCONSTANT A = a_1\n"),
        )
        .unwrap();
        assert_eq!(m.view.as_ref().map(|v| v.ok.as_str()), Some("false"));
        assert_eq!(m.init_error, Some(crate::InitStop::View));
    }

    /// TLC fingerprints the view of each orbit's least state in its own order, which is
    /// refused, as is a VIEW that names no definition; liveness under a VIEW is checked over
    /// the graph of views, as TLC checks it
    #[test]
    fn view_refusals_name_the_reason() {
        let main = "EXTENDS Naturals, TLC\nCONSTANT P\nVARIABLES x, n\nInit == x = 0 /\\ n = 0\nNext == x' = 1 - x /\\ n' = (n + 1) % 3\nView == x\nViewOf(a) == a\nSpec == Init /\\ [][Next]_<<x, n>> /\\ WF_<<x, n>>(Next)\nLive == []<>(x = 1)\nSym == Permutations(P)";
        let (m, report) = compile_model(
            "view-live",
            &[("Main", main)],
            "SPECIFICATION Spec\nCONSTANT P = {p1, p2}\nVIEW View\nPROPERTY Live\n",
        )
        .expect("liveness under the VIEW generates");
        assert!(m.view.is_some() && m.live.on());
        assert!(
            report
                .notes
                .iter()
                .any(|n| n.starts_with("VIEW View with temporal PROPERTIES")),
            "{:?}",
            report.notes
        );
        let cases = [
            (
                "INIT Init\nNEXT Next\nCONSTANT P = {p1, p2}\nVIEW View\nSYMMETRY Sym\n",
                "VIEW View together with SYMMETRY Sym is not supported",
            ),
            (
                "INIT Init\nNEXT Next\nCONSTANT P = {p1, p2}\nVIEW x\n",
                "VIEW x: the view function is not defined",
            ),
            (
                "INIT Init\nNEXT Next\nCONSTANT P = {p1, p2}\nVIEW ViewOf\n",
                "VIEW ViewOf takes arguments",
            ),
        ];
        for (i, (cfg, want)) in cases.into_iter().enumerate() {
            let err = compile_main(&format!("view{i}"), &[("Main", main)], cfg)
                .expect_err("must be refused");
            assert!(format!("{err:?}").contains(want), "{err:?}");
        }
        // --skip-liveness leaves the property unchecked, so safety under the VIEW generates
        let cfg = "SPECIFICATION Spec\nCONSTANT P = {p1, p2}\nVIEW View\nPROPERTY Live\n";
        let dir =
            std::env::temp_dir().join(format!("tla-gpu-gen-view-skip-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("Main.tla"),
            format!("---- MODULE Main ----\n{main}\n====\n"),
        )
        .unwrap();
        std::fs::write(dir.join("Main.cfg"), cfg).unwrap();
        let args = Args::parse_from([
            "tla-gpu-gen",
            dir.join("Main.tla").to_str().unwrap(),
            dir.join("Main.cfg").to_str().unwrap(),
            dir.join("out.rs").to_str().unwrap(),
            "--skip-liveness",
        ]);
        let r = compile(
            &args,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &mut BTreeSet::new(),
        );
        std::fs::remove_dir_all(&dir).unwrap();
        let (m, _) = r.expect("safety only under the VIEW generates");
        assert!(m.view.is_some() && !m.live.on());
    }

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
                "Assumption line 6, col 8 to line 6, col 19 of module Main is false",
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
                "Assumption line 3, col 8 to line 3, col 21 of module Main is false",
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
                "Assumption line 5, col 8 to line 5, col 19 of module Main is false",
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
                "of module Main is false",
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
                "TLCExt!Trace is implemented by TLC in Java",
            ),
            (
                "random",
                &[(
                    "Main",
                    "EXTENDS Naturals, Randomization\nVARIABLE x\nInit == x \\in RandomSubset(1, {1, 2})\nNext == x' = x\nInv == TRUE",
                )],
                behavior,
                "RandomSubset needs a new value each time TLC evaluates it, for each state",
            ),
            (
                "io",
                &[(
                    "Main",
                    "EXTENDS Naturals, IOUtils\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == IOExec(<<\"true\">>).exitValue = 0",
                )],
                behavior,
                "IOExec needs a process TLC runs each time it evaluates the call",
            ),
            // TLC: the second call reuses the first's value, so Inv fails
            (
                "cache",
                &[(
                    "Main",
                    "EXTENDS Naturals, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == TLCCache(1, {}) # TLCCache(2, {})",
                )],
                behavior,
                "TLCExt!TLCCache is implemented by TLC in Java",
            ),
        ];
        for (case, files, cfg, want) in cases {
            let err = compile_main(case, files, cfg)
                .err()
                .unwrap_or_else(|| panic!("{case} must be refused"));
            let err = format!("{err:?}");
            assert!(err.contains(want), "{case}: {err}");
        }

        // a draw in an ASSUME is TLC's own draw, so a false one fails as TLC's does
        let err = compile_main(
            "assume",
            &[(
                "Main",
                "EXTENDS FiniteSets, Randomization\nVARIABLE x\nASSUME Cardinality(RandomSubset(1, {1, 2})) = 0\nInit == x = 0\nNext == x' = x\nInv == TRUE",
            )],
            behavior,
        )
        .expect_err("the draw has one element");
        assert!(
            format!("{err}").ends_with("of module Main is false"),
            "{err}"
        );
    }

    /// What TLC's Java computes for each state is refused naming the operator and where the
    /// spec calls it; a file write for a state stops the run where it is reached instead, so
    /// a model that never reaches it still generates
    #[test]
    fn java_operators_for_each_state_are_refused_or_stop_the_run() {
        let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        // the level and the registers TLC keeps as it explores run in the checker's runtime
        // (`rt.rs`), so a model that reads or writes them for each state generates
        for (case, src) in [
            (
                "level",
                "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == TLCGet(\"level\") < 9",
            ),
            (
                "register",
                "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x /\\ TLCSet(1, x)\nInv == TRUE",
            ),
        ] {
            let (model, _) = compile_model(case, &[("Main", src)], behavior)
                .unwrap_or_else(|e| panic!("{case}: {e:?}"));
            assert!(model.rt.is_some(), "{case} runs the checker's runtime");
        }
        let cases: &[Case] = &[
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
        assert_eq!(
            before.files.get(&out),
            Some(&crate::const_eval::FileWas::Missing)
        );
        assert_eq!(std::fs::read_to_string(&out).unwrap(), "[2,[1,2]]");
        assert_eq!(std::fs::read_to_string(&csv).unwrap().trim_end(), "2#{3}");
        assert!(
            report
                .io
                .effects
                .iter()
                .any(|e| matches!(e, warpspec_trace::gen_meta::Effect::Reads(_)))
        );
        assert!(
            report
                .io
                .effects
                .iter()
                .any(|e| matches!(e, warpspec_trace::gen_meta::Effect::Writes(_)))
        );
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
            assert!(
                format!("{err}").starts_with("ASSUME at line 4, col 8 to line 4, col "),
                "{case}: {err}"
            );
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
        .expect_err("the second ASSUME is false");
        assert_eq!(
            format!("{err}"),
            "Assumption line 5, col 8 to line 5, col 12 of module Main is false"
        );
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
        assert_eq!(
            format!("{err}"),
            "Assumption line 6, col 8 to line 6, col 12 of module Main is false"
        );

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
        assert_eq!(
            format!("{err}"),
            "Assumption line 8, col 8 to line 8, col 12 of module Main is false"
        );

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
        assert_eq!(
            format!("{err}"),
            "Assumption line 9, col 8 to line 9, col 12 of module Main is false"
        );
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

        // the cfg's substitution check evaluates after the startup writes, so the constant it
        // reads, which the generator memoizes, holds what they wrote
        let file = at("substituted.json");
        std::fs::write(&file, "[1]").unwrap();
        compile_main(
            "subafter",
            &[(
                "Main",
                &format!(
                    "EXTENDS Naturals, Json\nCONSTANT C\nVARIABLE x\nUpdate == JsonSerialize({file:?}, <<2>>)\nGet == JsonDeserialize({file:?})\nRep == IF Get = <<1>> THEN 0 ELSE 1\nASSUME Get = <<2>>\nInit == x = 0\nNext == x' = x\nInv == TRUE"
                ),
            )],
            &format!("{behavior}CONSTANT C <- Rep\n"),
        )
        .expect("Get reads what Update wrote");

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

        // a file whose bytes are not text is kept as its bytes, and still takes its write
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
        assert_eq!(
            before.files.get(&bin),
            Some(&crate::const_eval::FileWas::Bytes(vec![0xff, 0xfe]))
        );
        assert_eq!(std::fs::read_to_string(&bin).unwrap(), "[1]");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A second run over the same inputs, such as the CPU lowering of a model a GPU check hands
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
            crate::const_eval::begin_generation();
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
        std::fs::write(&record, before.to_json().unwrap()).unwrap();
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
            // the parameter stands for C's variable, which C's ENABLED primes as C's own
            (
                "paramvar",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals\nVARIABLE x\nP(ctr) == INSTANCE C\nInit == x = 0\nNext == P(x)!Inc\nSpec == Init /\\ [][Next]_x\nLive == P(x)!Fair",
                    ),
                    c,
                ],
                "SPECIFICATION Spec\nPROPERTY Live\n",
                "under ENABLED of a parameterized instance is not supported",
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

    /// TLC's constant Tail and SubSeq: an empty SubSeq range is <<>> whatever its bounds,
    /// while Tail(<<>>) and a nonempty range outside 1..Len(s) fail an ASSUME that reaches
    /// them and leave one whose IF never takes them checked
    #[test]
    fn constant_tail_and_subseq_follow_tlc() {
        let cfg = "INIT Init\nNEXT Next\n";
        let ok = r#"EXTENDS Integers, Sequences
VARIABLE x
ASSUME SubSeq(<<>>, 1, 0) = <<>> /\ SubSeq(<<1, 2>>, 2, 1) = <<>> /\ SubSeq(<<1>>, 0, -1) = <<>>
ASSUME SubSeq(<<1, 2, 3>>, 2, 3) = <<2, 3>> /\ SubSeq(<<1, 2, 3>>, 1, 3) = <<1, 2, 3>>
ASSUME Tail(<<1, 2>>) = <<2>> /\ Tail(<<1>>) = <<>>
ASSUME IF Len(<<>>) = 1 THEN Tail(<<>>) = <<>> ELSE TRUE
ASSUME IF Len(<<>>) = 1 THEN Tail([i \in 2..3 |-> i]) = <<3>> ELSE TRUE
Init == x = 0
Next == x' = x"#;
        compile_main("seqok", &[("Main", ok)], cfg).expect("TLC accepts every ASSUME");
        for (name, bad) in [
            ("tailempty", "Tail(<<>>) = <<>>"),
            ("subseqlow", "SubSeq(<<1, 2>>, 0, 1) = <<1>>"),
            ("subseqhigh", "SubSeq(<<1, 2>>, 1, 3) = <<1, 2>>"),
            ("subseqempty", "SubSeq(<<>>, 1, 1) = <<>>"),
            ("tailnonseq", "Tail([i \\in 2..3 |-> i]) = <<3>>"),
            ("subseqnonseq", "SubSeq([i \\in 2..3 |-> i], 2, 1) = <<>>"),
        ] {
            let main = format!(
                "EXTENDS Integers, Sequences\nVARIABLE x\nASSUME {bad}\nInit == x = 0\nNext == x' = x"
            );
            let err = compile_main(name, &[("Main", &main)], cfg)
                .expect_err("TLC fails evaluating the ASSUME");
            assert!(format!("{err:?}").contains("ASSUME at"), "{name}: {err:?}");
        }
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
            format!("{:?}", wrong.err()).contains("of module Main is false"),
            "different powersets must differ"
        );
    }

    /// TLC checks invariants on the successors CONSTRAINT prunes, so one the generator cannot
    /// stage over a pruned successor's values is refused rather than skipped
    #[test]
    fn unstageable_pruned_checks_are_refused() {
        // TLC: ENABLED Next holds on the pruned x = 2, so the model passes; the bound narrows x
        // to 0..1, so neither the staged values nor a packed state can evaluate it there
        let err = compile_main(
            "prunedenabled",
            &[(
                "Main",
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nBound == x <= 1\nInv == ENABLED Next",
            )],
            "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Inv\n",
        )
        .expect_err("ENABLED on a pruned successor must be refused");
        let msg = format!("{err:?}");
        assert!(
            msg.contains("invariant Inv on a successor CONSTRAINT or ACTION_CONSTRAINT prunes, which TLC checks")
                && msg.contains("ENABLED"),
            "{msg}"
        );
    }

    /// A guard of Next over an Append past a CONSTRAINT cap reads a cut-short value, so one
    /// that the cap alone makes false is refused rather than dropped with the successor TLC
    /// builds; inside ENABLED the cut stops the run instead (`PrunedSeqGuard*.cfg`)
    #[test]
    fn guard_false_only_by_a_cut_short_append_is_refused() {
        // TLC: Len(Append(s, 1)) = 13, so Next steps to x = 1, which Bound prunes
        let err = compile_main(
            "cutshortguard",
            &[(
                "Main",
                "EXTENDS Integers, Sequences\nVARIABLES s, x\nInit == s = <<0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>> /\\ x = 0\nNext == Len(Append(s, 1)) > 12 /\\ UNCHANGED s /\\ x' = 1\nBound == Len(s) <= 12 /\\ x <= 0\nTypeOK == s \\in Seq(Int)",
            )],
            "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT TypeOK\n",
        )
        .expect_err("a guard false only by the cap must be refused");
        let msg = format!("{err:?}");
        assert!(
            msg.contains("a guard that appends past the sequence capacity a CONSTRAINT bounds"),
            "{msg}"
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

    /// Up to `n` of the model's states in breadth-first order from Init, through the IR's
    /// interpreter, as the search would meet them before reducing by the SYMMETRY
    fn reachable_states(model: &crate::Model, report: &crate::Report, n: usize) -> Vec<Vec<u64>> {
        use warpspec_lir::interp::{Interp, Sink, Value};
        struct Kept(Vec<Vec<u64>>);
        impl Sink for Kept {
            fn generated(&mut self) {}
            fn overflow(&mut self) {}
            fn pruned(&mut self, _: u32) {}
            fn emit(&mut self, state: Value) {
                if let Value::Array(ws) = state {
                    self.0.push(
                        ws.iter()
                            .map(|v| v.bits().expect("a word") as u64)
                            .collect(),
                    );
                }
            }
        }
        let m = warpspec_lir::lower(&emit::file(model, report)).expect("the model lowers");
        let it = Interp::new(&m).expect("an interpreter");
        let mut seen = std::collections::HashSet::new();
        let mut queue: std::collections::VecDeque<Vec<u64>> = model.init.iter().cloned().collect();
        let mut out = Vec::new();
        while let Some(s) = queue.pop_front() {
            if out.len() >= n {
                break;
            }
            if !seen.insert(s.clone()) {
                continue;
            }
            let mut kept = Kept(Vec::new());
            let words = s
                .iter()
                .map(|&w| Value::Int(warpspec_lir::ir::Int::U64, i128::from(w)))
                .collect();
            it.call("successors", &mut [Value::Array(words)], Some(&mut kept))
                .expect("successors");
            queue.extend(kept.0);
            out.push(s);
        }
        out
    }

    /// A product of 64 two-element groups has order 2^64, past `usize`; the note gives it
    /// exactly, and `canon` takes the 65 images factor by factor
    #[test]
    fn a_symmetry_past_usize_reports_its_order() {
        std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(|| {
                let pairs: Vec<(String, String)> =
                    (1..=64).map(|i| (format!("a{i}"), format!("b{i}"))).collect();
                let names: Vec<&str> = pairs
                    .iter()
                    .flat_map(|(a, b)| [a.as_str(), b.as_str()])
                    .collect();
                let perms: Vec<String> = pairs
                    .iter()
                    .map(|(a, b)| format!("Permutations({{{a}, {b}}})"))
                    .collect();
                let spec = format!(
                    "---- MODULE FactorOrder ----\nEXTENDS TLC\nCONSTANTS {}\nVARIABLE f\nS == {{{}}}\nInit == f = [v \\in S |-> FALSE]\nNext == \\E v \\in S : f' = [f EXCEPT ![v] = TRUE]\nPerms == {}\n====\n",
                    names.join(", "),
                    names.join(", "),
                    perms.join(" \\cup ")
                );
                let consts: Vec<String> = names.iter().map(|n| format!("{n} = {n}")).collect();
                let cfg = format!(
                    "CONSTANTS {}\nINIT Init\nNEXT Next\nSYMMETRY Perms\n",
                    consts.join("\n")
                );
                let dir = std::env::temp_dir().join("tla-gpu-gen-factor-order");
                std::fs::create_dir_all(&dir).unwrap();
                let (tla, cfg_path, out) = (
                    dir.join("FactorOrder.tla"),
                    dir.join("FactorOrder.cfg"),
                    dir.join("model.rs"),
                );
                std::fs::write(&tla, spec).unwrap();
                std::fs::write(&cfg_path, cfg).unwrap();
                let args = Args::parse_from([
                    "tla-gpu-gen",
                    tla.to_str().unwrap(),
                    cfg_path.to_str().unwrap(),
                    out.to_str().unwrap(),
                ]);
                let (model, report) = generate(&args).unwrap_or_else(|e| panic!("{e}"));
                assert_eq!(model.sym_gens.len(), 64);
                let note = report
                    .notes
                    .iter()
                    .find(|n| n.starts_with("SYMMETRY"))
                    .expect("a note");
                assert!(
                    note.contains("18446744073709551616 images, found factor by factor over 65 images"),
                    "{note}"
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// `canon` finds the least image factor by factor only for a product group whose factors'
    /// images are independent, and then exactly the whole group's (checked against the orbits
    /// enumerated in full); groups whose sets meet in a variable are walked whole
    #[test]
    fn symmetry_factors_only_when_exact() {
        // generating and lowering FastPaxos nests deeper than a test thread's stack
        std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(|| {
                // (spec, cfg, whether canon finds the least image factor by factor)
                let root = concat!(env!("CARGO_MANIFEST_DIR"), "/..");
                let cases = [
                    (
                        "specs/regress/SymFactor.tla",
                        "specs/regress/SymFactor.cfg",
                        true,
                    ),
                    (
                        "specs/regress/SymFactor.tla",
                        "specs/regress/SymFactor3.cfg",
                        true,
                    ),
                    (
                        "specs/regress/SymFactorCoupled.tla",
                        "specs/regress/SymFactorCoupled.cfg",
                        false,
                    ),
                    (
                        "specs/sym/SimplifiedFastPaxos/Paxos.tla",
                        "specs/sym/SimplifiedFastPaxos/Paxos.cfg",
                        false,
                    ),
                    (
                        "specs/sym/Paxos/MCVoting.tla",
                        "specs/sym/Paxos/MCVoting.cfg",
                        false,
                    ),
                    (
                        "specs/sym/GermanProtocol/MCGermanData.tla",
                        "specs/sym/GermanProtocol/MCGermanData.cfg",
                        false,
                    ),
                    (
                        "specs/kvs/MCKVS.tla",
                        "specs/kvs/MCKVSSafetyMedium.cfg",
                        false,
                    ),
                    (
                        "specs/regress/SymNested.tla",
                        "specs/regress/SymNested.cfg",
                        false,
                    ),
                    (
                        "specs/regress/SymShapes.tla",
                        "specs/regress/SymShapes.cfg",
                        false,
                    ),
                    (
                        "specs/regress/SymMapBag.tla",
                        "specs/regress/SymMapBag.cfg",
                        false,
                    ),
                ];
                let out = std::env::temp_dir().join("tla-gpu-gen-sym-factors.rs");
                let mut coupled_misses = 0;
                for (spec, cfg, factors) in cases {
                    let args = Args::parse_from([
                        "tla-gpu-gen",
                        &format!("{root}/{spec}"),
                        &format!("{root}/{cfg}"),
                        out.to_str().unwrap(),
                        "--skip-liveness",
                    ]);
                    let (model, report) = generate(&args).unwrap_or_else(|e| panic!("{cfg}: {e}"));
                    assert!(!model.sym_gens.is_empty(), "{cfg}: a SYMMETRY");
                    let reachable = reachable_states(&model, &report, 120);
                    assert!(reachable.len() > 10, "{cfg}: {} states", reachable.len());
                    let d = crate::sym::test_support::differential(
                        &model.layout,
                        &model.sym_gens,
                        &reachable,
                        2000,
                    )
                    .unwrap_or_else(|e| panic!("{cfg}: {e}"));
                    assert_eq!(d.factored, factors, "{cfg}");
                    let note = report
                        .notes
                        .iter()
                        .find(|n| n.starts_with("SYMMETRY"))
                        .expect("a note");
                    assert_eq!(note.contains("factor by factor"), factors, "{cfg}: {note}");
                    if cfg.contains("Coupled") || cfg.contains("Paxos.cfg") {
                        coupled_misses += d.naive_misses;
                    }
                }
                // where the sets meet, the least image taken one factor at a time is not the orbit's,
                // which is why those groups are walked whole
                assert!(
                    coupled_misses > 0,
                    "factor-by-factor least images of coupled sets"
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// A primeless fork past MULT_MAX copies of one successor packs as 0, constant or computed
    /// at run time, rather than wrapping `build`'s u32 to a count it then emits that many
    /// times; nested forks past i32 saturate rather than raise TLC's integer overflow, and the
    /// traced successors of Metal and CUDA read the 0 as one copy and an overflow
    #[test]
    fn wide_branch_counts_pack_as_zero_on_every_dialect() {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let fork = |n: u32, body: &str| {
            (0..3)
                .map(|i| {
                    format!(
                        "/\\ \\E a{i} \\in 1..{n} : {}",
                        body.replace('@', &format!("a{i}"))
                    )
                })
                .collect::<Vec<_>>()
                .join("\n    ")
        };
        let spec = |forks: &str| {
            format!(
                "EXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext ==\n    {forks}\n    /\\ x' = 1\nInv == x = 0"
            )
        };
        // (case, spec, what `build` packs the count as, whether the count is noted as wide);
        // `@` in a fork's body is its bound variable
        let cases = [
            // 1024^3 = 2^30, one past MULT_MAX
            (
                "const-wide",
                spec(&fork(1024, "TRUE")),
                "let k: u32 = 0u32;",
                true,
            ),
            // 1023 * 1023 * 1023 fits
            (
                "const-fits",
                spec(&fork(1023, "TRUE")),
                "let k: u32 = 1070599167u32;",
                false,
            ),
            // each count is known only at run time, up to 1024 each
            (
                "runtime",
                spec(&fork(1024, "@ > x")),
                "let k: u32 = if km3 > 1073741823u64 { 0u32 } else { km3 as u32 };",
                true,
            ),
            // 2^31 branches: past i32, still no integer overflow
            (
                "nested",
                spec("/\\ \\A i \\in 1..31 : (TRUE \\/ TRUE)"),
                "let k: u32 = 0u32;",
                true,
            ),
        ];
        for (case, main, packed, noted) in cases {
            let (m, r) = compile_model(case, &[("Main", &main)], cfg)
                .unwrap_or_else(|e| panic!("{case}: {e}\n{main}"));
            let src = emit::file(&m, &r);
            assert!(src.contains(packed), "{case}: no `{packed}`\n{src}");
            // the product `build` once packed, which wraps past u32
            assert!(
                !src.contains(") as u32) * (("),
                "{case}: a wrapping u32 product"
            );
            assert_eq!(
                r.notes.iter().any(|n| n.contains(crate::BRANCH_COUNT_NOTE)),
                noted,
                "{case}: {:?}",
                r.notes
            );
            for d in [Dialect::Msl, Dialect::Cuda] {
                let low = warpspec_lir::lower_model(&src, case, d)
                    .unwrap_or_else(|e| panic!("{case} {d:?}: {}", e.reason));
                assert!(low.code.contains("bool wide"), "{case} {d:?}");
            }
        }
    }
    /// Sparse sets lower to MSL for Metal and to CUDA C++ for NVRTC: their helpers are spelled
    /// out per size, and a set member's order key reverses its bits
    #[test]
    fn sparse_sets_lower_to_every_dialect() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../specs/regress");
        for (name, reverses) in [("SparseSet", false), ("SparseNested", true)] {
            let out = std::env::temp_dir().join(format!("tla-gpu-gen-msl-{name}.rs"));
            let args = Args::parse_from([
                "tla-gpu-gen",
                &format!("{dir}/{name}.tla"),
                &format!("{dir}/{name}.cfg"),
                out.to_str().unwrap(),
            ]);
            let (model, report) = generate(&args).expect(name);
            let src = crate::emit::file(&model, &report);
            assert!(src.contains("fn sp_build_"), "{name}: no sparse helper");
            for (d, call) in [
                (crate::Dialect::Msl, "ws_reverse_bits("),
                (crate::Dialect::Cuda, "ws_reverse_bits("),
            ] {
                let low = warpspec_lir::lower_model(&src, name, d)
                    .unwrap_or_else(|e| panic!("{name} {d:?}: {}", e.reason));
                assert!(low.code.contains("sp_build_"), "{name} {d:?}");
                assert_eq!(low.code.contains(call), reverses, "{name} {d:?}");
            }
        }
        // a sparse set whose strings TLC interns out of text order reorders via a reversible
        // TLC-order key and lowers to both GPU dialects
        let out = std::env::temp_dir().join("tla-gpu-gen-msl-SparseMemberOrderNoView.rs");
        let args = Args::parse_from([
            "tla-gpu-gen",
            &format!("{dir}/SparseMemberOrder.tla"),
            &format!("{dir}/SparseMemberOrderNoView.cfg"),
            out.to_str().unwrap(),
        ]);
        let (model, report) = generate(&args).expect("SparseMemberOrderNoView");
        let src = crate::emit::file(&model, &report);
        assert!(src.contains("fn sp_build_"), "no sparse helper");
        for d in [crate::Dialect::Msl, crate::Dialect::Cuda] {
            let low = warpspec_lir::lower_model(&src, "SparseMemberOrderNoView", d)
                .unwrap_or_else(|e| panic!("SparseMemberOrderNoView {d:?}: {}", e.reason));
            assert!(
                low.code.contains("sp_build_"),
                "SparseMemberOrderNoView {d:?}"
            );
        }
        // a sparse set whose element type holds nested sets cannot be keyed in TLC order and
        // is refused cleanly when enumerated in successor order
        let unkeyable_set = "\
EXTENDS Naturals, FiniteSets
VARIABLES x, s
Init == x = <<{\"zz\"}, 0>> /\\ s = {<<{\"zz\"}, 0>>, <<{\"aa\"}, 0>>}
Next == x' \\in s /\\ UNCHANGED s
TypeOK == x \\in ((SUBSET {\"zz\", \"aa\"}) \\X (0..3000)) /\\ s \\subseteq ((SUBSET {\"zz\", \"aa\"}) \\X (0..3000)) /\\ Cardinality(s) <= 4
";
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
        let err = match compile_model("sparse-unkeyable-set", &[("Main", unkeyable_set)], cfg) {
            Ok(_) => panic!("sparse set of nested sets must refuse ordered enumeration"),
            Err(e) => format!("{e:#}"),
        };
        assert!(
            err.contains("sparse set") && err.contains("TLC order"),
            "{err}"
        );
    }

    /// The layout descriptor Metal prints traces with maps a sparse set's order keys back to
    /// the members the generator packed, in slot order and up to the count
    #[test]
    fn sparse_layouts_decode_members_from_their_keys() {
        use crate::stage::Gen;
        use crate::ty::Lay;
        use warpspec_trace::Layout;
        use warpspec_trace::layout::{Lay as DLay, Pos as DPos, Var};

        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../specs/regress");
        let mut rng = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        let mut checked = 0;
        for name in ["SparseSet", "SparseInts", "SparseNested", "SparseMem"] {
            let out = std::env::temp_dir().join(format!("tla-gpu-gen-layout-{name}.rs"));
            let args = Args::parse_from([
                "tla-gpu-gen",
                &format!("{dir}/{name}.tla"),
                &format!("{dir}/{name}.cfg"),
                out.to_str().unwrap(),
            ]);
            let (model, _) = generate(&args).expect(name);
            let desc = crate::layout::describe(&model).expect(name);
            let json = serde_json::to_value(&desc).unwrap();
            let univs: Vec<Vec<warpspec_trace::Val>> =
                serde_json::from_value(json["univs"].clone()).unwrap();
            let vars: Vec<Var> = serde_json::from_value(json["vars"].clone()).unwrap();
            for (var, lay) in &model.layout.vars {
                let Lay::Sparse(t, n, ps) = lay else {
                    continue;
                };
                let Ty::Sparse { elem, .. } = &**t else {
                    unreachable!()
                };
                let w = elem.width().unwrap();
                let Some(DLay::Sparse { ty, .. }) =
                    vars.iter().find(|v| v.name == *var).map(|v| v.lay.clone())
                else {
                    panic!("{name}: {var} is not described as sparse")
                };
                // one leaf holding a member's packed bits, as the decoder of record
                let leaf = Layout::new(
                    1,
                    vec![Var {
                        name: "x".into(),
                        lay: DLay::Leaf {
                            at: DPos {
                                word: 0,
                                off: 0,
                                width: w,
                            },
                            ty,
                        },
                    }],
                    vec![],
                    univs.clone(),
                )
                .unwrap();
                let member = |c: u64| leaf.decode(&[c])[0].1.clone();
                for _ in 0..50 {
                    // codes the key keeps whole, two members of three slots used
                    let mut code = || {
                        let r = next() & (u64::MAX >> (64 - w.max(1)));
                        Gen::code_bits(elem, Gen::key_bits(elem, r).unwrap()).unwrap()
                    };
                    let (a, b) = (code(), code());
                    let mut s = vec![0u64; model.layout.words];
                    let mut put = |p: &crate::ty::Pos, v: u64| s[p.w] |= v << p.off;
                    put(n, 2);
                    put(&ps[0], Gen::key_bits(elem, a).unwrap());
                    put(&ps[1], Gen::key_bits(elem, b).unwrap());
                    if ps.len() > 2 {
                        put(&ps[2], Gen::key_bits(elem, a ^ b).unwrap());
                    }
                    let got = desc.decode(&s);
                    let got = &got.iter().find(|(v, _)| v == var).unwrap().1;
                    assert_eq!(
                        *got,
                        warpspec_trace::Val::Set(vec![member(a), member(b)]),
                        "{name}: {var} with codes {a:#x} and {b:#x}"
                    );
                    checked += 1;
                }
            }
        }
        // sets of integers, records, variant records and sets each took a turn
        assert!(checked >= 6 * 50, "{checked}");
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
        assert!(err.contains("of module Main is false"), "{err}");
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
            // TLC: true; Lib's LOCAL ++ and -., whose applications call them by name, are
            // renamed beside Main's ++ and Integers' -.
            (
                "localinfix",
                &[
                    (
                        "Main",
                        "EXTENDS Integers, Lib\na ++ b == a + b\nASSUME Val = 103 /\\ 1 ++ 2 = 3 /\\ -2 = 0 - 2",
                    ),
                    (
                        "Lib",
                        "EXTENDS Naturals\nLOCAL a ++ b == a + b + 10\nLOCAL -. a == 100 - a\nVal == (1 ++ 2) + -10",
                    ),
                ],
            ),
            // TLC: true; Lib's LOCAL Len, beside the Len of Sequences that Main reads
            (
                "localstandard",
                &[
                    (
                        "Main",
                        "EXTENDS Sequences, Lib\nASSUME Val = 5 /\\ Len(<<1, 2>>) = 2",
                    ),
                    ("Lib", "LOCAL Len(s) == 5\nVal == Len(<<1, 2>>)"),
                ],
            ),
            // TLC: true; Parent's LOCAL Scale and Child's Scale, both in one named instance's
            // group, each read by its own module
            (
                "group",
                &[
                    (
                        "Main",
                        "EXTENDS Naturals\nI == INSTANCE Child\nASSUME I!Value = 2 /\\ I!Scale(0) = 2 /\\ I!Both = 5",
                    ),
                    (
                        "Parent",
                        "EXTENDS Naturals\nLOCAL Scale(v) == v + 1\nLOCAL a ** b == a + b\nValue == Scale(1)",
                    ),
                    (
                        "Child",
                        "EXTENDS Parent, Naturals\nScale(v) == v + 2\na ** b == a * b\nBoth == Value + (1 ** 3)",
                    ),
                ],
            ),
            // TLC: true; Lib, which Mid instantiates, binds a Step of its own, which the rename
            // of Mid's LOCAL Step leaves alone, as it does every name Lib's copies read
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
            ),
            // TLC: true; Wrap's LOCAL + and Len reach neither the + and Len of Sequences in
            // what its instance of Lib copies, nor Main, which defines + itself
            (
                "copied",
                &[
                    (
                        "Main",
                        "EXTENDS Wrap\na + b == 8\nASSUME Read = 4 /\\ 1 + 1 = 8",
                    ),
                    (
                        "Wrap",
                        "LOCAL a + b == 7\nLOCAL Len(s) == 9\nI == INSTANCE Lib\nRead == I!Read",
                    ),
                    (
                        "Lib",
                        "EXTENDS Naturals, Sequences\nRead == 1 + 2 + Len(<<1>>)",
                    ),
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

    /// An invariant's Len bound leaves room for one 10-bit element more: a bound of 11 fits
    /// two words, one of 12 three, and one of 100 sixteen, the most a sequence spans. A
    /// bound of 101 is its own cap, as room past it would need 1027 bits, and a bound of
    /// 102 needs 1027 bits itself
    #[test]
    fn sequences_span_up_to_sixteen_words() {
        let main = |k: u32| {
            format!(
                "EXTENDS Naturals, Sequences\nVARIABLE s\nTypeOK == s \\in Seq(0..1023) /\\ Len(s) <= {k}\nInit == s = <<>>\nNext == Len(s) < {k} /\\ s' = Append(s, 1023)"
            )
        };
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
        for (k, words) in [(11, 2), (12, 3), (100, 16), (101, 16)] {
            let (m, _) = compile_model(&format!("wide{k}"), &[("Main", &main(k))], cfg)
                .unwrap_or_else(|e| panic!("bound {k}: {e:?}"));
            assert_eq!(m.layout.words, words, "bound {k}");
        }
        // an Append a guard keeps within the cap is stored as is, so it keeps its one-word
        // carrier rather than a u128 temporary, which MSL lacks
        let (m, r) = compile_model("guarded5", &[("Main", &main(5))], cfg).expect("generates");
        assert_eq!(m.layout.words, 1);
        assert!(!crate::emit::file(&m, &r).contains("u128"));
        let err = compile_main("wide102", &[("Main", &main(102))], cfg)
            .expect_err("a 1027-bit sequence is refused");
        assert!(
            format!("{err:?}").contains("a sequence of 1027 bits does not fit 16 words"),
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

    /// `--meta-out` and other outputs cannot overwrite an imported module the spec EXTENDS
    #[test]
    fn refuses_meta_out_over_imported_module() {
        let dir = std::env::temp_dir().join(format!("ws-meta-mod-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let spec = dir.join("MetaCollision.tla");
        let cfg = dir.join("MetaCollision.cfg");
        let lib = dir.join("ReviewLibrary.tla");
        let original = "---- MODULE ReviewLibrary ----\nStartValue == TRUE\n====\n";
        std::fs::write(
            &spec,
            "---- MODULE MetaCollision ----\nEXTENDS ReviewLibrary\nVARIABLE x\nInit == x = StartValue\nNext == UNCHANGED x\n====\n",
        )
        .unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
        std::fs::write(&lib, original).unwrap();
        let path = |p: &std::path::Path| p.display().to_string();
        let args = Args::parse_from([
            "tla-gpu-gen".to_string(),
            path(&spec),
            path(&cfg),
            path(&dir.join("out.rs")),
            "--meta-out".into(),
            path(&lib),
        ]);
        let err = refuse_shared_meta(&args, &lib).unwrap_err();
        assert!(
            err.to_string().contains("imported module"),
            "expected imported module refusal, got: {err}"
        );
        assert_eq!(std::fs::read_to_string(&lib).unwrap(), original);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A kept undecided initial state followed by a pruned failing initial state marks
    /// `init_unsettled_seeds` so GPU backends (which rank by numeric code) refuse it
    #[test]
    fn gpu_seed_order_blocks_kept_error_before_pruned_violation() {
        let (m, _) = compile_model(
            "gpu-seed-order",
            &[(
                "Main",
                "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x\nKeep == x = 0\nA == x = 0\nB == IF x = 0 THEN Assert(FALSE, \"earlier initial invariant\") ELSE TRUE",
            )],
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANTS A B\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("generates");
        assert!(
            m.init_unsettled_seeds,
            "kept error + pruned violation must set init_unsettled_seeds"
        );
        assert!(gpu::init_seeds(&m).is_some());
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

    /// A tail call guarded by an Assert lowers to a loop, as one guarded by another error does,
    /// rather than unrolling past every depth the runtime value allows
    #[test]
    fn runtime_recursion_with_an_assert_lowers_to_a_loop() {
        let body = "EXTENDS Naturals, TLC\nNodes == 1..2\nRECURSIVE Root(_, _)\nRoot(p, n) == IF Assert(p[n] # n + 1, \"root check\") /\\ p[n] = n THEN n ELSE Root(p, p[n])\nVARIABLE parent\nInit == parent = [n \\in Nodes |-> n]\nNext == \\E a, b \\in Nodes : parent[a] = a /\\ Root(parent, b) # a /\\ parent' = [parent EXCEPT ![a] = b]\nInv == \\A n \\in Nodes : parent[Root(parent, n)] = Root(parent, n)";
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let (next, inv) = std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(move || {
                let (m, _) = compile_model("recassert", &[("Main", body)], cfg).expect("generates");
                let next: Vec<String> = m
                    .slots
                    .iter()
                    .flat_map(|s| s.cx.stmts.iter().map(ToString::to_string))
                    .collect();
                (
                    next.join(" "),
                    crate::stage::Stmt::join_rendered(&m.invariants.stmts),
                )
            })
            .unwrap()
            .join()
            .unwrap();
        for (what, code) in [("Next", &next), ("Inv", &inv)] {
            assert!(code.contains(" loop { "), "{what} unrolls Root: {code}");
        }
    }

    /// Recursion over a runtime value that neither lowers to a loop nor splits into few enough
    /// cases is refused with the line that defines the operator
    #[test]
    fn runtime_recursion_refusal_names_the_definition() {
        let body = "EXTENDS Integers\nVARIABLE x\nRECURSIVE Sum(_)\nSum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)\nInit == x = 0\nNext == x' = IF x >= 993 THEN x - 993 ELSE x + 7\nTypeOK == x \\in 0..999\nInv == Sum(x) >= 0";
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
        let err = std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(move || {
                in_spec_dir("recrefuse", &[("Main", body)], cfg, &[], crate::run)
                    .expect_err("Sum recurses on a runtime value with 1000 cases")
                    .to_string()
            })
            .unwrap()
            .join()
            .unwrap();
        assert!(err.contains("Sum: calls nest past 4096"), "{err}");
        // the module header line comes first, so `Sum` is defined on line 5
        assert!(err.contains("Main.tla:5:1)"), "{err}");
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
