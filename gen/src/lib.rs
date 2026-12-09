//! warpspec-gen: compiles a TLA+ spec and its .cfg into a `no_std` Rust model file in
//! the shape of the hand-compiled `host/src/shared/lamport.rs`, which the CPU and GPU drivers run
//!
//!   warpspec-gen SPEC.tla CFG.cfg OUT.rs [--int-bits N] [--lib DIR]...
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
mod fp64;
mod gpu;
mod layout;
mod level;
mod liveness;
mod locate;
mod meta;
use warpspec_syntax::lower::{pinst, rename};
mod possible;
mod postcondition;
mod rt;
mod shadow;
mod stage;
mod subst;
mod sym;
mod text;
mod ty;
mod view;

use crate::stage::Raise;
use act::{SpecParts, SpecTemporal};
use clap::Parser as _;
use color_eyre::eyre::{Result, bail, eyre};
use cv::{CV, EVAL_ERROR};
use shadow::Loaded;
use stage::{Bind, Cx, Env, Gen, V};
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use ty::{Edge, Layout, Promotion, Reach, Step, Ty};
use warpspec_lir::gpu::{Blocker, Kind};
use warpspec_lir::{Dialect, LiveOff};
use warpspec_modules::Standard;
use warpspec_syntax::lower::{Assume, Ast, Def, InternalRef, Module};
use warpspec_syntax::resolved::Level;
use warpspec_syntax::{Library, SearchDir, check_file};
use warpspec_trace::gen_meta::{
    GenFailure, GenHint, InitCut, Site as MetaSite, Summary, TemporalFailure,
};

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
    /// Walk the conjuncts of Next still to come as actions even once every variable is
    /// assigned, as TLC does under -nowarning, which turns off its shortcut of testing them as
    /// Booleans (Tool.java `getNextStatesAllAssigned`, `TLCGlobals.warn`)
    #[arg(long)]
    no_assigned_shortcut: bool,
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
    /// TLC's `-postCondition MOD!OP`: MOD is loaded beside the root module, in a scope of its
    /// own, and once the check is done OP is evaluated, before the cfg's _POSSIBLE predicates
    /// and POSTCONDITIONs; may be given more than once
    #[arg(long = "postcondition", value_name = "MOD!OP", value_parser = PostconditionOp::parse)]
    postconditions: Vec<PostconditionOp>,
    /// The module of a TLC `-postCondition` the run never evaluates, as TLC's depth-first
    /// search never does: MOD is parsed beside the root module, as TLC parses it, but its
    /// operator is not looked up; may be given more than once
    #[arg(long = "parse-module", value_name = "MOD")]
    parsed_modules: Vec<String>,
    /// Check safety only: PROPERTY entries other than `[]P` are left unchecked instead of
    /// lowered for the liveness pass; the model's header and the generator's output name them
    #[arg(long)]
    skip_liveness: bool,
    /// Keep every initial state, without VIEW deduplication or early stops on failing checks,
    /// and evaluate no VIEW on them, so that a conformance check (`warpspec conform`), which
    /// fingerprints none, can match any state Init allows even past one whose VIEW raises
    #[arg(long)]
    all_init: bool,
    /// TLC's -maxSetSize bound on constructed enumerated sets (default 1,000,000)
    #[arg(long, default_value_t = cv::DEFAULT_MAX_SET_SIZE, value_name = "N")]
    max_set_size: u64,
    /// Keep every state Init emits, in Init's order: a state two branches emit twice, and each
    /// state of a VIEW, as TLC's simulator checks each emission's invariants and picks a
    /// behavior's first state among them (`warpspec check --simulate`)
    #[arg(long, conflicts_with = "all_init")]
    emitted_init: bool,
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
    /// TLC's seed, which the command line gave: `TLCGet("config").seed` reports it, and a
    /// draw on constants is refused, as TLC's draws for it are its own. Without it or
    /// `--picked-seed` TLC picks one at random, so reading it is refused
    #[arg(long, conflicts_with = "picked_seed")]
    seed: Option<u64>,
    /// A seed warpspec picked for a simulation whose command line gave none, as TLC picks its
    /// own: `TLCGet("config").seed` reports it, and `RandomElement` on constants draws from it
    #[arg(long)]
    picked_seed: Option<u64>,
    /// TLC's `-fp`: which of TLC's fingerprint polynomials `TLCGet("config").fingerprint`
    /// reports; without it TLC picks one at random, so reading it is refused
    #[arg(long, value_parser = clap::value_parser!(u8).range(0..fp64::POLYS.len() as i64))]
    fp: Option<u8>,
    /// TLC's `-simulate num=N`, the Java long TLC parsed, 9223372036854775807 when the run
    /// gave none: the run is TLC's simulation, whose `TLCGet("config").traces` is N times the
    /// workers as a Java int, with `--simulate-depth`; without them it is TLC's breadth-first
    /// search
    #[arg(long, requires = "simulate_depth", allow_negative_numbers = true)]
    simulate_num: Option<i64>,
    /// TLC's `-depth N` under `-simulate`, a Java int: the most steps a behavior takes; the
    /// run is a simulation, whose `TLCGet("config").traces` is not known without
    /// `--simulate-num`
    #[arg(long, value_parser = clap::value_parser!(u64).range(0..=i32::MAX as u64))]
    simulate_depth: Option<u64>,
    /// TLC's workers, which `TLCGet("config").worker` reports and each keep a copy of every
    /// register
    #[arg(long, default_value = "1", value_parser = parse_workers)]
    workers: const_eval::Workers,
    /// TLC's `-deadlock`: `TLCGet("config").deadlock` is FALSE whatever the cfg's
    /// CHECK_DEADLOCK; the model's own deadlock check is the runner's to skip
    #[arg(long)]
    no_deadlock: bool,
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
    /// `NAME=VALUE`: a Java system property the TLC run was given (`java -DNAME=VALUE`), which
    /// `TLCGet("-DNAME")` reads; a name given twice takes its last value. Under `--jvm-profile
    /// native` (the default), `tlc2.tool.impl.Tool.cdot` defaults to `true`; under `--jvm-profile
    /// java` (`warpspec java`), only properties explicitly passed are set, matching plain Java
    #[arg(long = "jvm-property", value_name = "NAME=VALUE")]
    jvm_property: Vec<String>,
    /// Which Java system-property defaults apply: `native` (`tlc2.tool.impl.Tool.cdot=true`
    /// unless overridden) or `java` (only explicit `--jvm-property` values are set)
    #[arg(long = "jvm-profile", value_enum, default_value_t = JvmProfileArg::Native)]
    jvm_profile: JvmProfileArg,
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
    /// and writes each step's aliased state to OUT as `{"alias", "steps": [...]}`; with
    /// `"view": true` in the file, through the cfg's VIEW, as TLC's `-view` prints them, as
    /// `{"view", "steps": [...]}`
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

/// Modules of `STANDARD` whose operators TLC overrides with Java methods in `tlc2.module.*`:
/// TLC loads these methods into its top-level `defns` table even for a named INSTANCE and skips
/// arity checks when one appears on the right of `<-`. Proof modules (`TLAPS`, etc.) and `Reals`
/// have no Java module in TLC and behave as ordinary TLA+ definitions
const JAVA_STANDARD: &[&str] = &["Naturals", "Integers", "Sequences", "FiniteSets", "TLC"];

/// Operators of the modules in `STANDARD`, which the generator evaluates itself rather than
/// from a module's source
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
    /// The cfg's INVARIANT names a definition above state level, with primes or temporal
    /// operators: TLC's `EC.TLC_INVARIANT_VIOLATED_LEVEL`, exit 76
    InvariantLevel { invariant: String },
    /// The PROPERTYs' temporal conjuncts are tautologies by TLC's simplification, so their
    /// negation has no behavior to search for: TLC's `EC.TLC_LIVE_FORMULA_TAUTOLOGY`, exit 77
    Tautology,
    /// A constant part of a PROPERTY fails to evaluate, or is no Boolean, as TLC builds its
    /// liveness tableau before it checks the ASSUMEs: TLC's general error, exit 255
    Temporal {
        property: String,
        error: liveness::TableauError,
    },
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
            Self::InvariantLevel { .. } => 76,
            Self::Tautology => 77,
            Self::Temporal { .. } => 255,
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
            Self::InvariantLevel { invariant } => GenFailure::InvariantLevel {
                invariant: invariant.clone(),
            },
            Self::Tautology => GenFailure::Tautology,
            Self::Temporal { property, error } => GenFailure::Temporal {
                property: property.clone(),
                failure: match error {
                    liveness::TableauError::NotBoolean(e) => TemporalFailure::NotBoolean(e.clone()),
                    liveness::TableauError::ActionForm => TemporalFailure::ActionForm,
                    liveness::TableauError::DivisionByZero => TemporalFailure::DivisionByZero,
                    liveness::TableauError::Eval(m) => TemporalFailure::Eval(m.clone()),
                },
            },
        }
    }
}

/// An error carrying a typed [`GenHint`] so `warpspec` attaches the right hint without
/// scanning error strings
#[derive(Debug)]
struct Hinted {
    message: String,
    hint: GenHint,
}

impl std::fmt::Display for Hinted {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for Hinted {}

fn hinted(hint: GenHint, message: impl Into<String>) -> color_eyre::Report {
    color_eyre::Report::new(Hinted {
        message: message.into(),
        hint,
    })
}

impl std::fmt::Display for Rejected {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Spec(m) | Self::Config(m) | Self::Init(m) | Self::Assumption(m) => f.write_str(m),
            Self::InvariantLevel { invariant } => {
                write!(f, "{INVARIANT_LEVEL}{invariant}{INVARIANT_LEVEL_END}")
            }
            Self::Tautology => f.write_str(TAUTOLOGY),
            Self::Temporal { property, error } => write!(f, "{TEMPORAL}{property}: {error}"),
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

/// The first LET definition without parameters, in `m` or a module nested in it, whose value
/// writes a TLC register. TLC evaluates such a definition once per LET when it reads the LET as
/// an expression, and again at each use when it walks the LET as an action; the staged model
/// evaluates it once per LET everywhere, and an ASSUME's at each use
fn let_register_write<'m>(m: &'m Module, defs: &HashMap<String, &Def>) -> Option<&'m str> {
    fn writes(a: &Ast, defs: &HashMap<String, &Def>, seen: &mut HashSet<String>) -> bool {
        if let Ast::Apply(n, args) = a
            && n.strip_prefix(stage::STANDARD).unwrap_or(n) == "TLCSet"
            && !matches!(args.first(), Some(Ast::Str(_)))
        {
            return true;
        }
        let called = match a {
            Ast::Ident(n) | Ast::Apply(n, _) if seen.insert(n.clone()) => defs.get(n.as_str()),
            _ => None,
        };
        called.is_some_and(|d| writes(&d.body, defs, seen))
            || warpspec_syntax::lower::children(a)
                .into_iter()
                .any(|c| writes(c, defs, seen))
    }
    fn walk<'m>(a: &'m Ast, defs: &HashMap<String, &Def>) -> Option<&'m str> {
        if let Ast::Let(ds, _) = a
            && let Some(d) = ds
                .iter()
                .find(|d| d.params.is_empty() && writes(&d.body, defs, &mut HashSet::new()))
        {
            return Some(&d.name);
        }
        warpspec_syntax::lower::children(a)
            .into_iter()
            .find_map(|c| walk(c, defs))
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
        .find_map(|a| walk(a, defs))
        .or_else(|| m.inner.iter().find_map(|m| let_register_write(m, defs)))
}

/// TLC's words for an INVARIANT above state level, around the invariant's name
pub const INVARIANT_LEVEL: &str = "The invariant ";
pub const INVARIANT_LEVEL_END: &str =
    " is not a state predicate (one with no primes or temporal operators).";

/// TLC's words for PROPERTYs whose negation is unsatisfiable by its simplification
pub const TAUTOLOGY: &str = "Temporal formula is a tautology (its negation is unsatisfiable).";

/// How the generator words a PROPERTY whose constant part TLC fails to evaluate, before the
/// property's name and TLC's error
pub const TEMPORAL: &str = "Evaluating a constant part of the temporal formula failed in PROPERTY ";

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
fn flush_init_prints<'s>(
    builtins: &const_eval::Builtins,
    start: impl IntoIterator<Item = &'s rt::Start>,
) {
    for x in start {
        if let rt::StartKind::Print(parts) = &x.what {
            builtins.record_print(parts.join("  "));
        }
    }
}

/// Whether an invariant could fail on, or run effects on, the initial state `assigns`, as
/// far as the generator can tell: one it cannot settle to TRUE counts
fn init_invariants_may_fail(
    g: &Gen<'_>,
    assigns: &BTreeMap<String, V>,
    invariants: &[(String, &Ast, Env<'_>)],
    lay: &Layout,
) -> bool {
    if invariants.is_empty() {
        return false;
    }
    if !lay
        .vars
        .iter()
        .all(|(n, _)| assigns.get(n).is_some_and(|v| g.const_cv(v).is_some()))
    {
        return true;
    }
    invariants.iter().any(|(_, p, env)| {
        let mut cx = Cx {
            init: true,
            when: rt::When::InitState,
            assigns: assigns.clone(),
            ..Default::default()
        };
        let (held, used) = g.rt.probe(|| g.ev(&mut cx, env, p));
        used || !cx.checks.is_empty() || !matches!(held, Ok(V::C(CV::Bool(true))))
    })
}

/// Whether Init's branches `later`, which a stop on an initial state leaves out, print, write
/// or check something the generator has not settled; TLC's `-dfid` and `-simulate` compute
/// all of Init before they check a state, so they meet these first
fn later_init_acts(later: &[Cx], started: &BTreeSet<u64>) -> bool {
    later.iter().any(|b| {
        b.effects.start().iter().any(|x| !started.contains(&x.id))
            || !b.checks.is_empty()
            || (!b.dead && !b.err_at.is_empty())
    })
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
    /// the names each loaded module sees: its own definitions and constants, and those the
    /// modules it extends do not hide
    visible: HashMap<String, HashSet<String>>,
    /// the definitions a module other than the root keeps LOCAL and the root does not see,
    /// which the cfg cannot name
    cfg_hidden: HashSet<String>,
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
    /// SANY's parameters of the body of each definition without parameters in the root
    /// module's scope, which `-view` prints a VIEW by
    all_params: HashMap<String, Vec<String>>,
    /// The `STANDARD` modules the spec loads, lowered for their names and parameters only, with
    /// whether TLC implements them in Java (`JAVA_STANDARD`)
    standard: HashMap<String, (Module, bool)>,
    /// The parsed syntax trees of the loaded non-standard modules (and nested inner modules),
    /// kept so tableau diagnostics can report SANY's exact source spans on demand
    parsed: HashMap<String, Rc<warpspec_syntax::ast::Module>>,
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
    fn parse(s: &str) -> std::result::Result<Self, String> {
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
fn has_module(modules: &[Module], m: &str) -> bool {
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
fn check_postcondition_ops(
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
) -> Option<(&'m Module, &'m Rc<Def>)> {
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
fn spec_library(args: &Args) -> Library {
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
        names: warpspec_syntax::tlc_interned_names(&args.spec, &library),
        levels,
        all_params,
        standard: HashMap::new(),
        parsed: HashMap::new(),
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
        None => {
            return Err(hinted(
                GenHint::MissingModule,
                format!("module {name} not found"),
            ));
        }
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
        let renamed = rename_local_clashes(&mut group, uses, &inst.module, &HashSet::new()).renamed;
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
    uses.visible.insert(m.name.clone(), visible);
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
            if bundled::has_native(&om, &on)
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
                        name: a.name.clone(),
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

/// The definition `n` resolves to for a cfg-named check: its written body when a
/// module-scoped override replaced it (`cfg_written`), else `g.cfg_def(n)`
fn cfg_def_written<'a>(
    g: &Gen<'a>,
    cfg_written: &'a HashMap<String, Rc<Def>>,
    n: &str,
) -> Option<&'a Def> {
    cfg_written.get(n).map(Rc::as_ref).or_else(|| g.cfg_def(n))
}

/// Checks the cfg's INVARIANTs as TLC does first of all the cfg's names
/// (`SpecProcessor.processConfigInvariants`), in the cfg's order: each must be defined; one
/// TLC bounds at constant level once the cfg's values and substitutions are in place was
/// evaluated at startup and must be TRUE; SANY must level any other's definition, or the one
/// the cfg substitutes for it, at most a state predicate
fn check_invariants(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Rc<Def>>,
    levels: &HashMap<String, Level>,
    startup: &StartupScope<'_>,
    held: &HashMap<String, cfg::Value>,
) -> Result<()> {
    for n in &cfg.invariants {
        if let Some(v) = held.get(n) {
            return Err(config_error(format!(
                "The invariant of {n} is equal to {v}"
            )));
        }
        let d = match g.cfg_binding(n) {
            act::CfgBinding::JavaMethod(op) => {
                return Err(config_error(format!(
                    "The invariant of {n} is equal to the Java method {op}"
                )));
            }
            act::CfgBinding::Skipped(m) => {
                bail!("INVARIANT {n}: defined in module {m}, which the generator skips");
            }
            act::CfgBinding::Undefined => {
                return Err(undefined_in_cfg("INVARIANT", n));
            }
            act::CfgBinding::Def(d) => cfg_written.get(n).map(Rc::as_ref).unwrap_or(d),
        };
        if !d.params.is_empty() {
            return Err(config_error(format!(
                "the INVARIANT {n} takes arguments, and TLC requires one that takes none"
            )));
        }
        if let Some(body) = startup.binding(g, n).constant_body() {
            constant_value(g, "invariant", n, body)?;
            continue;
        }
        let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
        if levels.get(r).is_some_and(|l| *l >= Level::Action) {
            return Err(Rejected::InvariantLevel {
                invariant: n.clone(),
            }
            .into());
        }
    }
    Ok(())
}

/// Checks the cfg's INIT and NEXT as TLC does after its INVARIANTs
/// (`SpecProcessor.processConfigInitAndNext`): each must be defined, take no arguments and
/// not be a value, which a cfg value, a `<-` of a constant the cfg gives one, or a definition
/// TLC computes at constant level at startup each makes it
fn check_init_next(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Rc<Def>>,
    startup: &StartupScope<'_>,
) -> Result<()> {
    for (what, kind, n) in [
        ("INIT", "initial predicate", &cfg.init),
        ("NEXT", "next state action", &cfg.next),
    ] {
        let Some(n) = n else { continue };
        match g.cfg_binding(n) {
            act::CfgBinding::JavaMethod(_) => {
                return Err(config_error(format!(
                    "The {kind} {n} cannot be a constant."
                )));
            }
            act::CfgBinding::Skipped(m) => {
                bail!("{what} {n}: defined in module {m}, which the generator skips");
            }
            act::CfgBinding::Def(_) | act::CfgBinding::Undefined => {}
        }
        let val_target = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
        let given = |x: &str| cfg.constants.iter().any(|(c, _)| c == x);
        let constant = given(val_target)
            || startup
                .binding(g, n)
                .constant_body()
                .is_some_and(|body| matches!(startup_value(g, body), Startup::Value(_)));
        if constant {
            return Err(config_error(format!(
                "The {kind} {n} cannot be a constant."
            )));
        }
        let Some(d) = cfg_def_written(g, cfg_written, n) else {
            return Err(undefined_in_cfg(what, n));
        };
        if !d.params.is_empty() {
            return Err(config_error(format!(
                "TLC requires {kind} not to take any argument, but one was given: {n}"
            )));
        }
    }
    Ok(())
}

/// Checks the cfg's SPECIFICATION as TLC does after its INVARIANTs and before its PROPERTYs
/// (`SpecProcessor.processConfig`): TLC refuses one it holds a value for, a cfg value or a
/// constant it computes at startup, with that value, and else requires a definition taking
/// no arguments
fn check_specification(g: &Gen, cfg: &cfg::Base, startup: &StartupScope<'_>) -> Result<()> {
    let Some(s) = &cfg.spec else { return Ok(()) };
    match g.cfg_binding(s) {
        act::CfgBinding::JavaMethod(op) => {
            return Err(config_error(format!(
                "The value of {s} is equal to the Java method {op}"
            )));
        }
        act::CfgBinding::Skipped(m) => {
            bail!("SPECIFICATION {s}: defined in module {m}, which the generator skips");
        }
        act::CfgBinding::Def(_) | act::CfgBinding::Undefined => {}
    }
    let val_target = g.subst.get(s.as_str()).map_or(s.as_str(), String::as_str);
    if let Some(v) = cfg
        .constants
        .iter()
        .find(|(c, _)| c == val_target)
        .map(|(_, v)| v)
    {
        return Err(config_error(format!("The value of {s} is equal to {v}")));
    }
    if let Some(body) = startup.binding(g, s).constant_body() {
        match startup_value(g, body) {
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
    let Some(d) = g.cfg_def(s) else {
        return Err(undefined_in_cfg("SPECIFICATION", s));
    };
    if !d.params.is_empty() {
        return Err(config_error(format!(
            "TLC requires {s} not to take any argument."
        )));
    }
    Ok(())
}

/// What TLC does with a behavior that has no next-state action: it refuses the cfg when it
/// has invariants to check on states, and otherwise computes the initial states and stops at
/// the first step, which the generator does not reproduce
fn missing_next(cfg: &cfg::Base) -> color_eyre::Report {
    if cfg.invariants.is_empty() {
        eyre!("the cfg gives no next-state action, where TLC stops at the first step")
    } else {
        config_error("The configuration file did not specify the next state predicate.")
    }
}

/// Checks the cfg's CONSTRAINTs and ACTION_CONSTRAINTs as TLC does after its PROPERTYs
/// (`SpecProcessor.processModelConstraints`, `processActionConstraints`): each must be
/// TRUE where TLC holds a value for it, a cfg value or a constant TLC computes at startup,
/// or else a definition taking no arguments. A standard operator is a Java method to TLC,
/// which is no constraint whatever value the cfg gives it
fn check_constraints(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Rc<Def>>,
    startup: &StartupScope<'_>,
) -> Result<()> {
    let value = |n: &str| cfg.constants.iter().find(|(c, _)| c == n).map(|(_, v)| v);
    for (what, names) in [
        ("constraint", &cfg.constraints),
        ("action constraint", &cfg.action_constraints),
    ] {
        for n in names {
            let has = |v: &dyn std::fmt::Display| {
                config_error(format!("The {what} of {n} is equal to {v}"))
            };
            let d = match g.cfg_binding(n) {
                act::CfgBinding::JavaMethod(op) => {
                    return Err(has(&format!("the Java method {op}")));
                }
                act::CfgBinding::Skipped(m) => {
                    bail!("{what} {n}: defined in module {m}, which the generator skips");
                }
                act::CfgBinding::Def(d) => Some(cfg_written.get(n).map(Rc::as_ref).unwrap_or(d)),
                act::CfgBinding::Undefined => None,
            };
            let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
            if let Some(v) = value(r) {
                if *v != cfg::Value::Bool(true) {
                    return Err(has(v));
                }
                continue;
            }
            if d.is_some_and(|d| !d.params.is_empty()) {
                return Err(config_error(format!(
                    "TLC requires {what} not to take any argument, but one was given: {n}"
                )));
            }
            if let Some(body) = startup.binding(g, n).constant_body()
                && let Startup::Value(c) = startup_value(g, body)
                && c != CV::Bool(true)
            {
                return Err(has(&c));
            }
        }
    }
    Ok(())
}

/// Refuses the PROPERTYs as TLC does before it checks the ASSUMEs: a `\A` over an empty
/// domain where TLC splits them as it reads the cfg, a tautology or a constant part that fails
/// to evaluate as it builds the liveness tableau. A PROPERTY the liveness pass cannot take
/// is left to it
fn check_tableau(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Rc<Def>>,
    startup_true: &HashSet<&str>,
    spec_temporal: &[SpecTemporal],
    skip_liveness: bool,
) -> Result<()> {
    // TLC evaluates the formulas' constant parts once as it builds the tableau, so what they
    // print stands before it refuses one, as `PrintT("a") \/ <>P` prints and is a tautology
    const FRAME: &str = "the liveness tableau";
    g.builtins.enter(const_eval::FrameKind::Tableau, FRAME);
    let r = tableau(
        g,
        cfg,
        cfg_written,
        startup_true,
        spec_temporal,
        skip_liveness,
    );
    g.builtins.leave(true, FRAME).map_err(|m| eyre!(m))?;
    r
}

/// `check_tableau` inside the frame that keeps what the tableau prints
fn tableau(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Rc<Def>>,
    startup_true: &HashSet<&str>,
    spec_temporal: &[SpecTemporal],
    skip_liveness: bool,
) -> Result<()> {
    let temporal = temporal_properties(g, cfg, cfg_written, startup_true);
    // TLC builds the tableau, and so reads the SPECIFICATION's temporal conjuncts, only where
    // some PROPERTY has a conjunct it checks there (`Spec.livenessIsTrue`)
    let builds = temporal
        .iter()
        .any(|(_, d)| liveness::Live::has_temporal_conjunct(g, &d.body, &None));
    if !builds {
        return Ok(());
    }
    // TLC builds the tableau from the SPECIFICATION's temporal conjuncts before the
    // PROPERTYs (`Liveness.parseLiveness`), so an error in one stops it first
    if !skip_liveness
        && let (Some(s), Some(error)) = (
            &cfg.spec,
            spec_temporal
                .iter()
                .find_map(|t| liveness::Live::tlc_error_in(g, t.ast())),
        )
    {
        return Err(Rejected::Temporal {
            property: s.clone(),
            error,
        }
        .into());
    }
    if let Some(SpecTemporal::Unsupported(_, why)) = spec_temporal
        .iter()
        .find(|t| matches!(t, SpecTemporal::Unsupported(..)))
    {
        bail!("{why}");
    }
    if skip_liveness {
        return Ok(());
    }
    let mut live = liveness::Live::classifying();
    let mut whole = true;
    for (n, d) in temporal {
        whole &= live.property(g, n, &d.body, &None).is_ok();
        if let Some((property, error)) = live.tlc_error.take() {
            return Err(Rejected::Temporal { property, error }.into());
        }
    }
    if whole && live.tautology() {
        return Err(Rejected::Tautology.into());
    }
    Ok(())
}

/// The cfg's PROPERTYs TLC builds its tableau from: those it did not drop as TRUE at startup,
/// taking no arguments and no `[]P` of a state predicate, which it checks as an invariant
fn temporal_properties<'a>(
    g: &Gen<'a>,
    cfg: &'a cfg::Base,
    cfg_written: &'a HashMap<String, Rc<Def>>,
    startup_true: &HashSet<&str>,
) -> Vec<(&'a String, &'a Def)> {
    cfg.properties
        .iter()
        .filter(|n| !startup_true.contains(n.as_str()))
        .filter_map(|n| Some((n, cfg_def_written(g, cfg_written, n)?)))
        .filter(|(n, d)| {
            d.params.is_empty() && !g.boxed_state_preds(n, &d.body, &mut Vec::new(), 0)
        })
        .collect()
}

/// Checks that the spec defines every remaining operator the cfg names, after INVARIANTs,
/// INIT/NEXT, SPECIFICATION and PROPERTYs have been checked in TLC's order, and before any
/// ASSUME is evaluated
fn check_cfg_names(g: &Gen, cfg: &cfg::Base) -> Result<()> {
    let mut named: Vec<(&str, &String)> = Vec::new();
    for (what, ns) in [
        ("SPECIFICATION", cfg.spec.as_slice()),
        ("INIT", cfg.init.as_slice()),
        ("NEXT", cfg.next.as_slice()),
        ("CONSTRAINT", &cfg.constraints[..]),
        ("ACTION_CONSTRAINT", &cfg.action_constraints[..]),
        ("SYMMETRY", cfg.symmetry.as_slice()),
        ("POSTCONDITION", &cfg.postconditions[..]),
        ("_POSSIBLE", &cfg.possible[..]),
    ] {
        named.extend(ns.iter().map(|n| (what, n)));
    }
    for (what, n) in named {
        // TLC reads a constraint the cfg gives a value by that value (`Spec.getConstraints`),
        // which `check_constraints` checks in its turn
        let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
        if matches!(what, "CONSTRAINT" | "ACTION_CONSTRAINT")
            && cfg.constants.iter().any(|(c, _)| c == r)
        {
            continue;
        }
        match g.cfg_binding(n) {
            act::CfgBinding::Def(_) => {}
            // CONSTRAINT and ACTION_CONSTRAINT report Java methods in TLC's order
            act::CfgBinding::JavaMethod(_)
                if matches!(what, "CONSTRAINT" | "ACTION_CONSTRAINT") => {}
            act::CfgBinding::JavaMethod(op) => {
                return Err(config_error(format!(
                    "The {what} {n} is equal to the Java method {op}"
                )));
            }
            act::CfgBinding::Skipped(m) => {
                bail!("{what} {n}: defined in module {m}, which the generator skips");
            }
            act::CfgBinding::Undefined => return Err(undefined_in_cfg(what, n)),
        }
    }
    Ok(())
}

/// TLC's error for a name the cfg's section `section` gives that the spec does not define
/// (`EC.TLC_CONFIG_SPECIFIED_NOT_DEFINED`), which names the section as TLC does
fn undefined_in_cfg(section: &str, name: &str) -> color_eyre::Report {
    let what = match section {
        "SPECIFICATION" => "name",
        "INIT" => "initial predicate",
        "NEXT" => "next state action",
        "PROPERTY" => "property",
        "INVARIANT" => "invariant",
        "CONSTRAINT" => "constraint",
        "ACTION_CONSTRAINT" => "action constraint",
        "SYMMETRY" => "symmetry function",
        "POSTCONDITION" => "post condition",
        "_POSSIBLE" => "possible",
        other => other,
    };
    config_error(format!(
        "The {what} {name} specified in the configuration file\nis not defined in the specification."
    ))
}

/// Checks the structural SANY rules on the cfg's `_POSSIBLE` predicates before startup
/// evaluation runs: no name twice, and none declared LOCAL in the root module
fn check_possible_syntax(cfg: &cfg::Base, root_locals: &HashSet<String>) -> Result<()> {
    for (i, n) in cfg.possible.iter().enumerate() {
        // TLC generates one definition per name, which SANY rejects as a redefinition, in a
        // module that extends the root one and so does not see its LOCAL definitions
        let analysis = |why: &str| -> color_eyre::Report {
            Rejected::Spec(format!(
                "{}: _POSSIBLE {why}",
                warpspec_syntax::cfg::POSSIBLE_ANALYSIS_FAILED
            ))
            .into()
        };
        if cfg.possible[..i].contains(n) {
            return Err(analysis(&format!("names {n} twice")));
        }
        if root_locals.contains(n) {
            return Err(analysis(&format!(
                "names {n}, which the root module defines LOCAL"
            )));
        }
    }
    Ok(())
}

/// Checks the cfg's `_POSSIBLE` predicates after startup constant evaluation, as TLC does in
/// `SpecProcessor.processConfigPossible` (before ASSUMEs): each names an operator without
/// parameters below temporal level that is no constant. A state-level one beside an
/// ACTION_CONSTRAINT is refused, as TLC counts it on the successors the ACTION_CONSTRAINT
/// prunes, which the search that counts them never sees
fn check_possible_values(g: &Gen, cfg: &cfg::Base, levels: &HashMap<String, Level>) -> Result<()> {
    for n in &cfg.possible {
        let op = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
        let def = g.defs.get(op);
        if def.is_some_and(|d| !d.params.is_empty()) {
            return Err(config_error(format!(
                "TLC requires possible not to take any argument, but one was given: {n}"
            )));
        }
        // TLC replaces each constant definition by its value at startup, then rejects a
        // value; a cfg value is one, while a numeral or string literal stays a definition,
        // as does one whose evaluation fails, and `n <- m` binds n to m's definition, which
        // that replacement never reaches; evaluating by identifier reuses any startup memo so
        // earlier prints are neither dropped nor repeated
        let constant = g.consts.contains_key(op)
            || (op == n.as_str()
                && levels.get(op) == Some(&Level::Constant)
                && def.is_some_and(|d| {
                    if matches!(d.body, Ast::Num(_) | Ast::Str(_)) {
                        return false;
                    }
                    let mut cx = Cx::on("s");
                    matches!(
                        g.ev(&mut cx, &None, &Ast::Ident(op.to_string())),
                        Ok(V::C(c)) if !Gen::unnormalizable(&c)
                    ) && cx.checks.is_empty()
                }));
        if constant {
            return Err(config_error(format!(
                "The possible {n} cannot be a constant."
            )));
        }
        let level = levels.get(op).copied().unwrap_or(Level::State);
        if level == Level::Temporal {
            return Err(config_error(format!(
                "The possible of {n} is equal to a temporal formula; only state- and action-level predicates are supported"
            )));
        }
        if level < Level::Action && !cfg.action_constraints.is_empty() {
            bail!(
                "_POSSIBLE {n} is a state predicate beside an ACTION_CONSTRAINT: TLC counts it on the successors the ACTION_CONSTRAINT prunes, which warpspec's search does not see; remove the ACTION_CONSTRAINT or the _POSSIBLE entry"
            );
        }
    }
    Ok(())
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

/// What is evaluated to check the cfg's invariant or constraint `n`: its written body when a
/// module-scoped override replaced it, its name when TLC computes it once at startup
/// (`Gen::startup`), so its value is read and what it printed is not printed again for each
/// state, else its body; none for an undefined one
fn checked<'a>(
    g: &Gen<'a>,
    cfg_written: &'a HashMap<String, Rc<Def>>,
    named: &'a HashMap<String, Ast>,
    n: &str,
) -> Option<&'a Ast> {
    if let Some(d) = cfg_written.get(n) {
        return Some(&d.body);
    }
    if g.startup.iter().any(|s| s == n) {
        return named.get(n);
    }
    g.cfg_def(n).map(|d| &d.body)
}

/// TLC's error on the first state it would explore when the SPECIFICATION has no
/// `[][Next]_v` (TLC_STATES_AND_NO_NEXT_ACTION, its exit 75)
pub(crate) const NO_NEXT: &str = "No next state actions defined to generate successor states from.";

/// The SPECIFICATION's state predicates as one Init and its scope. A constant TLC computed at
/// startup is dropped when TRUE and refused otherwise, as TLC's `processConfigSpec` does;
/// predicates from different scopes are conjoined through names bound to each in its own
fn spec_inits<'a>(
    g: &Gen<'a>,
    levels: &HashMap<String, Level>,
    leaves: Vec<act::Scoped<'a>>,
) -> Result<Option<act::Scoped<'a>>> {
    let mut kept = Vec::new();
    for (a, env) in leaves {
        if let Ast::Ident(n) = a
            && stage::lookup(&env, n).is_none()
        {
            let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
            let value = match g.consts.get(n.as_str()) {
                Some(c) => Some(c.clone()),
                None => match g.defs.get(r) {
                    Some(d)
                        if d.params.is_empty()
                            && (levels.get(r) == Some(&Level::Constant)
                                || !above_constant(g, &d.body, &mut HashSet::new())) =>
                    {
                        match startup_value(g, &d.body) {
                            Startup::Value(v) => Some(v),
                            _ => None,
                        }
                    }
                    _ => None,
                },
            };
            match value {
                Some(CV::Bool(true)) => continue,
                Some(CV::Bool(false)) => {
                    return Err(config_error(format!(
                        "The spec is trivially false because {n} is false."
                    )));
                }
                Some(v) => {
                    return Err(config_error(format!(
                        "The operator {n}, which equals {v}, cannot be used as a spec"
                    )));
                }
                None => {}
            }
        }
        kept.push((a, env));
    }
    Ok(conjoin_inits(kept))
}

/// The conjunction TLC builds from a SPECIFICATION's state predicates as its Init, or None
/// when it has none
fn conjoin_inits(mut kept: Vec<act::Scoped<'_>>) -> Option<act::Scoped<'_>> {
    match kept.len() {
        0 => None,
        1 => kept.pop(),
        // the generator runs once per model, so leaking the joined Init is free
        _ if kept.iter().all(|(_, e)| e.is_none()) => Some((
            Box::leak(Box::new(Ast::And(
                kept.into_iter().map(|(a, _)| a.clone()).collect(),
            ))),
            None,
        )),
        _ => {
            let mut env = None;
            let mut names = Vec::new();
            for (k, (a, e)) in kept.into_iter().enumerate() {
                // no TLA+ source can write the name, so it shadows nothing
                let n = format!("(SPECIFICATION conjunct {k})");
                env = stage::bind(&env, &n, Bind::Lazy(a, e, stage::LazyFrom::Action));
                names.push(Ast::Ident(n));
            }
            Some((Box::leak(Box::new(Ast::And(names))), env))
        }
    }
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
    startup_value_at(g, body, false)
}

/// [`startup_value`], before TLC fingerprints the first initial state where `pre_fingerprint`:
/// TLC caches no constant definition whose evaluation fails at startup, so a CONSTRAINT's
/// error is raised on the first initial state, where whether a constant function is
/// normalized depends on the initial states. An error that read one as unnormalized is left
/// to the initial states' staging, which knows that
fn startup_value_at(g: &Gen, body: &Ast, pre_fingerprint: bool) -> Startup {
    let mut cx = Cx {
        pre_fingerprint,
        ..Default::default()
    };
    let norms = g.snap_fn_norms();
    let lazy_reads = g.lazy_global_reads.get();
    let r = g.ev(&mut cx, &None, body);
    let raised = matches!(&r, Err(m) if m.starts_with(EVAL_ERROR))
        || cx.checks.iter().any(|(c, k)| c == "false" && k.raises());
    if pre_fingerprint && raised && g.lazy_global_reads.get() != lazy_reads {
        g.restore_fn_norms(norms);
        return Startup::Unknown;
    }
    match r {
        Err(m) if m.starts_with(EVAL_ERROR) => Startup::Error(format!(": {}", cv::unmarked(&m))),
        // a constant's guards fold away, so an error check that is simply false, such as
        // `Assert(FALSE, msg)`'s, is one TLC raises evaluating it
        _ if cx.checks.iter().any(|(c, k)| c == "false" && k.raises()) => {
            Startup::Error(String::new())
        }
        Ok(v)
            if cx.checks.is_empty()
                && let Some(c) = g.const_cv(&v) =>
        {
            g.promote_unconditional_fn_norms(&cx);
            Startup::Value(c)
        }
        _ => Startup::Unknown,
    }
}

/// How TLC's `defns` table resolves cfg-named operators at startup (`SpecProcessor`)
struct StartupScope<'a> {
    /// Declared constants and module-scoped overrides, which TLC keeps as definitions rather
    /// than pre-computed startup values unless replaced by a cfg value or built-in `<-`
    held: HashSet<&'a str>,
    /// Names substituted via `n <- TRUE | FALSE | BOOLEAN | STRING`, which TLC stores directly
    /// as built-in values in `defns`
    builtin_substs: &'a HashSet<String>,
}

/// Classification of what TLC's `defns` table holds for a cfg-named operator at startup
enum StartupBinding<'a> {
    /// Built-in constant supplied via `<-`, stored directly as a value in `defns`
    Builtin(&'a Ast),
    /// Direct, unsubstituted constant-level definition TLC computes once at startup
    ConstantDef(&'a Ast),
    /// Definition supplied via `<-` (`Other <- K`), stored as `K`'s `OpDefNode` and evaluated
    /// on states or behaviors rather than treated as a startup cfg value
    SubstitutedDef,
    /// Any other definition evaluated on states or behaviors (non-constant, numeral/string
    /// literal, declared constant, or module-scoped override)
    StateDef,
}

impl<'a> StartupBinding<'a> {
    /// The body TLC evaluates as a startup constant value, if any
    fn constant_body(self) -> Option<&'a Ast> {
        match self {
            Self::Builtin(body) | Self::ConstantDef(body) => Some(body),
            Self::SubstitutedDef | Self::StateDef => None,
        }
    }
}

impl StartupScope<'_> {
    /// Classifies `n` as TLC binds it at startup: a built-in `<-` is stored as a value even
    /// when `n` is a declared constant; any other `<-` supplies a spec definition evaluated on
    /// states; an unsubstituted, non-literal constant-level definition not in `held` is computed
    /// once at startup
    fn binding<'g>(&self, g: &'g Gen<'g>, n: &str) -> StartupBinding<'g> {
        if let Some(r) = g.subst.get(n) {
            if self.builtin_substs.contains(n)
                && let Some(d) = g.defs.get(r.as_str())
            {
                return StartupBinding::Builtin(&d.body);
            }
            return StartupBinding::SubstitutedDef;
        }
        if self.held.contains(n) {
            return StartupBinding::StateDef;
        }
        let Some(d) = g.defs.get(n) else {
            return StartupBinding::StateDef;
        };
        // TLC leaves a numeral or string literal a definition, which it evaluates on states
        let literal = matches!(d.body, Ast::Num(_) | Ast::Str(_));
        if !literal && d.params.is_empty() && level::of_def(g, n) == level::Bound::Constant {
            StartupBinding::ConstantDef(&d.body)
        } else {
            StartupBinding::StateDef
        }
    }
}

/// Checks each cfg PROPERTY in cfg order (`SpecProcessor.processConfigProps`), before cfg
/// constraints are checked and before building the liveness tableau: undefined, Java method,
/// constant value other than TRUE, parameterized, refused conjunct, and `\A` over an empty
/// domain (exit 77). Returns the PROPERTYs found TRUE at startup, which TLC drops before the
/// tableau
fn check_properties<'c>(
    g: &Gen,
    cfg: &'c cfg::Base,
    cfg_written: &HashMap<String, Rc<Def>>,
    startup: &StartupScope<'_>,
    held: &HashMap<String, cfg::Value>,
    skip_liveness: bool,
) -> Result<HashSet<&'c str>> {
    let mut startup_true = HashSet::new();
    for n in &cfg.properties {
        if let Some(v) = held.get(n) {
            return Err(config_error(format!("The property of {n} is equal to {v}")));
        }
        match g.cfg_binding(n) {
            act::CfgBinding::JavaMethod(op) => {
                return Err(config_error(format!(
                    "The property of {n} is equal to the Java method {op}"
                )));
            }
            act::CfgBinding::Skipped(m) => {
                bail!("PROPERTY {n}: defined in module {m}, which the generator skips");
            }
            act::CfgBinding::Undefined => {
                return Err(undefined_in_cfg("PROPERTY", n));
            }
            act::CfgBinding::Def(_) => {}
        }
        // TLC checks at startup only a direct constant definition or built-in substitution;
        // a declared constant or a definition supplied via `<-` is checked on states
        if let Some(body) = startup.binding(g, n).constant_body() {
            if constant_value(g, "property", n, body)? {
                startup_true.insert(n.as_str());
            }
            continue;
        }
        let Some(d) = cfg_def_written(g, cfg_written, n) else {
            continue;
        };
        if !d.params.is_empty() {
            return Err(config_error(format!(
                "the PROPERTY {n} takes arguments, and TLC refuses that (\"TLC requires {n} not to take any argument\")"
            )));
        }
        // TLC splits the property's conjunctions as it reads it, at any level, and refuses a
        // zero-argument conjunct it holds as a value other than TRUE
        let value = |m: &str| {
            if let Some(v) = held.get(m) {
                return Some(cfg_cv(v));
            }
            if g.java_methods.contains_key(m)
                && let Some((_, v)) = cfg.constants.iter().find(|(c, _)| c == m)
            {
                return Some(cfg_cv(v));
            }
            // TLC computes each constant-level definition with no `<-` once, at startup, a
            // numeral or string too, and the walk reads that value
            let body = match startup.binding(g, m) {
                StartupBinding::StateDef if !startup.held.contains(m) => g
                    .defs
                    .get(m)
                    .filter(|d| d.params.is_empty() && matches!(d.body, Ast::Num(_) | Ast::Str(_)))
                    .map(|d| &d.body),
                b => b.constant_body(),
            }?;
            match startup_value(g, body) {
                Startup::Value(c) => Some(c),
                _ => None,
            }
        };
        match liveness::Live::refused_conjunct(g, &d.body, &None, &value) {
            None => {}
            Some(liveness::Refused::False(m)) => {
                return Err(config_error(format!(
                    "The spec is trivially false because {m} is false."
                )));
            }
            Some(liveness::Refused::Equals(m, v)) => {
                return Err(config_error(format!(
                    "The operator {m}, which equals {v},\ncannot be used as a property"
                )));
            }
            Some(liveness::Refused::EmptyForall) => {
                if !skip_liveness {
                    return Err(Rejected::Tautology.into());
                }
                continue;
            }
        }
        if !skip_liveness
            && !g.boxed_state_preds(n, &d.body, &mut Vec::new(), 0)
            && liveness::Live::empty_forall(g, &d.body, &None)
        {
            return Err(Rejected::Tautology.into());
        }
    }
    Ok(startup_true)
}

/// Refuses the constant-level INVARIANT or PROPERTY `n` whose value TLC computed at startup
/// and found not TRUE ("The invariant of Inv is equal to FALSE"), or failed to compute; true
/// where it is TRUE
fn constant_value(g: &Gen, what: &str, n: &str, body: &Ast) -> Result<bool> {
    match startup_value(g, body) {
        Startup::Value(CV::Bool(true)) => Ok(true),
        // TLC holds any constant value in place of the definition and refuses one that is not
        // TRUE, a value that is no Boolean too
        Startup::Value(c) => Err(config_error(format!("The {what} of {n} is equal to {c}"))),
        // TLC raises the error evaluating it at startup, before any successor
        Startup::Error(m) => Err(Rejected::Init(format!(
            "{INIT_EVAL_ERROR}: evaluating the {what} {n} raises TLC's error{m}"
        ))
        .into()),
        _ => Ok(false),
    }
}

/// Computes the constant definitions TLC computes as it processes the spec, before it reads
/// the cfg's INVARIANTs and long before the ASSUMEs, so what they print, draw and write comes
/// first; one it cannot compute is computed at its use instead. TLC's order is the spec's
/// extended modules, then each external `-postCondition` option module (appended to the root
/// module's EXTENDS list), then the root module's own definitions; within each module, the
/// definitions the cfg substitutes for its constants come before its own (`startup_plan`).
/// It also computes each definition that makes strings (`makes_strings`), so they take TLC's
/// intern order before `Gen::close_startup` fixes the model's order of names
fn run_startup<'a>(
    g: &Gen<'a>,
    modules: &'a [Module],
    option_scopes: &'a [OptionScope],
    opt_gens: &mut [Gen<'a>],
) -> Result<PerUseRefusals> {
    let split = modules.len().saturating_sub(1);
    let (ext_modules, root_modules) = modules.split_at(split);
    let mut per_use = PerUseRefusals(Vec::new());
    let ext = startup_plan(g, modules, ext_modules, &mut per_use).map_err(|m| eyre!(m))?;
    let root = startup_plan(g, modules, root_modules, &mut per_use).map_err(|m| eyre!(m))?;
    *g.startup_pending.borrow_mut() = g
        .defs
        .iter()
        .filter(|(_, d)| d.params.is_empty())
        .map(|(n, _)| n.clone())
        .collect();
    // each definition is computed once, as TLC computes it once: one the shaped pass
    // evaluates keeps its record field order for ALIAS, and is never evaluated again
    let evaluate = |n: &str, substituting: bool| {
        g.builtins.set_startup(true);
        g.builtins.set_substituting(substituting);
        // a substitution is computed as TLC computes it, apart from the definition's own place
        let shaped = !substituting
            && (g.startup_done.borrow().contains_key(n) || alias::eval_one_startup(g, n).is_some());
        if !shaped {
            let mut cx = Cx::default();
            if g.ev(&mut cx, &None, &Ast::Ident(n.to_string())).is_ok() {
                g.promote_unconditional_fn_norms(&cx);
            }
        }
        g.builtins.set_substituting(false);
        g.builtins.set_startup(false);
    };
    let run = |steps: &[StartupStep<'_>]| {
        for step in steps {
            let (n, compute, substituting) = match *step {
                StartupStep::Substitute { by } => (by, true, true),
                StartupStep::Define { name, compute } => (name, compute, false),
            };
            // TLC keeps the value of the definition it computes here from now on
            g.startup_pending.borrow_mut().remove(n);
            if compute {
                evaluate(n, substituting);
            }
        }
    };
    run(&ext);
    if !option_scopes.is_empty() {
        run_option_startup(g, option_scopes, opt_gens);
    }
    run(&root);
    g.startup_pending.borrow_mut().clear();
    Ok(per_use)
}

/// The refusals of substitutions above constant level that print or touch a file for a
/// constant the spec reads, which TLC computes anew at each use. They stand only once
/// `check_substitutes` finds TLC accepts the substitution, since one TLC cannot compute at
/// startup, such as `PrintT(x)`, is TLC's own error first
#[must_use]
struct PerUseRefusals(Vec<String>);

impl PerUseRefusals {
    /// Refuses the model by the first of them, if any
    fn check(self) -> Result<()> {
        match self.0.into_iter().next() {
            Some(m) => Err(eyre!(m)),
            None => Ok(()),
        }
    }
}

/// One step of TLC's startup (`SpecProcessor.processConstantDefns`)
#[derive(Clone, Copy, Debug)]
enum StartupStep<'a> {
    /// The definition `by`, which the cfg substitutes for a constant: TLC computes it, and
    /// keeps its value, before the definitions of the module declaring the constant, whether
    /// or not the spec reads the constant
    Substitute { by: &'a str },
    /// The definition TLC computes in the place of one of a module's own: that one, or the
    /// definition the cfg replaces it by (`F <- G`). `compute` says whether the generator
    /// computes it now, as it prints, draws, touches a file or makes a string
    Define { name: &'a str, compute: bool },
}

/// TLC's startup over `of`, the modules of `modules` it reaches in turn: for each, the
/// definitions the cfg substitutes for the constants it declares, then its definitions
/// without parameters, through any cfg override of each, a value (`F = v`) leaving nothing
/// to compute. TLC computes a module's substitutions in the order of SANY's table of names,
/// which neither the spec nor the cfg sets, so two of a module's whose effects or strings
/// show their order are refused; it computes one for a constant an extended module declares
/// again for each module extending it, so one with effects there is refused too. A
/// substitution that reads, writes or prints is refused where the spec reads its constant,
/// and so is a constant replacement of a definition (`F <- G`) where the spec reads `F`:
/// TLC computes the constant or `F` anew at each use while keeping the replacement's first
/// value, which the generator, keeping one value for both, does not follow. Computing one
/// that only reads files the spec never changes again shows nothing (`shows_when_repeated`),
/// so neither refusal applies to it. A substitution
/// is computed in its place whatever its level, as TLC tries each; the per-use refusal of
/// one above constant level goes to `per_use`, which stands after `check_substitutes`
fn startup_plan<'g>(
    g: &'g Gen<'_>,
    modules: &'g [Module],
    of: &'g [Module],
    per_use: &mut PerUseRefusals,
) -> Result<Vec<StartupStep<'g>>, String> {
    let (mut seen, mut strings) = (HashMap::new(), HashMap::new());
    let mut io = HashMap::new();
    let mut steps = Vec::new();
    let root = modules.last().map(|m| m.name.as_str());
    let mut used: Option<BTreeSet<&str>> = None;
    let mut writes = None;
    for m in of {
        let mut subs = Vec::new();
        for c in &m.constants {
            let first = modules.iter().find(|x| x.constants.contains(c));
            let Some(by) = g.subst.get(c.as_str()) else {
                continue;
            };
            // a replacement the cfg gives a value is that value, whatever its body
            if !first.is_some_and(|x| x.name == m.name)
                || g.consts.contains_key(by.as_str())
                || !g.defs.get(by.as_str()).is_some_and(|d| d.params.is_empty())
            {
                continue;
            }
            // TLC computes a substitution here whatever its level, so one above constant
            // level that still evaluates, as `IF TRUE THEN "a" \o "a" ELSE x` does, prints
            // and interns in this place; one that fails is refused by `check_substitutes`
            let effects = reach(by, g, &mut seen).0;
            let shows = effects || makes_strings(by, g, &mut strings);
            if effects
                && Some(m.name.as_str()) != root
                && shows_when_repeated(by, g, &mut writes, modules)
            {
                return Err(format!(
                    "the cfg substitutes {by}, which prints, draws, writes a file or reads one the spec may change, for the constant {c} of the extended module {}, which TLC computes again for each module extending it",
                    m.name
                ));
            }
            if touches_io(by, g, &mut io) && shows_when_repeated(by, g, &mut writes, modules) {
                let used = used.get_or_insert_with(|| names_read(g, modules));
                if used.contains(c.as_str()) {
                    let m = format!(
                        "the cfg substitutes {by}, which prints, writes a file or reads one the spec may change, for the constant {c}, which TLC computes anew at each use while it keeps {by}'s first value"
                    );
                    if g.defs
                        .get(by.as_str())
                        .is_some_and(|d| above_constant(g, &d.body, &mut HashSet::new()))
                    {
                        per_use.0.push(m);
                    } else {
                        return Err(m);
                    }
                }
            }
            subs.push((c.as_str(), by.as_str(), shows));
        }
        if let [(a, x, _), (b, y, _), ..] = subs
            .iter()
            .filter(|s| s.2)
            .copied()
            .collect::<Vec<_>>()
            .as_slice()
        {
            return Err(format!(
                "the cfg substitutes {x} for the constant {a} and {y} for {b}, which print, draw, touch a file or make strings, and which TLC computes in the order of SANY's table of names rather than the spec's or the cfg's"
            ));
        }
        steps.extend(
            subs.iter()
                .map(|&(_, by, _)| StartupStep::Substitute { by }),
        );
        for d in &m.defs {
            // a definition a later module overrides is not the one TLC computes under its name,
            // and a theorem's or assumption's statement is no operator definition, which alone
            // TLC computes
            if !d.params.is_empty()
                || !g.defs.get(&d.name).is_some_and(|x| std::ptr::eq(*x, &**d))
                || is_statement(m, d)
            {
                continue;
            }
            let name = match g.subst.get(&d.name) {
                _ if g.consts.contains_key(&d.name) => continue,
                Some(by) if g.defs.get(by.as_str()).is_some_and(|x| x.params.is_empty()) => {
                    by.as_str()
                }
                Some(_) => continue,
                None => d.name.as_str(),
            };
            let (effects, state) = reach(name, g, &mut seen);
            // TLC keeps the replacement's value on the replacement alone, so each use of
            // the replaced name computes its body anew, printing or reading the file again,
            // while the generator reads the value it kept
            if name != d.name
                && !state
                && touches_io(name, g, &mut io)
                && shows_when_repeated(name, g, &mut writes, modules)
            {
                let used = used.get_or_insert_with(|| names_read(g, modules));
                if used.contains(d.name.as_str()) {
                    return Err(format!(
                        "the cfg replaces {} by {name}, which prints, writes a file or reads one the spec may change, and TLC computes {name} anew at each use of {} while it keeps {name}'s first value",
                        d.name, d.name
                    ));
                }
            }
            let compute = !state && (effects || makes_strings(name, g, &mut strings));
            steps.push(StartupStep::Define { name, compute });
        }
    }
    Ok(steps)
}

/// Whether `d` of module `m` is a named theorem's statement, `T!:`, the name `T` that reads
/// it, a named assumption, or a subexpression selection (`T!1`, `A!1`, `Op!1`, ...) lowered
/// from one, none of which is an operator definition TLC computes at startup
fn is_statement(m: &Module, d: &Def) -> bool {
    use warpspec_syntax::lower::THEOREM_STATEMENT;
    let is_thm = |name: &str| {
        m.defs
            .iter()
            .any(|t| t.name == format!("{name}{THEOREM_STATEMENT}"))
    };
    let is_assume = |name: &str| m.assumes.iter().any(|a| a.name.as_deref() == Some(name));
    if d.name.ends_with(THEOREM_STATEMENT)
        || is_assume(&d.name)
        || m.defs
            .iter()
            .any(|t| t.name == format!("{}{THEOREM_STATEMENT}", d.name) && t.body == d.body)
    {
        return true;
    }
    let mut rest = d.name.as_str();
    while let Some((prefix, _)) = rest.rsplit_once('!') {
        if is_thm(prefix) || is_assume(prefix) || m.defs.iter().any(|x| x.name == prefix) {
            return true;
        }
        rest = prefix;
    }
    false
}

/// The names the definitions and ASSUMEs of `modules` read, and those the cfg names for TLC
/// to evaluate
fn names_read<'m>(g: &'m Gen<'_>, modules: &'m [Module]) -> BTreeSet<&'m str> {
    let mut names: BTreeSet<&str> = g.cfg_named.iter().map(String::as_str).collect();
    for m in modules {
        for d in &m.defs {
            idents(&d.body, &mut names);
        }
        for a in &m.assumes {
            idents(&a.expr, &mut names);
        }
    }
    names
}

/// Whether the definition named `n` may print or read or write a file as it is computed,
/// through every name its body uses: one of `ACTS` but the draws
fn touches_io(n: &str, g: &Gen, seen: &mut HashMap<String, bool>) -> bool {
    reaches_act(n, g, seen, |a| {
        ACTS.contains(&a).then(|| !a.contains("Random"))
    })
}

/// Whether TLC computing the definition named `n` once more may show: it prints, draws,
/// reads the clock, writes a file, or reads one the spec may change (`changes_files`). One
/// that only reads files the spec never changes gives the same value and leaves no mark each
/// time TLC computes it, so the generator's one computation stands for all of them
fn shows_when_repeated(n: &str, g: &Gen, writes: &mut Option<bool>, modules: &[Module]) -> bool {
    let shows = |a: &str| ACTS.contains(&a).then(|| !READS.contains(&a));
    let reads = |a: &str| ACTS.contains(&a).then(|| READS.contains(&a));
    reaches_act(n, g, &mut HashMap::new(), shows)
        || (reaches_act(n, g, &mut HashMap::new(), reads)
            && *writes.get_or_insert_with(|| changes_files(g, modules)))
}

/// Whether TLC may write a file or start a process as it checks the spec: whether a
/// definition without parameters of `modules`, which TLC computes at startup, an ASSUME, or a
/// name the cfg gives TLC to evaluate reaches one of `CHANGES_FILES`, under any qualifier
fn changes_files(g: &Gen, modules: &[Module]) -> bool {
    let mut roots: BTreeSet<&str> = g.cfg_named.iter().map(String::as_str).collect();
    for m in modules {
        roots.extend(
            m.defs
                .iter()
                .filter(|d| d.params.is_empty())
                .map(|d| d.name.as_str()),
        );
        for a in &m.assumes {
            idents(&a.expr, &mut roots);
        }
    }
    let mut seen = HashMap::new();
    roots.iter().any(|n| {
        reaches_act(n, g, &mut seen, |a| {
            CHANGES_FILES
                .contains(&a.rsplit('!').next().unwrap_or(a))
                .then_some(true)
        })
    })
}

/// Whether the definition named `n` reaches, through every name its body uses, one of TLC's
/// own operators that `act` says it reaches: `act` names those it decides, and whether each
/// counts
fn reaches_act(
    n: &str,
    g: &Gen,
    seen: &mut HashMap<String, bool>,
    act: fn(&str) -> Option<bool>,
) -> bool {
    if let Some(&r) = seen.get(n) {
        return r;
    }
    // TLC holds the value the cfg gives a name, and computes the replacement it names
    if g.consts.contains_key(n) && !g.vars.iter().any(|v| v == n) {
        return false;
    }
    if let Some(r) = g.subst.get(n).filter(|r| *r != n) {
        seen.insert(n.to_string(), false);
        let to = reaches_act(r, g, seen, act);
        seen.insert(n.to_string(), to);
        return to;
    }
    // TLC's own operator, as `reach` reads it
    let tlcs = !(STANDARD_OPS.contains(&n) && g.defs.contains_key(n));
    if tlcs && let Some(r) = act(n) {
        return r;
    }
    let Some(d) = g.defs.get(n) else {
        return false;
    };
    seen.insert(n.to_string(), false);
    let mut names = BTreeSet::new();
    idents(&d.body, &mut names);
    let r = names.iter().any(|m| reaches_act(m, g, seen, act));
    seen.insert(n.to_string(), r);
    r
}

/// The operators TLC's Java implements that make a string value, which TLC interns
const STRING_JAVA: &[&str] = &[
    "Json!ToJson",
    "Json!ToJsonArray",
    "Json!ToJsonObject",
    "CBOR!FromCBOR",
];

/// Whether the definition named `n` may make a string as it is computed: through every name
/// its body uses, a `\o`, `ToString` or one of `STRING_JAVA`
fn makes_strings(n: &str, g: &Gen, seen: &mut HashMap<String, bool>) -> bool {
    if let Some(&r) = seen.get(n) {
        return r;
    }
    // TLC holds the value the cfg gives a name, and computes the replacement it names
    if g.consts.contains_key(n) {
        return false;
    }
    if let Some(r) = g.subst.get(n).filter(|r| *r != n) {
        seen.insert(n.to_string(), false);
        let made = makes_strings(r, g, seen);
        seen.insert(n.to_string(), made);
        return made;
    }
    let Some(d) = g.defs.get(n) else {
        return n == "ToString";
    };
    // a recursive definition makes what it makes without itself
    seen.insert(n.to_string(), false);
    fn here(a: &Ast) -> bool {
        let made = match a {
            Ast::Bin("\\o", ..) => true,
            Ast::Ident(x) | Ast::Apply(x, _) if x == "ToString" => true,
            Ast::Apply(x, args) if x == bundled::JAVA_OVERRIDE => {
                matches!(args.first(), Some(Ast::Str(op)) if STRING_JAVA.contains(&op.as_str()))
            }
            _ => false,
        };
        made || warpspec_syntax::lower::children(a).into_iter().any(here)
    }
    let mut names = BTreeSet::new();
    idents(&d.body, &mut names);
    let r = here(&d.body) || names.iter().any(|m| makes_strings(m, g, seen));
    seen.insert(n.to_string(), r);
    r
}

/// Checks the ASSUMEs of the root module and of those it extends, as TLC does before it
/// computes a state (it skips those of instantiated modules). One that stages to FALSE is
/// refused with TLC's words; so is one whose evaluation fails as TLC's does. Any other ASSUME
/// the generator cannot evaluate, such as one calling an operator TLC implements in Java that
/// the generator does not reproduce, refuses the model as unsupported, since a search that ran
/// without it could pass where TLC fails
fn check_assumes<'a>(
    g: &Gen<'a>,
    modules: &'a [Module],
    option_scopes: &'a [OptionScope],
    opt_gens: &mut [Gen<'a>],
) -> Result<()> {
    run_startup(g, modules, option_scopes, opt_gens)?.check()?;
    check_assumes_only(g, modules)
}

/// Evaluates each ASSUME of `modules` once startup constant definitions have run
fn check_assumes_only(g: &Gen<'_>, modules: &[Module]) -> Result<()> {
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
                Ok(V::C(CV::Bool(true))) => {
                    g.promote_unconditional_fn_norms(&cx);
                    continue;
                }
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

/// The operators of `ACTS` that only read a file, giving the same value each time while the
/// file is unchanged
const READS: &[&str] = &[
    "JsonDeserialize",
    "ndJsonDeserialize",
    "Deserialize",
    "CSVRead",
    "CSVRecords",
    "CBORDeserialize",
];

/// The operators of TLC's Java that write a file or start a process, which may write one
const CHANGES_FILES: &[&str] = &[
    "JsonSerialize",
    "ndJsonSerialize",
    "CSVWrite",
    "CSVWriteRecord",
    "IOSerialize",
    "Serialize",
    "CBORSerialize",
    "SVGSerialize",
    "IOExec",
    "IOEnvExec",
    "IOExecTemplate",
    "IOEnvExecTemplate",
];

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

/// Whether the definition named `n` reaches an operator in ACTS, and whether it reaches
/// one that is not at constant level, as TLC bounds a level (`getLevelBound`): through every
/// name its body and its calls' arguments use, whether or not the callee reads them, and
/// through a prime, UNCHANGED, `\cdot`, ENABLED or temporal form, which TLC counts above
/// constant level even on a constant
fn reach(n: &str, g: &Gen, seen: &mut HashMap<String, (bool, bool)>) -> (bool, bool) {
    if let Some(r) = seen.get(n) {
        return *r;
    }
    // TLC holds the value the cfg gives a name, and computes the replacement it names
    if g.consts.contains_key(n) && !g.vars.iter().any(|v| v == n) {
        return (false, false);
    }
    if let Some(r) = g.subst.get(n).filter(|r| *r != n) {
        seen.insert(n.to_string(), (false, false));
        let to = reach(r, g, seen);
        seen.insert(n.to_string(), to);
        return to;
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

/// `--workers`: TLC's worker count, a Java int of at least 1
fn parse_workers(s: &str) -> std::result::Result<const_eval::Workers, String> {
    s.parse::<u64>()
        .ok()
        .and_then(const_eval::Workers::new)
        .ok_or_else(|| format!("expected a worker count from 1 to 2147483647, not {s:?}"))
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
fn check_no_behavior(modules: &[Module], cfg: &cfg::Base, skipped: &[String]) -> Result<()> {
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
    check_constants(modules, cfg)
}

/// Checks that the cfg gives every constant of the root module and the modules it extends a
/// value, a replacement or a table, as TLC requires before it checks anything; `subst`
/// checks the substitutions themselves
fn check_constants(modules: &[Module], cfg: &cfg::Base) -> Result<()> {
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
    Ok(())
}

/// Refuses a cfg constant holding a set TLC cannot sort, such as `{1_x, 2_x}`: TLC normalizes
/// every cfg value before it evaluates anything, so it stops there, used or not, while the
/// search would go on from values TLC never reaches
fn refuse_unsortable_cfg_sets(g: &Gen, cfg: &cfg::Base) -> Result<()> {
    fn stops(c: &CV, ord: &stage::TlcOrder) -> bool {
        match c {
            CV::Set(xs) => xs.iter().any(|x| stops(x, ord)) || stage::sort_stops(xs, ord),
            CV::Tup(xs) => xs.iter().any(|x| stops(x, ord)),
            _ => false,
        }
    }
    for (n, v) in &cfg.constants {
        if stops(&cfg_cv(v), &g.order) {
            bail!(
                "the cfg's value of {n}, {v}, holds a set TLC cannot sort, which stops TLC at startup"
            );
        }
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
    /// The successor's values as a trace prints them, staged before they are packed, for a
    /// trace that ends at a successor this slot built and never packed: one CONSTRAINT or
    /// ACTION_CONSTRAINT prunes with a check that fails, or one whose evaluation raised an
    /// error TLC stops on. None for a slot that builds no such successor
    pub shown: Option<ShownSuccessor>,
    /// The CONSTRAINT conjuncts not compiled into bounds, staged over the successor's values
    /// before they are packed; None where they hold on every successor the slot builds
    pub constraint: Option<SlotConstraint>,
    /// Where the ACTION_CONSTRAINT's checks start in `cx.checks`: TLC evaluates it only on a
    /// successor the CONSTRAINT keeps, so its errors come after the CONSTRAINT's pruning
    pub ac_from: usize,
    /// Where the checks of fingerprinting the successor start and end in `cx.checks`, at or
    /// after `ac_from`: TLC evaluates a lazy `\cap` or `\` a successor holds only when it
    /// fingerprints a successor both constraints keep, so their errors come after all pruning
    pub fp_from: usize,
    pub fp_to: usize,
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
}

/// A successor a slot builds as a trace prints it, from the values the slot computes rather
/// than its packed form, since one a CONSTRAINT or ACTION_CONSTRAINT stops at need not fit
/// the layout
pub struct ShownSuccessor {
    /// Each variable's value, every runtime set literal placed in a universe so its members
    /// print once and in order, or why it cannot be printed, which costs only a trace ending
    /// in this successor
    pub vars: BTreeMap<String, Result<V, String>>,
    /// The slot's statements, then those `vars` add, which only the trace module runs
    pub stmts: Vec<stage::Stmt>,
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

/// An initial state the CONSTRAINT prunes that fails a check TLC makes on it
#[derive(Clone, Debug)]
pub struct InitPruned {
    pub fail: InitFail,
    /// Its place in Init's order: how many initial states Init generated before it
    pub at: u32,
    /// The state's values in layout order, for the counterexample trace
    pub vals: Vec<CV>,
}

pub struct Model {
    /// Orders names as TLC does for as long as the model is used, as it is emitted too
    /// (`cv::NameOrder`)
    pub names: cv::NameOrder,
    pub layout: Layout,
    pub init: Vec<Vec<u64>>,
    /// The place in Init's order of each of `init`'s states: how many distinct states Init
    /// generated before it, which orders them with `init_pruned` and Init's effects as TLC
    /// checks them
    pub init_at: Vec<u32>,
    pub init_generated: usize,
    /// The distinct views among `init`'s states under the cfg's VIEW, which the search keeps
    /// one state of each; `init.len()` without one
    pub init_views: usize,
    /// The initial states the CONSTRAINT prunes that fail a check TLC makes on them. A state
    /// failing several invariants has one entry for each, its first failure first
    pub init_pruned: Vec<InitPruned>,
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
    /// The SPECIFICATION has no `[][Next]_v`, so Next's one slot raises TLC's
    /// TLC_STATES_AND_NO_NEXT_ACTION on the first state the search expands, which warpspec
    /// reports with TLC's message rather than as an error computing a successor
    pub no_next_action: bool,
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
    /// Global cached functions unconditionally normalized whenever this VIEW is fingerprinted
    pub(crate) fn_always: Vec<stage::CacheId>,
    /// Global cached functions conditionally normalized by this VIEW
    pub(crate) fn_cond: Vec<stage::CacheId>,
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

/// The error and overflow checks of one invariant, raised in `checks` in the order TLC
/// evaluates it. `invariants_hold` tests every overflow before any error, so an overflow
/// raised after errors fails only where those errors hold, and a check after one that stops
/// TLC wherever it is reached, which TLC never makes, is left out
fn invariant_checks(checks: &[(String, stage::Kind)]) -> (Vec<String>, Vec<String>) {
    let (mut errors, mut overflows) = (Vec::<String>::new(), Vec::new());
    for (c, k) in checks {
        match k {
            stage::Kind::Error(_) | stage::Kind::Assert => errors.push(format!("({c})")),
            _ if errors.is_empty() => overflows.push(format!("({c})")),
            _ => overflows.push(format!("(!({}) || ({c}))", errors.join(" && "))),
        }
        if c == "false" && matches!(k, stage::Kind::Error(_)) {
            break;
        }
    }
    (errors, overflows)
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
    /// with the names TLC reports them by; `inner` is the innermost definition holding `a`,
    /// and `depth` how many conjunctions and names deep `a` is, past which a recursive
    /// definition is left to the liveness split, which refuses it
    fn boxed_state_preds(
        &self,
        inner: &str,
        a: &'a Ast,
        out: &mut Vec<(String, &'a Ast)>,
        depth: u32,
    ) -> bool {
        if depth > 64 {
            return false;
        }
        match a {
            Ast::And(xs) => xs
                .iter()
                .all(|x| self.boxed_state_preds(inner, x, out, depth + 1)),
            Ast::Temporal("[]", xs) if xs.len() == 1 => {
                // TLC checks `[][]P`, also through a name such as `Q == []P` in `[]Q`,
                // through its tableau as it expands each state, which the liveness split
                // refuses
                let (_, x) = self.unfold_named(inner, &xs[0]);
                if self.temporal(x) || !self.is_primeless(&xs[0], &None) {
                    return false;
                }
                out.push((liveness::always_name(inner, &xs[0]).to_string(), &xs[0]));
                true
            }
            Ast::Ident(_) => {
                let (def, x) = self.unfold_named(inner, a);
                !std::ptr::eq(x, a) && self.boxed_state_preds(&def, x, out, depth + 1)
            }
            _ => false,
        }
    }

    /// [`Self::unfold`], with the name of the last definition it unfolded, else `name`
    fn unfold_named(&self, name: &str, a: &'a Ast) -> (String, &'a Ast) {
        let (mut name, mut a) = (name.to_string(), a);
        for _ in 0..64 {
            match a {
                Ast::Ident(n) if !self.vars.contains(n) => {
                    let n = self.subst.get(n).map_or(n.as_str(), String::as_str);
                    match self.defs.get(n) {
                        Some(d) if d.params.is_empty() => (name, a) = (n.to_string(), &d.body),
                        _ => break,
                    }
                }
                _ => break,
            }
        }
        (name, a)
    }

    /// The definition the name `a` of an operator without parameters stands for, or the one the
    /// cfg puts in its place (`Q <- R`)
    fn unfold_once(&self, a: &'a Ast) -> Option<&'a Ast> {
        match a {
            Ast::Ident(n) if !self.vars.contains(n) => {
                let n = self.subst.get(n).map_or(n.as_str(), String::as_str);
                self.defs
                    .get(n)
                    .filter(|d| d.params.is_empty())
                    .map(|d| &d.body)
            }
            _ => None,
        }
    }

    /// `a` with the name of an operator without parameters replaced by its definition, or by
    /// the definition the cfg puts in its place (`Q <- R`), until it is no such name
    fn unfold(&self, a: &'a Ast) -> &'a Ast {
        let mut a = a;
        // a bound, since a definition may name itself only through RECURSIVE, which needs
        // parameters, but a cycle must not hang the generator
        for _ in 0..64 {
            match self.unfold_once(a) {
                Some(b) => a = b,
                None => break,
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

    /// The members of a SYMMETRY set with fewer than two, which TLC warns of and checks
    /// without symmetry, or `None` when it has two or more; `Permutations(S)` is listed only
    /// for S of at most one element
    fn sym_few(&self, env: &Env<'a>, a: &'a Ast) -> std::result::Result<Option<Vec<CV>>, String> {
        let listed = |a: &'a Ast| -> std::result::Result<Option<Vec<CV>>, String> {
            match self.ev(&mut Cx::default(), env, a)? {
                V::C(s) => {
                    let xs = s.elems()?;
                    Ok((xs.len() < 2).then_some(xs))
                }
                v => Err(format!("not a constant set of permutations: {v:?}")),
            }
        };
        match a {
            Ast::Bin("\\cup", l, r) => {
                let (Some(l), Some(r)) = (self.sym_few(env, l)?, self.sym_few(env, r)?) else {
                    return Ok(None);
                };
                let mut all = l;
                all.extend(
                    r.into_iter()
                        .filter(|x| !all.contains(x))
                        .collect::<Vec<_>>(),
                );
                Ok((all.len() < 2).then_some(all))
            }
            Ast::Apply(p, args) if p == "Permutations" && args.len() == 1 => {
                match self.ev(&mut Cx::default(), env, &args[0])? {
                    V::C(s) if s.elems()?.len() >= 2 => Ok(None),
                    V::C(_) => listed(a),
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
                self.sym_few(env, &self.defs[n.as_str()].body)
            }
            _ => listed(a),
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
                let v = self.ev(&mut Cx::default(), env, &args[0])?;
                match self.const_cv(&v) {
                    Some(s) => {
                        out.extend(sym::generators(&s.elems()?)?);
                        Ok(())
                    }
                    None => Err(format!("Permutations of a non-constant set {v:?}")),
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
            _ => {
                let v = self.ev(&mut Cx::default(), env, a)?;
                match self.const_cv(&v) {
                    Some(s) => {
                        for f in s.elems()? {
                            out.push(sym::from_fun(&f)?);
                        }
                        Ok(())
                    }
                    None => Err(format!("not a constant set of permutations: {v:?}")),
                }
            }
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
                    Ok(val) if let Some(k) = self.const_cv(&val) => {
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
    let mut seen = stage::Seen::default();
    for pass in 0.. {
        cv::UNDECIDED_ORDER.with(|u| u.take());
        cv::reset_empty_read();
        stage::SITES.with(|t| *t.borrow_mut() = Default::default());
        stage::reset_word_helpers();
        promoted.clear();
        let staged = Rc::new(RefCell::new(seen.clone()));
        let mut init_seen = None;
        let res =
            compile_staged(args, extra, reach, promoted, &staged, &mut init_seen).map_err(|e| {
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
        // an intermediate widening round, a promoted leaf, or a temporaries-cap retry discards
        // this pass's result regardless, so skip settling `seen` until the round settles
        let will_widen = stage::WIDEN.with(|w| {
            w.borrow()
                .iter()
                .any(|(t, x)| !extra.get(t).is_some_and(|s| s.contains(x)))
        });
        let will_retry_loops = !args.member_loops
            && stage::UNROLLED_MEMBERS.with(|u| u.get())
            && res
                .as_ref()
                .is_err_and(|e| format!("{e}").contains("temporaries"));
        if will_widen || !promoted.is_empty() || will_retry_loops {
            return res;
        }
        // when nothing before Init finished read `seen`, `untracked` or `EMPTY_FORMS`,
        // Next/invariants/liveness already ran with Init's forms in place
        if let Some(after_init) = init_seen {
            seen = after_init;
        }
        // a pass reads each place as holding the forms the one before saw stored there, so
        // its model, or the error it stopped on, is TLC's only once staging sees no form it
        // did not read
        if !seen.merge(&staged.borrow()) {
            return res;
        }
        // each pass that changes adds at least one form at a place or to what was packed, so
        // a model whose places keep growing is refused rather than staged forever
        let bound = MIN_RESTAGES + 3 * (seen.places.len() + 1);
        if pass >= bound {
            bail!(
                "the forms of empty functions stored in the state did not settle after {bound} staging passes"
            );
        }
    }
    unreachable!()
}

/// Passes staging may take to settle the forms of empty functions beyond one per form it can
/// add (see `compile`)
const MIN_RESTAGES: usize = 4;

/// The spec loaded and checked, and the cfg read, before anything is staged
struct Front {
    modules: Vec<Module>,
    /// External `-postCondition MOD!OP` modules (outside `modules`) in their own scopes
    option_scopes: Vec<OptionScope>,
    uses: Uses,
    skipped: Vec<String>,
    cfg: cfg::Base,
    scoped_values: Vec<cfg::ScopedValue>,
    cdot: bool,
    /// The level SANY gave each definition in the root module's scope
    levels: HashMap<String, Level>,
    /// SANY's parameters of the body of each definition without parameters in the root
    /// module's scope
    all_params: HashMap<String, Vec<String>>,
    /// The definition the cfg's VIEW names (through a `<-`) as its module wrote it: TLC
    /// takes the view's body from there, past the cfg's module-scoped overrides
    view_written: Option<Rc<Def>>,
    /// The definition each `-postCondition` names as its module wrote it, past the cfg's
    /// module-scoped override of that definition, in the command line's order
    postconditions_written: Vec<Option<Rc<Def>>>,
    /// The definitions of the cfg's INIT, NEXT, INVARIANT, PROPERTY and CONSTRAINT as their
    /// module wrote them, where a module-scoped override replaces the body every use reads
    /// but not the one TLC checks the cfg entry from
    cfg_written: HashMap<String, Rc<Def>>,
    /// Parsed AST modules for on-demand source span resolution of tableau errors
    parsed: HashMap<String, Rc<warpspec_syntax::ast::Module>>,
    /// The order TLC sorts strings and model values in
    order: stage::TlcOrder,
    /// Orders every value made on this thread by `order` until the generation drops it
    name_order: cv::NameOrder,
    /// The constant function each cfg table `F(a, b) = v` became, by its constant's name
    tables: Vec<(String, CV)>,
    /// The cfg's value TLC holds for each declared constant or definition, through `<-`,
    /// which it reads in place of the name: one other than TRUE for an INVARIANT or PROPERTY
    /// is refused where TLC reaches the name, as is a conjunct of a PROPERTY not TRUE
    held: HashMap<String, cfg::Value>,
    /// LHS names of unscoped `x <- y` where `y` is a built-in constant (`TRUE`, `FALSE`,
    /// `BOOLEAN`, `STRING`), which TLC holds as a value in `defns` rather than an OpDefNode
    builtin_substs: HashSet<String>,
    /// The names in the root's scope whose definition a module-scoped override replaces,
    /// which TLC checks on states rather than at startup
    root_overridden: HashSet<String>,
    /// Names that hold a standard Java method in TLC's top-level cfg `defns` table
    java_methods: HashMap<String, String>,
    /// Definitions in the root scope written in an unlowered non-Java module
    skipped_defs: HashMap<String, String>,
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
    // every value made from here on, the cfg's included, takes TLC's order of the names
    let order = tlc_order(args, &sources);
    let name_order = order.install();
    let cfg::Cfg {
        base: mut cfg,
        scoped_values,
    } = parsed.lower()?;
    load(&sources, &name, &mut modules, &mut uses, &mut skipped)?;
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
    let option_scopes = load_option_scopes(args, &sources, &modules, &uses)?;
    check_symbol_spellings(&cfg)?;
    let scopes = subst::Scopes::new(&sources.modules, &sources.standard, &name);
    scopes.check(&cfg).map_err(config_error)?;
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
    let reached = body_overrides(&scopes, &scoped_values, &cfg.scoped_substitutions)?;
    // the names of the root's scope whose definition a module-scoped override reaches, through
    // any body it reads, and no unscoped one sets, which TLC checks on states rather than at
    // startup
    let root_overridden: HashSet<String> = reached
        .iter()
        .map(|(_, o)| o.name())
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
    let cfg_written: HashMap<String, Rc<Def>> = cfg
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
    let winners = body_overrides(&scopes, &scoped_values, &cfg.scoped_substitutions)?;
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
    // the others read the body every override leaves, found where `MOD!OP` names it: the
    // spec's modules or the module's own scope beside the root, which no override reaches
    let postconditions_written: Vec<Option<Rc<Def>>> = postconditions_written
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
            let key = CV::Tup(args.iter().map(cfg_cv).collect());
            (key, cfg_cv(v))
        });
        // the sort is stable and keeps the first of equal keys, so the first entry wins, as in TLC
        tables.push((cfg::table_name(&t.name), CV::fun(graph.collect())));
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
            *d = Rc::new(Def {
                name: d.name.clone(),
                params: d.params.clone(),
                op_arity: d.op_arity.clone(),
                body: Ast::Ident(name.clone()),
            });
        }
        // a standard operator the root module's scope holds, such as Len, which no loaded
        // definition writes: a definition of the root module reading the value replaces it
        let standard =
            !found && !modules.iter().any(|m| m.constants.contains(n)) && scopes.root_defines(n);
        if standard && let Some(root) = modules.last_mut() {
            let k = scopes.arity(None, n).unwrap_or(0);
            let def = format!("{name}/{k}");
            root.defs.push(Rc::new(Def {
                name: def.clone(),
                op_arity: vec![0; k],
                params: (0..k).map(|i| format!("a{i}")).collect(),
                body: Ast::Ident(name.clone()),
            }));
            standard_values.push((n.clone(), def));
            found = true;
        }
        if found {
            tables.push((name, cfg_cv(v)));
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
    if let (Some(v), Some(s)) = (&cfg.view, &cfg.symmetry) {
        // TLC hashes the view of the least state of each orbit in its own value order, while
        // `canon` takes the least packed image, so the two can collapse different orbits
        bail!(
            "VIEW {v} together with SYMMETRY {s} is not supported: TLC fingerprints the view of each orbit's least state in its value order, which the generator's symmetry reduction does not reproduce"
        );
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
        name_order,
        tables,
        held,
        builtin_substs,
        root_overridden,
        java_methods,
        skipped_defs,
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
        seed: match (args.seed, args.picked_seed) {
            (Some(s), _) => const_eval::Seed::Given(s),
            (None, Some(s)) => const_eval::Seed::Picked(s),
            (None, None) => const_eval::Seed::Random,
        },
        fingerprint: args.fp.map(|i| fp64::POLYS[usize::from(i)]),
        workers: args.workers,
        deadlock: cfg.check_deadlock && !args.no_deadlock,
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
        max_set_size: args.max_set_size.max(1),
        effects: if args.no_effects {
            const_eval::Effects::Withhold
        } else {
            const_eval::Effects::Perform
        },
        mode: match args.simulate_depth {
            Some(depth) => const_eval::RunMode::Simulate {
                num: args.simulate_num,
                depth,
            },
            None => const_eval::RunMode::Bfs,
        },
        jvm: jvm_properties(args)?,
        tlc_ints: args.tlc_ints,
    })
}

/// CLI selector for [`const_eval::JvmProfile`]
#[derive(Clone, Copy, Debug, Default, clap::ValueEnum)]
enum JvmProfileArg {
    #[default]
    Native,
    Java,
}

impl From<JvmProfileArg> for const_eval::JvmProfile {
    fn from(arg: JvmProfileArg) -> Self {
        match arg {
            JvmProfileArg::Native => Self::Native,
            JvmProfileArg::Java => Self::Java,
        }
    }
}

/// The Java system properties `args` gives (`--jvm-profile` and `--jvm-property`)
fn jvm_properties(args: &Args) -> Result<const_eval::JvmProperties> {
    const_eval::JvmProperties::parse(
        args.jvm_profile.into(),
        args.jvm_property.iter().map(String::as_str),
    )
    .map_err(|m| eyre!(m))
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
    tables: &'c [(String, CV)],
    /// Names that hold a standard Java method in TLC's top-level cfg `defns` table
    java_methods: HashMap<String, String>,
    /// Definitions in the root scope written in an unlowered non-Java module
    skipped_defs: HashMap<String, String>,
}

/// The stager over `modules`, with the cfg's constants and substitutions
fn new_gen<'a>(
    modules: &'a [Module],
    uses: &mut Uses,
    cfg: &cfg::Base,
    values: CfgValues<'_>,
    cdot: bool,
    order: stage::TlcOrder,
    builtins: Rc<const_eval::Builtins>,
) -> Gen<'a> {
    let CfgValues {
        scoped: scoped_values,
        tables,
        java_methods,
        skipped_defs,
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
        branch_stmt_cap: std::cell::Cell::new(stage::MAX_BRANCH_STMTS),
        branch_work: std::cell::Cell::new(0),
        over_cap: std::cell::Cell::new(false),
        unroll_sites: Default::default(),
        in_family_trial: std::cell::Cell::new(false),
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
            .chain(tables.iter().cloned())
            .collect(),
        subst: cfg.substitutions.iter().cloned().collect(),
        cfg_named: cfg.named().map(String::from).collect(),
        java_methods,
        skipped_defs,
        cfg_hidden: HashSet::new(),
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
        seen: Default::default(),
        untracked: stage::Repr::Tuple,
        read_seen: Default::default(),
        enum_repr: Default::default(),
        range_spaces: Default::default(),
        state_reads: Default::default(),
        guarded_code: Default::default(),
        resolving: Default::default(),
        subst_cycle: Default::default(),
        actions: Default::default(),
        dead_actions: Default::default(),
        forked_sets: Default::default(),
        quiet_sets: Default::default(),
        enabled_staged: Default::default(),
        var_doms: Default::default(),
        var_set_reps: Default::default(),
        var_nested_reps: Default::default(),
        memo_lazy: Default::default(),
        memo_origins: Default::default(),
        memo_filters: Default::default(),
        global_fn_norms: Default::default(),
        global_fn_lazy_used: Default::default(),
        const_fn_startup: Default::default(),
        lazy_global_reads: Default::default(),
        view_norms: None,
        quiet_mem: Default::default(),
        cont: Default::default(),
        enabled_sub: Default::default(),
        cdot,
        bits: Default::default(),
        rt: Default::default(),
        order,
        stops: Default::default(),
        builtins,
        unbound: Default::default(),
        seeds,
        sparse: Default::default(),
        startup: Vec::new(),
        startup_done: Default::default(),
        known: Default::default(),
        startup_pending: RefCell::default(),
        tlc_ints: false,
        has_view: cfg.view.is_some(),
        view_flat_vars: Default::default(),
        view_flat_deps: Default::default(),
        view_flat_flow: Default::default(),
        assigned_shortcut: true,
        expr_loc: None,
        shared_sets: act::shared::SharedSetUses::scan(modules, cfg),
    }
}

/// The stager for one external `-postCondition` module's isolated scope: only modules shared
/// with the spec's own module graph inherit the cfg's unscoped constants and substitutions;
/// constants declared only by external modules remain unbound, matching TLC
pub(crate) fn new_option_gen<'a>(
    opt: &'a OptionScope,
    spec_modules: &'a [Module],
    cfg: &cfg::Base,
    values: CfgValues<'_>,
    order: stage::TlcOrder,
    builtins: Rc<const_eval::Builtins>,
) -> Gen<'a> {
    // the root scope's Java-method and skipped-module names are the root's own, which a
    // module loaded beside it does not see
    let CfgValues {
        scoped: scoped_values,
        tables,
        ..
    } = values;
    let seeds = std::cell::RefCell::new(stage::dynv::Seeds::new(&order));
    let mut defs: HashMap<String, &'a Def> = HashMap::new();
    let mut vars = Vec::new();
    let mut shared_consts: HashSet<&str> = HashSet::new();
    let mut shared_names: HashSet<&str> = HashSet::new();
    for m in &opt.modules {
        let is_shared = opt.shared_modules.contains(&m.name);
        for d in &m.defs {
            defs.insert(d.name.clone(), &**d);
            if is_shared {
                shared_names.insert(d.name.as_str());
            }
        }
        if is_shared {
            for c in &m.constants {
                shared_consts.insert(c.as_str());
                shared_names.insert(c.as_str());
            }
        }
        vars.extend(m.variables.iter().cloned());
    }
    let subst: HashMap<String, String> = cfg
        .substitutions
        .iter()
        .filter(|(x, _)| shared_names.contains(x.as_str()))
        .cloned()
        .collect();
    // pull synthetic [cfg] defs installed on spec modules for shared substitutions/tables
    for y in subst.values() {
        if y.starts_with("[cfg]")
            && !defs.contains_key(y)
            && let Some(d) = spec_modules
                .iter()
                .flat_map(|m| &m.defs)
                .rfind(|d| d.name == *y)
        {
            defs.insert(d.name.clone(), &**d);
        }
    }
    let consts: HashMap<String, CV> = cfg
        .constants
        .iter()
        .filter(|(n, _)| shared_consts.contains(n.as_str()))
        .map(|(n, v)| (n.clone(), cfg_cv(v)))
        .chain(
            scoped_values
                .iter()
                .filter(|s| has_module(&opt.modules, &s.module))
                .map(|s| (cfg::value_name(&s.module, &s.name), cfg_cv(&s.value))),
        )
        .chain(
            tables
                .iter()
                .filter(|(n, _)| {
                    n.strip_prefix("[cfg]")
                        .is_some_and(|orig| shared_names.contains(orig))
                })
                .cloned(),
        )
        .collect();
    // constants declared only by non-shared option modules are never bound by the spec's cfg
    let unbound: HashSet<String> = opt
        .modules
        .iter()
        .filter(|m| !opt.shared_modules.contains(&m.name))
        .flat_map(|m| m.constants.iter())
        .filter(|c| {
            !consts.contains_key(c.as_str())
                && !defs.contains_key(c.as_str())
                && !subst.contains_key(c.as_str())
        })
        .cloned()
        .collect();
    let substituted: HashSet<&str> = subst.keys().map(String::as_str).collect();
    let scoped: HashSet<&str> = cfg
        .scoped_substitutions
        .iter()
        .filter(|(m, _, _)| has_module(&opt.modules, m))
        .map(|(m, _, _)| m.as_str())
        .chain(
            scoped_values
                .iter()
                .filter(|s| has_module(&opt.modules, &s.module))
                .map(|s| s.module.as_str()),
        )
        .collect();
    let natives = bundled::natives(&opt.modules, &opt.uses.builtin_text, &substituted, &scoped);
    let evaluated = bundled::builtins(&opt.modules, &opt.uses.builtin_text);
    let fresh_sets: HashMap<String, Rc<HashSet<String>>> = opt
        .modules
        .iter()
        .flat_map(|md| {
            md.defs
                .iter()
                .map(move |d| (md.name.clone(), d.name.clone()))
        })
        .filter_map(|k| {
            let set = opt.uses.fresh.get(&k)?;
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
        branch_stmt_cap: std::cell::Cell::new(stage::MAX_BRANCH_STMTS),
        branch_work: std::cell::Cell::new(0),
        over_cap: std::cell::Cell::new(false),
        unroll_sites: Default::default(),
        in_family_trial: std::cell::Cell::new(false),
        natives,
        evaluated,
        vars,
        consts,
        subst,
        cfg_named: cfg.named().map(String::from).collect(),
        abstract_vars: opt.uses.abstract_vars.clone(),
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
        forked_sets: Default::default(),
        quiet_sets: Default::default(),
        cont: Default::default(),
        cdot: opt.cdot,
        bits: Default::default(),
        rt: Default::default(),
        order,
        stops: Default::default(),
        builtins,
        unbound,
        seeds,
        sparse: Default::default(),
        startup: Vec::new(),
        startup_done: Default::default(),
        known: Default::default(),
        startup_pending: RefCell::default(),
        tlc_ints: false,
        // the root scope's Java-method and skipped-module names are the root's own
        java_methods: Default::default(),
        skipped_defs: Default::default(),
        cfg_hidden: HashSet::new(),
        seen: Default::default(),
        untracked: stage::Repr::Tuple,
        read_seen: Default::default(),
        enum_repr: Default::default(),
        enabled_staged: Default::default(),
        var_doms: Default::default(),
        var_set_reps: Default::default(),
        var_nested_reps: Default::default(),
        memo_lazy: Default::default(),
        memo_origins: Default::default(),
        memo_filters: Default::default(),
        global_fn_norms: Default::default(),
        global_fn_lazy_used: Default::default(),
        const_fn_startup: Default::default(),
        lazy_global_reads: Default::default(),
        view_norms: None,
        quiet_mem: Default::default(),
        enabled_sub: Default::default(),
        has_view: cfg.view.is_some(),
        view_flat_vars: Default::default(),
        view_flat_deps: Default::default(),
        view_flat_flow: Default::default(),
        assigned_shortcut: true,
        expr_loc: None,
        shared_sets: act::shared::SharedSetUses::scan(&opt.modules, cfg),
    }
}

/// Evaluates constant definitions of each external `-postCondition` module's non-shared
/// modules at startup (after the spec's own startup and ASSUMEs), reusing memoized values
/// from `spec_g` for shared dependencies and checking no ASSUMEs
pub(crate) fn run_option_startup<'a>(
    spec_g: &Gen<'a>,
    opt_scopes: &'a [OptionScope],
    opt_gens: &mut [Gen<'a>],
) {
    let spec_memo = spec_g.memo.borrow();
    for (scope, g) in opt_scopes.iter().zip(opt_gens.iter_mut()) {
        {
            let mut memo = g.memo.borrow_mut();
            for m in &scope.modules {
                if scope.shared_modules.contains(&m.name) {
                    for d in &m.defs {
                        if let Some(v) = spec_memo.get(&d.name) {
                            memo.insert(d.name.clone(), v.clone());
                        }
                    }
                }
            }
        }
        let non_shared: HashSet<&str> = scope
            .modules
            .iter()
            .filter(|m| !scope.shared_modules.contains(&m.name))
            .flat_map(|m| m.defs.iter().map(|d| d.name.as_str()))
            .collect();
        g.startup = startup_defs(&scope.modules, g)
            .into_iter()
            .filter(|n| non_shared.contains(n))
            .map(String::from)
            .collect();
        g.builtins.set_startup(true);
        for n in &g.startup {
            let _ = g.ev(&mut Cx::default(), &None, &Ast::Ident(n.clone()));
        }
        g.builtins.set_startup(false);
    }
}

/// Resolves a lowered expression pointer `target` inside `modules` or `cfg_written` to SANY's
/// `"line a, col b to line c, col d of module M"` string using the parsed AST modules
fn locate_ast(
    modules: &[Module],
    cfg_written: &HashMap<String, Rc<Def>>,
    parsed: &HashMap<String, Rc<warpspec_syntax::ast::Module>>,
    target: *const Ast,
) -> Option<String> {
    for m in modules.iter().rev() {
        for d in m.defs.iter().rev() {
            if let Some(path) = warpspec_syntax::lower::ast_path(&d.body, target) {
                let (orig_mod, orig_def) = m
                    .origins
                    .get(&d.name)
                    .map(|(om, od)| (om.as_str(), od.as_str()))
                    .unwrap_or((m.name.as_str(), d.name.as_str()));
                let ast_mod = parsed.get(orig_mod)?;
                let range = warpspec_syntax::lower::expr_range(ast_mod, orig_def, &path)?;
                return Some(format!("{range} of module {orig_mod}"));
            }
        }
    }
    for d in cfg_written.values() {
        if let Some(path) = warpspec_syntax::lower::ast_path(&d.body, target) {
            for m in modules.iter().rev() {
                if m.defs.iter().any(|md| md.name == d.name) {
                    let (orig_mod, orig_def) = m
                        .origins
                        .get(&d.name)
                        .map(|(om, od)| (om.as_str(), od.as_str()))
                        .unwrap_or((m.name.as_str(), d.name.as_str()));
                    if let Some(ast_mod) = parsed.get(orig_mod)
                        && let Some(range) =
                            warpspec_syntax::lower::expr_range(ast_mod, orig_def, &path)
                    {
                        return Some(format!("{range} of module {orig_mod}"));
                    }
                }
            }
        }
    }
    None
}

/// Each variable's constant values over the initial states Init's branches `brs` stand for,
/// an empty function of any form folded to `<<>>` (`Gen::const_cv`)
fn init_values<'b>(g: &Gen, brs: &'b [Cx]) -> HashMap<&'b str, Vec<Cow<'b, CV>>> {
    let mut m: HashMap<&str, Vec<Cow<CV>>> = HashMap::new();
    for b in brs {
        for (n, x) in &b.assigns {
            let c = match x {
                V::C(c) => Some(Cow::Borrowed(c)),
                x => g.const_cv(x).map(Cow::Owned),
            };
            if let Some(c) = c {
                m.entry(n).or_default().push(c);
            }
        }
        if let Some(im) = &b.init_members {
            m.entry(&im.var)
                .or_default()
                .extend(im.members.iter().map(Cow::Borrowed));
        }
    }
    m
}

/// Which of Init's states the model lists, by the run that reads them. Each lists every state
/// Init emits up to the branch that raises TLC's error, whatever a pruned state fails: each
/// driver stops where its TLC mode does, BFS at the first failure in Init's order, `-dfid`
/// once all of Init is computed, and a conformance check never
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InitStream {
    /// Each distinct state once, for the exhaustive searches: TLC fingerprints a kept state, so
    /// the VIEW is evaluated on it and Init stops where that raises. A model with temporal
    /// PROPERTIES lists every state that shares a view, as TLC's second pass over Init after a
    /// temporal atom's error checks each, and the search keeps the first of each view as it
    /// admits them; any other lists only that first state, so a run never holds the others
    Search,
    /// Each distinct state once with no VIEW evaluated (`--all-init`), as a conformance check
    /// fingerprints none
    All,
    /// Every emission in Init's order, repeats included (`--emitted-init`), as TLC's simulator
    /// checks each and picks a behavior's first state among them
    Emitted,
}

impl InitStream {
    fn of(args: &Args) -> Self {
        match (args.all_init, args.emitted_init) {
            (_, true) => Self::Emitted,
            (true, false) => Self::All,
            (false, false) => Self::Search,
        }
    }
}

fn compile_staged(
    args: &Args,
    extra: &BTreeMap<String, BTreeSet<CV>>,
    reach: &BTreeMap<Rc<str>, Reach>,
    promoted: &mut BTreeSet<String>,
    staged: &Rc<RefCell<stage::Seen>>,
    init_seen: &mut Option<stage::Seen>,
) -> Result<(Model, Report)> {
    let int_bits = args.int_bits.unwrap_or(DEFAULT_INT_BITS);
    // a constant `<<>>` stands for any empty function the last pass folded or stored
    let untracked = staged.borrow().untracked();
    cv::set_empty_forms(untracked);
    let Front {
        modules,
        option_scopes,
        mut uses,
        skipped,
        cfg,
        scoped_values,
        cdot,
        levels,
        view_written,
        cfg_written,
        parsed,
        order,
        tables,
        held,
        builtin_substs,
        root_overridden,
        java_methods,
        skipped_defs,
        name_order,
        ..
    } = front(args)?;
    let named = checked_names(&cfg);
    let cfg_hidden = std::mem::take(&mut uses.cfg_hidden);
    let root_locals = args
        .spec
        .file_stem()
        .and_then(|s| uses.locals.get(&*s.to_string_lossy()))
        .map(|l| l.own.clone())
        .unwrap_or_default();
    let builtins = Rc::new(const_eval::Builtins::new(
        builtins_config(args, &cfg, &scoped_values)?,
        order.clone(),
    ));
    let mut g = new_gen(
        &modules,
        &mut uses,
        &cfg,
        CfgValues {
            scoped: &scoped_values,
            tables: &tables,
            java_methods,
            skipped_defs,
        },
        cdot,
        order.clone(),
        builtins.clone(),
    );
    g.shared_sets
        .scan_defs(cfg_written.values().chain(&view_written).map(|d| &**d));
    g.tlc_ints = args.tlc_ints;
    g.cfg_hidden = cfg_hidden;
    g.assigned_shortcut = !args.no_assigned_shortcut;
    g.seen = staged.clone();
    g.untracked = untracked.repr();
    g.expr_loc = Some(Rc::new({
        let (modules, cfg_written, parsed) = (&modules, &cfg_written, &parsed);
        move |a: &Ast| locate_ast(modules, cfg_written, parsed, a)
    }));
    if args.member_loops {
        g.action_unroll = stage::WITNESS_ELEMS;
    }
    check_constants(&modules, &cfg)?;
    if let Some(n) = modules.iter().find_map(|m| let_register_write(m, &g.defs)) {
        bail!(
            "the LET definition {n} writes a TLC register with TLCSet, which TLC evaluates once \
             per LET read as an expression but at each use in a LET walked as an action; \
             only tier 0 follows that"
        );
    }
    let e = |s: String| eyre!(s);
    // SANY refuses the module TLC generates for the cfg's `_POSSIBLE` names before any
    // constant definition is computed, and warpspec refuses an unknown `-postCondition`
    // operator before anything prints
    check_possible_syntax(&cfg, &root_locals)?;
    check_postcondition_ops(&modules, &option_scopes, &args.postconditions)?;
    // the cfg names the root module's scope: its constants and those of the modules it
    // extends, not those only a named instance declares
    let root_constants: HashSet<&str> = modules
        .iter()
        .flat_map(|m| &m.constants)
        .map(String::as_str)
        .collect();
    g.startup = startup_defs(&modules, &g)
        .into_iter()
        .map(String::from)
        .collect();
    // what the constants print and write from here on stands should the round fail
    let io = const_eval::KeepIo::new(&g.builtins);
    let mut opt_gens: Vec<Gen<'_>> = option_scopes
        .iter()
        .map(|opt| {
            let mut og = new_option_gen(
                opt,
                &modules,
                &cfg,
                CfgValues {
                    scoped: &scoped_values,
                    tables: &tables,
                    java_methods: HashMap::new(),
                    skipped_defs: HashMap::new(),
                },
                order.clone(),
                builtins.clone(),
            );
            og.tlc_ints = args.tlc_ints;
            og
        })
        .collect();
    // TLC's startup, in its order: the constant definitions and the substitutions for
    // constants as it computes them, the cfg's INVARIANTs, its other names, its PROPERTYs,
    // its `_POSSIBLE` names, the liveness tableau, and last the ASSUMEs. The substitutions
    // are computed in their place in startup; whether TLC refuses one is checked after it
    let per_use = run_startup(&g, &modules, &option_scopes, &mut opt_gens)?;
    check_substitutes(&g, &cfg.substitutions, &root_constants)?;
    per_use.check()?;
    let startup = StartupScope {
        held: root_constants
            .iter()
            .copied()
            .chain(root_overridden.iter().map(String::as_str))
            .collect(),
        builtin_substs: &builtin_substs,
    };
    check_invariants(&g, &cfg, &cfg_written, &levels, &startup, &held)?;
    // TLC refuses the conflict while it reads the cfg, before it evaluates any ASSUME
    if cfg.spec.is_some() && (cfg.init.is_some() || cfg.next.is_some()) {
        return Err(config_error(
            "the cfg names SPECIFICATION and INIT or NEXT, where TLC takes one or the other",
        ));
    }
    check_init_next(&g, &cfg, &cfg_written, &startup)?;
    check_specification(&g, &cfg, &startup)?;
    // TLC reads the SPECIFICATION's constant conjuncts by their values before the PROPERTYs
    if let Some(s) = &cfg.spec {
        refuse_spec_constants(&g, &levels, &root_constants, s)?;
    }
    // TLC splits the SPECIFICATION as it reads the cfg, after its INVARIANTs and before its
    // PROPERTYs, and refuses a missing Init or Next only after the PROPERTYs
    let parts = match (&cfg.spec, &cfg.init, &cfg.next) {
        (Some(s), _, _) => Some(g.spec_parts(s).map_err(|r| match r {
            act::SpecRefusal::Config(m) => config_error(m),
            act::SpecRefusal::Unsupported(m) => eyre!(m),
        })?),
        _ => None,
    };
    // TLC checks each PROPERTY in cfg order (including empty `\A` tautologies) before
    // checking CONSTRAINT and remaining cfg names
    let startup_true =
        check_properties(&g, &cfg, &cfg_written, &startup, &held, args.skip_liveness)?;
    check_cfg_names(&g, &cfg)?;
    refuse_unsortable_cfg_sets(&g, &cfg)?;
    // a SPECIFICATION over no variables has no state to compute, so TLC only checks the
    // ASSUMEs, as it does with no behavior at all
    let stateless = g.vars.is_empty() && cfg.spec.is_some();
    let undefined = undefined_in_cfg;
    let missing_init =
        || config_error("The configuration file did not specify the initial state predicate.");
    let none: &'static Ast = Box::leak(Box::new(Ast::Bool(false)));
    // with no [][Next]_v in the SPECIFICATION TLC computes the initial states and stops on
    // the first it would explore
    let mut no_next = false;
    #[allow(clippy::type_complexity)]
    let ((init_ast, init_env), (next_ast, next_env), spec_temporal): (
        act::Scoped,
        act::Scoped,
        Vec<SpecTemporal>,
    ) = match (parts, &cfg.init, &cfg.next) {
        (Some(parts), _, _) => {
            // with no variables TLC drops Init as a constant, so a PROPERTY it checks on
            // behaviors finds no initial predicate; one that is constant and TRUE it
            // dropped at startup
            let on_behaviors = |n: &&String| {
                startup
                    .binding(&g, n)
                    .constant_body()
                    .is_none_or(|b| !matches!(startup_value(&g, b), Startup::Value(CV::Bool(true))))
            };
            if stateless && cfg.properties.iter().any(|n| on_behaviors(&n)) {
                return Err(missing_init());
            }
            let SpecParts {
                init,
                next,
                temporal,
                ..
            } = parts;
            if stateless {
                ((none, None), (none, None), temporal)
            } else {
                let Some(i) = spec_inits(&g, &levels, init)? else {
                    return Err(missing_init());
                };
                match next {
                    Some(n) => (i, n, temporal),
                    None => {
                        no_next = true;
                        (i, (none, None), temporal)
                    }
                }
            }
        }
        // TLC reads the definition a cfg `<-` puts in place of the named one, and the
        // written body where a module-scoped override replaced it
        (None, Some(i), Some(n)) => {
            let read = |what: &str, x: &String| {
                cfg_def_written(&g, &cfg_written, x)
                    .map(|d| &d.body)
                    .ok_or_else(|| undefined(what, x))
            };
            (
                (read("INIT", i)?, None),
                (read("NEXT", n)?, None),
                Vec::new(),
            )
        }
        (None, None, Some(_)) if !g.vars.is_empty() => return Err(missing_init()),
        (None, Some(_), None) => return Err(missing_next(&cfg)),
        (None, None, None) if g.vars.is_empty() => {
            check_no_behavior(&modules, &cfg, &skipped)?;
            // with no variables and no behavior, TLC checks the ASSUMEs and finds no state
            ((none, None), (none, None), Vec::new())
        }
        _ => {
            return Err(config_error(
                "the cfg names neither SPECIFICATION nor INIT and NEXT",
            ));
        }
    };
    check_constraints(&g, &cfg, &cfg_written, &startup)?;
    // TLC reads the cfg's `_POSSIBLE` names last of its sections (`processConfigPossible`)
    check_possible_values(&g, &cfg, &levels)?;
    // a constraint the cfg gives a value TLC checks once at startup, where only TRUE passes,
    // and never evaluates on a state
    let unvalued = |ns: &[String]| -> Vec<String> {
        ns.iter()
            .filter(|n| {
                let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
                !cfg.constants.iter().any(|(c, _)| c == r)
            })
            .cloned()
            .collect()
    };
    let (constraints, action_constraints) = (
        unvalued(&cfg.constraints),
        unvalued(&cfg.action_constraints),
    );
    check_tableau(
        &g,
        &cfg,
        &cfg_written,
        &startup_true,
        &spec_temporal,
        args.skip_liveness,
    )?;
    check_assumes_only(&g, &modules)?;
    g.close_startup().map_err(|m| eyre!(m))?;
    for og in &opt_gens {
        og.close_startup().map_err(|m| eyre!(m))?;
    }
    // TLC's registers keep what the ASSUMEs set, so Init and the search start from them
    for (i, v) in g.builtins.int_registers() {
        g.rt.seed(i, &v);
    }
    let fair_src: Vec<act::Scoped> = spec_temporal
        .iter()
        .filter_map(|t| match t {
            SpecTemporal::Fair(a) => Some(a.clone()),
            SpecTemporal::Unsupported(..) => None,
        })
        .collect();

    // a PROPERTY that is []P for a state predicate P is an invariant to TLC as well; the
    // rest is split by liveness.rs into initial predicates, action properties and temporal
    // formulas, all checked by the liveness pass
    let mut notes = Vec::new();
    let mut prop_invs: Vec<(String, &Ast, Env)> = Vec::new();
    let mut unchecked = Vec::new();
    let mut live = liveness::Live::with_fairness(fair_src);
    // whether a check TLC runs on steps or behaviors, which a SPECIFICATION without
    // [][Next]_v cannot give, was named: an INVARIANT that is not TRUE at startup, or a
    // PROPERTY beyond initial predicates
    let mut on_steps = cfg.invariants.iter().any(|n| {
        startup
            .binding(&g, n)
            .constant_body()
            .is_none_or(|b| !matches!(startup_value(&g, b), Startup::Value(CV::Bool(true))))
    });
    for n in &cfg.properties {
        let d = cfg_def_written(&g, &cfg_written, n).ok_or_else(|| undefined("PROPERTY", n))?;
        let mut ps = Vec::new();
        if no_next && !on_steps && d.params.is_empty() {
            let mut probe = liveness::Live::default();
            // an error reading the property is raised by the loop below, as before
            on_steps = probe.property(&g, n, &d.body, &None).is_ok()
                && !(probe.invs.is_empty()
                    && probe.actions.is_empty()
                    && probe.temporal.is_empty());
        }
        if d.params.is_empty() && g.boxed_state_preds(n, &d.body, &mut ps, 0) {
            notes.push(format!(
                "PROPERTY {n} is []P with P a state predicate, checked as an invariant"
            ));
            prop_invs.extend(ps.into_iter().map(|(by, p)| (by, p, None)));
        } else if args.skip_liveness {
            // TLC refuses a PROPERTY it cannot read as it reads the cfg, so skipping
            // liveness does not skip that
            if d.params.is_empty()
                && let Err(m) = liveness::Live::default().property(&g, n, &d.body, &None)
                && let Some(m) = m.strip_prefix(liveness::CONFIG_ERROR)
            {
                return Err(config_error(m));
            }
            // the []P conjuncts stay checked as invariants, as TLC checks them; the rest
            // needs the liveness pass. A formula whose conjuncts cannot be told apart is
            // refused, since dropping it could drop a []P that fails
            if !d.params.is_empty() {
                bail!("PROPERTY {n} takes parameters");
            }
            let mut scratch = liveness::Live::default();
            scratch
                .safety_property(&g, n, &d.body, &None)
                .map_err(|m| eyre!("{m}"))?;
            if !scratch.invs.is_empty() {
                notes.push(format!(
                    "PROPERTY {n} has a []P conjunct with P a state predicate, checked as an invariant"
                ));
                prop_invs.extend(scratch.invs);
            }
            unchecked.push(n.clone());
        } else {
            let before = live.invs.len();
            live.property(&g, n, &d.body, &None).map_err(|m| {
                if let Some(m) = m.strip_prefix(liveness::CONFIG_ERROR) {
                    return config_error(m);
                }
                let m = if m.starts_with("PROPERTY ") {
                    m
                } else {
                    format!("PROPERTY {n}: {m}")
                };
                hinted(
                    GenHint::SkipLiveness,
                    format!("{m} (--skip-liveness checks safety only)"),
                )
            })?;
            for _ in before..live.invs.len() {
                notes.push(format!(
                    "PROPERTY {n} has a []P conjunct with P a state predicate, checked as an invariant"
                ));
            }
            // TLC checks each PROPERTY's invariants in the cfg's order, so a later boxed-only
            // PROPERTY's come after these
            prop_invs.extend(live.invs.drain(before..));
        }
    }
    // TLC's TLC_CONFIG_MISSING_NEXT, raised after reading every check and before computing
    // a state (SpecProcessor.processSpec)
    if no_next && on_steps {
        return Err(config_error(
            "The configuration file did not specify the next state predicate.",
        ));
    }
    // TLC sets up the liveness checks after it reads the cfg and before it computes the
    // initial states, evaluating each constant part of a temporal formula once
    // (`Liveness.processLiveness`), so an error there stops the run before any state, as one
    // the tableau's translation meets does; fairness comes only from a SPECIFICATION
    match live.setup(&g, cfg.spec.as_deref().unwrap_or_default()) {
        Ok(()) => {}
        Err(liveness::SetupStop::Raises { property, error }) => {
            return Err(Rejected::Temporal { property, error }.into());
        }
        Err(liveness::SetupStop::Unsupported(m)) => {
            return Err(hinted(
                GenHint::SkipLiveness,
                format!(
                    "unsupported: {m}; TLC evaluates it once as it sets up the liveness checks, so the \
                     check stops rather than leave an error there to the search (--skip-liveness \
                     checks safety only)"
                ),
            ));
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

    // types from `v \in S` conjuncts of the invariants, then bounds; snapshot function
    // normalization state across type inference so speculative evaluations never leak
    let pre_infer_fn_snap = g.snap_fn_norms();
    let mut inv_conj = Vec::new();
    for n in &cfg.invariants {
        let d = cfg_def_written(&g, &cfg_written, n).ok_or_else(|| undefined("INVARIANT", n))?;
        g.conjuncts(&d.body, &None, &mut inv_conj).map_err(e)?;
    }
    let mut types: Vec<(String, Ty)> = Vec::new();
    // the types inferred from Init's values, which a stored value of another shape widens
    let mut inferred: HashMap<String, Ty> = HashMap::new();
    // Init's constant values, for variables TypeOK does not describe
    let mut init_vals: Option<HashMap<String, Vec<CV>>> = None;
    // the variables an Init branch gives a lazy \cap or \ that raises TLC's error, which TLC
    // raises only on a state the CONSTRAINT keeps, so the variable may have no value
    let mut init_raised: HashSet<String> = HashSet::new();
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
                    let mut brs = g.enumerate(init_ast, &init_env, Cx { init: true, when: rt::When::Init, ..Default::default() }).map_err(|m| init_failed(&format!("{v}: no TypeOK type, and Init does not enumerate before a layout: "), m))?;
                    // a lazy \cap or \ TLC raises an error on gives no value, as TLC evaluates
                    // it only on a state the CONSTRAINT keeps
                    g.materialize_all_assigned(&mut brs).map_err(|m| {
                        init_failed(
                            &format!(
                                "{v}: no TypeOK type, and Init does not enumerate before a layout: "
                            ),
                            m,
                        )
                    })?;
                    // with no state to take a type from, TLC stops on Init's first error
                    if let Some(why) = brs
                        .iter()
                        .map(|b| b.failed.as_deref())
                        .collect::<Option<Vec<_>>>()
                        .and_then(|f| f.first().copied())
                    {
                        return Err(init_eval_error(why));
                    }
                    for b in &brs {
                        for (n, x) in &b.assigns {
                            if g.has_deferred_set(x) {
                                init_raised.insert(n.clone());
                            }
                        }
                    }
                    init_vals = Some(
                        init_values(&g, &brs)
                            .into_iter()
                            .map(|(n, vs)| {
                                (n.to_string(), vs.into_iter().map(Cow::into_owned).collect())
                            })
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
                let mut t = if vals.is_empty()
                    && init_raised.contains(v)
                    && extra.get(v.as_str()).is_none_or(|x| x.is_empty())
                {
                    // no state holds a value for it: Init's raises TLC's error where the
                    // CONSTRAINT keeps the state, and no state is reached where it prunes it
                    notes.push(format!(
                        "{v}: every value Init gives it is a lazy set TLC raises an error on, so no state holds it"
                    ));
                    Ty::Enum(Rc::new(cv::Univ::tagged(Vec::new(), v.clone())))
                } else {
                    Ty::infer(v, &vals, extra, args.int_bits, &mut promote).map_err(|m| eyre!("no `{v} \\in S` or `{v} \\subseteq S` conjunct in an invariant to take its type from, and inferring from Init failed: {m}"))?
                };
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
    for n in &constraints {
        let c = checked(&g, &cfg_written, &named, n).ok_or_else(|| undefined("CONSTRAINT", n))?;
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
                &init_env,
                Cx {
                    init: true,
                    when: {
                        g.rt.restart();
                        rt::When::Init
                    },
                    ..Default::default()
                },
            )
            .and_then(|mut brs| {
                g.materialize_all_assigned(&mut brs)?;
                Ok(brs)
            })
            .unwrap_or_default(),
    };
    let init_cvs: HashMap<&str, Vec<Cow<CV>>> = match &init_vals {
        Some(m) => m
            .iter()
            .map(|(n, vs)| (n.as_str(), vs.iter().map(Cow::Borrowed).collect()))
            .collect(),
        None => init_values(&g, &early_brs),
    };
    // while the invariant bounds are still claimed, so an initial state past one is encoded
    // and reported as the violation TLC reports, whatever the CONSTRAINT
    for (n, t) in &mut types {
        if let Some(vals) = init_cvs.get(n.as_str()) {
            let vals: Vec<&CV> = vals.iter().map(|c| &**c).collect();
            t.fit_init(int_bits, n, &vals, &mut notes);
        }
    }
    // Init is enumerated again below, once the layout is known
    drop(init_cvs);
    drop(early_brs);
    g.restore_fn_norms(pre_infer_fn_snap);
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
            let d = match g.cfg_binding(n) {
                act::CfgBinding::JavaMethod(_) => {
                    return Err(config_error(format!(
                        "The view function {n} cannot be a constant."
                    )));
                }
                act::CfgBinding::Skipped(m) => {
                    bail!("VIEW {n}: defined in module {m}, which the generator skips");
                }
                act::CfgBinding::Def(d) => d,
                act::CfgBinding::Undefined => {
                    bail!("VIEW {n}: the view function is not defined in the specification");
                }
            };
            // the cfg's `n <- m` makes m the view, as TLC evaluates it; `check_substitutions`
            // refuses a chain of them
            let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
            // a module-scoped override (`<-[M]`) of the view's own definition does not reach
            // TLC's view, which takes the body as the module wrote it
            let written = view_written
                .as_deref()
                .filter(|w| !std::ptr::eq(*w, d) && w.params.is_empty())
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
    if let Some((_, body, _)) = view_def {
        g.view_norms = Some(g.compute_view_norms(body));
    }
    let mut view = match view_def {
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
            let few = g
                .sym_few(&None, &d.body)
                .map_err(|m| eyre!("SYMMETRY {n}: {m}"))?;
            if few.is_some() {
                // TLC warns that the set "contains less than two elements" and checks
                // every state, though its one member may be a permutation other than
                // the identity
                notes.push(format!(
                    "SYMMETRY {n}: the set has fewer than two elements, so TLC checks without symmetry"
                ));
                None
            } else {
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
        }
    };

    // the cfg's INVARIANTs, then its `[]P` PROPERTIES, in the order TLC checks them
    let inv_list: Vec<(String, &Ast, Env)> = cfg
        .invariants
        .iter()
        .map(|n| {
            (
                n.clone(),
                checked(&g, &cfg_written, &named, n).unwrap(),
                None,
            )
        })
        .chain(prop_invs.iter().cloned())
        .collect();

    // Init: constant, enumerated now
    g.rt.restart();
    let reads_before_init = g.rt.reads();
    let init_brs = g
        .enumerate(
            init_ast,
            &init_env,
            Cx {
                init: true,
                init_copies: true,
                when: rt::When::Init,
                ..Default::default()
            },
        )
        .map_err(|m| init_failed("", m))?;
    // a VIEW staged before Init stored its sets read them as listed
    let mut reps_moved = g.settle_var_set_reps(g.branch_set_reps(&init_brs));
    g.promote_init_fn_norms(&init_brs);
    // what Init printed and set, each once though branches share it, then what the CONSTRAINT
    // and invariants evaluated on its states did, which the model replays as a run starts
    let mut start: Vec<(u64, rt::Start)> = Vec::new();
    let mut started = BTreeSet::new();
    let mut init = Vec::new();
    let mut init_at = Vec::new();
    let mut init_pruned = Vec::new();
    // monotonic count of states Init has emitted so far (including equal states from
    // separate branches, as TLC increments its generated count for every Init emission), which
    // gives each kept state, pruned failure and Init effect its place in Init's order
    let mut emitted: u64 = 0;
    // Init's branches can repeat a state, and Init is a set of states: kept once, in the
    // order first reached, so the search finds the same levels. One branch repeats none, as
    // the members of the set its last conjunct ranges over are distinct, so a set of millions
    // is not held twice. TLC's simulator keeps each emission instead ([`InitStream::Emitted`])
    let stream = InitStream::of(args);
    let mut seen = HashSet::new();
    let one_branch = init_brs.iter().filter(|b| !b.dead).count() == 1;
    let lay = g.layout.as_ref().unwrap();
    // the packed views of the initial states listed so far
    let mut init_views: HashSet<Vec<u64>> = HashSet::new();
    // whether Init lists the states that share an earlier state's view: only TLC's second pass
    // over Init, after a temporal atom raises on an initial state, checks them
    let view_copies = !live.state.is_empty();
    let mut init_error = None;
    let init_reads = g.rt.reads() > reads_before_init;
    let sets_before_checks = g.rt.sets();
    // TLC checks each initial state's CONSTRAINT and invariants as Init finds it, so they read
    // the registers as Init's effects up to that state and the checks before it left them
    g.rt.restart();
    // the Init branch that raises TLC's error after the states before it
    let mut cut = None;
    let mut kept_after_pruned_fail = false;
    let mut pruned_init_reads = false;
    let mut init_constraint_reads = false;
    let mut init_view_reads = false;
    'brs: for (i, b) in init_brs.iter().enumerate() {
        if !b.pre.is_empty() || !b.post.is_empty() {
            bail!("Init has a guard that is not constant");
        }
        // the branch's effects run once TLC has checked the states emitted before it
        let fx_at = emitted.min(u32::MAX as u64) as u32;
        for x in b.effects.start() {
            if started.insert(x.id) {
                g.rt.replay(x);
                start.push((u64::from(fx_at), x.clone()));
            }
        }
        // an Init that fails an Assert or a range check is a TLC error, not a state; Init is
        // constant, so a check that fails is constant false. TLC stops on it where no initial
        // state came before it, since an earlier one's failed invariant would be reported first
        if let Some((c, _)) = b.checks.first() {
            let raised = b.checks.iter().find_map(|(c, k)| match k {
                stage::Kind::Assert if c == "false" => {
                    Some("the first argument of Assert evaluated to FALSE")
                }
                stage::Kind::Error(_) if c == "false" => Some(b.failed.as_deref().unwrap_or(
                    "an evaluation error, such as a function applied outside its domain",
                )),
                _ => None,
            });
            let Some(why) = raised else {
                bail!("Init raises a check that may fail: {c}");
            };
            if emitted == 0 {
                flush_init_prints(&g.builtins, start.iter().map(|(_, x)| x));
                return Err(init_eval_error(why));
            }
            // TLC checks each initial state as Init finds it, so the run checks the states
            // before this branch and then stops on its error, as TLC's -continue does after
            // their violations
            notes.push(
                "Init raises TLC's error after its first initial states, so the run checks those and then stops on it, as TLC does".to_string(),
            );
            init_error = Some(InitStop::Eval(format!("{INIT_FAILED}{why}")));
            cut = Some(i);
            break 'brs;
        }
        // a branch false after its effects ran is no state, though TLC ran them
        if b.dead {
            if !b.err_at.is_empty() {
                bail!("Init raises a check that may fail before a false conjunct");
            }
            continue;
        }
        for mut assigns in b.init_states() {
            // TLC checks that Init assigns every variable before applying CONSTRAINT; a deferred
            // lazy \cap or \ satisfies that check only for its own variable
            for (n, _) in &lay.vars {
                match assigns.get(n) {
                    Some(v) if g.const_cv_ref(v).is_some() => {}
                    Some(v) if g.has_deferred_set(v) && stage::Gen::is_const_or_deferred(v) => {}
                    _ => bail!("Init leaves {n} unassigned or not constant"),
                }
            }
            let mut words = vec![0u64; lay.words];
            // TLC evaluates an initial state's CONSTRAINT before it fingerprints the state; with
            // none there is nothing to evaluate it in, which spares an Init of millions of
            // states a copy of each
            let mut cx = (!constraints.is_empty()).then(|| Cx {
                init: true,
                when: rt::When::InitState,
                assigns: assigns.clone().into_owned(),
                pre_fingerprint: true,
                ..Default::default()
            });
            let at = emitted.min(u32::MAX as u64) as u32;
            emitted = emitted.saturating_add(1);
            let mut ok = true;
            let reads = g.rt.reads();
            // TLC's error evaluating a CONSTRAINT on this state, which ends Init as one Init
            // raises
            let mut raised = None;
            for c in &constraints {
                // TLC stops at the first CONSTRAINT that is false, so the ones after it never
                // fail
                if !ok {
                    break;
                }
                let Some(cx) = cx.as_mut() else {
                    unreachable!("made for every CONSTRAINT")
                };
                match g.ev(cx, &None, checked(&g, &cfg_written, &named, c).unwrap()) {
                    Ok(V::C(CV::Bool(x))) => ok &= x,
                    Err(m) => match cv::eval_message(&m) {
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
            if g.rt.reads() > reads && !init.is_empty() {
                init_constraint_reads = true;
            }
            // the CONSTRAINT's effects on this state, which TLC's -dfid does only once Init
            // is computed
            start.extend(
                cx.as_mut()
                    .map(|cx| cx.effects.take_start())
                    .unwrap_or_default()
                    .into_iter()
                    .map(|x| (u64::from(at) | rt::CHECK_EFFECT, x)),
            );
            if let Some(why) = raised {
                // TLC's --simulate checks a state's invariants before its CONSTRAINT, so where an
                // invariant could fail or run effects on this state, a CONSTRAINT error in the
                // search's order would hide that violation there
                let constraint_error = init_invariants_may_fail(&g, &assigns, &inv_list, lay);
                // TLC's -dfid and -simulate compute all of Init before they check a state
                let later_init = later_init_acts(&init_brs[i + 1..], &started);
                if at == 0 {
                    let cut = InitCut {
                        constraint_error,
                        later_init,
                        ..InitCut::default()
                    };
                    if cut != InitCut::default() {
                        meta::init_cut(cut);
                    }
                    flush_init_prints(&g.builtins, start.iter().map(|(_, x)| x));
                    return Err(init_eval_error(&why));
                }
                // as an Init branch that raises after the first initial states
                notes.push(
                    "a CONSTRAINT raises TLC's error on an initial state after the first, so the run checks those and then stops on it, as TLC does".to_string(),
                );
                // TLC's -continue, like its search, stops Init here, so only the modes that
                // compute all of Init first meet what its later branches do
                let left_out = InitCut {
                    constraint_error,
                    whole_init: later_init,
                    ..InitCut::default()
                };
                if left_out != InitCut::default() {
                    meta::init_cut(left_out);
                }
                init_error = Some(InitStop::Constraint(format!("{INIT_FAILED}{why}")));
                cut = Some(i + 1);
                break 'brs;
            }
            if let Some((c, _)) = cx.as_ref().and_then(|cx| cx.checks.first()) {
                bail!("a CONSTRAINT on an initial state raises a check that may fail: {c}");
            }
            // TLC fingerprints an initial state the CONSTRAINT keeps, which evaluates any lazy
            // \cap or \ it holds; one it prunes keeps them lazy for the invariants it still checks
            let mut lazy_raises = false;
            if assigns.values().any(|v| g.has_deferred_set(v)) {
                let mut m = Cx {
                    init: true,
                    assigns: assigns.clone().into_owned(),
                    ..Default::default()
                };
                match g.materialize_assigned(&mut m) {
                    Ok(None) => {
                        assigns = std::borrow::Cow::Owned(m.assigns);
                    }
                    // under a VIEW TLC fingerprints the view, so the set raises its error only
                    // where something reads it
                    Ok(Some(why)) if ok && view_def.is_some() => bail!(
                        "an initial state the CONSTRAINT keeps holds a lazy \\cap or \\ that raises TLC's error when evaluated ({why}), which TLC under the VIEW stores unevaluated"
                    ),
                    Ok(Some(why)) if ok => {
                        if at == 0 {
                            return Err(init_eval_error(&why));
                        }
                        notes.push(
                            "Init raises TLC's error after its first initial states, so the run checks those and then stops on it, as TLC does".to_string(),
                        );
                        // TLC's -dfid fingerprints the state only once all of Init is computed
                        // and the states before it checked, and its -simulate never does
                        meta::init_cut(InitCut {
                            whole_init: true,
                            ..InitCut::default()
                        });
                        init_error = Some(InitStop::Eval(format!("{INIT_FAILED}{why}")));
                        cut = Some(i + 1);
                        break 'brs;
                    }
                    Err(m) if ok => return Err(init_failed("", m)),
                    // TLC never fingerprints a pruned initial state, so a lazy set whose
                    // enumeration fails stays unevaluated unless a failing invariant needs to
                    // print the state
                    Ok(Some(_)) | Err(_) => lazy_raises = true,
                }
            }
            if !lazy_raises {
                for (n, _) in &lay.vars {
                    if !assigns.get(n).is_some_and(|v| g.const_cv_ref(v).is_some()) {
                        bail!("Init leaves {n} unassigned or not constant")
                    }
                }
            }
            // an initial state the CONSTRAINT prunes need not fit bounds the CONSTRAINT set,
            // but TLC still checks the invariants and the PROPERTIES' initial-state conjuncts
            // on it, so what fails is recorded for the run to report: every false invariant up
            // to the first that raises, as TLC's -continue reports each on an initial state,
            // else the first PROPERTY conjunct that fails
            if !ok {
                // whether the check fails on the state: Some(true) where evaluating it raises
                // TLC's error, which a value that is no Boolean is too
                let mut fails = |what: &str, env: &Env, p: &Ast| -> Result<Option<bool>> {
                    // TLC does not fingerprint an initial state the CONSTRAINT prunes
                    let mut cx = Cx {
                        init: true,
                        when: rt::When::InitState,
                        assigns: assigns.clone().into_owned(),
                        pre_fingerprint: true,
                        ..Default::default()
                    };
                    let reads = g.rt.reads();
                    let held = g.ev(&mut cx, env, p);
                    if !cx.effects.take_start().is_empty() {
                        bail!(
                            "{what} runs TLC's TLCSet, Print or PrintT on an initial state the \
                             CONSTRAINT prunes: TLC runs those effects in Init's order and stops on \
                             a failing invariant unless -continue is set, which is not supported"
                        );
                    }
                    if g.rt.reads() > reads && !init.is_empty() {
                        pruned_init_reads = true;
                    }
                    // the state's values are constants, so a check that is simply false, such
                    // as a failed Assert's, is one TLC raises evaluating it
                    let raised = cx.checks.iter().any(|(c, k)| c == "false" && k.raises());
                    match held {
                        _ if raised => Ok(Some(true)),
                        Ok(V::C(CV::Bool(x))) if cx.checks.is_empty() => Ok((!x).then_some(false)),
                        Ok(V::C(_)) if cx.checks.is_empty() => Ok(Some(true)),
                        Err(m) if m.starts_with(EVAL_ERROR) => Ok(Some(true)),
                        Ok(v) => bail!(
                            "{what} on an initial state the CONSTRAINT prunes, which TLC checks, is not a constant boolean: {v:?}"
                        ),
                        Err(m) => bail!(
                            "{what} on an initial state the CONSTRAINT prunes, which TLC checks: {m}"
                        ),
                    }
                };
                // the state's first failure comes first, so a run that stops reports it alone
                let mut failed = Vec::new();
                for (j, (n, p, env)) in inv_list.iter().enumerate() {
                    if let Some(error) = fails(&format!("invariant {n}"), env, p)? {
                        failed.push(InitFail::Invariant { at: j, error });
                        if error {
                            break;
                        }
                    }
                }
                if failed.is_empty() {
                    for (k, (n, a)) in live.inits.iter().enumerate() {
                        let at = &live.state[*a];
                        if let Some(error) = fails(&format!("PROPERTY {n}"), &at.env, at.ast)? {
                            failed.push(InitFail::Property { at: k, error });
                            break;
                        }
                    }
                }
                if !failed.is_empty() {
                    if lazy_raises {
                        bail!(
                            "an invariant fails on an initial state the CONSTRAINT prunes that holds a lazy \\cap or \\ TLC cannot evaluate, which TLC evaluates printing the state"
                        );
                    }
                    let vals: Vec<CV> = lay
                        .vars
                        .iter()
                        .map(|(n, _)| match assigns.get(n).and_then(|x| g.const_cv(x)) {
                            Some(c) => c,
                            None => unreachable!("checked constant above"),
                        })
                        .collect();
                    init_pruned.extend(failed.into_iter().map(|fail| InitPruned {
                        fail,
                        at,
                        vals: vals.clone(),
                    }));
                }
                // TLC's exhaustive search stops Init at an initial state whose invariant raises
                // an error, even under -continue, but `-dfid` computes all of Init first and a
                // conformance check stops nowhere, so the later states stay listed and the
                // search stops at this one in Init's order
                continue;
            }
            // TLC fingerprints an initial state the CONSTRAINT keeps, by its view when the cfg
            // has one, and stops on a value it cannot fingerprint with an error whose exit code
            // depends on where its sort fails, which the generator does not reproduce
            if view_def.is_none() {
                for (n, _) in &lay.vars {
                    if let Some(v) = assigns.get(n).and_then(|x| g.const_cv_ref(x))
                        && g.unfingerprintable_cv(&v)
                    {
                        bail!(
                            "an initial state gives {n} the value {v}, which TLC cannot fingerprint (a set it cannot enumerate, or whose members it cannot compare), so TLC stops computing the initial states with an error the generator does not reproduce"
                        );
                    }
                }
            }
            // TLC fingerprints an initial state the CONSTRAINT keeps, so it evaluates the view
            // there and stops where that raises; the search keeps the first state of each view
            if let (Some((n, body, _)), Some(vc), InitStream::Search) = (view_def, &view, stream) {
                let mut cx = Cx {
                    init: true,
                    assigns: assigns.clone().into_owned(),
                    ..Default::default()
                };
                // on an initial state every check is constant, so one left is one that fails,
                // such as a false Assert
                let reads = g.rt.reads();
                let ev = match g.ev(&mut cx, &None, body) {
                    _ if vc.ok == "false" => Err(cv::eval_error("it fails on every state".into())),
                    Ok(ref v) if g.const_cv(v).is_some() && !cx.checks.is_empty() => {
                        Err(cv::eval_error(format!("a check fails: {}", cx.checks[0].0)))
                    }
                    r => r,
                };
                if g.rt.reads() > reads && !init.is_empty() {
                    init_view_reads = true;
                }
                match ev {
                    Ok(v) if let Some(v) = g.const_cv(&v) => {
                        let mut vw = vec![0u64; vc.words];
                        g.pack_const(&vc.lay, &v, &mut vw)
                            .map_err(|m| eyre!("VIEW {n} of an initial state: {m}"))?;
                        // fingerprinting the initial state's view normalizes any cached function
                        // returned in its value before invariants or later states run
                        let mut always = Vec::new();
                        let mut cond = Vec::new();
                        for (id, c) in cx.fn_origins.flatten() {
                            if c {
                                cond.push(id);
                            } else {
                                always.push(id);
                            }
                        }
                        if let Some(norms) = cx.fn_norms.as_deref() {
                            for (id, rec) in norms {
                                if rec.sure.iter().any(|p| p.is_empty()) {
                                    always.push(id.clone());
                                } else {
                                    cond.push(id.clone());
                                }
                            }
                        }
                        g.promote_view_fn_norms(&always, &cond, true).map_err(e)?;
                        // TLC checks nothing more of a state whose view it has seen; its
                        // emission is counted and its effects keep their place
                        if !init_views.insert(vw) && !view_copies {
                            continue;
                        }
                    }
                    // TLC stops here, once the initial states before this one are checked
                    Err(m) if m.starts_with(cv::EVAL_ERROR) => {
                        notes.push(format!(
                            "VIEW {n}: evaluating it on an initial state fails ({}), so the run stops there, as TLC does",
                            cv::unmarked(&m)
                        ));
                        // TLC's -dfid evaluates the VIEW only once all of Init is computed
                        if later_init_acts(&init_brs[i + 1..], &started) {
                            meta::init_cut(InitCut {
                                whole_init: true,
                                ..InitCut::default()
                            });
                        }
                        init_error = Some(InitStop::View);
                        cut = Some(i + 1);
                        break 'brs;
                    }
                    Err(m) => bail!("VIEW {n} of an initial state: {m}"),
                    Ok(v) => bail!("VIEW {n} of an initial state is not constant: {v:?}"),
                }
            }
            for (n, l) in &lay.vars {
                let Some(raw) = assigns.get(n) else {
                    unreachable!()
                };
                g.record_var(n, raw);
                let Some(v) = g.const_cv_ref(raw) else {
                    unreachable!()
                };
                g.pack_const(l, &v, &mut words).map_err(e)?;
            }
            if stream == InitStream::Emitted || one_branch || seen.insert(words.clone()) {
                if !init_pruned.is_empty() {
                    kept_after_pruned_fail = true;
                }
                init.push(words);
                init_at.push(at);
            }
        }
    }
    // Init has now recorded every empty-function form stored by initial states; if nothing
    // before this point depended on `seen`, `untracked` or `EMPTY_FORMS`, expose Init's forms
    // before staging Next, invariants and liveness so the pass settles without a full restage
    // when Next adds no further form
    if !g.read_seen.get() && !cv::empty_was_read() && view_def.is_none() && init_pruned.is_empty() {
        let s = g.seen.borrow().clone();
        let u = s.untracked();
        g.untracked = u.repr();
        cv::set_empty_forms(u);
        *init_seen = Some(s);
    }
    // TLC never evaluates the branches from the one that raised its error
    let mut init_brs = init_brs;
    if let Some(i) = cut {
        init_brs.truncate(i);
    }
    if let Some(vc) = &view {
        g.promote_view_fn_norms(&vc.fn_always, &vc.fn_cond, !init.is_empty())
            .map_err(e)?;
    }

    // Init is evaluated whole before the checks of its states, where TLC evaluates the
    // CONSTRAINT on each state before it finds the next, or before a later branch of Init
    // turns out false
    let several_inits = init_brs.iter().map(Cx::init_count).sum::<usize>() > 1;
    // the kept states' invariants are staged below, and may write too
    let init_checks_set = g.rt.sets() > sets_before_checks;
    let init_brs: Vec<Cx> = init_brs.into_iter().filter(|b| !b.dead).collect();
    // under VIEW, state variables omitted from the view are not fingerprinted by TLC; a
    // variable whose every Init branch assigns a flat set (and whose every Next branch keeps
    // it flat, verified right after Next) still enumerates in TLC value order without repeats
    if g.has_view {
        let live_init: Vec<&Cx> = init_brs.iter().filter(|b| b.failed.is_none()).collect();
        if !live_init.is_empty() {
            let flat: BTreeSet<String> = g
                .vars
                .iter()
                .filter(|v| {
                    live_init.iter().all(|b| {
                        matches!(
                            b.assigned_sets.get(*v),
                            Some(
                                stage::AssignedSet::Built(_)
                                    | stage::AssignedSet::LazyFlat
                                    | stage::AssignedSet::Normalized
                            )
                        )
                    })
                })
                .cloned()
                .collect();
            *g.view_flat_vars.borrow_mut() = flat;
        }
    }
    let init_sets = start
        .iter()
        .any(|(_, x)| matches!(x.what, rt::StartKind::Set(..)));

    // which invariants run TLC's operators on a successor, which its slot's checks of a pruned
    // successor cannot, and whether the CONSTRAINT or one of them does, so the residual
    // CONSTRAINT is staged on the packed successor, where its effects and theirs run in the
    // order TLC runs them, rather than on each slot's values
    let prunes = !residual.is_empty() || !action_constraints.is_empty() || g.cdot;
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
    if rt_checks && !action_constraints.is_empty() {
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
        cx.act.enter(g.resolved(n));
    }
    // how each variable's set is held comes from the values the staged Init and Next store
    // in it: Next is staged again, from the same runtime state, while a read it staged
    // assumed another representation than its own writes then gave
    let reads_before_next = g.rt.reads();
    let rt_snap = g.rt.snap();
    let fn_snap = g.snap_fn_norms();
    let mut brs;
    let mut restaged = 0;
    loop {
        g.actions.borrow_mut().clear();
        g.dead_actions.borrow_mut().clear();
        g.view_flat_deps.borrow_mut().clear();
        g.view_flat_flow.borrow_mut().clear();
        g.branch_work.set(0);
        g.note_action(&cx);
        brs = if no_next {
            // TLC's TLC_STATES_AND_NO_NEXT_ACTION, raised on the first state it would explore
            let mut b = cx.clone();
            b.checks
                .push(("false".into(), stage::Kind::Error(Raise::Core)));
            b.failed = Some(NO_NEXT.into());
            b.label.push("(no next-state action)".into());
            vec![b]
        } else {
            // a lazy \cap or \ a successor holds is evaluated after its constraints, below
            g.enumerate(next_ast, &next_env, cx.clone()).map_err(e)?
        };
        if !g.settle_var_set_reps(g.branch_set_reps(&brs)) {
            break;
        }
        reps_moved = true;
        restaged += 1;
        // each restage moves some variable, or some place inside one, up a lattice of
        // height three
        if restaged > 3 * g.set_rep_places() {
            bail!("the representations of the sets the state variables store did not settle");
        }
        g.rt.restore(&rt_snap);
        g.restore_fn_norms(fn_snap.clone());
    }
    // under VIEW, close the inductive flatness proof for state variables whose enumeration
    // relied on `view_flat_vars`: any variable that any live Next branch leaves unflat (or
    // whose flatness flowed from one) cannot be guaranteed normalized in TLC
    if g.has_view {
        let init_flat = g.view_flat_vars.borrow().clone();
        let live_next: Vec<&Cx> = brs
            .iter()
            .filter(|b| !b.dead && b.failed.is_none())
            .collect();
        let mut unflat: BTreeSet<String> = g
            .vars
            .iter()
            .filter(|v| {
                !init_flat.contains(*v)
                    || live_next.iter().any(|b| {
                        !matches!(
                            b.assigned_sets.get(*v),
                            Some(
                                stage::AssignedSet::Built(_)
                                    | stage::AssignedSet::LazyFlat
                                    | stage::AssignedSet::Normalized
                            )
                        )
                    })
            })
            .cloned()
            .collect();
        let flow = g.view_flat_flow.borrow();
        loop {
            let mut changed = false;
            for (v, deps) in flow.iter() {
                if !unflat.contains(v) && deps.iter().any(|u| unflat.contains(u)) {
                    unflat.insert(v.clone());
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        drop(flow);
        // refine `view_flat_vars` to the exact inductively-flat subset before invariants /
        // liveness `ENABLED` walks run
        g.view_flat_vars
            .borrow_mut()
            .retain(|v| !unflat.contains(v));
        for v in g.view_flat_deps.borrow().iter() {
            if unflat.contains(v) {
                bail!(
                    "enumerating state variable {v} where TLC's normalization cannot be guaranteed (under VIEW or \\cdot)"
                );
            }
        }
    }
    // the VIEW is staged again once its reads assume how the variables' sets are held
    if reps_moved && let Some((n, body, kept)) = view_def {
        let (code, _) = view_code(
            &g,
            n,
            body,
            kept,
            (int_bits, args.seq_words),
            &mut Vec::new(),
        )?;
        view = Some(code);
    }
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
    // variables assigned a deferred lazy \cap or \ under a runtime CONSTRAINT that either
    // could not be packed or added runtime fingerprint checks: the runtime CONSTRAINT and
    // pruned invariant effects read packed state `t` and must not read these variables
    let mut rt_lazy_unpacked: BTreeSet<String> = BTreeSet::new();
    let mut rt_lazy_checked: BTreeSet<String> = BTreeSet::new();
    for mut b in brs {
        // TLC raises an error before evaluating the guards and effects after it, so an error
        // that precedes some of the branch's guards or effects gets a slot of its own under
        // only the guards and effects before it
        let full = (
            b.pre.len(),
            b.post.len(),
            b.family.len(),
            b.effects.run().len(),
        );
        // each error with whether it is raised inside an action composition and its check index
        type Errs = Vec<(String, stage::Kind, bool, usize)>;
        let mut at: BTreeMap<(usize, usize, usize, usize), Errs> = BTreeMap::new();
        for (ok, np, nq, nf, ne, k, check_ix) in &b.err_at {
            if b.dead || (*np, *nq, *nf, *ne) != full {
                let composed = b.composed_from.is_some_and(|c| c <= *check_ix);
                at.entry((*np, *nq, *nf, *ne)).or_default().push((
                    ok.clone(),
                    k.stopping(),
                    composed,
                    *check_ix,
                ));
            } else if *k == stage::Kind::Truncated
                && let Some((_, ck)) = b.checks.get_mut(*check_ix)
                && *ck == stage::Kind::Truncated
            {
                *ck = k.stopping();
            }
        }
        for ((np, nq, nf, ne), mut oks) in at {
            oks.sort_by_key(|(_, _, composed, check_ix)| (*composed, *check_ix));
            let fkey: Vec<(String, String, String)> = b.family[..nf]
                .iter()
                .map(|l| (l.cur.clone(), l.has.clone(), l.next.clone()))
                .collect();
            let key = (
                b.pre[..np].to_vec(),
                b.post[..nq].to_vec(),
                fkey,
                b.effects.run()[..ne].to_vec(),
                oks.iter().map(|(c, _, _, _)| c.clone()).collect::<Vec<_>>(),
            );
            if !probes.insert(key) {
                continue;
            }
            let mut p = b.clone();
            p.pre.truncate(np);
            p.post.truncate(nq);
            p.family.truncate(nf);
            // errors raised inside the composition are ordered after pre-composition checks
            p.composed_from = oks.iter().position(|(_, _, composed, _)| *composed);
            p.checks = oks.into_iter().map(|(c, k, _, _)| (c, k)).collect();
            p.mult.clear();
            p.probe = true;
            // keep only the effects evaluated before this error, so later ones do not run
            // before the check can stop the run
            p.effects.truncate_run(ne);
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
                shown: None,
                constraint: None,
                ac_from,
                fp_from: ac_from,
                fp_to: ac_from,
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
                    shown: None,
                    constraint: None,
                    ac_from,
                    fp_from: ac_from,
                    fp_to: ac_from,
                });
            }
            continue;
        }
        let mut writes = Vec::new();
        let label = b.label.join(" ");
        let lay = g.layout.as_ref().unwrap();
        // only a successor that is built can be pruned and checked
        let mut pruned = None;
        let mut shown = None;
        let mut constraint = None;
        let mut ac_from = None;
        let mut fp_from = None;
        let mut fp_to = None;
        let mut missing = Vec::new();
        // packs the values of the successor's variables `pack` picks into `writes`, naming each
        // variable left unassigned
        let write_vars = |b: &mut Cx,
                          writes: &mut Vec<(usize, u32, u32, String)>,
                          missing: &mut Vec<String>,
                          pack: &dyn Fn(&str, &V) -> bool|
         -> Result<()> {
            for (n, l) in &lay.vars {
                match b.assigns.get(n).cloned() {
                    Some(v) if !pack(n, &v) => {}
                    Some(v) => {
                        g.record_var(n, &v);
                        // a packed variable given a value read from the arena takes values its
                        // inferred type never saw, so it is held in the arena too
                        if !l.holds_dyn() && stage::Gen::holds_h(&v) {
                            stage::DYN_WANT.with(|w| {
                                w.borrow_mut().entry(n.clone()).or_insert_with(|| {
                                    "Next stores values read from the interned arena into it".into()
                                });
                            });
                        }
                        if let Some(t) = inferred.get(n) {
                            g.want_shape(n, t, &v);
                        }
                        // under a VIEW, TLC fingerprints the view rather than the state
                        let store = match cfg.view {
                            None => stage::Store::State,
                            Some(_) => stage::Store::Scratch,
                        };
                        stage::STORE.with(|s| *s.borrow_mut() = Some(n.as_str().into()));
                        let wrote = g.write_lay(b, l, &v, store, writes);
                        stage::STORE.with(|s| *s.borrow_mut() = None);
                        wrote.map_err(e)?
                    }
                    None => missing.push(n.clone()),
                }
            }
            Ok(())
        };
        // a variable holding a lazy \cap or \ is packed only once the constraints keep the
        // successor; the others are packed here, so a CONSTRAINT bound on one prunes the
        // successor before fingerprinting evaluates the lazy sets, as TLC prunes first
        let action_checks = b.checks.len();
        let lazy = !b.ghost && b.failed.is_none() && g.holds_lazy_sets(&b);
        if !b.ghost && b.failed.is_none() {
            write_vars(&mut b, &mut writes, &mut missing, &|_, v| {
                !g.has_deferred_set(v)
            })?;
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
            // slot stops the run once its guards hold, before any CONSTRAINT could prune it;
            // keep any earlier action errors, form overflows, sequence cuts and err_at checks
            // ahead of Incomplete so an unreachable incomplete branch cannot shadow them
            incomplete.push(format!("{label} ({})", missing.join(", ")));
            b.checks.truncate(action_checks);
            let keep: BTreeSet<usize> = b
                .cut
                .iter()
                .filter(|c| c.kind.overflows())
                .map(|c| c.ix)
                .chain(b.err_at.iter().map(|e| e.6))
                .collect();
            for (i, (c, k)) in b.checks.iter_mut().enumerate() {
                let stops = k.raises()
                    || *k == stage::Kind::Incomplete
                    || k.early_overflow()
                    || keep.contains(&i);
                if !stops {
                    *c = "true".into();
                }
            }
            b.checks.push(("false".into(), stage::Kind::Incomplete));
            writes.clear();
        } else {
            // an ACTION_CONSTRAINT prunes the transition as a CONSTRAINT prunes the state; its
            // unprimed variables and TLCGet("level") are the source state's, even after a
            // composition
            if b.over.take().is_some() {
                b.src = Some("s");
                b.memo_clear();
            }
            b.step_levels = stage::StepLevels::default();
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
            for n in &action_constraints {
                let c = checked(&g, &cfg_written, &named, n)
                    .ok_or_else(|| undefined("ACTION_CONSTRAINT", n))?;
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
            // stage checks on pruned successors before fingerprinting materializes any lazy
            // \cap or \, so a pruned state keeps its lazy sets unevaluated as TLC does
            let prunable = rt_checks
                || constraint.as_ref().is_some_and(|c| c.holds != "true")
                || b.checks.iter().any(|(_, k)| k.prunes());
            let checks = inv_rt.iter().any(|&rt| !rt) || !live.actions.is_empty();
            if prunable && checks {
                pruned = Some(
                    stage_pruned(&g, &b, &inv_list, &inv_rt, &live)
                        .map_err(|m| eyre!("{label}: {m}"))?,
                );
            }
            // TLC's trace ends at the successor its CONSTRAINT or ACTION_CONSTRAINT raised an
            // error on, which was never packed; staged before fingerprinting, which TLC never
            // reaches on it
            let raises = rt_checks
                || constraint
                    .as_ref()
                    .is_some_and(|c: &SlotConstraint| c.checks.iter().any(|(_, k)| k.raises()))
                || ac_from.is_some_and(|ac| b.checks[ac..].iter().any(|(_, k)| k.raises()));
            if pruned.is_some() || raises {
                let after = pruned.as_ref().map_or(&b.stmts, |p: &Pruned| &p.stmts);
                shown = Some(stage_shown(&g, &b, after));
            }
            // TLC fingerprints a successor both constraints keep, which evaluates any lazy
            // \cap or \ it holds, so the errors of that come after all the pruning; a slot that
            // static constraints, or a CONSTRAINT bound a packed variable crosses, already prune
            // never reaches fingerprinting
            let statically_pruned = !rt_checks
                && (constraint.as_ref().is_some_and(|c| c.holds == "false")
                    || b.checks.iter().any(|(c, k)| c == "false" && k.prunes()));
            if lazy && !statically_pruned {
                let lazy_vars: Vec<String> = lay
                    .vars
                    .iter()
                    .filter(|(n, _)| b.assigns.get(n).is_some_and(|v| g.has_deferred_set(v)))
                    .map(|(n, _)| n.clone())
                    .collect();
                let mat_from = b.checks.len();
                match g
                    .materialize_assigned(&mut b)
                    .map_err(|m| eyre!("{label}: {m}"))?
                {
                    None => {
                        fp_from = Some(mat_from);
                        fp_to = Some(b.checks.len());
                        if rt_checks && b.checks.len() > mat_from {
                            rt_lazy_checked.extend(lazy_vars.iter().cloned());
                        }
                        write_vars(&mut b, &mut writes, &mut missing, &|n, _| {
                            lazy_vars.iter().any(|l| l == n)
                        })?;
                        // the slot reads only the checks before `fp_to` as pruning, and TLC
                        // prunes before it fingerprints, so a CONSTRAINT bound inside a value
                        // that held a lazy set cannot be checked in TLC's order
                        if b.checks[fp_to.unwrap_or(b.checks.len())..]
                            .iter()
                            .any(|(_, k)| k.prunes())
                        {
                            bail!(
                                "{label}: a CONSTRAINT bound on {} is not supported: the variable holds a lazy \\cap or \\ that TLC evaluates only after the CONSTRAINT keeps the successor",
                                lazy_vars.join(", ")
                            );
                        }
                    }
                    // under a VIEW TLC fingerprints the view, so the set raises its error only
                    // where something reads it; a state holding it is one warpspec cannot pack
                    Some(why) if view_def.is_some() => {
                        if rt_checks {
                            rt_lazy_unpacked.extend(lazy_vars);
                        }
                        fp_from = Some(b.checks.len());
                        let k = stage::overflow(
                            stage::Why::EvalUncertain,
                            "Next",
                            format!(
                                "a lazy \\cap or \\ that raises TLC's error when evaluated, which TLC under the VIEW stores unevaluated ({why})"
                            ),
                        );
                        b.checks.push(("false".into(), k));
                        fp_to = Some(b.checks.len());
                    }
                    Some(why) => {
                        if rt_checks {
                            rt_lazy_unpacked.extend(lazy_vars);
                        }
                        fp_from = Some(b.checks.len());
                        failing.push(format!("{label} ({why})"));
                        b.checks
                            .push(("false".into(), stage::Kind::Error(Raise::Core)));
                        fp_to = Some(b.checks.len());
                    }
                }
            }
            // its effects run as the slot builds, before the CONSTRAINT can prune, where TLC
            // evaluates it only on a successor the CONSTRAINT keeps
            if b.effects.run().len() > effects_from && !constraints.is_empty() {
                bail!(
                    "an ACTION_CONSTRAINT that runs TLC's TLCSet, Print or PrintT beside a \
                     CONSTRAINT is not supported: TLC runs it only on a successor the \
                     CONSTRAINT keeps"
                );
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
        for (_, _, _, _, _, k, check_ix) in &b.err_at {
            if *k == stage::Kind::Truncated
                && let Some((_, ck)) = b.checks.get_mut(*check_ix)
                && *ck == stage::Kind::Truncated
            {
                *ck = k.stopping();
            }
        }
        let ac_from = ac_from.unwrap_or(b.checks.len());
        let fp_from = fp_from.unwrap_or(b.checks.len());
        let fp_to = fp_to.unwrap_or(fp_from);
        slots.push(Slot {
            label,
            cx: b,
            writes,
            fp_from,
            fp_to,
            pruned,
            shown,
            constraint,
            ac_from,
        });
    }
    if !incomplete.is_empty() {
        notes.push(format!(
            "{} slots leave a variable unassigned and stop the run if enabled, as TLC does: {}",
            incomplete.len(),
            incomplete.join("; ")
        ));
    }
    // a \cdot the Java properties disable stops the generation where Next reaches it
    if g.cdot && g.builtins.cdot_disabled().is_none() {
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
    if !action_constraints.is_empty() {
        notes.push(format!(
            "ACTION_CONSTRAINT {} prunes transitions after they are generated",
            action_constraints.join(", ")
        ));
    }

    if !residual.is_empty() {
        notes.push(format!(
            "{} CONSTRAINT conjuncts are checked on each successor, not as bounds",
            residual.len()
        ));
    }
    let mut rt_constraint_vars: BTreeSet<String> = BTreeSet::new();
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
        rt_constraint_vars = cx.vars_read;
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
    if let Some(v) = rt_lazy_unpacked
        .union(&rt_lazy_checked)
        .find(|v| rt_constraint_vars.contains(*v))
    {
        bail!(
            "a CONSTRAINT that runs TLC's TLCGet, TLCSet, Print or PrintT reads {v}, which a \
             successor assigns a lazy \\cap or \\ that cannot be evaluated before the \
             CONSTRAINT runs"
        );
    }

    let mut cx = Cx::on("s");
    cx.when = rt::When::Successor;
    let mut each = Vec::new();
    let mut invariant_effects = Vec::new();
    let reads_before_invariants = g.rt.reads();
    let sets_before_invariants = g.rt.sets();
    // what Next and the checks of its successors read, which run as `successors` builds each
    // successor, before the runner checks any successor's invariants
    let next_reads = reads_before_invariants > reads_before_next;
    for (n, body, env) in inv_list {
        // the checks this invariant raises are its own, so a failed one names it; a value an
        // earlier invariant cached keeps that one's checks, which run first anyway
        let first = cx.checks.len();
        cx.check_floor = first;
        let effects_from = cx.effects.run().len();
        let value = match g.ev(&mut cx, &env, body) {
            // an error TLC raises evaluating it wherever it is checked, which stops the run
            // as TLC's does, after the invariants before it pass; keep earlier checks (such as
            // an encoding overflow or cut-short sequence in a guard) ahead of the error so an
            // unreachable error arm cannot shadow them
            Err(m) if m.starts_with(cv::EVAL_ERROR) => {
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
            // it checks, as for an error raised evaluating it; keep earlier checks ahead of it
            v if !stage::may_be_bool(&v) => {
                cx.checks
                    .push(("false".into(), stage::Kind::Error(stage::Raise::Core)));
                "true".to_string()
            }
            v => bail!("invariant {n} is not a boolean: {v:?}"),
        };
        let (errors, overflows) = invariant_checks(&cx.checks[first..]);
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
    if kept_after_pruned_fail
        && let Some((i, _)) = each
            .iter()
            .zip(&invariant_effects)
            .find(|(_, fx)| !fx.is_empty())
    {
        bail!(
            "invariant {} runs TLC's TLCSet, Print or PrintT on a later initial state after an \
             initial state the CONSTRAINT prunes failed: TLC stops before checking the later \
             initial state unless -continue is set, which is not supported",
            i.name
        );
    }
    if pruned_init_reads && g.rt.sets() > sets_before_invariants {
        bail!(
            "an invariant reads a register on an initial state the CONSTRAINT prunes while an \
             invariant writes one on an earlier initial state: TLC checks each initial state's \
             invariants in Init's order, which is not supported"
        );
    }
    if init_constraint_reads && g.rt.sets() > sets_before_invariants {
        bail!(
            "a CONSTRAINT reads a register on an initial state while an invariant writes one on \
             an earlier initial state: TLC checks each initial state's invariants before the next \
             state's CONSTRAINT, which is not supported"
        );
    }
    if init_view_reads && g.rt.sets() > sets_before_invariants {
        bail!(
            "a VIEW reads a register on an initial state while an invariant writes one on an \
             earlier initial state: TLC checks each initial state's invariants before the next \
             state's VIEW, which is not supported"
        );
    }
    // past the initial states, TLC checks each successor's invariants before it evaluates the
    // next branch of Next, where the runner checks them once it has built the state's
    // successors, and a slot that folds a primeless fork runs every branch's write before its
    // one successor: a register one writes and the other reads would see another value
    let inv_reads = g.rt.reads() > reads_before_invariants;
    let inv_sets = g.rt.sets() > sets_before_invariants;
    if (g.forked_sets.get() && inv_reads) || (inv_sets && next_reads) {
        bail!(
            "an invariant reads a register that a fork of Next writes, or writes one that Next \
             reads: TLC checks each successor's invariants before it evaluates the next branch \
             of Next, which is not supported"
        );
    }
    // a successor the CONSTRAINT or ACTION_CONSTRAINT prunes has its invariants checked over
    // the values its slot computes, which leaves out one that runs TLC's operators there; so
    // one that runs them and may fail is refused
    if (!residual.is_empty() || !action_constraints.is_empty())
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
    if (con_bounds || !action_constraints.is_empty())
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
    if invariant_effects.iter().any(|e| !e.is_empty())
        && let Some(v) = rt_lazy_unpacked
            .union(&rt_lazy_checked)
            .find(|v| cx.vars_read.contains(*v))
    {
        bail!(
            "an INVARIANT that runs TLC's TLCSet, Print or PrintT beside a runtime CONSTRAINT \
             reads {v}, which a successor assigns a lazy \\cap or \\ that cannot be evaluated \
             before the CONSTRAINT runs"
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

    let (live, live_notes) = live.lower(&g, canon.is_some()).map_err(|m| {
        hinted(
            GenHint::SkipLiveness,
            format!("{m} (--skip-liveness checks safety only)"),
        )
    })?;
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
        start.splice(0..0, g.rt.seeded().into_iter().map(|x| (0, x)));
    }
    let rt = (!ops.is_empty() || !start.is_empty()).then(|| rt::RtModel {
        start,
        one_worker: g.rt.writes(),
        prints: g.rt.prints(),
        ops: ops.clone(),
        constraint: rt_constraint,
        invariants: invariant_effects,
    });
    // the liveness pass expands each state once, in the search's order, as TLC's search
    // does, so the level and the registers the ASSUMEs set read as TLC's. TLC's liveness
    // checker evaluates Next again for each step and ENABLED atom, printing each time,
    // which the pass's atoms do not, and checks the steps out of the order a register
    // write would need
    let prints = ops.iter().any(|o| o.name == "Print" || o.name == "PrintT");
    if live.on() && (g.rt.writes() || (prints && live.reevaluates_actions)) {
        return Err(hinted(
            GenHint::SkipLiveness,
            format!(
                "{} with liveness PROPERTIES is not supported: TLC's liveness checker evaluates the actions again as it checks steps and ENABLED (--skip-liveness checks safety only)",
                rt::names(&ops)
            ),
        ));
    }
    // the pass evaluates the atoms without their effects, so a print or register write TLC
    // makes each time it evaluates one would go missing
    if let Some(atom) = &live.effectful {
        return Err(hinted(
            GenHint::SkipLiveness,
            format!(
                "{atom} calls Print, PrintT or TLCSet, which TLC runs each time its liveness checker evaluates the formula: not supported (--skip-liveness checks safety only)"
            ),
        ));
    }
    if let Some(r) = &rt {
        notes.push(format!(
            "{} run as the CPU explores states, as TLC runs them{}",
            rt::names(&r.ops),
            if r.one_worker { ", on one worker" } else { "" }
        ));
    }

    // TLC counts every state Init emits as generated, including equal states emitted by
    // separate branches, before deduplicating into the fingerprint set
    let init_generated = usize::try_from(emitted).unwrap_or(usize::MAX);
    let init_views = if view.is_some() && stream == InitStream::Search {
        init_views.len()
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
        let Some(p) = &s.shown else { continue };
        for (n, v) in &p.vars {
            if let Err(m) = v {
                notes.push(format!(
                    "{}: a counterexample trace ending in a successor it builds and CONSTRAINT or ACTION_CONSTRAINT prunes or fails on cannot print {n} ({m}); the check itself still runs",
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
                .map(|v| Some((v.clone(), g.const_cv(a.get(v)?)?)))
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
            let tried = a.eval(&g, &s, &s, alias::StepLevel { cur: 1, next: 1 });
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
        names: name_order,
        intern,
        interned,
        layout,
        init,
        init_at,
        init_pruned,
        init_generated,
        init_views,
        slots,
        invariants,
        constraints: (constraints.iter().map(|c| ("CONSTRAINT", c.clone())))
            .chain(
                action_constraints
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
        no_next_action: no_next,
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

/// Refuses a CONSTRAINT or ACTION_CONSTRAINT that may raise an error on a successor, whose
/// checks are `checks`: TLC traces the successor it was evaluating and exits by the error's
/// Java class (255 for `\div` by 0, 75 for a value outside a domain, 14 for Assert), where
/// the compiled run reports an error computing a successor of its predecessor
/// Refuses a SPECIFICATION that conjoins a constant TLC may not read as TRUE: TLC reads each
/// such conjunct by its value as it reads the cfg, between the INVARIANTs' and the
/// PROPERTYs' values, and stops on one that is FALSE ("The spec is trivially false"), which
/// the compiled model would read as an initial predicate with no state
fn refuse_spec_constants(
    g: &Gen,
    levels: &HashMap<String, Level>,
    constants: &HashSet<&str>,
    spec: &str,
) -> Result<()> {
    let r = g.subst.get(spec).map_or(spec, String::as_str);
    // a SPECIFICATION that is itself constant is refused with its value as Init is read
    if startup_constant(g, levels, r).is_some() {
        return Ok(());
    }
    // a SPECIFICATION the generator cannot split is refused where Init and Next are read
    let Ok(parts) = g.spec_parts(spec) else {
        return Ok(());
    };
    let is_constant = |n: &str| {
        g.vars.iter().all(|v| v != n)
            && (constants.contains(n)
                || startup_constant(g, levels, g.subst.get(n).map_or(n, String::as_str)).is_some())
    };
    // the walk has followed each LET and application to the conjuncts TLC reads, and
    // `spec_inits` reads a constant among them by its value; one whose value the generator
    // does not hold may not be TRUE
    for (a, env) in parts.init {
        let constant = match a {
            Ast::Ident(n) => stage::lookup(&env, n).is_none() && is_constant(n),
            _ => false,
        };
        if constant && !matches!(startup_value(g, a), Startup::Value(_)) {
            bail!(
                "a SPECIFICATION that conjoins a constant whose value the generator cannot \
                 compute is not supported: TLC reads it by its value as it reads the cfg"
            );
        }
    }
    Ok(())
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
            // checked first, earlier overflows/cuts in this invariant still win, and TLC
            // evaluates none after it
            Err(m) if m.starts_with(EVAL_ERROR) => {
                cx.checks
                    .push(("false".into(), stage::Kind::Error(stage::Raise::Core)));
                let (errors, overflows) = invariant_checks(&cx.checks[first..]);
                each.push(Invariant {
                    name: n.clone(),
                    holds: "true".into(),
                    errors,
                    overflows,
                });
                break;
            }
            Err(m) => bail!(
                "invariant {n} on a successor CONSTRAINT or ACTION_CONSTRAINT prunes, which TLC checks: {m}"
            ),
        };
        let (errors, overflows) = invariant_checks(&cx.checks[first..]);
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
        // the assignments hold the pruned successor, so `A \\cdot B` is tested on the step
        // as the unpruned check does, not walked into new successors
        let base = Cx {
            src: b.src,
            assigns: b.assigns.clone(),
            no_family: true,
            live: true,
            step: true,
            ..Default::default()
        };
        let a = liveness::implied_step(g, &live.step[*k], base, &mut cx, &mut seen).map_err(
            |m| eyre!("PROPERTY {n} on a transition CONSTRAINT or ACTION_CONSTRAINT prunes, which TLC checks: {m}"),
        )?;
        actions.push(a);
    }
    Ok(Pruned {
        stmts: cx.stmts,
        invs: each,
        actions,
    })
}

/// The successor slot `b` builds as a trace prints it, staged after the statements `after`,
/// which start with the slot's own
fn stage_shown(g: &Gen, b: &Cx, after: &[stage::Stmt]) -> ShownSuccessor {
    let mut cx = Cx {
        src: b.src,
        stmts: after.to_vec(),
        assigns: b.assigns.clone(),
        primed: true,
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
    ShownSuccessor {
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

/// The size past which generation tries again with an action's `\E` over many members as a
/// loop and with wide sets held as interned handles, which compile much faster than code
/// unrolled per member; the usual cause is a set operation over a runtime set
const SOFT_MAX_BYTES: usize = 16 << 20;

/// The size past which the model is refused: code still this large once looped and interned
/// takes rustc many minutes or more
const HARD_MAX_BYTES: usize = 64 << 20;

/// Where generated code of some size stands against [`SOFT_MAX_BYTES`] and [`HARD_MAX_BYTES`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CodeSize {
    /// At most [`SOFT_MAX_BYTES`]: kept as generated
    Small,
    /// Past [`SOFT_MAX_BYTES`] and at most [`HARD_MAX_BYTES`]: generated again with loops and
    /// interned variables where those apply, and kept when neither does
    Large,
    /// Past [`HARD_MAX_BYTES`]: refused
    TooLarge,
}

impl CodeSize {
    fn of(bytes: usize) -> Self {
        if bytes <= SOFT_MAX_BYTES {
            Self::Small
        } else if bytes <= HARD_MAX_BYTES {
            Self::Large
        } else {
            Self::TooLarge
        }
    }
}

/// `bytes` in whole MB, rounded up so code just past a limit never reads as the limit itself
fn megabytes(bytes: usize) -> usize {
    bytes.div_ceil(1 << 20)
}

/// The refusal of a model whose generated code is `bytes`, past [`HARD_MAX_BYTES`]
fn too_large(bytes: usize, live: bool) -> String {
    // the liveness atoms restage the actions, so a model may fit without them
    let hint = if live {
        " (--skip-liveness checks safety only)"
    } else {
        ""
    };
    format!(
        "generated code is {} MB, over the {} MB limit: runtime set operations unroll per element{hint}",
        megabytes(bytes),
        HARD_MAX_BYTES >> 20
    )
}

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
/// [`SOFT_MAX_BYTES`]. Each such variable is found by one failed or flagged generation and typed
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
        stage::UNROLLED_MEMBERS.with(|u| u.set(false));
        let res = generate(&args);
        let wanted = stage::DYN_WANT.with(|w| w.take());
        let sparse = stage::SPARSIFIED.with(|s| s.take());
        let unrolled = stage::UNROLLED_MEMBERS.with(|u| u.get());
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
                if CodeSize::of(src.len()) == CodeSize::Small {
                    return Ok((out.0, out.1, src));
                }
                // unrolling an action's `\E` over a set's members folds each one, which is
                // smaller than a loop for most models, but not where each member's branch is
                // large; a packed loop is tried before any variable is interned
                if !args.member_loops && out.0.unrolled_members {
                    args.member_loops = true;
                    loops_why = Some(format!("is over {} MB", SOFT_MAX_BYTES >> 20));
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
                        "its sets range over {} values, and the generated code unrolled per value is {} MB, over {} MB",
                        l.set_bits(),
                        megabytes(src.len()),
                        SOFT_MAX_BYTES >> 20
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
                        "its sets range over more than {} values, and the generated code unrolled per slot of the sparse set that packs them is {} MB, over {} MB",
                        ty::MAX_SET_BITS,
                        megabytes(src.len()),
                        SOFT_MAX_BYTES >> 20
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
            } else if !args.member_loops && unrolled && format!("{e}").contains("temporaries") {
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
        option_scopes,
        mut uses,
        cfg,
        scoped_values,
        cdot,
        levels,
        all_params,
        view_written,
        order,
        tables,
        java_methods,
        skipped_defs,
        name_order: _name_order,
        ..
    } = front(args)?;
    let builtins = Rc::new(const_eval::Builtins::new(
        builtins_config(args, &cfg, &scoped_values)?,
        order.clone(),
    ));
    let mut g = new_gen(
        &modules,
        &mut uses,
        &cfg,
        CfgValues {
            scoped: &scoped_values,
            tables: &tables,
            java_methods,
            skipped_defs,
        },
        cdot,
        order.clone(),
        builtins.clone(),
    );
    let mut opt_gens: Vec<Gen<'_>> = option_scopes
        .iter()
        .map(|opt| {
            new_option_gen(
                opt,
                &modules,
                &cfg,
                CfgValues {
                    scoped: &scoped_values,
                    tables: &tables,
                    java_methods: HashMap::new(),
                    skipped_defs: HashMap::new(),
                },
                order.clone(),
                builtins.clone(),
            )
        })
        .collect();
    let req: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(input)?)?;
    // TLC prints the trace through the values its startup computed, as a POSTCONDITION reads
    // them
    postcondition::replay_startup(&mut g, &modules, &option_scopes, &mut opt_gens, &req)?;
    // TLC's -view prints each state through the cfg's VIEW instead
    let through = match req["view"].as_bool() == Some(true) {
        true => {
            let name = cfg
                .view
                .as_deref()
                .ok_or_else(|| eyre!("{} names no VIEW", args.cfg.display()))?;
            let def = view_written.ok_or_else(|| eyre!("VIEW {name}: no operator is defined"))?;
            let params = all_params.get(&def.name).cloned().unwrap_or_default();
            Through::View(view::View::new(name, def, &params, &g.vars))
        }
        false => {
            let name = cfg
                .alias
                .as_deref()
                .ok_or_else(|| eyre!("{} names no ALIAS", args.cfg.display()))?;
            Through::Alias(alias::Alias::new(&g, name, &levels).map_err(|m| eyre!(m))?)
        }
    };
    let models = alias::model_values(&g);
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
        // a state's level is its place in its behavior, from the first state of its trace
        let level = |i: usize| i.saturating_sub(first) as i64 + 1;
        let levels = alias::StepLevel {
            cur: level(cur),
            next: level(next),
        };
        let out = match &through {
            Through::Alias(a) => a.step(&g, &map(cur)?, &map(next)?, levels, &states[cur]),
            Through::View(v) => v.step(&g, &states[cur]),
        };
        steps.push(out);
    }
    std::fs::write(
        &args.out,
        serde_json::to_string(&match &through {
            Through::Alias(a) => serde_json::json!({"alias": a.name(), "steps": steps}),
            Through::View(v) => serde_json::json!({"view": v.name(), "steps": steps}),
        })?,
    )?;
    Ok(())
}

/// What `--eval-alias` prints each state through
enum Through<'a> {
    /// The cfg's ALIAS
    Alias(alias::Alias<'a>),
    /// The cfg's VIEW, for TLC's `-view`
    View(view::View),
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

/// Function that executes an external `IOExec` child process and captures its output
pub type ProcessRunner = fn(&mut std::process::Command) -> std::io::Result<std::process::Output>;

static PROCESS_RUNNER: std::sync::OnceLock<ProcessRunner> = std::sync::OnceLock::new();

/// Registers the process runner `IOExec` uses to spawn external commands, such as the CLI's
/// tracked process-group runner so `SIGTERM`/`SIGINT` kills `IOExec` children cleanly
pub fn set_process_runner(runner: ProcessRunner) {
    let _ = PROCESS_RUNNER.set(runner);
}

/// Runs an external `IOExec` command through the registered runner, or `Command::output`
pub(crate) fn run_external_command(
    cmd: &mut std::process::Command,
) -> std::io::Result<std::process::Output> {
    match PROCESS_RUNNER.get() {
        Some(runner) => runner(cmd),
        None => cmd.output(),
    }
}

/// Outcome of an in-process generator run (`run_in_process`)
#[derive(Debug)]
pub struct RunOutput {
    /// Exit status: `None` on success, `Some(code)` on failure (TLC's exit code for a
    /// [`Rejected`] spec/cfg/init error, or `1` otherwise)
    pub exit_code: Option<i32>,
    /// Typed metadata recorded by the run, matching `--meta-out`
    pub meta: warpspec_trace::gen_meta::GenMeta,
    /// Protocol and diagnostic text that CLI mode writes to stderr
    pub stderr: String,
}

/// Converts a generator error into the typed failure and optional hint written into `GenMeta`
fn to_failure(e: &color_eyre::Report) -> (GenFailure, Option<GenHint>) {
    if let Some(r) = e.downcast_ref::<Rejected>() {
        return (r.failure(), None);
    }
    if let Some(h) = e.downcast_ref::<Hinted>() {
        return (GenFailure::Other(cv::unmarked(&h.message)), Some(h.hint));
    }
    (GenFailure::Other(cv::unmarked(&format!("{e:#}"))), None)
}

/// Runs the generator in-process on a fresh `GEN_STACK` worker thread from `argv` (whose
/// element 0 is the program name), returning its exit code, typed [`GenMeta`], and captured
/// protocol lines without writing to stderr or spawning a subprocess
pub fn run_in_process<I, T>(argv: I) -> RunOutput
where
    I: IntoIterator<Item = T>,
    T: Into<std::ffi::OsString> + Clone,
{
    let args = match Args::try_parse_from(argv) {
        Ok(args) => args,
        Err(e) => {
            let msg = e.to_string();
            return RunOutput {
                exit_code: if e.use_stderr() { Some(1) } else { None },
                meta: warpspec_trace::gen_meta::GenMeta {
                    finished: true,
                    failure: e.use_stderr().then(|| GenFailure::Other(msg.clone())),
                    generator_id: meta::identity(),
                    ..warpspec_trace::gen_meta::GenMeta::started()
                },
                stderr: msg,
            };
        }
    };
    let worker = std::thread::Builder::new()
        .name("warpspec-gen".into())
        .stack_size(GEN_STACK)
        .spawn(move || {
            meta::enter_in_process();
            let out = dispatch_on_worker(args);
            let (exit_code, failure, err_line) = match &out {
                Ok(()) => (None, None, None),
                Err(e) => {
                    let code = e.downcast_ref::<Rejected>().map_or(1, Rejected::exit_code);
                    (
                        Some(code),
                        Some(to_failure(e)),
                        Some(format!("Error: {e:?}\n")),
                    )
                }
            };
            let (meta, mut stderr) = meta::leave_in_process(failure);
            if let Some(line) = err_line {
                stderr.push_str(&line);
            }
            RunOutput {
                exit_code,
                meta,
                stderr,
            }
        });
    match worker {
        Ok(handle) => match handle.join() {
            Ok(out) => out,
            Err(panic) => {
                let msg = panic
                    .downcast_ref::<&str>()
                    .map(|s| (*s).to_string())
                    .or_else(|| panic.downcast_ref::<String>().cloned())
                    .unwrap_or_else(|| "generator thread panicked".to_string());
                RunOutput {
                    exit_code: Some(1),
                    meta: warpspec_trace::gen_meta::GenMeta {
                        finished: false,
                        failure: Some(GenFailure::Other(msg.clone())),
                        generator_id: meta::identity(),
                        ..warpspec_trace::gen_meta::GenMeta::started()
                    },
                    stderr: format!("{msg}\n"),
                }
            }
        },
        Err(e) => {
            let msg = format!("spawn generator thread: {e}");
            RunOutput {
                exit_code: Some(1),
                meta: warpspec_trace::gen_meta::GenMeta {
                    finished: true,
                    failure: Some(GenFailure::Other(msg.clone())),
                    generator_id: meta::identity(),
                    ..warpspec_trace::gen_meta::GenMeta::started()
                },
                stderr: format!("{msg}\n"),
            }
        }
    }
}

/// Runs the generator CLI from `argv` (whose element 0 is the program name), printing
/// protocol lines and diagnostics to stderr and writing `--meta-out` when requested
pub fn run_cli<I, T>(argv: I) -> std::process::ExitCode
where
    I: IntoIterator<Item = T>,
    T: Into<std::ffi::OsString> + Clone,
{
    let args = match Args::try_parse_from(argv) {
        Ok(args) => args,
        Err(e) => {
            let _ = e.print();
            return if e.use_stderr() {
                std::process::ExitCode::from(2)
            } else {
                std::process::ExitCode::SUCCESS
            };
        }
    };
    // first, so warpspec reads the contract even from a run that crashes
    if let Some(p) = &args.meta_out
        && let Err(e) = refuse_shared_meta(&args, p).and_then(|()| meta::write_started(p))
    {
        eprintln!("Error: {e:?}");
        return std::process::ExitCode::from(1);
    }
    let meta_out = args.meta_out.clone();
    let worker = match std::thread::Builder::new()
        .name("warpspec-gen".into())
        .stack_size(GEN_STACK)
        .spawn(move || {
            meta::enter_cli(meta_out);
            let out = dispatch_on_worker(args);
            let failure = out.as_ref().err().map(to_failure);
            let finish = meta::leave_cli(failure);
            (out, finish)
        }) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("Error: spawn generator thread: {e}");
            return std::process::ExitCode::from(1);
        }
    };
    let (out, finish) = match worker.join() {
        Ok(r) => r,
        Err(panic) => std::panic::resume_unwind(panic),
    };
    if let Err(e) = finish {
        eprintln!("Error: {e:?}");
        return std::process::ExitCode::from(1);
    }
    match out {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("Error: {e:?}");
            let code = e
                .downcast_ref::<Rejected>()
                .map_or(1, |r| u8::try_from(r.exit_code()).unwrap_or(1));
            std::process::ExitCode::from(code)
        }
    }
}

/// Checks the command line's outputs, then dispatches on the current `GEN_STACK` worker thread
fn dispatch_on_worker(mut args: Args) -> Result<()> {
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
        return postcondition::evaluate(&args, input);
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
    run(&args)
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
    if CodeSize::of(src.len()) == CodeSize::TooLarge {
        let msg = too_large(src.len(), model.live.on());
        if model.live.on() {
            return Err(hinted(GenHint::SkipLiveness, msg));
        }
        bail!("{msg}");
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
        // only the Rust model checks PROPERTIES on TLC's graph of views
        let view_props = gpu::view_properties(&model, spec_src.as_ref(), *target);
        if !view_props.is_empty() {
            stale()?;
            refused.push((*target, view_props));
            continue;
        }
        if let (Target::Gpu(_), Some(b)) = (target, gpu::init_raises(&model)) {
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
    if model.no_next_action {
        meta::no_next_action();
    }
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
                .push(std::rc::Rc::new(warpspec_syntax::lower::Def {
                    name,
                    op_arity: vec![0; params.len()],
                    params,
                    body,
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
                std::rc::Rc::new(match standard_copy(scopes, m, d) {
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
                    md.defs[x] = Rc::new(Def {
                        name: d.name.clone(),
                        params: d.params.clone(),
                        op_arity: d.op_arity.clone(),
                        body,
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

/// A module-scoped override of the cfg, which TLC sets on the body of the definition it names
/// in its module's scope (`SpecProcessor.processSpec`)
#[derive(Clone, Debug)]
enum BodyOverride {
    /// `x = [M]v`, read through the constant `cfg::value_name(M, x)`
    Value(cfg::ScopedValue),
    /// `x <-[M] y`
    Subst {
        module: String,
        name: String,
        by: String,
    },
}

impl BodyOverride {
    fn module(&self) -> &str {
        match self {
            Self::Value(v) => &v.module,
            Self::Subst { module, .. } => module,
        }
    }

    fn name(&self) -> &str {
        match self {
            Self::Value(v) => &v.name,
            Self::Subst { name, .. } => name,
        }
    }
}

/// The override each body holds once TLC has applied the cfg's module-scoped ones, in its
/// order: every value, then every substitution, each kind module by module in SANY's order,
/// which finishes a module after those it reads, so a later one on the same body replaces an
/// earlier one whatever the cfg's order. Two on one body from modules neither of which reads
/// the other are refused, as only SANY's order of unrelated modules decides. The cfg's
/// entries are one per module and name already (`cfg::last_by`)
fn body_overrides(
    scopes: &subst::Scopes,
    values: &[cfg::ScopedValue],
    substs: &[(String, String, String)],
) -> Result<Vec<(subst::DeclId, BodyOverride)>> {
    let entries = values
        .iter()
        .map(|v| BodyOverride::Value(v.clone()))
        .chain(substs.iter().map(|(m, x, y)| BodyOverride::Subst {
            module: m.clone(),
            name: x.clone(),
            by: y.clone(),
        }));
    let mut held: Vec<(subst::DeclId, BodyOverride)> = Vec::new();
    for o in entries {
        let (m, x) = (o.module(), o.name());
        // a name the module's scope does not hold is reported where it is applied
        let layer = scopes.body(m, x).unwrap_or_else(|| subst::DeclId {
            name: x.to_string(),
            at: subst::Node::Written(m.to_string()),
        });
        let Some(k) = held.iter().position(|(l, _)| *l == layer) else {
            held.push((layer, o));
            continue;
        };
        let before = &held[k].1;
        let replaces = match (before, &o) {
            (BodyOverride::Value(_), BodyOverride::Subst { .. }) => true,
            _ if scopes.reads(m, before.module()) => true,
            _ if scopes.reads(before.module(), m) => false,
            _ => bail!(
                "the cfg overrides {x} in {} and in {m}, which reach one definition: TLC applies the one scoped to the module SANY finishes last, which neither module reading the other leaves to SANY's order",
                before.module()
            ),
        };
        if replaces {
            held[k].1 = o;
        }
    }
    Ok(held)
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

/// Applies the cfg's module-scoped overrides as TLC holds them (`body_overrides`): each
/// definition reads the override of the outermost body it reads that holds one, so one
/// scoped to a module reaches every module and INSTANCE copy sharing that body, a named
/// instance's `I!Op` included. A body no loaded definition holds, such as a standard
/// operator's, is read as the substitution wherever a module sharing its declaration names
/// it, ASSUMEs included, unless an unscoped override of that declaration, which TLC's lookup
/// reads first, holds it
fn apply_body_overrides(
    modules: &mut [Module],
    scopes: &subst::Scopes,
    winners: &[(subst::DeclId, BodyOverride)],
    instance_params: &HashMap<(String, String), usize>,
    unscoped: &HashSet<String>,
) -> Result<()> {
    let replace = |d: &Def, body| {
        Rc::new(Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body,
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
            let body = match &winners[k].1 {
                BodyOverride::Value(v) => {
                    // a definition of a parameterized instance `P(a, b)!X` takes a and b first
                    let leading = instance_params
                        .get(&(md.name.clone(), d.name.clone()))
                        .copied()
                        .unwrap_or(0);
                    if d.params.len() != leading {
                        bail!(
                            "CONSTANT {} = [{}]: {} takes arguments, so it cannot be given a value",
                            v.name,
                            v.module,
                            d.name
                        );
                    }
                    Ast::Ident(cfg::value_name(&v.module, &v.name))
                }
                BodyOverride::Subst { module, name, by } => {
                    if d.params.iter().any(|p| p == by) {
                        bail!(
                            "CONSTANT {name} <-[{module}] {by}: {} binds {by} itself",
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
    for ((layer, o), applied) in winners.iter().zip(applied) {
        let from = match &layer.at {
            subst::Node::Written(e) | subst::Node::Copied { from: e, .. } => e,
        };
        match o {
            BodyOverride::Value(v) if !applied => {
                bail!(
                    "CONSTANT {} = [{}]: no loaded module {} defines {}",
                    v.name,
                    v.module,
                    v.module,
                    v.name
                );
            }
            BodyOverride::Subst { module, name, by } if scopes.standard_module(from) => {
                // every module whose scope reads this standard body sees the scoped override,
                // unless its declaration is the root's declaration and an unscoped override
                // sits on it, which TLC's lookup reads first
                let shadowed = unscoped
                    .contains(name)
                    .then(|| scopes.root_node(name))
                    .flatten();
                rename_standard_uses(modules, scopes, layer, shadowed.as_ref(), module, name, by)?;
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
        Rc::new(Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body,
        })
    };
    let sharing = scopes.sharing_body(body, shadowed);
    let err = |w: String| eyre!("CONSTANT {x} <-[{m}] {y}: {w}");
    for md in modules.iter_mut() {
        for j in 0..md.defs.len() {
            let d = md.defs[j].clone();
            if !sharing.contains(&written_as(md, &d).0) {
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
        let (Ok(kv_v), Ok(sv_v)) = (g.ev(&mut cx, env, k), g.ev(&mut cx, env, r)) else {
            continue;
        };
        let (Some(k), Some(s)) = (g.const_cv(&kv_v), g.const_cv(&sv_v)) else {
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
        // an infix chain nests to the left, so collect the conjuncts at every depth
        fn conjuncts<'b>(a: &'b Ast, out: &mut Vec<&'b Ast>) {
            match a {
                Ast::And(xs) => xs.iter().for_each(|x| conjuncts(x, out)),
                e => out.push(e),
            }
        }
        let mut atoms = Vec::new();
        conjuncts(body, &mut atoms);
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
        // TLC computes it while it reads the spec, before its checker exists
        g.builtins.set_substituting(true);
        let mut cx = Cx::default();
        let result = g.ev(&mut cx, &None, &d.body);
        g.builtins.set_substituting(false);
        // a constant's guards fold away, so an error check that is simply false, such as
        // `Assert(FALSE, msg)`'s in the branch an `IF TRUE` takes, is one TLC raises
        let result = match result {
            Ok(_) if cx.checks.iter().any(|(c, k)| c == "false" && k.raises()) => {
                Err(format!("{EVAL_ERROR}: evaluating {y} raises an error"))
            }
            r => r,
        };
        if result.is_ok() {
            g.promote_unconditional_fn_norms(&cx);
        }
        if g.subst_cycle.get() {
            bail!(
                "the cfg substitutes {y} for {x}, and {y} refers back to {x} through the cfg's substitutions, on which TLC overflows its stack"
            );
        }
        // TLC fails only where its evaluation fails and the replacement is above constant
        // level: it reached a variable, so `IF TRUE THEN 2 ELSE x` and `ENABLED TRUE` stand,
        // or it calls a Java operator TLC levels above constant, such as `TLCGet("diameter")`,
        // which is undefined before the checker exists; an error of a constant is not this one
        let read_state = g.state_reads.get() > before;
        let Err(m) = result else {
            continue;
        };
        if !constants.contains(x.as_str())
            || !(read_state || above_constant(g, &d.body, &mut HashSet::new()))
        {
            continue;
        }
        // an evaluation the generator cannot make with no variable read, such as
        // `TLCGet("revision")`, which TLC answers, is no error of TLC's
        if !read_state && !m.starts_with(EVAL_ERROR) {
            bail!(
                "the cfg substitutes {y} for the constant {x}, which TLC computes before its checker exists: {m}"
            );
        }
        return Err(config_error(format!(
            "the cfg substitutes {y}, which is not a constant, for the constant {x}, which TLC refuses (\"The configuration file substitutes constant {x} with non-constant {y}\")"
        )));
    }
    Ok(())
}

/// Whether `a` is above SANY's constant level, through the definitions it names: it reads a
/// variable, or primes, `UNCHANGED`, `[A]_v`, `\cdot`, `ENABLED` or a temporal operator raise
/// it. TLC evaluates a constant-level definition once at startup and leaves the others be
fn above_constant(g: &Gen, a: &Ast, seen: &mut HashSet<usize>) -> bool {
    above_constant_in(g, a, seen, &mut Vec::new())
}

/// [`above_constant`] under the LET definitions in `local`, whose names shadow the module's
fn above_constant_in(g: &Gen, a: &Ast, seen: &mut HashSet<usize>, local: &mut Vec<String>) -> bool {
    if above_constant_shallow(a) {
        return true;
    }
    if let Ast::Let(defs, body) = a {
        let n = local.len();
        local.extend(defs.iter().map(|d| d.name.clone()));
        let above = defs
            .iter()
            .any(|d| above_constant_in(g, &d.body, seen, local))
            || above_constant_in(g, body, seen, local);
        local.truncate(n);
        return above;
    }
    let shadowed = |local: &[String], n: &str| local.iter().any(|l| l == n);
    match a {
        // the Java operators TLC gives a level above constant (`minLevel = 1`), as they read
        // the checker's state
        Ast::Ident(n) | Ast::Apply(n, _)
            if !shadowed(local, n) && level::reads_checker_state(g, n) =>
        {
            return true;
        }
        _ => {}
    }
    if warpspec_syntax::lower::children(a)
        .into_iter()
        .any(|c| above_constant_in(g, c, seen, local))
    {
        return true;
    }
    let (Ast::Ident(n) | Ast::Apply(n, _)) = a else {
        return false;
    };
    if shadowed(local, n) {
        return false;
    }
    let n = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
    if g.consts.contains_key(n) {
        return false;
    }
    if g.vars.iter().any(|v| v == n) {
        return true;
    }
    match g.defs.get(n) {
        Some(d) if seen.insert(&d.body as *const Ast as usize) => {
            above_constant_in(g, &d.body, seen, &mut Vec::new())
        }
        _ => false,
    }
}

/// Whether `a`'s own form, apart from what it names, is above constant level: a prime,
/// `UNCHANGED`, `[A]_v`, `\cdot`, `ENABLED` or a temporal operator
fn above_constant_shallow(a: &Ast) -> bool {
    match a {
        Ast::Prime(_) | Ast::Unchanged(_) | Ast::BoxAction(..) | Ast::Temporal(..) => true,
        Ast::Bin(op, ..) => *op == act::CDOT,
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
            fn_always: Vec::new(),
            fn_cond: Vec::new(),
        },
        line,
    ))
}

/// How TLC's startup `deepNormalize()` and runtime `fingerPrint()` treat a constant-level
/// `VIEW` expression whose lazy set constructors may fold to `{}` during staging
#[derive(Clone, Copy, PartialEq, Eq)]
enum ViewNorm {
    /// TLC's startup `deepNormalize()` succeeds, so TLC rejects the constant VIEW (exit 151)
    Normalizes,
    /// `deepNormalize()` fails (so TLC keeps the VIEW as an expression and does not exit 151),
    /// while runtime `fingerPrint()` still succeeds (e.g. `{FALSE, 1} \X {}`)
    DeepNormalizeOnly,
    /// Both `deepNormalize()` and runtime `fingerPrint()` fail (e.g. `{y \in {FALSE, 1} : FALSE}`)
    FailsFingerprint,
}

impl ViewNorm {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::FailsFingerprint, _) | (_, Self::FailsFingerprint) => Self::FailsFingerprint,
            (Self::DeepNormalizeOnly, _) | (_, Self::DeepNormalizeOnly) => Self::DeepNormalizeOnly,
            (Self::Normalizes, Self::Normalizes) => Self::Normalizes,
        }
    }
}

/// Checks lazy TLC set/composite expressions in a constant-level VIEW `a` whose unnormalizable
/// operands staging may have eagerly folded away (such as `({FALSE, 1} \X {}) \cup {}`,
/// `SUBSET ({FALSE, 1} \X {})`, `UNION {{FALSE, 1} \X {}}`, or `{y \in {FALSE, 1} : FALSE}`)
fn view_lazy_norm<'a>(g: &Gen<'a>, env: &Env<'a>, a: &'a Ast, depth: usize) -> ViewNorm {
    if depth > 64 {
        return ViewNorm::Normalizes;
    }
    let eval_c = |x: &'a Ast| -> Option<CV> {
        let mut cx = Cx::on("s");
        // a lazy set, such as a product, is the constant it stands for
        match g.ev(&mut cx, env, x) {
            Ok(v) if cx.checks.is_empty() => g.const_cv(&v),
            _ => None,
        }
    };
    let check_lazy_operand = |x: &'a Ast| -> ViewNorm {
        let from_cv = match eval_c(x) {
            Some(c) if Gen::unnormalizable(&c) => {
                if Gen::printable(&c) {
                    ViewNorm::DeepNormalizeOnly
                } else {
                    ViewNorm::FailsFingerprint
                }
            }
            _ => ViewNorm::Normalizes,
        };
        from_cv.join(view_lazy_norm(g, env, x, depth + 1))
    };
    match a {
        Ast::Ident(n) => {
            if let Some(b) = stage::lookup(env, n) {
                return match b {
                    stage::Bind::Lazy(body, e2, _) => view_lazy_norm(g, e2, body, depth + 1),
                    _ => ViewNorm::Normalizes,
                };
            }
            if g.consts.contains_key(n.as_str()) {
                return ViewNorm::Normalizes;
            }
            let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
            if g.consts.contains_key(r) {
                return ViewNorm::Normalizes;
            }
            match g.defs.get(r).copied() {
                Some(d) if d.params.is_empty() => view_lazy_norm(g, &None, &d.body, depth + 1),
                _ => ViewNorm::Normalizes,
            }
        }
        Ast::If(cond, then_a, else_a) => match eval_c(cond) {
            Some(CV::Bool(true)) => view_lazy_norm(g, env, then_a, depth + 1),
            Some(CV::Bool(false)) => view_lazy_norm(g, env, else_a, depth + 1),
            _ => ViewNorm::Normalizes,
        },
        Ast::Let(defs, body) => {
            let e = g.bind_let(env, defs);
            view_lazy_norm(g, &e, body, depth + 1)
        }
        Ast::Prefix("SUBSET" | "UNION", x) => check_lazy_operand(x),
        Ast::Bin("\\cup" | "\\", l, r) => check_lazy_operand(l).join(check_lazy_operand(r)),
        Ast::SetFilter(b, _) => check_lazy_operand(&b.set),
        Ast::SetEnum(xs) | Ast::Tuple(xs) | Ast::Product(xs) => {
            xs.iter().fold(ViewNorm::Normalizes, |acc, x| {
                acc.join(view_lazy_norm(g, env, x, depth + 1))
            })
        }
        Ast::Record(fs) | Ast::RecordSet(fs) => {
            fs.iter().fold(ViewNorm::Normalizes, |acc, (_, x)| {
                acc.join(view_lazy_norm(g, env, x, depth + 1))
            })
        }
        Ast::FuncSet(d, c) => {
            view_lazy_norm(g, env, d, depth + 1).join(view_lazy_norm(g, env, c, depth + 1))
        }
        _ => ViewNorm::Normalizes,
    }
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
    // keep global normalization state untouched while staging VIEW before Init runs; the
    // bindings VIEW normalizes are promoted once Init actually fingerprints a state
    let fn_snap = g.snap_fn_norms();
    let mut cx = Cx::on("s");
    let ev = g.ev(&mut cx, &None, body);
    g.restore_fn_norms(fn_snap);
    let v = match ev {
        // TLC evaluates a constant-level view once at startup (`processConstantDefns`) and calls
        // `deepNormalize()`; only when that succeeds does TLC replace the definition by its value
        // and reject it as a constant. When `deepNormalize()` fails (e.g. `{<<1>>, <<TRUE>>}` or
        // `{FALSE, 1} \X {}`), TLC keeps it as an expression and fingerprints it per state:
        // `{<<1>>, <<TRUE>>}` fails `fingerprint_fails` (exit 75), while `{FALSE, 1} \X {}`
        // enumerates to `{}` and passes (exit 0)
        Ok(v)
            if cx.checks.is_empty()
                && !above_constant(g, body, &mut HashSet::new())
                && let Some(c) = g.const_cv(&v) =>
        {
            let norm = if Gen::unnormalizable(&c) {
                if Gen::printable(&c) {
                    ViewNorm::DeepNormalizeOnly
                } else {
                    ViewNorm::FailsFingerprint
                }
            } else {
                view_lazy_norm(g, &None, body, 0)
            };
            match norm {
                ViewNorm::Normalizes if !kept => {
                    return Err(config_error(format!(
                        "VIEW {n} is a constant, and TLC rejects such a view (\"The view function {n} cannot be a constant\")"
                    )));
                }
                ViewNorm::FailsFingerprint => {
                    return failing_view(n, "TLC cannot normalize its value", notes);
                }
                ViewNorm::Normalizes | ViewNorm::DeepNormalizeOnly => {
                    if !Gen::printable(&c) {
                        return failing_view(n, "TLC cannot fingerprint its value", notes);
                    }
                    V::C(c)
                }
            }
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
    // the view's type admits no value TLC fails to fingerprint, checked above
    g.write_lay(&mut cx, &lay, &v, stage::Store::Scratch, &mut writes)
        .map_err(|m| eyre!("VIEW {n}: {m}"))?;
    // cached functions returned in the VIEW value or normalized while evaluating it are
    // normalized whenever TLC fingerprints a state under this VIEW
    let mut fn_always = Vec::new();
    let mut fn_cond = Vec::new();
    for (id, c) in cx.fn_origins.flatten() {
        if c {
            fn_cond.push(id);
        } else {
            fn_always.push(id);
        }
    }
    if let Some(norms) = cx.fn_norms.as_deref() {
        for (id, rec) in norms {
            if rec.sure.iter().any(|p| p.is_empty()) {
                fn_always.push(id.clone());
            } else {
                fn_cond.push(id.clone());
            }
        }
    }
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
            fn_always,
            fn_cond,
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
        Ast::Bin("\\in", l, r) if is_v(l) => {
            g.ev(&mut cx, env, r).ok().and_then(|x| g.const_cv(&x))
        }
        Ast::Bin("\\subseteq", l, r) if is_v(l) => g
            .ev(&mut cx, env, r)
            .ok()
            .and_then(|x| g.const_cv(&x))
            .map(|s| CV::Sym(Box::new(cv::Sym::Subset(s)))),
        Ast::Bin("=", l, r) if is_v(l) => g
            .ev(&mut cx, env, r)
            .ok()
            .and_then(|x| g.const_cv(&x))
            .map(|x| CV::set(vec![x])),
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
        Args, CodeSize, HARD_MAX_BYTES, InitStop, Report, SOFT_MAX_BYTES, compile,
        distinct_outputs, emit, generate, refuse_shared_meta, refuse_shared_outputs, too_large,
    };
    use crate::ty::{Edge, Past, Reach, Ty};
    use clap::Parser;
    use std::collections::{BTreeMap, BTreeSet};
    use std::rc::Rc;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use warpspec_lir::Dialect;

    /// Code past 16 MB is generated again with loops and interned variables, and refused only
    /// past 64 MB, with its size rounded up so it never reads as the limit itself
    #[test]
    fn generated_code_retries_past_16_mb_and_stops_past_64_mb() {
        assert_eq!((SOFT_MAX_BYTES, HARD_MAX_BYTES), (16 << 20, 64 << 20));
        for (bytes, want) in [
            (0, CodeSize::Small),
            (16 << 20, CodeSize::Small),
            ((16 << 20) + 1, CodeSize::Large),
            (40 << 20, CodeSize::Large),
            (64 << 20, CodeSize::Large),
            ((64 << 20) + 1, CodeSize::TooLarge),
            (317 << 20, CodeSize::TooLarge),
        ] {
            assert_eq!(CodeSize::of(bytes), want, "{bytes} bytes");
        }
        assert_eq!(
            too_large((64 << 20) + 1, false),
            "generated code is 65 MB, over the 64 MB limit: runtime set operations unroll per element"
        );
        assert_eq!(
            too_large(91 << 20, true),
            "generated code is 91 MB, over the 64 MB limit: runtime set operations unroll per element (--skip-liveness checks safety only)"
        );
    }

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

    /// Init's overlapping disjuncts keep each distinct initial state once (in the order first
    /// reached, so a simulation picks each as often as any other), while counting every
    /// complete state Init generates as TLC does (4 generated, 3 distinct for `0..1 \/ 1..2`);
    /// once all variables are assigned, a later disjunction is a Boolean guard and does not
    /// fork again (1 generated, 1 distinct for `x \in 0..2 /\ (x = 0 \/ x = 0)`)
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
        // TLC reports "4 states generated, with 3 of them distinct" on InitDup: Init keeps each
        // distinct state once while counting every generated initial state
        assert_eq!((model.init.len(), model.init_generated), (3, 4));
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
        std::fs::write(
            dir.join("InitGuard.tla"),
            "---- MODULE InitGuard ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..2 /\\ (x = 0 \\/ x = 0)\nNext == x' = x\n====\n",
        )
        .unwrap();
        std::fs::write(dir.join("InitGuard.cfg"), "INIT Init\nNEXT Next\n").unwrap();
        let args = Args::parse_from([
            "tla-gpu-gen",
            dir.join("InitGuard.tla").to_str().unwrap(),
            dir.join("InitGuard.cfg").to_str().unwrap(),
            dir.join("out_guard.rs").to_str().unwrap(),
        ]);
        let (guard, _) = compile(
            &args,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &mut BTreeSet::new(),
        )
        .expect("InitGuard generates");
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!((guard.init.len(), guard.init_generated), (1, 1));
    }

    /// An Init whose last conjunct ranges over a filter of a record set TLC keeps lazy lists
    /// the members the filter keeps as one branch, filtering the record set once for both
    /// enumerations of Init; it lists the same initial states in the same order as the same
    /// Init written as a quantifier, which takes the generic walk one member at a time
    #[test]
    fn a_filtered_record_set_init_lists_the_states_tlc_lists() {
        let dir =
            std::env::temp_dir().join(format!("tla-gpu-gen-filtered-init-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let model = |name: &str, init: &str| {
            std::fs::write(
                dir.join(format!("{name}.tla")),
                format!(
                    "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE can\n\
                     Can == [black : 0..40, white : 0..40]\nInit == {init}\n\
                     Next == UNCHANGED can\nTypeOK == can \\in Can\n====\n"
                ),
            )
            .unwrap();
            std::fs::write(
                dir.join(format!("{name}.cfg")),
                "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            )
            .unwrap();
            let args = Args::parse_from([
                "tla-gpu-gen",
                dir.join(format!("{name}.tla")).to_str().unwrap(),
                dir.join(format!("{name}.cfg")).to_str().unwrap(),
                dir.join(format!("{name}.rs")).to_str().unwrap(),
            ]);
            compile(
                &args,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &mut BTreeSet::new(),
            )
            .unwrap_or_else(|e| panic!("{name} generates: {e:#}"))
            .0
        };
        let filtered = model(
            "FilteredInit",
            "can \\in {c \\in Can : c.black + c.white \\in 1..40}",
        );
        let walked = model(
            "WalkedInit",
            "\\E c \\in Can : c.black + c.white \\in 1..40 /\\ can = c",
        );
        std::fs::remove_dir_all(&dir).unwrap();
        // TLC: 860 initial states, each generated once (41 * 42 / 2 - 1 cans of 1 to 40 beans)
        assert_eq!((filtered.init.len(), filtered.init_generated), (860, 860));
        assert_eq!(filtered.init, walked.init);
        assert_eq!(filtered.init_at, walked.init_at);
        assert_eq!(filtered.init_generated, walked.init_generated);
    }

    /// A CONSTRAINT that raises TLC's error on an initial state after the first stops the run
    /// once the states before it are checked, which the model's `INIT_CONSTRAINT_ERROR` says in
    /// TLC's words; an Init branch that raises after the first states is `INIT_EVAL_ERROR`. A
    /// model with neither writes no constant for them, so its code, and its checkpoints'
    /// identity, stay what they were
    #[test]
    fn init_constraint_errors_are_recorded_where_tlc_stops() {
        let model = |case: &str, body: &str, cfg: &str| {
            let (m, r) = compile_model(case, &[("Main", body)], cfg).expect(case);
            let src = emit::file(&m, &r);
            (m, src)
        };
        let cfg = |rest: &str| format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{rest}");
        let base = "EXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in 0..2\nNext == UNCHANGED x\n";

        // nothing fails before the CONSTRAINT's error on x = 2, which TLC reports in its words
        let (m, src) = model(
            "init-constraint-error",
            &format!(
                "{base}Keep == IF x = 2 THEN Assert(FALSE, \"l\u{e9}te\") ELSE TRUE\nInv == TRUE"
            ),
            &cfg("CONSTRAINT Keep\nINVARIANT Inv\n"),
        );
        assert_eq!(m.init.len(), 2);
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

        // the branch that raises TLC's error after x = 0 is Init's own error
        let (m, src) = model(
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
        assert!(!src.contains("INIT_CONSTRAINT_ERROR"), "{src}");

        // an unchanged model writes none of the constants
        let (m, src) = model(
            "init-unchanged",
            &format!("{base}Inv == x \\in 0..2"),
            &cfg("INVARIANT Inv\n"),
        );
        assert_eq!((m.init.len(), m.init_error.as_ref()), (3, None));
        assert!(!src.contains("INIT_CONSTRAINT_ERROR"), "{src}");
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
        // the built-in text on disk, as is, with CRLF line endings, trailing whitespace or
        // another comment, is the built-in module; whitespace that moves a token is refused,
        // as it may move a junction's bullets
        let naturals = warpspec_syntax::standard_source("Naturals").unwrap();
        let tlaps_text = warpspec_modules::source("TLAPS").unwrap();
        let copies = [
            ("Naturals", naturals.to_string(), nat, true),
            ("Naturals", naturals.replace('\n', "\r\n"), nat, true),
            ("Naturals", naturals.replacen('\n', " \n", 1), nat, true),
            (
                "Naturals",
                naturals.replacen('\n', "\n(* a note *)\n", 1),
                nat,
                true,
            ),
            (
                "Naturals",
                naturals.replacen("a+b       ==", "a+b        ==", 1),
                nat,
                false,
            ),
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
    /// its own, so the state keeps the words it has without a VIEW, Init lists the first state
    /// with each view (every state, for a model with temporal PROPERTIES, whose search keeps
    /// the first with each view), and an error evaluating the view stops the run where TLC
    /// stops
    #[test]
    fn view_fingerprints_the_view_without_state_words() {
        let main = "EXTENDS Naturals, Sequences\nVARIABLES x, tag, hist\nInit == x \\in 0..2 /\\ tag \\in {\"a\", \"b\"} /\\ hist = <<>>\nNext == x < 3 /\\ x' = x + 1 /\\ UNCHANGED tag /\\ hist' = Append(hist, x)\nW == [i \\in 0..2 |-> i * 10]\nPlain == x\nPicky == W[x]\nPair == <<x, {x, 3 - x}, [k |-> tag]>>";
        let cfg = |view: &str| format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{view}");
        let (base, _) = compile_model("view-none", &[("Main", main)], &cfg("")).unwrap();
        for v in ["Plain", "Picky", "Pair"] {
            let (m, r) =
                compile_model("view", &[("Main", main)], &cfg(&format!("VIEW {v}\n"))).unwrap();
            assert_eq!(
                m.layout.words, base.layout.words,
                "{v}: the state takes no view words"
            );
            let vc = m.view.as_ref().expect("a VIEW model has view code");
            assert!(!vc.writes.is_empty(), "{v}: the view packs some bits");
            assert!(
                r.notes.iter().any(|n| n.contains("exploration order")),
                "{v}"
            );
            // six initial states, three views: with no temporal PROPERTY, Init lists the first
            // state of each view alone, and counts all six as generated
            assert_eq!((base.init.len(), base.init_generated), (6, 6));
            let kept = if v == "Pair" { 6 } else { 3 };
            assert_eq!(m.init.len(), kept, "{v}");
            assert_eq!(
                (
                    m.init_views,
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
        // the set is enumerated in value order, so x = 0, 1 and 2 come before x = 3, the first
        // tag of each listed for its view
        assert_eq!((m.init.len(), m.init_views), (3, 3));
        // a temporal PROPERTY lists both tags of each, for TLC's second pass over Init after a
        // temporal atom's error, at the places Init generated them
        let live = format!("{init_fail}\nLive == <>(x = 2)");
        let (m, _) = compile_model(
            "view-init-live",
            &[("Main", &live)],
            &cfg("VIEW Picky\nPROPERTY Live\n"),
        )
        .unwrap();
        assert_eq!((m.init.len(), m.init_views), (6, 3));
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
        // x packs as its code in the enum, which lists the strings in TLC's order: "zz_kept"
        // is 0 and "aa_dropped" 1
        assert_eq!(all.init, [[0], [1]], "x = \"zz_kept\" comes first");
        assert_eq!(m.init_generated, 2);
        // the first listed for the one view, at its place in Init's order
        assert_eq!(m.init, [[0]], "the VIEW keeps x = \"zz_kept\"");
        assert_eq!((m.init_at.as_slice(), m.init_views), (&[0][..], 1));
        // a view shared by a later state leaves that state's place counted
        let later = strings
            .replace(
                "{\"zz_kept\", \"aa_dropped\"}",
                "{\"zz_kept\", \"aa_dropped\", \"mm_new\"}",
            )
            .replace("V == 0", "V == x = \"mm_new\"");
        let (m, _) = compile_model(
            "view-init-places",
            &[("Main", &later)],
            &format!("{cfg_strings}VIEW V\n"),
        )
        .unwrap();
        assert_eq!(
            (m.init.len(), m.init_at.as_slice(), m.init_generated),
            (2, &[0, 2][..], 3)
        );
    }

    /// The view TLC evaluates is the cfg's substitute for it, and one that fails, or that TLC
    /// cannot fingerprint, stops the run at the first state the constraints keep
    /// TLC refuses a name on both sides of a `<-`, in any order, a variable as the
    /// replacement, and a replacement above constant level for a declared CONSTANT
    #[test]
    fn substitutions_follow_tlcs_cfg_rules() {
        let main = "EXTENDS Naturals, TLC\nCONSTANT C\nVARIABLE x\nInit == x \\in 0..2\nNext == x < 3 /\\ x' = x + 1\nPass == x\nTwo == 1 + 1\nUses == C >= 0\nA == x\nB == x\nIfTrue == IF TRUE THEN 2 ELSE x\nIfX == IF x = 0 THEN 2 ELSE 3\nEnTrue == ENABLED TRUE\nI == INSTANCE Param WITH D <- 0, Missing <- 0\nD == x + 1\nShown == PrintT(x)\nGuardShown == IF TRUE THEN PrintT(1) ELSE x\nPrinted == Print(x, 2)\nBack == C\nArg(p) == p";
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
            // TLC computes it, printing, and computes it again at each use of C
            (
                "CONSTANT C <- GuardShown\nINVARIANT Uses\n",
                "TLC computes anew at each use",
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
            m.init_views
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
        // (cfg, distinct views among the initial states, init error, the view fails everywhere)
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
                    m.init_views,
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

        // TLC computes Rep, the substitution, before the module's definitions but keeps only
        // Rep's value then: Get is computed again in its own place, after Update wrote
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

    /// A SPECIFICATION TLC rejects reading the cfg, and an action-level PROPERTY, give TLC's
    /// messages; a print the liveness checker would repeat is refused, while a CONSTRAINT on
    /// `TLCGet("level")` is checked with the liveness pass
    #[test]
    fn spec_parts_and_runtime_operators_under_liveness_follow_tlc() {
        let base = "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n";
        let main = |extra: &str| format!("{base}{extra}");
        let refused = [
            (
                "falsespec",
                main("Sane == 1 > 2\nSpec == Init /\\ [][Next]_x /\\ Sane"),
                "SPECIFICATION Spec\n",
                "The spec is trivially false because Sane is false.",
            ),
            (
                "varspec",
                main("Spec == Init /\\ x"),
                "SPECIFICATION Spec\n",
                "The operator x, which is a variable, cannot be used as a spec",
            ),
            (
                "actionprop",
                main("Spec == Init /\\ [][Next]_x\nGrows == x' >= x"),
                "SPECIFICATION Spec\nPROPERTY Grows\n",
                "The formula Grows is an action-level formula",
            ),
            (
                "printlive",
                main(
                    "Step == PrintT(x) /\\ Next\nSpec == Init /\\ [][Step]_x /\\ WF_x(Step)\nP == <>(x = 1)",
                ),
                "SPECIFICATION Spec\nPROPERTY P\n",
                "PrintT with liveness PROPERTIES is not supported",
            ),
        ];
        for (case, src, cfg, want) in &refused {
            let err = compile_main(case, &[("Main", src)], cfg)
                .err()
                .unwrap_or_else(|| panic!("{case} must be refused"));
            assert!(format!("{err:?}").contains(want), "{case}: {err:?}");
        }
        let level = main(
            "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nBound == TLCGet(\"level\") < 4\nP == <>(x = 1)",
        );
        compile_main(
            "levellive",
            &[("Main", &level)],
            "SPECIFICATION Spec\nCONSTRAINT Bound\nPROPERTY P\n",
        )
        .expect("a CONSTRAINT on the level is checked with liveness");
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
            // TLC types a model value by its first character whatever that is, and stops
            // sorting the cfg's {1_x, 2_x} at startup, so `[who |-> 1_x] \\in [who : P]`
            // has no order TLC searches P in that the generator could follow: TypeOK stops
            // the run where that order decides it (asserted below)
            (
                "vardigit",
                main("", "m # (CHOOSE p \\in P : TRUE)"),
                cfg.replace("{p1, p2}", "{1_x, 2_x}"),
                Some("holds a set TLC cannot sort"),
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
                    let type_ok = &model.invariants.each[0];
                    assert_eq!(type_ok.name, "TypeOK", "{case}");
                    assert_eq!(
                        type_ok.overflows.is_empty(),
                        case != "vardigit",
                        "{case}: {:?}",
                        type_ok.overflows
                    );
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
        // the callers run on a thread of GEN_STACK, where an unoptimized build's frames for a
        // large model's nested successors pass the interpreter's default budget
        let it = Interp::new(&m)
            .expect("an interpreter")
            .with_stack_budget(crate::GEN_STACK / 2);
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
        // a sparse set of strings TLC interns only as the constants make them, "zz" before
        // "aa", packs in TLC's order, which the values take as the startup makes them, so
        // ranging over it reorders nothing and lowers to both GPU dialects
        let made = tempfile::tempdir().expect("a temp dir");
        let spec = std::fs::read_to_string(format!("{dir}/SparseMemberOrder.tla"))
            .expect("SparseMemberOrder.tla")
            .replace(
                "EXTENDS Naturals, FiniteSets",
                "EXTENDS Naturals, FiniteSets, Sequences",
            )
            .replace(
                "VARIABLES phase, x, s",
                "ZZ == \"z\" \\o \"z\"\nAA == \"a\" \\o \"a\"\nVARIABLES phase, x, s",
            )
            .replace("\"zz\"", "ZZ")
            .replace("\"aa\"", "AA");
        assert!(spec.contains("{<<ZZ, 0>>, <<AA, 0>>}"), "{spec}");
        let (tla, cfg) = (
            made.path().join("SparseMemberOrder.tla"),
            made.path().join("SparseMemberOrderNoView.cfg"),
        );
        std::fs::write(&tla, spec).expect("write the spec");
        std::fs::copy(format!("{dir}/SparseMemberOrderNoView.cfg"), &cfg).expect("copy the cfg");
        let out = made
            .path()
            .join("tla-gpu-gen-msl-SparseMemberOrderNoView.rs");
        let args = Args::parse_from([
            "tla-gpu-gen",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
            out.to_str().unwrap(),
        ]);
        let (model, report) = generate(&args).expect("SparseMemberOrderNoView");
        let src = crate::emit::file(&model, &report);
        assert!(
            !src.contains("fn sp_build_"),
            "a TLC-order key for strings in TLC's order"
        );
        for d in [crate::Dialect::Msl, crate::Dialect::Cuda] {
            warpspec_lir::lower_model(&src, "SparseMemberOrderNoView", d)
                .unwrap_or_else(|e| panic!("SparseMemberOrderNoView {d:?}: {}", e.reason));
        }
        // a sparse set whose element type holds nested sets of strings Init makes, which TLC
        // interns as its search makes them, in an order the generator does not know, cannot
        // be keyed in TLC order and is refused cleanly when enumerated in successor order
        let unkeyable_set = "\
EXTENDS Naturals, FiniteSets, Sequences
Zz(u) == \"z\" \\o \"z\"
Aa(u) == \"a\" \\o \"a\"
VARIABLES x, s
Init == x = <<{Zz(0)}, 0>> /\\ s = {<<{Zz(0)}, 0>>, <<{Aa(0)}, 0>>}
Next == x' \\in s /\\ UNCHANGED s
TypeOK == x \\in ((SUBSET {Zz(0), Aa(0)}) \\X (0..3000)) /\\ s \\subseteq ((SUBSET {Zz(0), Aa(0)}) \\X (0..3000)) /\\ Cardinality(s) <= 4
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
        // `generate` stages on the generator's own stack in a run, which these specs' nesting needs
        std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(|| {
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
            })
            .expect("spawn the generator thread")
            .join()
            .expect("the layout checks");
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

    /// TLC evaluates each constant part of a temporal PROPERTY once as it sets up the liveness
    /// checks (`Liveness.astToLive`), so a false constant Assert there is the run's error
    /// (TLC exits 255 for each refused one), walking only the branch a constant IF guard
    /// picks and each instance of a bounded quantifier; a true one, or one that reads a
    /// variable, waits for the search
    #[test]
    fn liveness_setup_evaluates_the_constant_parts_tlc_does() {
        let cases = [
            (r#"<>[](x # 1 \/ Assert(FALSE, "a"))"#, true),
            (r#"<>[](x # 1 \/ Assert(TRUE, "a"))"#, false),
            (r#"<>[](x # 1 \/ Assert(x = 0, "a"))"#, false),
            (r#"IF TRUE THEN <>(x = 0) ELSE <>Assert(FALSE, "b")"#, false),
            (r#"IF FALSE THEN <>(x = 0) ELSE <>Assert(FALSE, "b")"#, true),
            (r#"\A i \in {1} : <>(x = 0 \/ Assert(FALSE, "q"))"#, true),
        ];
        for (goal, raises) in cases {
            let body = format!(
                "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nGoal == {goal}"
            );
            let got = generate_with(
                "livesetup",
                &[("Main", &body)],
                "INIT Init\nNEXT Next\nPROPERTY Goal\n",
                &[],
            );
            match (got, raises) {
                (Err(e), true) => assert!(
                    matches!(e.downcast_ref::<super::Rejected>(), Some(super::Rejected::Temporal { property, .. }) if property == "Goal"),
                    "{goal}: {e:?}"
                ),
                (Ok(_), false) => {}
                (got, _) => panic!("{goal}: {:?}", got.map(|_| ())),
            }
        }
    }

    /// TLC unfolds a PROPERTY's call before it sorts its conjuncts by level, so `Drop(x = 1,
    /// x' = 0)` with `Drop(a, b) == a` is the state predicate `x = 1`, checked on the initial
    /// states as `Drop`
    #[test]
    fn a_property_call_is_named_by_the_operator_called() {
        let body = "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nDrop(a, b) == a\nProperty == Drop(x = 1, x' = 0)";
        let (model, _) = generate_with(
            "dropname",
            &[("Main", body)],
            "INIT Init\nNEXT Next\nPROPERTY Property\n",
            &[],
        )
        .unwrap();
        let names: Vec<&str> = model.live.inits.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["Drop"]);
        assert!(model.live.checks.is_empty());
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

    /// A runtime `SUBSET` family loop whose continuation forks into multiple disjuncts folds
    /// into one family slot with an inner arm odometer level instead of unrolling `2^N`
    /// subsets, while an arm with runtime effects still declines folding
    #[test]
    fn family_loop_with_forking_continuation_folds_into_arm_odometer() {
        let body = "\
EXTENDS Naturals, FiniteSets
VARIABLES s, pc, rcvd
Init == s = 1..10 /\\ pc = \"V0\" /\\ rcvd = {}
Step == /\\ \\E m \\in SUBSET s : rcvd' = rcvd \\cup m
        /\\ \\/ (pc = \"V0\" /\\ Cardinality(rcvd') >= 4 /\\ pc' = \"SE\")
           \\/ (pc = \"V0\" /\\ Cardinality(rcvd') >= 7 /\\ pc' = \"AC\")
           \\/ (pc = \"SE\" /\\ Cardinality(rcvd') >= 7 /\\ pc' = \"AC\")
           \\/ (pc = \"AC\" /\\ pc' = \"AC\")
Next == (Step /\\ UNCHANGED s) \\/ UNCHANGED <<s, pc, rcvd>>
TypeOK == s \\subseteq 1..10 /\\ pc \\in {\"V0\", \"SE\", \"AC\"} /\\ rcvd \\subseteq 1..10
";
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
        let (slots, levels, src_len) = std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(move || {
                let (m, rep) = compile_model("foldfam", &[("Main", body)], cfg).expect("generates");
                let src = crate::emit::file(&m, &rep);
                let max_levels = m.slots.iter().map(|s| s.cx.family.len()).max().unwrap_or(0);
                (m.slots.len(), max_levels, src.len())
            })
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(slots, 2, "expected 1 folded Step slot + 1 UNCHANGED slot");
        assert_eq!(levels, 2, "expected outer SUBSET level + inner arm level");
        assert!(
            src_len < 128 * 1024,
            "folded model should stay compact, got {src_len} bytes"
        );
    }

    /// A runtime-domain function-set comprehension that explodes candidate count stops cleanly
    /// at the staging budget without exhausting memory or retrying pointless member loops
    #[test]
    fn runtime_funcset_explosion_stops_within_staging_budget() {
        let body = "\
EXTENDS Naturals
Nodes == 1..5
VARIABLES a, b
Init == a \\in SUBSET Nodes /\\ b \\in SUBSET Nodes
Next == \\E f \\in {g \\in [a -> b] : \\A v \\in a : g[v] \\in b} :
          \\/ (a' = a /\\ b' = {f[v] : v \\in a})
          \\/ (a' = b /\\ b' = a)
TypeOK == a \\subseteq Nodes /\\ b \\subseteq Nodes
";
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
        let err = std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(move || {
                in_spec_dir("funcsetcap", &[("Main", body)], cfg, &[], crate::run)
                    .expect_err("exploding runtime FuncSet must be refused within budget")
                    .to_string()
            })
            .unwrap()
            .join()
            .unwrap();
        assert!(
            err.contains("temporaries") || err.contains("candidates"),
            "expected staging budget refusal, got: {err}"
        );
    }

    /// Pure `Cx::memo` entries stay capped while volatile expression-LET entries (such as
    /// `PrintT`) are always kept so TLC's once-per-LET semantics stays intact even after
    /// `MAX_CX_MEMO` pure entries are cached
    #[test]
    fn cx_memo_preserves_volatile_expression_let_under_heavy_memoization() {
        let body = "\
EXTENDS Naturals, TLC
VARIABLE x
Id(k) == k + x
Init == x = 0
Next == x' = LET s == {Id(k) : k \\in 1..1200}
                 r == PrintT(\"once\")
             IN  IF (1 \\in s) /\\ r /\\ r THEN 1 ELSE 0
TypeOK == x \\in 0..1
";
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
        let (slots, effects) = std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(move || {
                let (m, _) = compile_model("memocap", &[("Main", body)], cfg).expect("generates");
                (m.slots.len(), m.slots[0].cx.effects.run().len())
            })
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(slots, 1);
        // `s` fills `Cx::memo` to `MAX_CX_MEMO` first, then `r` is referenced twice in
        // `r /\ r`; TLC evaluates an expression LET once, so only one `PrintT` effect is staged
        assert_eq!(
            effects, 1,
            "volatile expression LET must still be cached once despite >1024 pure calls"
        );
    }

    #[test]
    fn interval_difference_at_i64_endpoints_is_exact() {
        use crate::cv::{CV, Sym};
        use crate::{CfgValues, Uses, cfg, const_eval, new_gen, stage};
        use std::collections::HashMap;
        let modules = Vec::new();
        let mut uses = Uses::default();
        let cfg = cfg::Base {
            spec: None,
            init: None,
            next: None,
            constants: Vec::new(),
            substitutions: Vec::new(),
            scoped_substitutions: Vec::new(),
            tables: Vec::new(),
            invariants: Vec::new(),
            properties: Vec::new(),
            constraints: Vec::new(),
            action_constraints: Vec::new(),
            symmetry: None,
            view: None,
            alias: None,
            postconditions: Vec::new(),
            possible: Vec::new(),
            check_deadlock: true,
        };
        let order = stage::TlcOrder::default();
        let builtins = Rc::new(const_eval::Builtins::default());
        let g = new_gen(
            &modules,
            &mut uses,
            &cfg,
            CfgValues {
                scoped: &[],
                tables: &[],
                java_methods: HashMap::new(),
                skipped_defs: HashMap::new(),
            },
            true,
            order,
            builtins,
        );
        let iv = |lo, hi| CV::Sym(Box::new(Sym::Interval(lo, hi)));

        assert_eq!(
            g.interval_diff(&iv(i64::MIN, i64::MIN + 10), &iv(i64::MIN, i64::MIN + 10))
                .unwrap(),
            CV::Set(vec![])
        );
        assert_eq!(
            g.interval_diff(&iv(i64::MAX - 10, i64::MAX), &iv(i64::MAX - 10, i64::MAX))
                .unwrap(),
            CV::Set(vec![])
        );
        assert_eq!(
            g.interval_diff(&iv(i64::MIN, i64::MAX), &iv(i64::MIN, i64::MAX))
                .unwrap(),
            CV::Set(vec![])
        );
        assert_eq!(
            g.interval_diff(&iv(i64::MIN, i64::MAX), &iv(i64::MIN + 1, i64::MAX - 1))
                .unwrap(),
            CV::Set(vec![CV::Int(i64::MIN), CV::Int(i64::MAX)])
        );
        assert_eq!(
            g.interval_diff(&iv(i64::MIN, i64::MIN + 2), &iv(i64::MIN + 1, i64::MAX))
                .unwrap(),
            CV::Set(vec![CV::Int(i64::MIN)])
        );
        assert_eq!(
            g.interval_diff(&iv(i64::MAX - 2, i64::MAX), &iv(i64::MIN, i64::MAX - 1))
                .unwrap(),
            CV::Set(vec![CV::Int(i64::MAX)])
        );
    }
}
