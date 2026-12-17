//! `warpspec tlc`: TLC's command line over `warpspec check`, for the scripts, editors and agents
//! written for `java tlc2.TLC`. It takes TLC's single-dash options and the spec as TLC names it
//! (`Spec` or `Spec.tla`, with `Spec.cfg` beside it unless `-config` names another), prints
//! TLC's messages, framed as TLC's `-tool` frames them when asked, and exits with TLC's exit
//! codes
//!
//! A TLC option with no counterpart in warpspec is either ignored with a warning, when it only
//! tunes TLC itself (`-fpmem`, `-gzip`), or refused with an error naming it, when ignoring it
//! would lose what the user asked for (`-generateSpecTE`)

use std::ffi::OsString;
use std::fmt;
use std::io::Write;
use std::num::{NonZeroU32, NonZeroUsize};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, SystemTime};

use warpspec_abi::GENERATION_STOP_HINT;
use warpspec_abi::check_order::ContinueExitPolicy;
use warpspec_interp::AfterAssigned;

use crate::backend::BackendChoice;
use crate::check::{self, CheckOptions, Threads, ViewOrder};
use crate::cpu_backend::{self, CpuBackendChoice};
use crate::generator::{FpIndex, GenFlags, Ints, JvmProperties, TlcWorkers};
use crate::java::ModulePath;
use crate::outcome::{
    self, BfsTotals, EvalError, Found, InitReported, InitTotals, IntError, OverflowAt, Raised,
    Stop, StopKind, StopTotals, TemporalFailure, Verdict,
};
use crate::progress;
use crate::report::{self, Draft, Mode, Report, ViewError};
use crate::runner::{self, DumpFormat, StateDump};
use crate::symmetry_liveness::SymmetryRequest;
use crate::trace_dump::{ModuleName, TraceFormat, TraceOutput};

/// How TLC's general error reports an EvalException it did not expect, before the
/// exception's message
const EVAL_EXCEPTION: &str = "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a tlc2.tool.EvalException\n";

/// TLC's message code for a command line it cannot run
const CODE_BAD_COMMAND_LINE: u16 = 1102;
/// TLC's code for a message with no code of its own (`EC.GENERAL`)
const CODE_GENERAL: u16 = 1000;
/// TLC's code for a successor that leaves a variable unassigned
/// (`EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT`)
const CODE_INCOMPLETE: u16 = 2109;
/// TLC's code for a numeral outside its integers (`EC.TLC_NUMBER_TOO_BIG`)
const CODE_NUMBER_TOO_BIG: u16 = 2265;
/// TLC's code for a cfg it cannot read (`EC.CFG_ERROR_READING_FILE`)
const CODE_CFG_UNREADABLE: u16 = 5001;
/// TLC's code for a name the cfg gives that the spec does not define
/// (`EC.TLC_CONFIG_SPECIFIED_NOT_DEFINED`), whose text ends [`CFG_NOT_DEFINED`]
const CODE_CFG_NOT_DEFINED: u16 = 2229;
/// The end of the generator's text for [`CODE_CFG_NOT_DEFINED`]: its error report joins TLC's
/// line break with a space, and its `--meta-out` record keeps TLC's text word for word
const CFG_NOT_DEFINED: (&str, &str) = (
    " specified in the configuration file is not defined in the specification.",
    " specified in the configuration file\nis not defined in the specification.",
);
/// TLC's code for a cfg error the generator words as TLC does, by its wording: a name the cfg
/// gives that takes arguments (`EC.TLC_CONFIG_ID_REQUIRES_NO_ARG`), whose value is not what the
/// section takes (`EC.TLC_CONFIG_ID_HAS_VALUE`), or that is a constant
/// (`EC.TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT`)
fn cfg_error_code(message: &str) -> u16 {
    if message.starts_with("The operator ") && message.ends_with(", cannot be used as a spec") {
        2236
    } else if message.starts_with("TLC requires ") && message.contains(" not to take any argument")
    {
        2228
    } else if message.starts_with("The ") && message.ends_with(" cannot be a constant.") {
        2233
    } else if message.starts_with("The ") && message.contains(" is equal to ") {
        2230
    } else {
        CODE_GENERAL
    }
}

/// TLC's code for `Parsing or semantic analysis failed.` with what failed after it
/// (`EC.TLC_PARSING_FAILED2`)
const CODE_PARSING_FAILED_WITH: u16 = 2171;
/// TLC's code for its warning that symmetry during liveness checking may miss violations,
/// whose text is [`SYMMETRY_LIVENESS_WARNING`]
const CODE_SYMMETRY_LIVENESS: u16 = 2279;
/// TLC's text for [`CODE_SYMMETRY_LIVENESS`], word for word
const SYMMETRY_LIVENESS_WARNING: &str = "Declaring symmetry during liveness checking is dangerous. It might cause TLC to miss violations of the stated liveness properties. Please check liveness without symmetry defined.";

const USAGE: &str = "Usage: warpspec tlc [-option] SPEC[.tla]";

const HELP: &str = "\
Model-check a TLA+ spec with TLC's command line and exit codes

Usage: warpspec tlc [-option] SPEC[.tla]

Exit codes: 0 ok, 10 assumption, 11 deadlock, 12 safety, 13 liveness or property,
14 false Assert, 75 Init/action error, 76 invariant error, 150 SANY error,
151 cfg error, 255 action property or module error, 1 other failure.

Options:
  -config FILE        TLC config file [default: SPEC.cfg]
  -deadlock           Disable deadlock checking
  -workers N|auto     CPU worker threads [default: auto; 1 under VIEW]
  -continue           Keep checking past violations
  -dfid N             Depth-first iterative deepening up to N states
  -simulate [num=N][,file=PREFIX]
                      Walk random behaviors (unbounded without num=N)
  -generate [num=N][,file=PREFIX][,stats=off]
                      Generate random behaviors probabilistically (one successor per step)
  -depth N            Maximum steps per simulated behavior, or -1 for unbounded [default: 100]
  -seed N             Seed reported in TLC's config record
  -aril N             Aril mixed into the simulation RNG seed [default: 0]
  -fp N               Fingerprint polynomial index reported in TLC's config record
  -checkpoint MIN     Save checkpoints every MIN minutes into -metadir; 0 disables [default: 0]
  -recover DIR        Resume a checkpoint from DIR
  -metadir DIR        Checkpoint directory [default: SPEC_DIR/states/TIME]
  -tool               Frame output for tools like TLC -tool
  -nowarning          Suppress warnings and match TLC -nowarning action handling
  -coverage MIN       Report action coverage once when checking finishes
  -dump FILE          Write distinct states to FILE.dump
  -dump dot[,actionlabels][,colorize] FILE
                      Write the state graph to FILE.dot
  -dumpTrace json|tla FILE
                      Write the counterexample trace to FILE as JSON or TLA+
  -difftrace          Show only changed variables after the first trace state
  -view               Print trace states through VIEW unless ALIAS is set
  -postCondition MOD!OP
                      Check MOD!OP after search finishes; repeatable
  -userFile FILE      Write Print and PrintT output to FILE
  -maxSetSize N       Maximum enumerated set size [default: 1000000]
  -lncheck WHEN       Accepts final, seqfinal, or off
  -noGenerateSpecTE, -noTE, -noGenerateSpecTEBin, -noTEBin
                      Skip loading _TLCTrace.tla at startup
  -cleanup, -terse, -gzip, -fpbits N, -fpmem X, -teSpecOutDir DIR
                      Ignored with a warning
  -generateSpecTE, -debugger
                      Unsupported; exits with an error

Warpspec options:
  --sound-symmetry-liveness
                      Check temporal PROPERTIES on the full state graph under SYMMETRY
  --max-code-mb MB    Generator code size limit in MB (0 removes the limit)
  --max-temps N       Maximum staged temporaries (default 4000000). Above the default,
                      N also sets the branch copy limit and proportionally increases
                      the liveness atom candidate limit. 0 removes all three limits

Run `warpspec check --help` for warpspec's native options.";

/// What an option TLC reads takes after it, which TLC parses as it reads the command line
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Takes {
    Nothing,
    /// A whole number within the bounds TLC checks
    Integer {
        min: i64,
        max: i64,
    },
    /// A finite number, at least 0, that may have a fraction
    Fraction,
    /// Any one argument, such as a path
    Text,
}

/// TLC options that only tune TLC itself, which are accepted and ignored with a warning, with
/// what each takes and why it is ignored
const IGNORED: &[(&str, Takes, &str)] = &[
    (
        "-cleanup",
        Takes::Nothing,
        "warpspec leaves no states directory to clean up",
    ),
    (
        "-terse",
        Takes::Nothing,
        "warpspec prints values as TLC does without it",
    ),
    ("-gzip", Takes::Nothing, "warpspec compresses no checkpoint"),
    (
        "-fpbits",
        Takes::Integer { min: 0, max: 30 },
        "warpspec sizes its fingerprint table itself",
    ),
    (
        "-fpmem",
        Takes::Fraction,
        "warpspec sizes its fingerprint table itself",
    ),
    (
        "-teSpecOutDir",
        Takes::Text,
        "warpspec writes no trace-exploration spec",
    ),
];

/// When TLC checks liveness, from `-lncheck`'s strategy, which TLC lowercases and compares
/// whole (`TLCGlobals.doLiveness`, `LiveCheck.finalCheck`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LivenessCheck {
    /// `final` or `seqfinal`: once, on the complete state graph, as warpspec always does
    Final,
    /// `off`: never searched for cycles, so a liveness violation warpspec finds TLC misses
    Off,
    /// Any other strategy, TLC's `default`: also while the graph grows, which can only stop TLC
    /// on the same violation sooner
    Periodic,
}

impl LivenessCheck {
    fn parse(strategy: &str) -> Self {
        match strategy.to_lowercase().as_str() {
            "final" | "seqfinal" => Self::Final,
            "off" => Self::Off,
            _ => Self::Periodic,
        }
    }
}

/// TLC options warpspec has no counterpart for, refused because ignoring them would lose what
/// they ask for, with why
const UNSUPPORTED: &[(&str, &str)] = &[
    (
        "-generateSpecTE",
        "warpspec writes no trace-exploration spec",
    ),
    ("-debugger", "warpspec has no TLA+ debugger"),
];

/// A TLC command line, parsed
#[derive(Clone, Debug, PartialEq)]
pub struct Invocation {
    pub spec: PathBuf,
    pub config: Option<PathBuf>,
    /// `-deadlock`: do not check for deadlock
    pub no_deadlock: bool,
    /// `-workers`; absent, TLC runs one worker, and warpspec one per core where the order
    /// cannot change the verdict, as it can under the cfg's VIEW (`ViewOrder`)
    pub workers: Option<Threads>,
    pub continue_search: bool,
    pub dfid: Option<NonZeroU32>,
    pub simulate: Option<runner::Simulate>,
    /// `-generate`: probabilistic single-successor behavior generation (`Tool.PROBABILISTIC`)
    pub generate: bool,
    /// `-checkpoint MIN`: the minutes between checkpoints, when more than 0
    pub checkpoint_minutes: Option<u64>,
    pub recover: Option<PathBuf>,
    pub metadir: Option<PathBuf>,
    pub tool: bool,
    pub no_warning: bool,
    /// `-coverage MIN`: report each action's coverage when the search ends
    pub coverage: bool,
    /// `-dump`: the states or state graph to write
    pub dump: Option<StateDump>,
    /// `-difftrace` and `-dumpTrace`
    pub trace_output: TraceOutput,
    /// `-postCondition Mod!Op`, in order
    pub postconditions: Vec<crate::postcondition::Operator>,
    /// `-seed N`, which `TLCGet("config").seed` reports and a simulation draws from; TLC's
    /// draws on constants for it are its own, so they are refused
    pub seed: Option<u64>,
    /// `-fp N`: warpspec fingerprints the states its own way, but
    /// `TLCGet("config").fingerprint` reports TLC's polynomial N; without it TLC picks one at
    /// random, so reading it is refused
    pub fp: Option<FpIndex>,
    /// `-maxSetSize N` (TLC's `setBound`, default 1,000,000): the largest enumerated set TLC
    /// constructs or lists, which tier 0 and the generator enforce, and the most successors
    /// one action may generate as TLC rebuilds a step of a counterexample, past which it
    /// stops printing it (its `StateVec` cap)
    pub max_set_size: Option<u64>,
    /// The last `-userFile FILE`, where what Print and PrintT print goes instead of the
    /// standard output; reading the command line created, and so truncated, each one given,
    /// as TLC does, before it reads the options after it
    pub user_file: Option<UserFile>,
    /// The options accepted with no effect, with why, which a warning names
    pub ignored: Vec<(String, &'static str)>,
    /// Directories searched for EXTENDS and INSTANCE modules before the spec's own, as TLC
    /// searches its working directory first
    pub lib_first: Vec<PathBuf>,
    /// Directories searched after the spec's own, which `warpspec java` takes from the
    /// command line TLC would read them from (`-DTLA-Library`, the classpath)
    pub libs: Vec<PathBuf>,
    /// `--sound-symmetry-liveness`, warpspec's own: check temporal PROPERTIES under a SYMMETRY
    /// over every state rather than over the orbits as TLC does
    pub sound_symmetry_liveness: bool,
    /// `--max-code-mb` and `--max-temps`, warpspec's own: the generator's limits, None for
    /// its defaults
    pub max_code_mb: Option<u64>,
    pub max_temps: Option<u64>,
    /// `-lncheck off`: skip temporal liveness cycle checking while keeping initial-state and
    /// action properties
    pub lncheck_off: bool,
    /// The Java system properties `warpspec java` takes from the command line, which
    /// `TLCGet("-D...")` reads
    pub jvm_properties: JvmProperties,
    /// Whether TLC would load `_TLCTrace.tla` at startup unless disabled by `-noGenerateSpecTE`,
    /// `-noTE`, `-noGenerateSpecTEBin`, `-noTEBin`, `-tool`, `-continue`, or a `*_TTrace*` file
    pub generate_spec_te: bool,
}

/// Why a command line cannot run
#[derive(Debug, PartialEq)]
pub enum ArgError {
    /// `-h` or `-help`: print the options
    Help,
    /// An option TLC does not have
    Unknown(String),
    /// A TLC option warpspec has no counterpart for, and why
    Unsupported {
        flag: String,
        why: &'static str,
    },
    MissingValue(String),
    BadValue {
        flag: String,
        value: String,
        why: String,
    },
    NoSpec,
    TwoSpecs(String, String),
    /// Two options warpspec does not run together
    Conflict {
        flag: &'static str,
        with: &'static str,
    },
    /// A value TLC rejects, with TLC's message
    Tlc(String),
}

impl fmt::Display for ArgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Help => f.write_str("-help"),
            Self::Unknown(flag) => write!(f, "unrecognized option: {flag}"),
            Self::Unsupported { flag, why } => {
                write!(f, "the TLC option {flag} is not supported: {why}")
            }
            Self::MissingValue(flag) => write!(f, "the option {flag} needs a value"),
            Self::BadValue { flag, value, why } => {
                write!(f, "bad value {value:?} for {flag}: {why}")
            }
            Self::NoSpec => f.write_str("missing input TLA+ module"),
            Self::TwoSpecs(a, b) => write!(f, "two input TLA+ modules given: {a} and {b}"),
            Self::Conflict { flag, with } => {
                write!(f, "warpspec does not run {flag} together with {with}")
            }
            Self::Tlc(m) => f.write_str(m),
        }
    }
}

/// The options and spec of `warpspec tlc`, as `java tlc2.TLC` takes them
pub fn parse(args: &[OsString]) -> Result<Invocation, ArgError> {
    let mut args = args
        .iter()
        .map(|a| a.to_string_lossy().into_owned())
        .peekable();
    let mut spec: Option<String> = None;
    let mut inv = Invocation {
        spec: PathBuf::new(),
        config: None,
        no_deadlock: false,
        workers: None,
        continue_search: false,
        dfid: None,
        simulate: None,
        generate: false,
        checkpoint_minutes: None,
        recover: None,
        metadir: None,
        tool: false,
        no_warning: false,
        coverage: false,
        dump: None,
        trace_output: TraceOutput::default(),
        postconditions: Vec::new(),
        seed: None,
        fp: None,
        max_set_size: None,
        user_file: None,
        ignored: Vec::new(),
        lib_first: Vec::new(),
        libs: Vec::new(),
        sound_symmetry_liveness: false,
        max_code_mb: None,
        max_temps: None,
        lncheck_off: false,
        jvm_properties: JvmProperties::default(),
        generate_spec_te: true,
    };
    let (mut simulate, mut generate, mut traces, mut sim_file, mut depth, mut seed, mut aril) =
        (false, false, None, None, None, None, None);
    // the arguments after -simulate / -generate that TLC reads as its options, such as `num=10`
    let mut sim_options: Option<String> = None;
    while let Some(arg) = args.next() {
        let mut value = |flag: &str| {
            args.next()
                .ok_or_else(|| ArgError::MissingValue(flag.to_string()))
        };
        match arg.as_str() {
            "-h" | "-help" | "--help" => return Err(ArgError::Help),
            "-config" => {
                // TLC adds the extension a bare name lacks
                let v = value("-config")?;
                inv.config = Some(PathBuf::from(if v.ends_with(".cfg") {
                    v
                } else {
                    format!("{v}.cfg")
                }));
            }
            "-deadlock" => inv.no_deadlock = true,
            "-workers" => inv.workers = Some(workers(&value("-workers")?)?),
            "-continue" => inv.continue_search = true,
            "-dfid" => {
                let v = value("-dfid")?;
                inv.dfid = Some(check::parse_depth(&v).map_err(|why| bad("-dfid", &v, why))?);
            }
            "-simulate" => {
                simulate = true;
                // TLC's sub-options follow as one argument, `num=10,file=t`
                sim_options = args.next_if(|n| n.contains('=') && !n.starts_with('-'));
            }
            "-generate" => {
                generate = true;
                // TLC's sub-options follow as one argument, `num=10,file=t,stats=off`
                sim_options = args.next_if(|n| n.contains('=') && !n.starts_with('-'));
            }
            "-depth" => depth = Some(sim_depth(&value("-depth")?)?),
            "-seed" => {
                let v = value("-seed")?;
                // TLC's seed is a Java long
                let n: i64 = v
                    .parse()
                    .map_err(|_| bad("-seed", &v, "expected an integer".into()))?;
                seed = Some(n);
            }
            "-aril" => {
                let v = value("-aril")?;
                // TLC's aril is a Java long
                let n: i64 = v
                    .parse()
                    .map_err(|_| bad("-aril", &v, "expected an integer".into()))?;
                aril = Some(n);
            }
            "-fp" => {
                let v = value("-fp")?;
                inv.fp = Some(v.parse().ok().and_then(FpIndex::new).ok_or_else(|| {
                    bad(
                        "-fp",
                        &v,
                        format!("expected an integer from 0 to {}", FpIndex::MAX),
                    )
                })?);
            }
            "-lncheck" => match LivenessCheck::parse(&value("-lncheck")?) {
                LivenessCheck::Final => inv.lncheck_off = false,
                LivenessCheck::Off => inv.lncheck_off = true,
                LivenessCheck::Periodic => {
                    inv.lncheck_off = false;
                    inv.ignored.push((
                        "-lncheck".into(),
                        "warpspec checks liveness once the state graph is complete",
                    ));
                }
            },
            "-maxSetSize" => {
                let v = value("-maxSetSize")?;
                inv.max_set_size = Some(
                    v.parse::<u64>()
                        .ok()
                        .filter(|n| (1..=i32::MAX as u64).contains(n))
                        .ok_or_else(|| {
                            bad(
                                "-maxSetSize",
                                &v,
                                format!("expected an integer from 1 to {}", i32::MAX),
                            )
                        })?,
                );
            }
            "-checkpoint" => {
                let v = value("-checkpoint")?;
                let minutes: u64 = v
                    .parse()
                    .map_err(|_| bad("-checkpoint", &v, "expected minutes".into()))?;
                inv.checkpoint_minutes = (minutes > 0).then_some(minutes);
            }
            "-recover" => inv.recover = Some(PathBuf::from(value("-recover")?)),
            "-userFile" => {
                // TLC's message names its own error twice
                let v = args.next().ok_or_else(|| {
                    ArgError::Tlc("Error: need to specify the full qualified file.".into())
                })?;
                let file = std::fs::File::create(&v).map_err(|_| {
                    ArgError::Tlc("Error: Failed to create user output log file.".into())
                })?;
                inv.user_file = Some(UserFile {
                    path: PathBuf::from(v),
                    file: Arc::new(Mutex::new(file)),
                });
            }
            "-metadir" => inv.metadir = Some(PathBuf::from(value("-metadir")?)),
            "-tool" => inv.tool = true,
            "-noGenerateSpecTE" | "-noGenerateSpecTEBin" => inv.generate_spec_te = false,
            flag if flag.eq_ignore_ascii_case("-noTE") || flag.eq_ignore_ascii_case("-noTEBin") => {
                inv.generate_spec_te = false;
            }
            "-nowarning" => inv.no_warning = true,
            // double-dashed, as no TLC option is, so it cannot collide with one TLC adds
            "--sound-symmetry-liveness" => inv.sound_symmetry_liveness = true,
            "--max-code-mb" => {
                inv.max_code_mb = Some(limit("--max-code-mb", &value("--max-code-mb")?)?)
            }
            "--max-temps" => inv.max_temps = Some(limit("--max-temps", &value("--max-temps")?)?),
            "-difftrace" => inv.trace_output.diff = true,
            "-view" => inv.trace_output.view = true,
            "-coverage" => {
                // TLC reports every MIN minutes and once more at the end; warpspec at the end
                let v = value("-coverage")?;
                let ok = v
                    .parse::<i64>()
                    .is_ok_and(|n| (0..=i32::MAX as i64).contains(&n));
                if !ok {
                    return Err(bad(
                        "-coverage",
                        &v,
                        format!("expected an integer from 0 to {}", i32::MAX),
                    ));
                }
                inv.coverage = true;
            }
            "-dump" => {
                let first = args
                    .next()
                    .ok_or_else(|| ArgError::MissingValue("-dump".into()))?;
                // TLC reads a format only from an argument starting with `dot` that another
                // argument follows, so a last `-dump dotfile` is a plain dump
                let file = match first.starts_with("dot") {
                    true => args.next(),
                    false => None,
                };
                inv.dump = Some(match file {
                    Some(file) => dot_dump(&first, &file)?,
                    None => StateDump {
                        path: absolute(with_extension(&first, ".dump")),
                        format: DumpFormat::States,
                    },
                });
            }
            // TLC reads this option's name in any case
            flag if flag.eq_ignore_ascii_case("-postCondition") => {
                // TLC's message names its own error twice
                let v = args.next().ok_or_else(|| {
                    ArgError::Tlc("Error: Module!Operator for postCondition required.".into())
                })?;
                let op = crate::postcondition::Operator::parse(&v).map_err(ArgError::Tlc)?;
                inv.postconditions.push(op);
            }
            // TLC reads this option's name in any case
            flag if flag.eq_ignore_ascii_case("-dumpTrace") => {
                let format = value("-dumpTrace")?;
                let file = value("-dumpTrace")?;
                let Some(format) = TraceFormat::parse(&format) else {
                    return Err(ArgError::Unsupported {
                        flag: format!("-dumpTrace {format}"),
                        why: "warpspec writes the trace as json or tla",
                    });
                };
                inv.trace_output.add(
                    format,
                    PathBuf::from(file),
                    ModuleName::AsTlc,
                    inv.postconditions.len(),
                );
            }
            flag if flag.starts_with('-') && flag.len() > 1 => {
                if let Some(&(name, takes, why)) = IGNORED.iter().find(|(name, ..)| *name == flag) {
                    // TLC still parses the value of an option it is told to apply
                    let number = |v: &str, ok: bool, what: String| match ok {
                        true => Ok(()),
                        false => Err(bad(name, v, format!("expected {what}"))),
                    };
                    match takes {
                        Takes::Nothing => {}
                        Takes::Integer { min, max } => {
                            let v = value(name)?;
                            let within = v.parse::<i64>().is_ok_and(|n| (min..=max).contains(&n));
                            let what = match (min, max) {
                                (i64::MIN, i64::MAX) => "an integer".to_string(),
                                _ => format!("an integer from {min} to {max}"),
                            };
                            number(&v, within, what)?;
                        }
                        Takes::Fraction => {
                            let v = value(name)?;
                            let ok = v.parse::<f64>().is_ok_and(|x| x.is_finite() && x >= 0.0);
                            number(&v, ok, "a finite number of at least 0".to_string())?;
                        }
                        Takes::Text => {
                            value(name)?;
                        }
                    }
                    inv.ignored.push((name.to_string(), why));
                } else if let Some(&(name, why)) =
                    UNSUPPORTED.iter().find(|(name, _)| *name == flag)
                {
                    return Err(ArgError::Unsupported {
                        flag: name.to_string(),
                        why,
                    });
                } else {
                    return Err(ArgError::Unknown(flag.to_string()));
                }
            }
            positional => match &spec {
                Some(first) => return Err(ArgError::TwoSpecs(first.clone(), positional.into())),
                None => spec = Some(positional.to_string()),
            },
        }
    }
    let spec = spec.ok_or(ArgError::NoSpec)?;
    // TLC takes the module's name with or without its extension
    inv.spec = if spec.ends_with(".tla") {
        PathBuf::from(spec)
    } else {
        PathBuf::from(format!("{spec}.tla"))
    };
    if simulate && generate {
        return Err(ArgError::Conflict {
            flag: "-generate",
            with: "-simulate",
        });
    }
    let sim_flag = if generate { "-generate" } else { "-simulate" };
    if let Some(options) = sim_options {
        for option in options.split(',') {
            match option.split_once('=') {
                Some(("num", n)) => traces = Some(sim_num(sim_flag, n)?),
                Some(("file", f)) => {
                    if f.is_empty() {
                        return Err(bad(
                            &format!("{sim_flag} file"),
                            f,
                            "expected a non-empty file prefix".into(),
                        ));
                    }
                    sim_file = Some(absolute(PathBuf::from(f)));
                }
                Some(("stats", "off")) => {}
                Some(("stats", v @ ("basic" | "full"))) => {
                    return Err(ArgError::Unsupported {
                        flag: format!("{sim_flag} stats={v}"),
                        why: "warpspec does not write simulation action-flow statistics",
                    });
                }
                Some(("stats", v)) => {
                    return Err(bad(
                        &format!("{sim_flag} stats"),
                        v,
                        "expected off, basic, or full".into(),
                    ));
                }
                _ => {
                    return Err(ArgError::Unsupported {
                        flag: format!("{sim_flag} {option}"),
                        why: if generate {
                            "warpspec's -generate takes only num=N, file=PREFIX, and stats=off"
                        } else {
                            "warpspec's -simulate takes only num=N and file=PREFIX"
                        },
                    });
                }
            }
        }
    }
    if simulate || generate {
        inv.generate = generate;
        if sim_file.is_some() && traces.is_none_or(|n| n == i64::MAX) {
            return Err(ArgError::Tlc(
                "Error: You need to specify a 'num' argument when using the 'file' argument, for example: '\"num=5,file=test.txt\"'.".into(),
            ));
        }
        // TLC's workers each walk num behaviors
        let workers = inv.workers.map_or_else(TlcWorkers::default, TlcWorkers::of);
        let (sim_depth, unbounded_depth) = match depth {
            Some((d, u)) => (d, u),
            None => (runner::Simulate::DEFAULT_DEPTH, false),
        };
        // TLC applies `-aril` only when `-seed` is explicitly given and `aril > 0`
        let effective_aril = match (seed, aril) {
            (Some(_), Some(a)) if a > 0 => a,
            _ => 0,
        };
        inv.simulate = Some(
            runner::Simulate::tlc(
                traces,
                workers,
                sim_depth,
                unbounded_depth,
                seed.map_or_else(
                    || runner::SimSeed::Own(check::random_seed()),
                    runner::SimSeed::Tlc,
                ),
                effective_aril,
                sim_file,
            )
            .map_err(|why| {
                bad(
                    &format!("{sim_flag} num"),
                    &traces.unwrap_or_default().to_string(),
                    why,
                )
            })?,
        );
    } else {
        // TLC reads them only to simulate or generate
        if depth.is_some() {
            inv.ignored.push((
                "-depth".into(),
                "it applies only to -simulate and -generate",
            ));
        }
        if aril.is_some() {
            inv.ignored
                .push(("-aril".into(), "it applies only to -simulate and -generate"));
        }
    }
    // TLCGet("config").seed reads the long's bits back as TLC's
    inv.seed = seed.map(|n| n as u64);
    // TLC writes a counterexample file under -continue where a deadlock stops it, which
    // warpspec does not write, so it refuses the pair up front as `check` refuses
    // `--continue` with `--dump-trace-*`, rather than leave out a file TLC writes
    if inv.continue_search && !inv.trace_output.no_dumps() {
        return Err(ArgError::Conflict {
            flag: "-dumpTrace",
            with: "-continue",
        });
    }
    // TLC writes no counterexample file under -dfid
    if inv.dfid.is_some() && !inv.trace_output.no_dumps() {
        inv.trace_output.clear_dumps();
        inv.ignored.push((
            "-dumpTrace".into(),
            "TLC writes no counterexample file under -dfid",
        ));
    }
    if inv.dfid.is_some() && !inv.postconditions.is_empty() {
        inv.ignored.push((
            "-postCondition".into(),
            "TLC's depth-first search parses its module but checks no postcondition",
        ));
    }
    let state_dump = inv.dump.as_ref().map(|d| d.path.as_path());
    if let Some(why) = inv.trace_output.collision(state_dump) {
        return Err(ArgError::BadValue {
            flag: "-dumpTrace".into(),
            value: (inv.trace_output.last_path())
                .map_or_else(String::new, |p| p.display().to_string()),
            why: format!("{why}; TLC would overwrite one with the other"),
        });
    }
    conflicts(&inv)?;
    Ok(inv)
}

/// `-dump dot,...` to `file`: the options after `dot` and the file with `.dot` added, as TLC
/// adds it
fn dot_dump(format: &str, file: &str) -> Result<StateDump, ArgError> {
    // TLC looks for each option anywhere in the argument, in any case, and skips the rest
    let options = format.to_ascii_lowercase();
    let refused = [
        (
            "constrained",
            "warpspec does not write the states the CONSTRAINT prunes",
        ),
        (
            "snapshot",
            "warpspec writes no snapshot of the graph while it searches",
        ),
        ("stuttering", "warpspec draws no stuttering steps"),
        (
            "strict",
            "warpspec writes every edge, under the strict digraph header",
        ),
    ];
    if let Some((option, why)) = refused.iter().find(|(o, _)| options.contains(o)) {
        return Err(ArgError::Unsupported {
            flag: format!("-dump dot,{option}"),
            why,
        });
    }
    let (labels, colorize) = (
        options.contains("actionlabels"),
        options.contains("colorize"),
    );
    Ok(StateDump {
        path: absolute(with_extension(file, ".dot")),
        format: DumpFormat::Dot { labels, colorize },
    })
}

/// `file` ending in `ext`, added when it lacks it, as TLC names its dumps
fn with_extension(file: &str, ext: &str) -> PathBuf {
    match file.ends_with(ext) {
        true => PathBuf::from(file),
        false => PathBuf::from(format!("{file}{ext}")),
    }
}

/// `p` from the working directory, where TLC writes it, so the runner may run elsewhere
fn absolute(p: PathBuf) -> PathBuf {
    std::path::absolute(&p).unwrap_or(p)
}

fn bad(flag: &str, value: &str, why: String) -> ArgError {
    ArgError::BadValue {
        flag: flag.to_string(),
        value: value.to_string(),
        why,
    }
}

/// A generator limit, where 0 sets none
fn limit(flag: &str, v: &str) -> Result<u64, ArgError> {
    v.parse()
        .map_err(|_| bad(flag, v, "expected a whole number, 0 for no limit".into()))
}

/// `-workers N|auto` as TLC parses it: a Java int, of at least 1
fn workers(v: &str) -> Result<Threads, ArgError> {
    if v == "auto" {
        return Ok(Threads::Auto);
    }
    let n: i32 = v.parse().map_err(|_| {
        ArgError::Tlc(format!(
            "Error: worker number or 'auto' required. But encountered {v}"
        ))
    })?;
    usize::try_from(n)
        .ok()
        .and_then(NonZeroUsize::new)
        .map(Threads::Fixed)
        .ok_or_else(|| ArgError::Tlc("Error: at least one worker required.".into()))
}

/// `-simulate num=N` / `-generate num=N` as TLC parses it, any Java long: a worker checks its
/// count only after each behavior, so with N of 0 or less each walks one ([`runner::Simulate::tlc`])
fn sim_num(flag: &str, v: &str) -> Result<i64, ArgError> {
    v.parse().map_err(|_| {
        bad(
            &format!("{flag} num"),
            v,
            "TLC reads it as a Java long, and stops on any other value".into(),
        )
    })
}

/// `-depth N` as TLC parses it, a Java int: positive, or `-1` (and `i32::MAX`) for unbounded
/// behavior length
fn sim_depth(v: &str) -> Result<(u64, bool), ArgError> {
    let n: i32 = v.parse().map_err(|_| {
        ArgError::Tlc(format!(
            "Error: An integer for trace length required. But encountered {v}"
        ))
    })?;
    if n == -1 || n == i32::MAX {
        return Ok((runner::Simulate::UNBOUNDED_DEPTH, true));
    }
    u64::try_from(n)
        .ok()
        .filter(|&n| n > 0)
        .map(|n| (n, false))
        .ok_or_else(|| {
            bad(
                "-depth",
                v,
                "warpspec walks a positive number of steps, or -1 for unbounded".into(),
            )
        })
}

/// The options `warpspec check` refuses together, refused here before any check runs
fn conflicts(inv: &Invocation) -> Result<(), ArgError> {
    let checkpointing = inv.checkpoint_minutes.is_some() || inv.recover.is_some();
    let checkpoint = if inv.recover.is_some() {
        "-recover"
    } else {
        "-checkpoint"
    };
    // the dump and coverage's labeled breadth-first search stops at the first failure
    let labeled = inv.dump.is_some() || inv.coverage;
    let diagnostic = if inv.dump.is_some() {
        "-dump"
    } else {
        "-coverage"
    };
    let sim_flag = if inv.generate {
        "-generate"
    } else {
        "-simulate"
    };
    let pairs = [
        (labeled, diagnostic, inv.simulate.is_some(), sim_flag),
        (labeled, diagnostic, inv.dfid.is_some(), "-dfid"),
        (labeled, diagnostic, inv.continue_search, "-continue"),
        (labeled, diagnostic, checkpointing, checkpoint),
        (
            inv.simulate.is_some(),
            sim_flag,
            inv.continue_search,
            "-continue",
        ),
        (
            inv.simulate.is_some(),
            sim_flag,
            inv.dfid.is_some(),
            "-dfid",
        ),
        (inv.simulate.is_some(), sim_flag, checkpointing, checkpoint),
        (
            inv.dfid.is_some(),
            "-dfid",
            inv.continue_search,
            "-continue",
        ),
        (checkpointing, checkpoint, inv.continue_search, "-continue"),
        (checkpointing, checkpoint, inv.dfid.is_some(), "-dfid"),
    ];
    match pairs.into_iter().find(|&(a, _, b, _)| a && b) {
        Some((_, flag, _, with)) => Err(ArgError::Conflict { flag, with }),
        None => Ok(()),
    }
}

impl Invocation {
    /// What `warpspec check` runs for this command line, started at `started`
    pub fn check_options(
        &self,
        cpu_backend: CpuBackendChoice,
        started: SystemTime,
    ) -> CheckOptions {
        let checkpoint = (self.checkpoint_minutes.is_some() || self.recover.is_some()).then(|| {
            runner::Checkpoint {
                // a recovered search keeps saving into its own directory, as in TLC
                dir: match (&self.recover, self.checkpoint_minutes) {
                    (None, Some(_)) => Some(self.metadir.clone().unwrap_or_else(|| {
                        spec_dir(&self.spec)
                            .join("states")
                            .join(timestamp(started, '-'))
                    })),
                    _ => self.metadir.clone(),
                },
                interval: self.checkpoint_minutes.map(|m| m.saturating_mul(60)),
                recover: self.recover.clone(),
            }
        });
        CheckOptions {
            spec: self.spec.clone(),
            cfg: self.config.as_ref().map(|c| config_path(c, &self.spec)),
            // the depth-first search, and the labeled search -dump and -coverage need, run on
            // the CPU only
            backend: BackendChoice::from_flags(
                self.dfid.is_some()
                    || self.dump.is_some()
                    || self.coverage
                    || self.generate
                    || self.simulate.as_ref().is_some_and(|s| s.file.is_some()),
                false,
            ),
            cpu_backend,
            simulate: self.simulate.clone(),
            replay: None,
            seed: self.seed,
            threads: self.workers.unwrap_or(Threads::Auto),
            // TLC's default is one worker, whose order decides the state kept for each view
            view_order: self.workers.map_or(ViewOrder::Queue, ViewOrder::of),
            slots: None,
            compact: None,
            fp128: false,
            no_dense_bitmap: false,
            frontier: None,
            gpu_device: None,
            spill: None,
            auto_ram: None,
            checkpoint,
            // TLC's integers are 32-bit, and an overflow is its error
            generator: GenFlags {
                ints: Ints::Tlc,
                libs: self.libs.clone(),
                lib_first: self.lib_first.clone(),
                // TLC's warnings flag also switches its successor walk once every variable
                // is assigned
                after_assigned: match self.no_warning {
                    true => AfterAssigned::Walk,
                    false => AfterAssigned::Test,
                },
                max_set_size: self.max_set_size,
                // TLC's depth-first search parses each -postCondition's module but never
                // evaluates its operator, nor looks it up
                postconditions: match self.dfid {
                    Some(_) => Vec::new(),
                    None => self.postconditions.clone(),
                },
                parsed_modules: match self.dfid {
                    Some(_) => self
                        .postconditions
                        .iter()
                        .map(|p| p.module.clone())
                        .collect(),
                    None => Vec::new(),
                },
                fp: self.fp,
                // TLC's workers, one unless -workers says otherwise, whatever threads warpspec
                // runs
                workers: self
                    .workers
                    .map_or_else(TlcWorkers::default, TlcWorkers::of),
                jvm_properties: self.jvm_properties.clone(),
                generate_spec_te: self.generate_spec_te
                    && !self.tool
                    && !self.continue_search
                    && !warpspec_interp::is_te_spec_file(&self.spec),
                max_code_mb: self.max_code_mb,
                max_temps: self.max_temps,
                ..GenFlags::default()
            },
            dfid: self.dfid,
            no_deadlock: self.no_deadlock,
            no_trace: false,
            trace_limit: None,
            max_set_size: self.max_set_size,
            continue_search: self.continue_search,
            // TLC's own integers and sequences need no layout, so an overflow of the inferred
            // one widens it as `warpspec check` does
            auto_widen: true,
            cache_dir: None,
            cache_max: None,
            no_cache: false,
            build_only: false,
            install_nvrtc: false,
            // -tool output is TLC's frames alone, so no notes on stderr and no NVRTC prompt
            progress: !self.tool,
            diagnostics: runner::Diagnostics {
                dump: self.dump.clone(),
                coverage: self.coverage,
                counterexample: false,
                possible_log: None,
                dump_stage: None,
            },
            trace_output: self.trace_output.clone(),
            symmetry_liveness: Some(SymmetryRequest::tlc(
                self.sound_symmetry_liveness,
                self.no_warning,
            )),
            lncheck_off: self.lncheck_off && self.simulate.is_none() && self.dfid.is_none(),
        }
    }
}

/// The directory holding `spec`
fn spec_dir(spec: &Path) -> PathBuf {
    match spec.parent() {
        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
        _ => PathBuf::from("."),
    }
}

/// `-config`'s file: relative to the working directory, or else, as TLC also looks, to the
/// spec's directory
fn config_path(config: &Path, spec: &Path) -> PathBuf {
    if config.is_relative() && !config.is_file() {
        let beside = spec_dir(spec).join(config);
        if beside.is_file() {
            return beside;
        }
    }
    config.to_path_buf()
}

/// `warpspec tlc`: runs the check the TLC command line `args` asks for, prints TLC's messages
/// and exits with TLC's exit code. Modules are looked up as TLC looks them up: in the working
/// directory, then the spec's, then `path`, which `warpspec java` takes from the Java command
/// line; a spec not found where its path points is looked up there too. `jvm_properties` are
/// the Java system properties that command line sets, which `TLCGet("-D...")` reads
pub fn main(args: &[OsString], path: &ModulePath, jvm_properties: &JvmProperties) -> ExitCode {
    let started = SystemTime::now();
    let inv = match parse(args) {
        Ok(inv) => Invocation {
            spec: path.find(&inv.spec),
            lib_first: std::env::current_dir().into_iter().collect(),
            libs: path.dirs().collect(),
            jvm_properties: jvm_properties.clone(),
            ..inv
        },
        Err(ArgError::Help) => {
            println!("{HELP}");
            return ExitCode::SUCCESS;
        }
        Err(e) => return bad_command_line(args, &e),
    };
    // the prints go through the handle reading the command line opened, at its offset, as
    // TLC's stream writes them, whatever the spec wrote to the file since
    let prints = Prints(inv.user_file.as_ref().map(|u| Arc::clone(&u.file)));
    let env = std::env::var(cpu_backend::ENV).ok();
    let live = Arc::new(Mutex::new(Live::default()));
    let report = match CpuBackendChoice::resolve(None, env.as_deref()) {
        Ok(choice) => {
            let _reporter = progress::Reporter::start(
                Box::new(Progress {
                    inv: inv.clone(),
                    prints: prints.clone(),
                    started,
                    live: Arc::clone(&live),
                }),
                progress::Cadence::from_env(progress::Cadence {
                    first: TLC_FIRST_PROGRESS,
                    every: TLC_PROGRESS_INTERVAL,
                }),
                if inv.tool {
                    progress::Output::Tool
                } else {
                    progress::Output::Tlc
                },
            );
            let opts = inv.check_options(choice, started);
            let mut report = if inv.generate {
                check::run_generate(opts)
            } else {
                check::run(opts)
            };
            // an in-process GPU search that traced its own stop counts its levels only through
            // the progress hook, as the failing level started; a CPU search always says what
            // its totals are, and a level past the replay limit started at counts that are not
            // TLC's at the failure
            let recount =
                matches!(&report.verdict, Verdict::Stopped(s) if s.kind == StopKind::RecountLimit);
            if report.draft.stopped_bfs.is_none()
                && report.verdict.stats().is_none()
                && report.draft.backend.is_some_and(|b| b != "cpu")
                && !recount
            {
                report.draft.stopped_bfs = progress::last_level().map(StopTotals::Compiled);
            }
            report
        }
        Err(e) => Report {
            draft: Draft::new(Some(&inv.spec)),
            verdict: Stop::new(StopKind::Usage, e).into(),
        },
    };
    let report = Report {
        verdict: report
            .verdict
            .for_tlc(report.draft.mode, inv.continue_search),
        ..report
    };
    let clock = Clock {
        started,
        finished: SystemTime::now(),
    };
    let live = *live.lock().unwrap_or_else(PoisonError::into_inner);
    let lines = prints.divert(messages(&report, &inv, &clock, &live));
    print!("{}", render(&lines, inv.tool));
    ExitCode::from(if inv.continue_search {
        report
            .verdict
            .continue_exit_code(ContinueExitPolicy::TlcLastRaise, report.draft.mode)
    } else {
        report.exit_code()
    })
}

/// TLC's message for a command line it cannot run, after its version, and its exit code
fn bad_command_line(args: &[OsString], e: &ArgError) -> ExitCode {
    let tool = args.iter().any(|a| a == "-tool");
    // TLC names its version before it reads the command line
    let msgs = [
        version().into(),
        Msg::new(CODE_BAD_COMMAND_LINE, Class::Error, format!("{e}\n{USAGE}")).into(),
    ];
    print!("{}", render(&msgs, tool));
    ExitCode::from(1)
}

/// The file `-userFile` names, with the handle that created it, which TLC keeps open and
/// writes through
#[derive(Clone)]
pub struct UserFile {
    pub path: PathBuf,
    file: Arc<Mutex<std::fs::File>>,
}

impl std::fmt::Debug for UserFile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "UserFile({})", self.path.display())
    }
}

impl PartialEq for UserFile {
    fn eq(&self, other: &Self) -> bool {
        self.path == other.path
    }
}

/// Where the lines Print and PrintT print go: the standard output, with TLC's messages, or
/// the file `-userFile` names
#[derive(Clone, Default)]
struct Prints(Option<Arc<Mutex<std::fs::File>>>);

impl Prints {
    /// `lines` without what Print and PrintT printed, once that went to the file, if any
    fn divert(&self, lines: Vec<Line>) -> Vec<Line> {
        let Some(file) = &self.0 else {
            return lines;
        };
        let mut file = file.lock().unwrap_or_else(PoisonError::into_inner);
        lines
            .into_iter()
            .filter(|line| match line {
                // TLC writes on as it can, as its PrintStream does
                Line::Output(text) => {
                    let _ = writeln!(file, "{text}");
                    false
                }
                Line::Msg(_) => true,
            })
            .collect()
    }
}

/// How long TLC's search runs before its first progress report
const TLC_FIRST_PROGRESS: Duration = Duration::from_secs(3);
/// How often TLC reports progress after that, its default `progressInterval`
const TLC_PROGRESS_INTERVAL: Duration = Duration::from_secs(60);

/// What `warpspec tlc` printed while the search ran, which the closing messages leave out
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Live {
    #[default]
    Pending,
    /// The opening went out, but the winning search still owns the ASSUME prints
    AwaitingPrints,
    /// Startup prints and the BFS Init announcement went out
    Searching { prints: usize },
    /// The initial states' count went out too
    Counted { prints: usize },
}

/// TLC's message that the initial states are computed: `init` distinct of the `generated`
/// Init gave, when known, which TLC words apart when they differ
fn init_done(init: InitTotals, at: SystemTime) -> Msg {
    let plural = |n: u64| if n == 1 { "" } else { "s" };
    let InitTotals {
        distinct: init,
        generated: g,
    } = init;
    match g != init {
        true => Msg::new(
            2191,
            Class::Info,
            format!(
                "Finished computing initial states: {g} state{} generated, with {init} of them distinct at {}.",
                plural(g),
                timestamp(at, ' ')
            ),
        ),
        false => Msg::new(
            2190,
            Class::Info,
            format!(
                "Finished computing initial states: {init} distinct state{} generated at {}.",
                plural(init),
                timestamp(at, ' ')
            ),
        ),
    }
}

/// TLC's message that a depth-first search computed its initial states, which TLC prints
/// without a time
fn dfid_init_done(init: u64) -> Msg {
    Msg::new(
        2208,
        Class::Info,
        format!(
            "Finished computing initial states: {init} distinct state{} generated.",
            if init == 1 { "" } else { "s" },
        ),
    )
}

/// TLC's progress reports, on stdout as TLC prints them, with the messages before them on the
/// first
struct Progress {
    inv: Invocation,
    prints: Prints,
    started: SystemTime,
    live: Arc<Mutex<Live>>,
}

impl Progress {
    fn write(&self, lines: &[Line]) {
        // drivers running in this process hold descriptor 1 meanwhile
        let mut stdout = crate::zero_rustc::inproc::own_stdout();
        let _ = stdout.write_all(render(lines, self.inv.tool).as_bytes());
        let _ = stdout.flush();
    }
}

impl progress::Render for Progress {
    fn render(
        &mut self,
        header: &progress::Header,
        snap: &progress::Snapshot,
        tick: &progress::Tick,
    ) {
        let mut out = Lines(Vec::new());
        let mut live = self.live.lock().unwrap_or_else(PoisonError::into_inner);
        if *live == Live::Pending {
            head(&mut out, header, &self.inv, self.started);
            *live = Live::AwaitingPrints;
        }
        if *live == Live::AwaitingPrints
            && let Some(prints) = &header.prints
        {
            out.0.extend(prints.iter().cloned().map(Line::Output));
            if header.mode == Mode::Exhaustive {
                out.push(init_start());
            }
            *live = Live::Searching {
                prints: prints.len(),
            };
        }
        if let Some(notice) = &tick.notice {
            out.push(Msg::new(CODE_GENERAL, Class::Info, notice.clone()));
        }
        match (*live, snap) {
            (
                Live::Searching { prints },
                progress::Snapshot::Bfs {
                    init: Some(n),
                    init_generated: Some(generated),
                    ..
                },
            ) if !self.inv.continue_search => {
                // under -continue only the closing report has the initial violations,
                // which TLC prints before the count
                out.push(init_done(
                    InitTotals {
                        distinct: *n,
                        generated: *generated,
                    },
                    SystemTime::now(),
                ));
                *live = Live::Counted { prints };
            }
            (Live::Searching { prints }, progress::Snapshot::Dfid { init: Some(n), .. }) => {
                out.push(dfid_init_done(*n));
                *live = Live::Counted { prints };
            }
            _ => {}
        }
        let now = timestamp(SystemTime::now(), ' ');
        out.push(progress_msg(
            snap,
            &now,
            tick.since,
            (tick.prev_generated, tick.prev_distinct),
            self.inv.tool,
        ));
        self.write(&self.prints.divert(out.0));
    }

    fn finish(&mut self, restart: Option<String>) {
        if let Some(notice) = restart {
            self.write(&[Msg::new(CODE_GENERAL, Class::Info, notice).into()]);
        }
    }
}

/// The messages before ASSUME output, safe to print even during speculation
fn head(out: &mut Lines, header: &progress::Header, inv: &Invocation, started: SystemTime) {
    out.push(version());
    searching(out, header, inv, true);
    out.push(Msg::new(2220, Class::Info, "Starting SANY..."));
    opening(out, header, inv, started);
}

fn init_start() -> Msg {
    Msg::new(2189, Class::Info, "Computing initial states...")
}

/// A TLC progress report of `snap` at `now`; a breadth-first search's rates are per minute
/// over the `since` its counts were `prev` (generated, distinct)
fn progress_msg(
    snap: &progress::Snapshot,
    now: &str,
    since: Duration,
    prev: (u64, u64),
    tool: bool,
) -> Msg {
    use progress::Snapshot;
    match *snap {
        Snapshot::Bfs {
            depth,
            generated,
            distinct,
            queue,
            ..
        } => {
            let minutes = since.as_secs_f64().max(1e-3) / 60.0;
            let spm = (generated.saturating_sub(prev.0) as f64 / minutes) as u64;
            let dspm = (distinct.saturating_sub(prev.1) as f64 / minutes) as u64;
            bfs_progress(depth, generated, distinct, queue, (spm, dspm), now)
        }
        Snapshot::Dfid {
            generated,
            distinct,
            ..
        } => dfid_progress(generated, distinct, now, tool),
        Snapshot::Simulate { generated, traces } => Msg::new(
            2209,
            Class::Info,
            match tool {
                true => sim_progress_tool(generated, traces, now),
                // TLC writes these counts with String.valueOf, ungrouped
                false => {
                    format!("Progress: {generated} states checked, {traces} traces generated.")
                }
            },
        ),
    }
}

/// TLC's breadth-first progress report (`EC.TLC_PROGRESS_STATS`), counts grouped by commas
fn bfs_progress(
    depth: u64,
    generated: u64,
    distinct: u64,
    queue: u64,
    (spm, dspm): (u64, u64),
    now: &str,
) -> Msg {
    use progress::grouped;
    Msg::new(
        2200,
        Class::Info,
        format!(
            "Progress({depth}) at {now}: {} states generated ({} s/min), {} distinct states found ({} ds/min), {} states left on queue.",
            grouped(generated),
            grouped(spm),
            grouped(distinct),
            grouped(dspm),
            grouped(queue)
        ),
    )
}

/// TLC's depth-first progress report (`EC.TLC_PROGRESS_STATS_DFID`), shaped under `-tool` as
/// the breadth-first one with -1 for what it does not count
fn dfid_progress(generated: u64, distinct: u64, now: &str, tool: bool) -> Msg {
    Msg::new(
        2206,
        Class::Info,
        match tool {
            true => format!(
                "Progress(-1) at {now}: {generated} states generated, {distinct} distinct states found, -1 states left on queue."
            ),
            false => {
                format!("Progress: {generated} states generated, {distinct} distinct states found.")
            }
        },
    )
}

/// TLC's simulation progress report under `-tool` (`EC.TLC_PROGRESS_SIMU`)
fn sim_progress_tool(generated: u64, traces: u64, now: &str) -> String {
    format!(
        "Progress({traces}) at {now}: {generated} states generated, -1 distinct states found, -1 states left on queue."
    )
}

/// A TLC message's class, the number after its code in a `-tool` frame
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Info = 0,
    Error = 1,
    Warning = 3,
    /// One state of a counterexample
    State = 4,
}

/// One TLC message
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Msg {
    pub code: u16,
    pub class: Class,
    pub text: String,
    /// The message without `-tool`, when it is not the text after the class's prefix
    plain: Option<String>,
    /// Messages TLC frames inside this one, after its text, such as the overflow inside
    /// `Evaluating invariant Inv failed.`
    nested: Vec<Msg>,
    /// Whether the nested messages follow the text on its last line, as TLC's general error
    /// for an EvalException ends `: ` before the message the exception carries
    joined: bool,
}

impl Msg {
    fn new(code: u16, class: Class, text: impl Into<String>) -> Self {
        Self {
            code,
            class,
            text: text.into(),
            plain: None,
            nested: Vec::new(),
            joined: false,
        }
    }

    /// The message framed as `-tool` frames it, with its nested messages inside
    fn framed(&self, out: &mut String) {
        let (code, class) = (self.code, self.class as u8);
        out.push_str(&format!("@!@!@STARTMSG {code}:{class} @!@!@\n"));
        // TLC's general error holding only a nested message has no text of its own
        if !(self.text.is_empty() && !self.nested.is_empty()) {
            out.push_str(&self.text);
            if !(self.joined && !self.nested.is_empty()) {
                out.push('\n');
            }
        }
        for m in &self.nested {
            m.framed(out);
        }
        out.push_str(&format!("@!@!@ENDMSG {code} @!@!@\n"));
    }

    /// The message without `-tool`: its text and then each nested message's, on a line of
    /// its own unless the text is empty
    fn plain(&self, out: &mut String) {
        if let Some(plain) = &self.plain {
            out.push_str(plain);
        } else {
            out.push_str(match self.class {
                Class::Info => "",
                Class::Error => "Error: ",
                Class::Warning => "Warning: ",
                Class::State => "State ",
            });
            out.push_str(&self.text);
        }
        for (i, m) in self.nested.iter().enumerate() {
            if i > 0 || !(self.text.is_empty() || self.joined) {
                out.push('\n');
            }
            out.push_str(&m.text);
        }
    }
}

/// One line of TLC's output: a message, or a line the spec's Print or PrintT printed
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Line {
    Msg(Msg),
    /// What Print or PrintT printed, which TLC prints as it is, unframed even under `-tool`
    Output(String),
}

impl From<Msg> for Line {
    fn from(m: Msg) -> Self {
        Self::Msg(m)
    }
}

/// The lines `messages` builds, in order
struct Lines(Vec<Line>);

impl Lines {
    fn push(&mut self, line: impl Into<Line>) {
        self.0.push(line.into());
    }
}

/// The lines as TLC prints them: with `tool`, each message framed by its code and class, as
/// `-tool` frames them; otherwise errors start `Error: `, warnings `Warning: ` and states
/// `State `
pub fn render(lines: &[Line], tool: bool) -> String {
    let mut out = String::new();
    for line in lines {
        let m = match line {
            Line::Msg(m) => m,
            Line::Output(text) => {
                out.push_str(text);
                out.push('\n');
                continue;
            }
        };
        if tool {
            m.framed(&mut out);
            continue;
        }
        m.plain(&mut out);
        out.push('\n');
    }
    out
}

/// An interrupted search has partial counts and no closing verdict
#[cfg(unix)]
pub(crate) fn interrupted(text: String, tool: bool) -> String {
    render(&[Msg::new(CODE_GENERAL, Class::Info, text).into()], tool)
}

/// When the check started and finished, for TLC's timestamps
pub struct Clock {
    pub started: SystemTime,
    pub finished: SystemTime,
}

/// TLC's messages for a finished check, in TLC's order, after the `live` ones printed while
/// the search ran
pub fn messages(report: &Report, inv: &Invocation, clock: &Clock, live: &Live) -> Vec<Line> {
    let mut out = Lines(Vec::new());
    lines(&mut out, report, inv, clock, live);
    out.0
}

/// The message naming how TLC searches and on how many workers
fn searching(out: &mut Lines, header: &progress::Header, inv: &Invocation, live: bool) {
    if header.backend.is_some() {
        let workers = header.threads.unwrap_or(1);
        let on = match (&header.device, header.cpu_backend) {
            (Some(device), _) => format!("on {device}"),
            (None, Some(cpu)) if live => format!("on the CPU ({cpu})"),
            (None, _) => "on the CPU".to_string(),
        };
        let s = if workers == 1 { "" } else { "s" };
        // a GPU search has no workers to count
        let workers = match &header.device {
            Some(_) => String::new(),
            None => format!(" with {workers} worker{s}"),
        };
        out.push(match (header.mode, &inv.simulate) {
            (Mode::Simulate, Some(sim)) => Msg::new(
                2188,
                Class::Info,
                format!(
                    "Running Random Simulation with seed {}{workers} {on}.",
                    sim.seed
                ),
            ),
            (Mode::Dfid, _) => Msg::new(
                2271,
                Class::Info,
                format!("Running depth-first search Model-Checking{workers} {on}."),
            ),
            _ => Msg::new(
                2187,
                Class::Info,
                format!("Running breadth-first search Model-Checking{workers} {on}."),
            ),
        });
    }
}

/// SANY's end, the start of the check and the warnings for ignored options
fn opening(out: &mut Lines, header: &progress::Header, inv: &Invocation, started: SystemTime) {
    // SANY emits stale PlusCal translation warnings during syntax parsing (even with -nowarning)
    for w in &header.pcal_warnings {
        out.push(Msg::new(CODE_GENERAL, Class::Warning, w.clone()));
    }
    out.push(Msg::new(2219, Class::Info, "SANY finished."));
    out.push(Msg::new(
        2185,
        Class::Info,
        format!("Starting... ({})", timestamp(started, ' ')),
    ));
    // TLC warns as it starts, before the ASSUMEs print
    if header.symmetry_warning && !inv.no_warning && !inv.lncheck_off {
        // without -tool, TLC follows it with how to turn it off
        out.push(Msg {
            plain: Some(format!(
                "Warning: {SYMMETRY_LIVENESS_WARNING}\n(Use the -nowarning option to disable this warning.)"
            )),
            ..Msg::new(
                CODE_SYMMETRY_LIVENESS,
                Class::Warning,
                SYMMETRY_LIVENESS_WARNING,
            )
        });
    }
    if !inv.no_warning {
        for (flag, why) in &inv.ignored {
            out.push(Msg::new(
                CODE_GENERAL,
                Class::Warning,
                format!("{flag} is ignored: {why}."),
            ));
        }
    }
}

/// The messages before the search, for a check whose head was not printed live: how it
/// searches, SANY's and the start; false when a cfg or spec error ended the output there
fn head_until_search(out: &mut Lines, report: &Report, inv: &Invocation, clock: &Clock) -> bool {
    let verdict = &report.verdict;
    let header = progress::Header::of(&report.draft);
    searching(out, &header, inv, false);
    // TLC reads the cfg before SANY parses the spec, so a cfg it cannot read stops it first
    if let Verdict::Stopped(s) = verdict
        && s.kind == StopKind::Config
        && let Some(unread) = unread_cfg(inv)
    {
        match unread {
            // TLC exits at once, without its closing message
            UnreadCfg::Missing(cfg) => out.push(Msg::new(
                CODE_CFG_UNREADABLE,
                Class::Error,
                format!(
                    "Cannot read the configuration file {}:\nFile not found.",
                    cfg.display()
                ),
            )),
            // TLC tells a missing name, a repeated section, an unexpected token and a lexical
            // error apart by code
            UnreadCfg::Malformed(kind) => {
                out.push(Msg::new(kind.tlc_code(), Class::Error, s.message.clone()));
                finish(out, clock, inv.tool);
            }
        }
        return false;
    }
    out.push(Msg::new(2220, Class::Info, "Starting SANY..."));
    if let Verdict::Stopped(s) = verdict
        && s.kind == StopKind::Spec
    {
        // TLC reports SANY rejecting the module it generates for the _POSSIBLE predicates in
        // one message, with no detail
        let possible = warpspec_syntax::cfg::POSSIBLE_ANALYSIS_FAILED;
        if s.message.starts_with(possible) {
            out.push(Msg::new(
                CODE_PARSING_FAILED_WITH,
                Class::Error,
                format!("Parsing or semantic analysis failed.{possible}"),
            ));
            finish(out, clock, inv.tool);
            return false;
        }
        out.push(Msg::new(CODE_GENERAL, Class::Error, s.message.clone()));
        out.push(Msg::new(
            3002,
            Class::Error,
            "Parsing or semantic analysis failed.",
        ));
        finish(out, clock, inv.tool);
        return false;
    }
    opening(out, &header, inv, clock.started);
    true
}

fn lines(out: &mut Lines, report: &Report, inv: &Invocation, clock: &Clock, live: &Live) {
    let draft = &report.draft;
    let verdict = &report.verdict;
    if *live == Live::Pending {
        out.push(version());
        if !head_until_search(out, report, inv, clock) {
            return;
        }
    }
    let prints = match *live {
        Live::Pending | Live::AwaitingPrints => 0,
        Live::Searching { prints } | Live::Counted { prints } => prints,
    };
    let now = timestamp(clock.finished, ' ');
    // TLC checks the ASSUMEs, sets up the liveness checks, and refuses an INVARIANT above state
    // level and the PROPERTYs it cannot build a tableau for, before it computes any state
    let searched = matches!(draft.stopped_bfs, Some(StopTotals::Interrupted(_)))
        || !matches!(
            verdict,
            Verdict::Stopped(_)
                | Verdict::Built
                | Verdict::Error(
                    EvalError::Assumption(_)
                        | EvalError::InvariantLevel(_)
                        | EvalError::Tautology
                        | EvalError::Temporal { .. }
                        | EvalError::Spec(_)
                )
        );
    // ASSUME output precedes the announcement, but Init's own output follows it.
    // The diagnostic replay is printed separately, immediately before its call stack
    let before_replay = draft.prints.as_slice();
    let mut diagnostic = draft.diagnostic_prints.iter().cloned().map(Line::Output);
    let announce = searched
        && draft.mode == Mode::Exhaustive
        && matches!(live, Live::Pending | Live::AwaitingPrints);
    let split = if announce {
        draft.startup_prints.min(before_replay.len())
    } else {
        0
    };
    out.0
        .extend(before_replay[..split].iter().cloned().map(Line::Output));
    if announce {
        out.push(init_start());
    }
    out.0.extend(
        before_replay
            .iter()
            .skip(prints.max(split))
            .cloned()
            .map(Line::Output),
    );
    let dfid = draft.mode == Mode::Dfid;
    // TLC stops inside Init on a PROPERTY an initial state breaks, as on such an INVARIANT,
    // so it prints neither Init's total nor the search's
    let stats = match verdict {
        Verdict::PropertyViolated { kind, .. } if kind == "initial" => None,
        v => v.stats(),
    };
    // TLC counts what its depth-first search found before a failure too
    let counted = match dfid {
        true => stats.or(draft.stopped_dfid.as_ref()),
        false => stats,
    };
    if let Some(run) = draft.simulation.as_ref().and_then(|sim| sim.run.as_ref())
        && run.temporal_checks > 0
    {
        out.push(Msg::new(
            2212,
            Class::Info,
            format!(
                "Implied-temporal checking--satisfiability problem has {} branches.",
                run.temporal_checks
            ),
        ));
        if let Some(init) = run.initial {
            out.push(Msg::new(
                2269,
                Class::Info,
                format!("Computed {} initial states...", init.generated),
            ));
            out.push(init_done(
                InitTotals::counted_once(init.distinct),
                clock.finished,
            ));
        }
    }
    if searched && dfid {
        // TLC's depth-first search announces Init only once it is done
        if !matches!(live, Live::Counted { .. })
            && let Some(s) = counted
        {
            out.push(dfid_init_done(s.search.init.distinct));
        }
    } else if searched && draft.mode != Mode::Simulate {
        // -continue reports an initial state's failure as Init finds it, before its total
        if let Verdict::Violations { found, .. } = verdict {
            for f in found.tlc_reported().into_iter().filter(|f| at_init(f)) {
                found_failure(out, f, draft.mode, report.overflow_cause(), &draft.notes);
            }
        }
        if let Some(StopTotals::Interrupted(stop)) = &draft.stopped_bfs {
            for f in stop.before.iter().filter(|f| f.in_init()) {
                found_failure(out, f, draft.mode, report.overflow_cause(), &draft.notes);
            }
        }
        let closed = closing(verdict, draft, searched);
        if !matches!(live, Live::Counted { .. })
            && let Some(init) = closed.and_then(|s| s.init)
        {
            out.push(init_done(init, clock.finished));
        }
    }
    // the states of a trace the ALIAS could not rewrite print as they are; a condition on
    // the trace, not a TLC warning, so -nowarning keeps them
    if let Some(alias) = &draft.alias {
        if let Some(e) = &alias.error {
            out.push(Msg::new(CODE_GENERAL, Class::Error, format!("{e}.")));
        }
        for w in &alias.warnings {
            out.push(Msg::new(CODE_GENERAL, Class::Warning, format!("{w}.")));
        }
    }
    // TLC evaluates the POSTCONDITIONs before it reports a clean finish, and after a
    // violation's counterexample
    let post_first = matches!(
        verdict,
        Verdict::Passed(_) | Verdict::Simulated | Verdict::PostconditionFailed { .. }
    );
    if post_first {
        postcondition(out, draft, verdict);
    }
    if let Some(StopTotals::Interrupted(stop)) = &draft.stopped_bfs {
        let init = searched && draft.mode != Mode::Simulate;
        for f in stop.before.iter().filter(|f| !(init && f.in_init())) {
            found_failure(out, f, draft.mode, report.overflow_cause(), &draft.notes);
        }
        // the error TLC printed expanding the state it then found deadlocked, with the same
        // trace
        if let Some(e) = &stop.raised {
            failure(
                out,
                &Verdict::Error(e.clone()),
                Trace {
                    locations: None,
                    text: draft.trace_text.as_deref(),
                    json: draft.trace.as_ref(),
                    bare_end: draft.trace_bare_end,
                    view_error: draft.view_error.as_ref(),
                    rebuild: None,
                    error_state_only: false,
                    finalized: None,
                },
                draft.mode,
                report.overflow_cause(),
                &draft.notes,
            );
        }
    }
    match verdict {
        // its error is the POSTCONDITION's, already out
        Verdict::PostconditionFailed { .. } => {}
        Verdict::Passed(s) => out.push(match &s.dfid {
            Some(b) if !b.complete => Msg::new(
                CODE_GENERAL,
                Class::Info,
                format!(
                    "No error has been found in behaviors of up to {} states; deeper states were not explored.",
                    b.max_depth
                ),
            ),
            // TLC claims completion only once an iteration past the deepest state found
            // nothing, which takes a bound two past the depth
            Some(b) if u64::from(b.max_depth) < s.depth + 2 => Msg::new(
                CODE_GENERAL,
                Class::Info,
                format!(
                    "No error has been found, and no state lies deeper than {} states; TLC reports completion from -dfid {}.",
                    s.depth,
                    s.depth + 2
                ),
            ),
            _ => Msg::new(
                2193,
                Class::Info,
                "Model checking completed. No error has been found.",
            ),
        }),
        Verdict::Simulated => {
            if let Some(sim) = &draft.simulation {
                out.push(Msg::new(
                    CODE_GENERAL,
                    Class::Info,
                    format!(
                        "Simulation completed. No error has been found in {} behaviors of up to {} steps (seed {}).",
                        sim.plan.traces, sim.plan.depth, sim.plan.seed
                    ),
                ));
            }
        }
        Verdict::Violations { found, .. } => {
            let init = searched && !dfid && draft.mode != Mode::Simulate;
            for f in found.tlc_reported().into_iter().filter(|f| !(init && at_init(f))) {
                found_failure(out, f, draft.mode, report.overflow_cause(), &draft.notes);
            }
            // TLC's -continue claims no error once the search ends past its violations
            if verdict.continue_exit_code(ContinueExitPolicy::TlcLastRaise, draft.mode) == 0
                && draft.mode != Mode::Simulate
            {
                out.push(Msg::new(
                    2193,
                    Class::Info,
                    "Model checking completed. No error has been found.",
                ));
            }
        }
        Verdict::Stopped(s) => {
            let undefined = [CFG_NOT_DEFINED.0, CFG_NOT_DEFINED.1]
                .into_iter()
                .find_map(|end| s.message.strip_suffix(end))
                .filter(|_| s.kind == StopKind::Config);
            let (code, mut text) = match undefined {
                Some(head) => (CODE_CFG_NOT_DEFINED, format!("{head}{}", CFG_NOT_DEFINED.1)),
                None if s.kind == StopKind::Config => {
                    let code = cfg_error_code(&s.message);
                    let text = if code == 2236 {
                        s.message.replace(", cannot be used as a spec", ",\ncannot be used as a spec")
                    } else { s.message.clone() };
                    (code, text)
                }
                None => (CODE_GENERAL, s.message.clone()),
            };
            if let Some(h) = &s.hint {
                text.push_str(&format!("\nhint: {h}"));
            }
            // TLC has no generation step, so the hint marks the stop as warpspec's own
            if s.kind == StopKind::Generation {
                text.push_str(&format!("\nhint: {GENERATION_STOP_HINT}"));
            }
            out.push(Msg::new(code, Class::Error, text));
        }
        Verdict::Paused { checkpoint, .. } => out.push(Msg::new(
            CODE_GENERAL,
            Class::Info,
            format!(
                "{} Resume it with: -recover {checkpoint}",
                report::describe(verdict)
            ),
        )),
        Verdict::Built => out.push(Msg::new(
            CODE_GENERAL,
            Class::Info,
            report::describe(verdict),
        )),
        Verdict::Error(EvalError::Init(reason)) if draft.init_diagnostic.is_some() => {
            use warpspec_interp::{FingerprintSource, InitDiagnostic};
            let stack_message = |stack: &[String]| {
                let stack = stack.iter().enumerate()
                    .map(|(i, s)| format!("{i}. {s}"))
                    .collect::<Vec<_>>().join("\n");
                Msg::new(2103, Class::Error, format!("The error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n{stack}\n\n"))
            };
            match draft.init_diagnostic.as_ref().unwrap() {
                InitDiagnostic::Evaluation { stack, .. } => {
                    out.push(Msg::new(CODE_GENERAL, Class::Error, reason));
                    out.0.extend(diagnostic.by_ref());
                    out.push(stack_message(stack));
                }
                InitDiagnostic::Fingerprint { state, source } => {
                    out.push(Msg::new(2102, Class::Error, format!("{reason}.\nWhile working on the initial state:\n{state}\n")));
                    match source {
                        FingerprintSource::Expression(location) => out.push(Msg::new(
                            2147, Class::Error, format!("TLC was unable to fingerprint.\n\nFingerprint Stack Trace:\n0) {location}\n\nReason:\n{reason}."),
                        )),
                        FingerprintSource::Constant => out.push(Msg::new(
                            2103, Class::Error, "The error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n    The error call stack is empty.\n",
                        )),
                    }
                }
                InitDiagnostic::Predicate { message, stack, nested, .. } => {
                    let mut msg = Msg::new(CODE_GENERAL, Class::Error, "");
                    if *nested {
                        msg.nested.push(Msg::new(2247, Class::Info, message));
                    } else {
                        msg.text.clone_from(message);
                    }
                    out.push(msg);
                    out.0.extend(diagnostic.by_ref());
                    out.push(stack_message(stack));
                }
            }
        }
        v => failure(
            out,
            v,
            Trace {
                locations: (draft.mode == Mode::Simulate && matches!(v, Verdict::LivenessViolated { .. })).then(|| report::action_locations(draft)),
                text: draft.trace_text.as_deref(),
                json: draft.trace.as_ref(),
                bare_end: draft.trace_bare_end,
                view_error: draft.view_error.as_ref(),
                rebuild: draft.rebuild.as_ref(),
                error_state_only: draft
                    .simulation
                    .as_ref()
                    .is_some_and(|s| s.plan.unbounded_depth),
                finalized: Some(&draft.finalized_output),
            },
            draft.mode,
            report.overflow_cause(),
            &draft.notes,
        ),
    }
    // the worker's walk of the counterexample, after the trace
    out.0.extend(
        draft
            .finalized_output
            .walk
            .iter()
            .cloned()
            .map(Line::Output),
    );
    // TLC prints its own PrintT line for each counterexample file it wrote, which the
    // POSTCONDITIONs' output holds for those written among them
    for w in draft.trace_dumps.iter().filter(|w| !w.announced) {
        out.push(match &w.error {
            None => Line::Output(format!("\"CounterExample written: {}\"", w.path.display())),
            Some(e) => Msg::new(
                CODE_GENERAL,
                Class::Warning,
                format!("No counterexample written: {e}."),
            )
            .into(),
        });
    }
    // TLC's -dumpTrace is a POSTCONDITION of its own, evaluated before the cfg's; a refused
    // POSTCONDITION is the stop's own message
    if !post_first && !matches!(verdict, Verdict::Stopped(_)) {
        postcondition(out, draft, verdict);
    }
    // TLC replays the failing step for its call stack once its checks are done
    out.0.extend(diagnostic);
    coverage(out, draft, clock);
    if let Some(sim) = &draft.simulation
        && let Some(run) = &sim.run
    {
        // TLC's simulator closes with its totals whether or not a behavior failed, under
        // -tool after repeating its progress report, as the toolbox reads them from that
        let progress = || {
            sim_progress_tool(
                run.states_generated,
                run.traces_completed.saturating_add(u64::from(matches!(
                    verdict,
                    Verdict::LivenessViolated { .. }
                ))),
                &now,
            )
        };
        if inv.tool {
            out.push(Msg::new(2209, Class::Info, progress()));
        }
        out.push(Msg::new(
            2210,
            Class::Info,
            format!(
                "The number of states generated: {}\nSimulation using seed {} and aril {}",
                run.states_generated, sim.plan.seed, sim.plan.aril
            ),
        ));
        if inv.tool && run.temporal_checks > 0 {
            out.push(Msg::new(2209, Class::Info, progress()));
        }
    } else if let Some(s) = counted
        && dfid
    {
        // under -tool TLC repeats its progress report before its totals, as the toolbox reads
        // them from that
        if inv.tool {
            out.push(dfid_progress(s.generated, s.distinct, &now, true));
        }
        out.push(Msg::new(
            2204,
            Class::Info,
            format!(
                "{} states generated, {} distinct states found.",
                s.generated, s.distinct
            ),
        ));
    } else if let Some(s) = closing(verdict, draft, searched)
        // with no next-state action TLC stops on the first state it would expand, before its
        // search counts one
        && !matches!(verdict, Verdict::Error(EvalError::NoNextAction))
    {
        if inv.tool {
            // TLC's final report counts its rates over the whole run
            let minutes = clock
                .finished
                .duration_since(clock.started)
                .unwrap_or_default()
                .as_secs_f64()
                .max(1e-3)
                / 60.0;
            let per_minute = |n: u64| (n as f64 / minutes) as u64;
            out.push(bfs_progress(
                s.depth.max(u64::from(draft.init_diagnostic.is_some())),
                s.generated,
                s.distinct,
                s.queue,
                (per_minute(s.generated), per_minute(s.distinct)),
                &now,
            ));
        }
        out.push(Msg::new(
            2199,
            Class::Info,
            format!(
                "{} states generated, {} distinct states found, {} states left on queue.",
                s.generated, s.distinct, s.queue
            ),
        ));
        out.push(Msg::new(
            2194,
            Class::Info,
            format!(
                "The depth of the complete state graph search is {}.",
                s.depth
            ),
        ));
    }
    finish(out, clock, inv.tool);
}

/// The coverage `-coverage` measured, as TLC reports it at the end: Init and each action with
/// where the spec defines it and how many distinct states it found of those it generated.
/// TLC's counts of each subexpression, variable and invariant have no counterpart
fn coverage(out: &mut Lines, draft: &Draft, clock: &Clock) {
    let Some(c) = &draft.diagnostics.coverage else {
        return;
    };
    out.push(Msg::new(
        2201,
        Class::Info,
        format!(
            "The coverage statistics at {} (see https://explain.tlapl.us/module-coverage-statistics for how to interpret the following statistics).",
            timestamp(clock.finished, ' ')
        ),
    ));
    for (i, (a, (name, at))) in c
        .actions
        .iter()
        .zip(report::coverage_names(draft, c))
        .enumerate()
    {
        let code = if i == 0 { 2773 } else { 2772 };
        let at = match at {
            Some(at) => format!("{name} {at}"),
            None => name,
        };
        out.push(Msg::new(
            code,
            Class::Info,
            format!("<{at}>: {}:{}", a.distinct, a.generated),
        ));
    }
    let elapsed = clock
        .finished
        .duration_since(clock.started)
        .unwrap_or_default();
    // TLC's CostModelCreator emits EC.TLC_COVERAGE_END_OVERHEAD (2777) iff elapsed_ms > 300_000
    if elapsed.as_millis() > 300_000 {
        out.push(Msg::new(
            2777,
            Class::Info,
            "End of statistics (please note that for performance reasons large models\nare best checked with coverage and cost statistics disabled).",
        ));
    } else {
        out.push(Msg::new(2202, Class::Info, "End of statistics."));
    }
}

/// The breadth-first totals TLC closes with: tier 0's at a failure that stopped the search,
/// else the search's, or, when a failure stopped a compiled search, TLC's totals at the stop
fn closing(verdict: &Verdict, draft: &Draft, searched: bool) -> Option<BfsTotals> {
    // TLC stops inside Init on a PROPERTY an initial state breaks, as on such an INVARIANT,
    // so it prints neither Init's total nor the search's; on a _POSSIBLE predicate that fails
    // at a placed Init stop, `draft.stopped_bfs` carries TLC's exact totals (1 gen, 0 distinct)
    if matches!(verdict, Verdict::PropertyViolated { kind, .. } if kind == "initial") {
        return None;
    }
    // tier 0's totals at the failure are TLC's own, the states left on the queue included,
    // which a property violation's statistics do not count
    if searched
        && draft.mode == Mode::Exhaustive
        && let Some(t) = draft.stopped_bfs.as_ref().and_then(StopTotals::tier0)
    {
        return Some(t);
    }
    // the labeled search gives TLC's totals at a [][A]_v step it placed, which ends the BFS
    // mid-level with states still left on the queue
    if let Verdict::PropertyViolated { kind, .. } = verdict
        && kind == "action"
        && let Some(at) = draft.stopped_bfs.as_ref().and_then(StopTotals::exact)
    {
        return Some(at);
    }
    // -continue stops at its first error, so its totals are the ones there, which
    // `Verdict::for_tlc` made sure the runner gave
    if let Verdict::Violations { found, .. } = verdict
        && let Ok(Some(at)) = found.tlc_totals()
    {
        return Some(at);
    }
    match verdict.stats() {
        Some(s) => {
            // TLC stops inside Init with no closing totals when an initial state leaves a
            // variable unassigned, even under -continue after an earlier false initial invariant
            if matches!(
                verdict,
                Verdict::Violations { found, .. }
                    if found.init_stop().is_some_and(|f| {
                        matches!(f.failure, outcome::Failure::InitIncomplete(_))
                    })
            ) {
                return None;
            }
            // TLC's -continue stops inside Init when Init or an initial state's invariant
            // raises an error: it prints no Init-completion line, and the distinct initial
            // states stay on the queue
            let in_init = matches!(
                verdict,
                Verdict::Violations { found, .. }
                    if found.init_stop().is_some()
            );
            Some(BfsTotals {
                depth: s.depth,
                generated: s.generated,
                distinct: s.distinct,
                queue: s.search.queue,
                init: (!in_init).then_some(s.search.init),
            })
        }
        None if searched && draft.mode == Mode::Exhaustive => {
            draft.stopped_bfs.as_ref().and_then(StopTotals::exact)
        }
        None => None,
    }
}

/// What the `_POSSIBLE` checks and POSTCONDITIONs printed, then TLC's error for one that does
/// not hold (`EC.TLC_POSSIBLE_UNWITNESSED`, `EC.TLC_POSTCONDITION_FALSE`,
/// `EC.TLC_POSTCONDITION_EVALUATION_ERROR`) or warpspec's for one it could not evaluate
fn postcondition(out: &mut Lines, draft: &crate::report::Draft, verdict: &Verdict) {
    let Some(p) = &draft.postcondition else {
        return;
    };
    for line in &p.printed {
        out.push(Line::Output(line.clone()));
    }
    if let Some(c) = p.constant_error()
        && let crate::postcondition::Holds::Constant(msg) = &c.holds
    {
        if draft.mode == Mode::Simulate {
            out.push(Msg::new(cfg_error_code(msg), Class::Error, msg.clone()));
        } else if matches!(
            verdict,
            Verdict::PostconditionFailed { constant: true, .. }
                | Verdict::Violations {
                    after: crate::outcome::AfterContinue::Constant,
                    ..
                }
        ) {
            out.push(Msg::new(
                CODE_GENERAL,
                Class::Error,
                format!(
                    "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.RuntimeException\n: {msg}"
                ),
            ));
        }
        return;
    }
    match p.failed() {
        Some(c) => {
            if let Some(e) = c.tlc_error() {
                out.push(Msg::new(c.tlc_code(), Class::Error, e));
            }
        }
        None => {
            if let Some(r) = p.refusal() {
                out.push(Msg::new(CODE_GENERAL, Class::Error, format!("{r}.")));
            }
        }
    }
}

/// A cfg TLC cannot read, which it reports before SANY parses the spec
enum UnreadCfg {
    /// No file at the path, as `-config` or the spec name it
    Missing(PathBuf),
    /// A file that does not parse, and why
    Malformed(warpspec_syntax::cfg::ErrorKind),
}

/// Why the cfg `inv` checks cannot be read, when it cannot
fn unread_cfg(inv: &Invocation) -> Option<UnreadCfg> {
    let (named, path) = match &inv.config {
        Some(c) => (c.clone(), config_path(c, &inv.spec)),
        None => {
            let c = inv.spec.with_extension("cfg");
            (c.clone(), c)
        }
    };
    if !path.is_file() {
        return Some(UnreadCfg::Missing(named));
    }
    warpspec_syntax::cfg::parse_file(&path)
        .err()
        .map(|e| UnreadCfg::Malformed(e.kind))
}

/// TLC's first message, its version
fn version() -> Msg {
    Msg::new(
        2262,
        Class::Info,
        format!("warpspec {}", env!("CARGO_PKG_VERSION")),
    )
}

/// TLC's closing message, its run time in milliseconds under `-tool` as TLC prints it there
/// (TLC.java, `TLCGlobals.tool`) and readable otherwise
fn finish(out: &mut Lines, clock: &Clock, tool: bool) {
    let elapsed = clock
        .finished
        .duration_since(clock.started)
        .unwrap_or_default()
        .as_millis();
    let took = match tool {
        true => format!("{elapsed}ms"),
        false => duration(elapsed),
    };
    out.push(Msg::new(
        2186,
        Class::Info,
        format!("Finished in {took} at ({})", timestamp(clock.finished, ' ')),
    ));
}

/// Whether `-continue`'s failure `f` is of an initial state, which TLC reports as Init finds it
fn at_init(f: &Found) -> bool {
    matches!(f.failure, outcome::Failure::Invariant(_))
        && f.trace_text.as_deref().is_some_and(|t| {
            t.contains(" by the initial state:\n")
                || matches!(steps(t, false).as_slice(), [Step::State { .. }])
        })
}

/// TLC's messages for one of `-continue`'s failures, and why it has no trace when it has none
fn found_failure(
    out: &mut Lines,
    f: &Found,
    mode: Mode,
    cause: Option<&crate::widen::Cause>,
    notes: &[String],
) {
    failure(
        out,
        &f.failure.verdict(),
        // -view never applies: -continue is refused under a VIEW
        Trace {
            locations: None,
            text: f.trace_text.as_deref(),
            json: f.trace.as_ref(),
            bare_end: false,
            view_error: None,
            rebuild: None,
            error_state_only: false,
            finalized: None,
        },
        mode,
        cause,
        notes,
    );
    if let Some(e) = &f.trace_error {
        out.push(Msg::new(
            CODE_GENERAL,
            Class::Warning,
            format!("No counterexample trace: {e}"),
        ));
    }
}

/// A failure's counterexample as TLC prints it
struct Trace<'a> {
    locations: Option<(crate::trace_dump::SpecInfo, Option<String>)>,
    /// The runner's TLC-format trace, when there is one
    text: Option<&'a str>,
    /// The JSON trace, whose steps record a parameterized action's call
    json: Option<&'a serde_json::Value>,
    /// Its last state prints with no newline after it
    bare_end: bool,
    /// Where `-view` stops printing it, with TLC's error
    view_error: Option<&'a ViewError>,
    /// The error TLC raises rebuilding its last step, which it prints instead of that state
    rebuild: Option<&'a crate::report::Rebuild>,
    /// Under `-simulate -depth -1`, TLC emits code 2120 and only the final error state (code 2216)
    error_state_only: bool,
    /// What the interpreter's finalizers printed before each state and before the printer's
    /// error
    finalized: Option<&'a crate::report::FinalOutput>,
}

/// TLC's messages for one failure: what failed, with the layout overflow `cause` behind it,
/// then its counterexample
fn failure(
    out: &mut Lines,
    v: &Verdict,
    trace: Trace,
    mode: Mode,
    cause: Option<&crate::widen::Cause>,
    notes: &[String],
) {
    let dfid = mode == Mode::Dfid;
    let unexpected_next = matches!(mode, Mode::Dfid | Mode::Simulate);
    let Trace {
        locations,
        text: trace_text,
        json: trace,
        bare_end,
        view_error,
        rebuild,
        error_state_only,
        finalized,
    } = trace;
    // what the finalizers printed before TLC's error header
    if let Some(f) = finalized {
        out.0
            .extend(f.before_header.iter().cloned().map(Line::Output));
    }
    // what the finalizers printed before each state the printer showed, in its order
    let mut before_rows = finalized
        .map(|f| f.rows.as_slice())
        .unwrap_or_default()
        .iter();
    let mut printed_before_row = |out: &mut Lines| {
        if let Some(lines) = before_rows.next() {
            out.0.extend(lines.iter().cloned().map(Line::Output));
        }
    };
    let mut steps = trace_text.map(|t| steps(t, bare_end)).unwrap_or_default();
    // the newline that ends a violating initial state's text, unless it prints bare
    let end = if bare_end { "" } else { "\n" };
    // the state a runner prints inside its message when an initial state fails
    let initial = trace_text
        .and_then(|t| t.split_once(" by the initial state:\n"))
        .map(|(_, vars)| vars.trim_end());
    let error = |code: u16, text: String| Msg::new(code, Class::Error, text);
    let behavior = || error(2121, "The behavior up to this point is:".into());
    let emit_before_behavior = |out: &mut Lines| {
        if let Some(f) = finalized {
            out.0
                .extend(f.before_behavior.iter().cloned().map(Line::Output));
        }
    };
    let emit_behavior = |out: &mut Lines| {
        emit_before_behavior(out);
        out.push(behavior());
    };
    let emit_error_state = |out: &mut Lines, steps: &[Step]| {
        emit_before_behavior(out);
        out.push(Msg::new(2120, Class::Info, "The error state is:\n"));
        if let Some(Step::State { vars, .. }) =
            steps.iter().rev().find(|s| matches!(s, Step::State { .. }))
        {
            out.push(Msg {
                plain: Some(format!("State :\n{vars}\n")),
                ..Msg::new(2216, Class::State, format!(":\n{vars}\n"))
            });
        }
    };
    match v {
        // TLC prints a violating initial state inside the message
        Verdict::Violated { property } => match initial.or(match steps.as_slice() {
            [Step::State { vars, .. }] => Some(vars.as_str()),
            _ => None,
        }) {
            Some(vars) => {
                out.push(error(
                    2107,
                    format!("Invariant {property} is violated by the initial state:\n{vars}{end}"),
                ));
            }
            _ => {
                out.push(error(2110, format!("Invariant {property} is violated.")));
                if !steps.is_empty() {
                    if error_state_only {
                        emit_error_state(out, &steps);
                        return;
                    }
                    emit_behavior(out);
                }
            }
        },
        Verdict::Deadlock => {
            out.push(error(2114, "Deadlock reached.".into()));
            if !steps.is_empty() {
                if error_state_only {
                    emit_error_state(out, &steps);
                    return;
                }
                emit_behavior(out);
            }
        }
        Verdict::PropertyViolated { kind, property, .. } if kind == "initial" => {
            out.push(error(
                2108,
                match initial {
                    Some(vars) => format!(
                        "Property {property} is violated by the initial state:\n{vars}{end}"
                    ),
                    None => format!("Property {property} is violated by the initial state."),
                },
            ));
        }
        Verdict::PropertyViolated { kind, property, .. } if kind == "safety_temporal" => {
            out.push(error(
                2116,
                format!("Temporal property {property} was violated.\n"),
            ));
            if !steps.is_empty() {
                if error_state_only {
                    emit_error_state(out, &steps);
                    return;
                }
                out.push(error(
                    2264,
                    "The following behavior constitutes a counter-example:\n".into(),
                ));
                emit_behavior(out);
            }
        }
        Verdict::PropertyViolated { property, .. } => {
            out.push(error(
                2112,
                format!("Action property {property} is violated."),
            ));
            if !steps.is_empty() {
                if error_state_only {
                    emit_error_state(out, &steps);
                    return;
                }
                emit_behavior(out);
            }
        }
        Verdict::LivenessViolated { property, .. } => {
            // TLC ends these two with a blank line
            out.push(error(
                2116,
                format!("Temporal property {property} was violated.\n"),
            ));
            out.push(error(
                2264,
                "The following behavior constitutes a counter-example:\n".into(),
            ));
        }
        // TLC prints the atom's error as it fails to add the initial state to its liveness
        // graph, then the false check its second pass over Init met, with the state
        Verdict::Error(EvalError::InitTemporal {
            reported, raised, ..
        }) => {
            let text = report::describe(v);
            let text = text.split_once(';').map_or(text.as_str(), |(atom, _)| atom);
            let code = if *raised == Some(Raised::Undefined) {
                2280
            } else {
                CODE_GENERAL
            };
            out.push(error(
                code,
                format!(
                    "{}.",
                    text.strip_prefix("Error: ")
                        .unwrap_or(text)
                        .trim_end_matches('.')
                ),
            ));
            let vars = initial.or(match steps.as_slice() {
                [Step::State { vars, .. }] => Some(vars.as_str()),
                _ => None,
            });
            let state = vars.map_or(".".to_string(), |vars| format!(":\n{vars}\n"));
            match reported {
                Some(InitReported::Invariant(n)) => out.push(error(
                    2107,
                    format!("Invariant {n} is violated by the initial state{state}"),
                )),
                Some(InitReported::Property(n)) => out.push(error(
                    2108,
                    format!("Property {n} is violated by the initial state{state}"),
                )),
                None => {}
            }
            return;
        }
        Verdict::Error(e) => {
            // TLC's EC.TLC_MODULE_OVERFLOW: on its own while it computes a successor, else
            // framed inside the error it raises there, the invariant's on a state the search
            // reached and its general error computing the initial states
            // TLC's integer arithmetic errors: on their own while it computes a successor,
            // else framed inside the error it raises there, the invariant's on a state the
            // search reached and its general error computing the initial states
            let nested = |int: &IntError| Msg::new(int.code(), Class::Info, int.message());
            let within = |code: u16, text: String, inner: Msg| Msg {
                nested: vec![inner],
                ..error(code, text)
            };
            let mut msg = match e {
                // TLC tells a false ASSUME (2104) from one it could not evaluate (2105)
                EvalError::Assumption(m) => {
                    let code = if m.ends_with(" is false") { 2104 } else { 2105 };
                    error(code, report::assumption_message(m))
                }
                // TLC reports the pruned successor's error as it does a kept one's, then fails
                // to fingerprint that successor as it prints the trace
                EvalError::Invariant { name: n, .. }
                | EvalError::ContinuedInvariant { name: n, .. }
                | EvalError::PrunedInvariant { name: n, .. } => {
                    error(2111, format!("Evaluating invariant {n} failed."))
                }
                // TLC's EC.TLC_INVARIANT_VIOLATED_LEVEL and EC.TLC_LIVE_FORMULA_TAUTOLOGY
                EvalError::InvariantLevel(n) => error(
                    2146,
                    format!(
                        "The invariant {n} is not a state predicate (one with no primes or temporal operators)."
                    ),
                ),
                EvalError::Tautology => error(
                    2253,
                    "Temporal formula is a tautology (its negation is unsatisfiable).".to_string(),
                ),
                // TLC's own errors building the tableau, by their codes
                EvalError::Temporal {
                    failure: f @ TemporalFailure::NotBoolean(_),
                    ..
                } => error(2215, f.message()),
                EvalError::Temporal {
                    failure: f @ TemporalFailure::ActionForm,
                    ..
                } => error(2214, f.message()),
                EvalError::Temporal {
                    failure: f @ TemporalFailure::StackOverflow,
                    ..
                } => error(1005, f.message()),
                EvalError::Temporal {
                    failure: f @ TemporalFailure::CannotHandleFormula(_),
                    ..
                } => error(2213, f.message()),
                // an EvalException escapes the tableau as an unexpected exception, whose
                // message is TLC's for the division, framed on its last line
                EvalError::Temporal {
                    failure: f @ TemporalFailure::DivisionByZero,
                    ..
                } => Msg {
                    joined: true,
                    ..within(
                        CODE_GENERAL,
                        format!("{EVAL_EXCEPTION}: "),
                        Msg::new(2179, Class::Info, f.message()),
                    )
                },
                EvalError::Temporal {
                    failure: TemporalFailure::Eval(m),
                    ..
                } => error(CODE_GENERAL, format!("{EVAL_EXCEPTION}: {m}")),
                EvalError::Spec(m) => error(1005, m.clone()),
                EvalError::Int {
                    at: OverflowAt::Next { .. },
                    error: int,
                } => error(int.code(), int.message()),
                EvalError::Int {
                    at:
                        OverflowAt::Invariant {
                            name,
                            initial: false,
                            ..
                        },
                    error: int,
                } => within(
                    2111,
                    format!("Evaluating invariant {name} failed."),
                    nested(int),
                ),
                EvalError::Int { error: int, .. } => {
                    within(CODE_GENERAL, String::new(), nested(int))
                }
                // TLC's EC.TLC_NUMBER_TOO_BIG for a spec's numeral; a cfg's fails as Java
                // parses it, as TLC's general error
                EvalError::NumberTooBig {
                    numeral,
                    in_cfg: false,
                } => error(
                    CODE_NUMBER_TOO_BIG,
                    format!("TLC can't handle a number this big.\n{numeral}"),
                ),
                EvalError::NumberTooBig { numeral, .. } => error(
                    CODE_GENERAL,
                    format!(
                        "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.NumberFormatException\n: For input string: \"{numeral}\""
                    ),
                ),
                // TLC's DFIDWorker and Simulator report Next/constraint assertions and
                // constraint errors as an unexpected exception (exit 255, EC.GENERAL) rather
                // than BFS's exit 14
                EvalError::Next {
                    raised: Raised::Assert,
                    ..
                }
                | EvalError::Next {
                    stage:
                        crate::outcome::CheckStage::Constraint
                        | crate::outcome::CheckStage::ActionConstraint,
                    ..
                } if unexpected_next => {
                    let text = report::describe(v);
                    let detail = text.strip_prefix("Error: ").unwrap_or(&text);
                    error(
                        CODE_GENERAL,
                        format!(
                            "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nThe error occurred when TLC was computing the set of next states.\n{detail}"
                        ),
                    )
                }
                // TLC's "The first argument of Assert evaluated to FALSE", whose second
                // argument the model does not keep
                EvalError::Next {
                    raised: Raised::Assert,
                    ..
                } => {
                    let text = report::describe(v);
                    error(
                        2132,
                        text.strip_prefix("Error: ").unwrap_or(&text).to_string(),
                    )
                }
                // TLC frames the Assert's own message inside its error for the property, whose
                // second argument the model does not keep
                EvalError::ActionProperty {
                    property,
                    raised: Raised::Assert,
                    ..
                } => within(
                    2113,
                    format!("Evaluating action property {property} failed."),
                    Msg::new(
                        2132,
                        Class::Info,
                        "The first argument of Assert evaluated to FALSE.",
                    ),
                ),
                EvalError::ActionProperty {
                    property,
                    raised: Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                    ..
                } => error(
                    2113,
                    format!("Evaluating action property {property} failed."),
                ),
                // TLC reports an initial state that leaves a variable unassigned with
                // EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL (2102) and the partial state
                EvalError::InitIncomplete(m) => {
                    let partial = trace_text
                        .and_then(|t| t.split_once("While working on the initial state:\n"))
                        .map(|(_, vars)| vars.trim_end());
                    let body = match partial {
                        Some(vars) => {
                            format!("{m}\nWhile working on the initial state:\n{vars}\n")
                        }
                        None => m.clone(),
                    };
                    error(2102, body)
                }
                // TLC's Assert message for a false Assert in a liveness atom, whose second
                // argument the model does not keep
                EvalError::LivenessAtom {
                    raised: Some(Raised::Assert),
                    ..
                } => error(
                    2132,
                    "The first argument of Assert evaluated to FALSE.".into(),
                ),
                // TLC's EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT
                EvalError::Incomplete { .. } => {
                    let text = report::describe(v);
                    error(
                        CODE_INCOMPLETE,
                        text.strip_prefix("Error: ").unwrap_or(&text).to_string(),
                    )
                }
                EvalError::NoNextAction => error(
                    2115,
                    "No next state actions defined to generate successor states from.".into(),
                ),
                // TLC raises these while it computes a state as a general error
                EvalError::LivenessAtom { .. }
                | EvalError::Composed { .. }
                | EvalError::Next { .. }
                | EvalError::Init(_)
                | EvalError::InitUnexpected(_)
                | EvalError::InitPossible { .. }
                | EvalError::InitInvariant(_)
                | EvalError::SimInitInvariant(_)
                | EvalError::InitAtom(_)
                | EvalError::InitView
                | EvalError::InitTemporal { .. } => {
                    let text = report::describe(v);
                    let text = text.strip_prefix("Error: ").unwrap_or(&text).to_string();
                    error(CODE_GENERAL, text)
                }
            };
            if let Some(h) = report::eval_hint(e) {
                msg.text.push_str(&format!("\nhint: {h}"));
            }
            out.push(msg);
            // TLC prints no behavior trace for an incomplete initial state, whose partial
            // state is in its message, or when evaluating an invariant or property fails on
            // an initial state
            if !steps.is_empty()
                && !matches!(
                    e,
                    EvalError::InitIncomplete(_)
                        | EvalError::InitUnexpected(_)
                        | EvalError::InitInvariant(_)
                )
            {
                if error_state_only {
                    emit_error_state(out, &steps);
                    return;
                }
                emit_behavior(out);
            }
        }
        // warpspec's own limit, which TLC has no message or code for: its general error,
        // with the behavior that led to it
        Verdict::EncodingLimit(_) => {
            let mut text = format!("{}\n{}", report::describe(v), report::LIMIT_NOTE);
            if let Some(c) = cause.filter(|c| **c != crate::widen::Cause::Unknown) {
                text.push_str(&format!(
                    "\nThe successor stopped the run because {}.",
                    c.describe()
                ));
            }
            if let Some(h) = report::limit_hint(cause, notes) {
                text.push_str(&format!("\nhint: {h}"));
            }
            out.push(error(CODE_GENERAL, text));
            if !steps.is_empty() {
                emit_behavior(out);
            }
        }
        other => out.push(error(CODE_GENERAL, report::describe(other))),
    }
    // the initial state of an invariant violated there or an incomplete initial state is in
    // its message, and an initial invariant evaluation error prints no behavior trace in TLC
    if (matches!(v, Verdict::Violated { .. }) && steps.len() == 1)
        || matches!(
            v,
            Verdict::Error(
                EvalError::InitIncomplete(_)
                    | EvalError::InitUnexpected(_)
                    | EvalError::InitInvariant(_)
            )
        )
    {
        return;
    }
    // TLC chose its message over the whole trace, then stops printing it at the state whose
    // VIEW fails to evaluate, with that error
    if let Some(e) = view_error {
        steps.truncate(e.state.get());
    }
    // TLC fails rebuilding the last step, so it prints the states before it
    if rebuild.is_some() {
        steps.truncate(steps.len().saturating_sub(1));
    }
    let located = |label: String| {
        let Some((info, init)) = &locations else {
            return label;
        };
        let name = match label.as_str() {
            "<Initial predicate>" => init.as_deref(),
            _ => label.strip_prefix('<').and_then(|s| s.strip_suffix('>')),
        };
        if let Some(name) = name
            && let Some((_, loc)) = info.definition(name)
        {
            format!("<{name} {} of module {}>", loc.range, loc.module)
        } else {
            label
        }
    };
    for step in steps {
        if matches!(step, Step::State { .. }) {
            printed_before_row(out);
        }
        out.push(match step {
            // TLC's depth-first search prints a deadlocked behavior's states without actions
            Step::State {
                n, vars, newline, ..
            } if dfid && matches!(v, Verdict::Deadlock) => Msg::new(
                2216,
                Class::State,
                format!("{n}:\n{vars}{}", if newline { "\n" } else { "" }),
            ),
            Step::State {
                n,
                label,
                vars,
                newline,
            } => {
                let label = if label.starts_with('<')
                    && label.ends_with('>')
                    && label != "<Initial predicate>"
                {
                    step_call(trace, n)
                        .map(|call| format!("<{call}>"))
                        .unwrap_or(label)
                } else {
                    label
                };
                Msg::new(
                    2217,
                    Class::State,
                    format!(
                        "{n}: {}\n{vars}{}",
                        located(label),
                        if newline { "\n" } else { "" }
                    ),
                )
            }
            Step::Stuttering { n } => Msg::new(2218, Class::State, format!("{n}: Stuttering")),
            Step::BackTo { n, label } => {
                let label = located(label);
                Msg {
                    plain: Some(format!("Back to state {n}: {label}\n")),
                    ..Msg::new(2122, Class::State, format!("{n}: Back to state: {label}\n"))
                }
            }
        });
    }
    let thrown = view_error
        .map(|e| ("tlc2.tool.EvalException", e.message.as_str()))
        .or(rebuild.map(|r| (r.exception, r.message.as_str())));
    // what the printer's failed step printed, before its error
    if let Some(f) = finalized {
        out.0
            .extend(f.interrupted.iter().cloned().map(Line::Output));
    }
    if let Some((exception, message)) = thrown {
        out.push(Msg::new(
            CODE_GENERAL,
            Class::Error,
            format!(
                "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a {exception}\n: {message}"
            ),
        ));
    }
}

/// The parameterized action call (`A(1)`) recorded on step `state` of the JSON trace, if any
fn step_call(trace: Option<&serde_json::Value>, state: u64) -> Option<&str> {
    trace?
        .as_array()?
        .iter()
        .find(|s| s.get("state").and_then(|v| v.as_u64()) == Some(state))?
        .get("call")?
        .as_str()
}

/// One step of a TLC-format trace
#[derive(Clone, Debug, PartialEq, Eq)]
enum Step {
    /// `State n: <label>` and its variables, one per line, and whether a blank line ends
    /// them, as it does unless `-view` or an ALIAS's `_format` prints the state without the
    /// newline a state's text ends in
    State {
        n: u64,
        label: String,
        vars: String,
        newline: bool,
    },
    /// A lasso closing by stuttering after its last state
    Stuttering { n: u64 },
    /// A lasso closing back to its state n
    BackTo { n: u64, label: String },
}

/// The steps of a TLC-format trace such as the runner prints, skipping its `Error:` lines
fn steps(text: &str, bare_end: bool) -> Vec<Step> {
    let mut out = Vec::new();
    let mut lines = text.lines().peekable();
    let header = |l: &str| {
        l.starts_with("Back to state ")
            || l.strip_prefix("State ")
                .and_then(|rest| rest.split_once(": "))
                .is_some_and(|(n, _)| n.parse::<u64>().is_ok())
    };
    while let Some(line) = lines.next() {
        if let Some(rest) = line.strip_prefix("Back to state ")
            && let Some((n, label)) = rest.split_once(": ")
            && let Ok(n) = n.parse()
        {
            out.push(Step::BackTo {
                n,
                label: label.to_string(),
            });
            continue;
        }
        let Some((n, label)) = line
            .strip_prefix("State ")
            .and_then(|rest| rest.split_once(": "))
        else {
            continue;
        };
        let Ok(n) = n.parse() else { continue };
        if label == "Stuttering" {
            out.push(Step::Stuttering { n });
            continue;
        }
        let mut vars = Vec::new();
        while let Some(l) = lines.next_if(|l| !l.trim().is_empty() && !header(l)) {
            vars.push(l);
        }
        out.push(Step::State {
            n,
            label: label.to_string(),
            vars: vars.join("\n"),
            newline: lines.peek().is_none_or(|l| l.trim().is_empty()),
        });
    }
    // the text ends after the last state's lines, whose newline the trace says
    if bare_end
        && let Some(Step::State { newline, .. }) = out
            .iter_mut()
            .rev()
            .find(|s| matches!(s, Step::State { .. }))
    {
        *newline = false;
    }
    out
}

/// A duration as TLC prints it: `205ms`, `07s`, `01min 02s` or `01h 02min 03s`
fn duration(millis: u128) -> String {
    if millis < 1000 {
        return format!("{millis}ms");
    }
    let s = millis / 1000;
    let (h, m, s) = (s / 3600, s / 60 % 60, s % 60);
    match (h, m) {
        (0, 0) => format!("{s:02}s"),
        (0, _) => format!("{m:02}min {s:02}s"),
        _ => format!("{h:02}h {m:02}min {s:02}s"),
    }
}

/// `t` in local time as TLC prints it, `2026-12-03 09:01:23` with `sep` ' '; with '-', a name
/// for a directory, `26-12-03-09-01-23`, as TLC names a run's states directory
fn timestamp(t: SystemTime, sep: char) -> String {
    let (y, mo, d, h, mi, s) = civil(t);
    if sep == ' ' {
        format!("{y:04}-{mo:02}-{d:02} {h:02}:{mi:02}:{s:02}")
    } else {
        format!(
            "{:02}{sep}{mo:02}{sep}{d:02}{sep}{h:02}{sep}{mi:02}{sep}{s:02}",
            y % 100
        )
    }
}

/// The local date and time of `t`
#[cfg(unix)]
fn civil(t: SystemTime) -> (i64, u32, u32, u32, u32, u32) {
    let secs = t
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs()) as libc::time_t;
    // SAFETY: localtime_r writes only into `tm`, which outlives the call
    let mut tm: libc::tm = unsafe { std::mem::zeroed() };
    if unsafe { libc::localtime_r(&secs, &mut tm) }.is_null() {
        return utc(t);
    }
    (
        i64::from(tm.tm_year) + 1900,
        (tm.tm_mon + 1) as u32,
        tm.tm_mday as u32,
        tm.tm_hour as u32,
        tm.tm_min as u32,
        tm.tm_sec as u32,
    )
}

/// The date and time of `t` in UTC, where no local time zone is at hand
#[cfg(not(unix))]
fn civil(t: SystemTime) -> (i64, u32, u32, u32, u32, u32) {
    utc(t)
}

/// The UTC date and time of `t` (Howard Hinnant's `civil_from_days`)
fn utc(t: SystemTime) -> (i64, u32, u32, u32, u32, u32) {
    let secs = t
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs()) as i64;
    let (days, rem) = (secs.div_euclid(86_400), secs.rem_euclid(86_400));
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    let y = yoe + era * 400 + i64::from(m <= 2);
    let (h, mi, s) = (rem / 3600, rem / 60 % 60, rem % 60);
    (y, m, d, h as u32, mi as u32, s as u32)
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;
    use std::time::Duration;

    use super::*;
    use crate::trace_dump::TraceDump;

    fn args(argv: &[&str]) -> Vec<OsString> {
        argv.iter().map(OsString::from).collect()
    }

    fn parsed(argv: &[&str]) -> Result<Invocation, ArgError> {
        parse(&args(argv))
    }

    #[test]
    fn takes_tlcs_options() {
        let inv = parsed(&[
            "-config",
            "M.cfg",
            "-deadlock",
            "-workers",
            "4",
            "-continue",
            "-tool",
            "-nowarning",
            "-cleanup",
            "-fpmem",
            "0.5",
            "Spec",
        ])
        .expect("TLC's options parse");
        assert_eq!(inv.spec, PathBuf::from("Spec.tla"));
        assert_eq!(inv.config, Some(PathBuf::from("M.cfg")));
        assert!(inv.no_deadlock && inv.continue_search && inv.tool && inv.no_warning);
        assert_eq!(
            inv.workers,
            Some(Threads::Fixed(NonZeroUsize::new(4).unwrap()))
        );
        let ignored: Vec<&str> = inv.ignored.iter().map(|(f, _)| f.as_str()).collect();
        assert_eq!(ignored, ["-cleanup", "-fpmem"]);
        assert!(!inv.coverage && inv.dump.is_none());
        assert!(parsed(&["-coverage", "1", "S"]).is_ok_and(|inv| inv.coverage));

        // warpspec's generator limits, where 0 sets none, reach the check's generator flags
        assert_eq!((inv.max_code_mb, inv.max_temps), (None, None));
        let limits = parsed(&["--max-code-mb", "32", "--max-temps", "0", "S"])
            .expect("the generator limits parse");
        let flags = limits
            .check_options(CpuBackendChoice::Auto, SystemTime::UNIX_EPOCH)
            .generator;
        assert_eq!((flags.max_code_mb, flags.max_temps), (Some(32), Some(0)));
        assert!(matches!(
            parsed(&["--max-code-mb", "-1", "S"]),
            Err(ArgError::BadValue { .. })
        ));

        // TLC adds the dump's extension when the file lacks it, and reads a format only from
        // an argument starting with `dot`
        let dump = |argv: &[&str]| parsed(argv).expect("a dump parses").dump.expect("a dump");
        let plain = dump(&["-dump", "states", "S"]);
        assert_eq!(
            (plain.path.file_name(), plain.format),
            (Some("states.dump".as_ref()), DumpFormat::States)
        );
        assert_eq!(
            dump(&["-dump", "s.dump", "S"]).path.file_name(),
            Some("s.dump".as_ref())
        );
        let dot = dump(&["-dump", "dot,colorize,actionlabels", "g", "S"]);
        assert_eq!(
            (dot.path.file_name(), dot.format),
            (
                Some("g.dot".as_ref()),
                DumpFormat::Dot {
                    labels: true,
                    colorize: true
                }
            )
        );
        assert!(dot.path.is_absolute());
        let bare = dump(&["-dump", "dot", "g.dot", "S"]);
        assert_eq!(
            (bare.path.file_name(), bare.format),
            (
                Some("g.dot".as_ref()),
                DumpFormat::Dot {
                    labels: false,
                    colorize: false
                }
            )
        );
        // TLC reads the dot options in any case, and a last `-dump dot...` as a file name
        let mixed = dump(&["-dump", "dot,Colorize,ActionLabels", "g", "S"]);
        assert_eq!(
            mixed.format,
            DumpFormat::Dot {
                labels: true,
                colorize: true
            }
        );
        let last = dump(&["S", "-dump", "dotfile"]);
        assert_eq!(
            (last.path.file_name(), last.format),
            (Some("dotfile.dump".as_ref()), DumpFormat::States)
        );
        // TLC writes a counterexample file where -continue stops at a deadlock, which
        // warpspec does not, so it refuses the pair as `check` does
        let cont = parsed(&["-continue", "-dumpTrace", "json", "t.json", "S"]);
        assert!(
            matches!(
                cont,
                Err(ArgError::Conflict {
                    flag: "-dumpTrace",
                    with: "-continue"
                })
            ),
            "{cont:?}"
        );
        // TLC writes none under -dfid, so the flag is ignored there
        let dfid = parsed(&["-dfid", "3", "-dumpTrace", "json", "t.json", "S"])
            .expect("-dfid with -dumpTrace parses");
        assert!(dfid.trace_output.no_dumps());
        assert_eq!(dfid.ignored[0].0, "-dumpTrace");
        let traces = parsed(&[
            "-difftrace",
            "-dumptrace",
            "JSON",
            "t.json",
            "-dumpTrace",
            "tla",
            "t.tla",
            "S",
        ])
        .expect("trace dumps parse")
        .trace_output;
        assert!(traces.diff);
        assert_eq!(
            traces.dumps(),
            [
                TraceDump {
                    format: TraceFormat::Json,
                    path: "t.json".into(),
                    module: ModuleName::AsTlc,
                    after_postconditions: 0,
                },
                TraceDump {
                    format: TraceFormat::Tla,
                    path: "t.tla".into(),
                    module: ModuleName::AsTlc,
                    after_postconditions: 0,
                }
            ]
        );

        let sim = parsed(&["-simulate", "num=7", "-depth", "9", "-seed", "-3", "S.tla"])
            .expect("a simulation parses")
            .simulate
            .expect("a simulation");
        assert_eq!(
            (sim.traces, sim.depth, sim.seed, sim.num),
            (7, 9, runner::SimSeed::Tlc(-3), Some(7))
        );
        // each of TLC's workers walks num behaviors
        let sim = parsed(&["-workers", "3", "-simulate", "num=2", "S"]).expect("parses");
        assert_eq!(sim.simulate.map(|s| (s.traces, s.num)), Some((6, Some(2))));
        // and at least one, as a worker checks its count after each, while
        // TLCGet("config").traces still reports num times the workers
        let zero = parsed(&["-workers", "2", "-simulate", "num=0", "S"]).expect("parses");
        assert_eq!(zero.simulate.map(|s| (s.traces, s.num)), Some((2, Some(0))));
        let negative = parsed(&["-workers", "2", "-simulate", "num=-3", "S"]).expect("parses");
        assert_eq!(
            negative.simulate.map(|s| (s.traces, s.num)),
            Some((2, Some(-3)))
        );
        let bad = parsed(&["-workers", "4", "-simulate", "num=9223372036854775807", "S"])
            .expect_err("more behaviors than warpspec counts");
        assert!(
            matches!(&bad, ArgError::BadValue { flag, .. } if flag == "-simulate num"),
            "{bad:?}"
        );
        // -simulate without sub-options leaves the next argument alone
        let bare = parsed(&["-simulate", "S"]).expect("a bare -simulate parses");
        assert_eq!(bare.spec, PathBuf::from("S.tla"));
        // without num TLC walks until stopped and reports Long.MAX_VALUE
        assert_eq!(
            bare.simulate.map(|s| (s.traces, s.num)),
            Some((runner::Simulate::UNBOUNDED_TRACES, Some(i64::MAX)))
        );
        // -simulate file=PREFIX,num=N and -depth -1 and -seed/-aril N
        let with_file = parsed(&[
            "-simulate",
            "file=sim_out,num=3",
            "-depth",
            "-1",
            "-seed",
            "9",
            "-aril",
            "42",
            "S",
        ])
        .expect("simulate with file, depth -1, seed, aril parses");
        assert!(with_file.ignored.is_empty(), "{:?}", with_file.ignored);
        let sim = with_file.simulate.expect("simulation");
        assert_eq!(sim.traces, 3);
        assert_eq!(sim.depth, runner::Simulate::UNBOUNDED_DEPTH);
        assert!(sim.unbounded_depth);
        assert_eq!(sim.aril, 42);
        assert!(
            sim.file.as_ref().is_some_and(|p| p.ends_with("sim_out")),
            "{:?}",
            sim.file
        );
        assert_ne!(sim.rng_seed(), sim.seed.bits());
        // TLC ignores -aril without -seed and treats negative aril as 0
        let aril_no_seed = parsed(&["-simulate", "num=1", "-aril", "7", "S"]).expect("parses");
        assert_eq!(aril_no_seed.simulate.expect("sim").aril, 0);
        let neg_aril =
            parsed(&["-simulate", "num=1", "-seed", "9", "-aril", "-5", "S"]).expect("parses");
        assert_eq!(neg_aril.simulate.expect("sim").aril, 0);

        let inv = parsed(&["-depth", "5", "-seed", "-1", "-dfid", "6", "S"]).expect("parses");
        assert_eq!(inv.dfid, NonZeroU32::new(6));
        assert_eq!(inv.seed, Some(-1i64 as u64));
        let ignored: Vec<&str> = inv.ignored.iter().map(|(f, _)| f.as_str()).collect();
        assert_eq!(ignored, ["-depth"]);

        let cp = parsed(&["-checkpoint", "0", "S"]).expect("parses");
        assert_eq!(cp.checkpoint_minutes, None);
        let cp = parsed(&["-checkpoint", "5", "-metadir", "m", "S"]).expect("parses");
        let opts = cp.check_options(CpuBackendChoice::Auto, SystemTime::UNIX_EPOCH);
        let c = opts.checkpoint.expect("a checkpoint");
        assert_eq!(
            (c.dir, c.interval, c.recover),
            (Some(PathBuf::from("m")), Some(300), None)
        );
        let rec = parsed(&["-recover", "d", "S"]).expect("parses");
        let c = rec
            .check_options(CpuBackendChoice::Auto, SystemTime::UNIX_EPOCH)
            .checkpoint
            .expect("a recovery");
        assert_eq!((c.dir, c.recover), (None, Some(PathBuf::from("d"))));
    }

    #[test]
    fn refuses_what_it_cannot_run_by_name() {
        let cases: &[(&[&str], ArgError)] = &[
            (&["-bogus", "S"], ArgError::Unknown("-bogus".into())),
            (
                &["-dumpTrace", "tlcplain", "t", "S"],
                ArgError::Unsupported {
                    flag: "-dumpTrace tlcplain".into(),
                    why: "warpspec writes the trace as json or tla",
                },
            ),
            (
                &["-dump", "dot,constrained", "g", "S"],
                ArgError::Unsupported {
                    flag: "-dump dot,constrained".into(),
                    why: "warpspec does not write the states the CONSTRAINT prunes",
                },
            ),
            (
                &["-coverage", "1", "-simulate", "S"],
                ArgError::Conflict {
                    flag: "-coverage",
                    with: "-simulate",
                },
            ),
            (
                &["-dump", "d", "-continue", "S"],
                ArgError::Conflict {
                    flag: "-dump",
                    with: "-continue",
                },
            ),
            (
                &["-simulate", "unknown=t,num=3", "S"],
                ArgError::Unsupported {
                    flag: "-simulate unknown=t".into(),
                    why: "warpspec's -simulate takes only num=N and file=PREFIX",
                },
            ),
            (&["-workers"], ArgError::MissingValue("-workers".into())),
            (&[], ArgError::NoSpec),
            (&["A", "B"], ArgError::TwoSpecs("A".into(), "B".into())),
            (
                &["-simulate", "-continue", "S"],
                ArgError::Conflict {
                    flag: "-simulate",
                    with: "-continue",
                },
            ),
            (
                &["-checkpoint", "1", "-dfid", "3", "S"],
                ArgError::Conflict {
                    flag: "-checkpoint",
                    with: "-dfid",
                },
            ),
            (&["-help"], ArgError::Help),
        ];
        for (argv, want) in cases {
            assert_eq!(parsed(argv).as_ref().err(), Some(want), "{argv:?}");
        }
        // TLC's own words for a count it does not take
        let bad = parsed(&["-workers", "zero", "S"]).expect_err("a bad count");
        assert_eq!(
            bad,
            ArgError::Tlc("Error: worker number or 'auto' required. But encountered zero".into())
        );
        let bad = parsed(&["-workers", "-1", "S"]).expect_err("no worker");
        assert_eq!(
            bad,
            ArgError::Tlc("Error: at least one worker required.".into())
        );
        let workers = parsed(&["-workers", "+2147483647", "S"]).expect("TLC's largest count");
        assert_eq!(
            workers.workers,
            Some(Threads::Fixed(NonZeroUsize::new(2147483647).unwrap()))
        );
        assert_eq!(
            ArgError::Unknown("-bogus".into()).to_string(),
            "unrecognized option: -bogus"
        );
    }

    #[test]
    fn bounds_the_numbers_of_ignored_options_as_tlc() {
        // the edges of what TLC 2026.12.01 accepts for each option
        let accepted = [
            ("-fpbits", "0"),
            ("-fpbits", "30"),
            ("-aril", "-1"),
            ("-aril", "2147483648"),
            ("-fpmem", "0"),
            ("-fpmem", "1.5"),
        ];
        for (flag, v) in accepted {
            let inv = parsed(&[flag, v, "S"]).unwrap_or_else(|e| panic!("{flag} {v}: {e}"));
            assert_eq!(inv.ignored[0].0, flag);
        }
        // -maxSetSize bounds the sets TLC builds and caps the trace's rebuild
        for v in ["1", "2147483647"] {
            let inv = parsed(&["-maxSetSize", v, "S"]).unwrap_or_else(|e| panic!("{v}: {e}"));
            assert_eq!(inv.max_set_size.map(|n| n.to_string()).as_deref(), Some(v));
            assert!(inv.ignored.is_empty(), "{:?}", inv.ignored);
        }
        // -fp is parsed, for the config record's fingerprint, which TLC picks at random
        // without it
        for v in ["0", "130"] {
            let inv = parsed(&["-fp", v, "S"]).unwrap_or_else(|e| panic!("-fp {v}: {e}"));
            assert_eq!(inv.fp.map(|f| f.get().to_string()).as_deref(), Some(v));
        }
        assert_eq!(parsed(&["S"]).expect("no -fp").fp, None);
        for v in ["0", "2147483647"] {
            assert!(
                parsed(&["-coverage", v, "S"]).is_ok_and(|inv| inv.coverage),
                "{v}"
            );
        }
        let refused = [
            ("-fpbits", "-1"),
            ("-fpbits", "31"),
            ("-coverage", "-1"),
            ("-coverage", "2147483648"),
            ("-fp", "131"),
            ("-fp", "-1"),
            ("-maxSetSize", "0"),
            ("-maxSetSize", "2147483648"),
            ("-aril", "9223372036854775808"),
            ("-fpmem", "NaN"),
            ("-fpmem", "inf"),
            ("-fpmem", "-0.5"),
        ];
        for (flag, v) in refused {
            let bad = parsed(&[flag, v, "S"]).expect_err(&format!("{flag} {v}"));
            assert!(
                matches!(&bad, ArgError::BadValue { flag: f, value, .. } if f == flag && value == v),
                "{bad:?}"
            );
        }
    }

    #[test]
    fn frames_messages_as_tlc_tool_does() {
        let msgs: [Line; 4] = [
            Line::Output("<<1, \"a\">>  TRUE".into()),
            Msg::new(2110, Class::Error, "Invariant Inv is violated.").into(),
            Msg::new(2217, Class::State, "1: <Initial predicate>\nx = 0\n").into(),
            Msg {
                plain: Some("Back to state 1: <Next>\n".into()),
                ..Msg::new(2122, Class::State, "1: Back to state: <Next>\n")
            }
            .into(),
        ];
        // Print's lines stay unframed under -tool, as TLC prints them
        assert_eq!(
            render(&msgs, true),
            concat!(
                "<<1, \"a\">>  TRUE\n",
                "@!@!@STARTMSG 2110:1 @!@!@\nInvariant Inv is violated.\n@!@!@ENDMSG 2110 @!@!@\n",
                "@!@!@STARTMSG 2217:4 @!@!@\n1: <Initial predicate>\nx = 0\n\n@!@!@ENDMSG 2217 @!@!@\n",
                "@!@!@STARTMSG 2122:4 @!@!@\n1: Back to state: <Next>\n\n@!@!@ENDMSG 2122 @!@!@\n",
            )
        );
        assert_eq!(
            render(&msgs, false),
            "<<1, \"a\">>  TRUE\nError: Invariant Inv is violated.\nState 1: <Initial predicate>\nx = 0\n\nBack to state 1: <Next>\n\n"
        );
    }

    #[test]
    fn reads_the_runners_trace() {
        let text = "Error: Temporal property P was violated.\n\nError: The following behavior constitutes a counter-example:\n\nState 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 1\n\nState 2: <Next>\n/\\ x = 1\n/\\ y = 1\n\nBack to state 1: <Reset>\n";
        assert_eq!(
            steps(text, false),
            [
                Step::State {
                    n: 1,
                    label: "<Initial predicate>".into(),
                    vars: "/\\ x = 0\n/\\ y = 1".into(),
                    newline: true,
                },
                Step::State {
                    n: 2,
                    label: "<Next>".into(),
                    vars: "/\\ x = 1\n/\\ y = 1".into(),
                    newline: true,
                },
                Step::BackTo {
                    n: 1,
                    label: "<Reset>".into()
                },
            ]
        );
        assert_eq!(
            steps(
                "State 1: <Initial predicate>\nx = 0\n\nState 2: Stuttering\n",
                false
            ),
            [
                Step::State {
                    n: 1,
                    label: "<Initial predicate>".into(),
                    vars: "x = 0".into(),
                    newline: true,
                },
                Step::Stuttering { n: 2 },
            ]
        );
        // -view prints a value that is no tuple of the variables with no blank line after it
        assert_eq!(
            steps(
                "State 1: <Initial predicate>\n[a |-> 0]\nState 2: <Next>\n[a |-> 1]",
                true
            ),
            [
                Step::State {
                    n: 1,
                    label: "<Initial predicate>".into(),
                    vars: "[a |-> 0]".into(),
                    newline: false,
                },
                Step::State {
                    n: 2,
                    label: "<Next>".into(),
                    vars: "[a |-> 1]".into(),
                    newline: false,
                },
            ]
        );
    }

    #[test]
    fn prints_times_as_tlc() {
        assert_eq!(duration(205), "205ms");
        assert_eq!(duration(7_400), "07s");
        assert_eq!(duration(62_000), "01min 02s");
        assert_eq!(duration(3_723_000), "01h 02min 03s");
        // 2026-12-03 15:01:23 UTC
        let t = SystemTime::UNIX_EPOCH + Duration::from_secs(1_796_310_083);
        assert_eq!(utc(t), (2026, 12, 3, 15, 1, 23));
        assert_eq!(utc(SystemTime::UNIX_EPOCH), (1970, 1, 1, 0, 0, 0));
    }

    #[test]
    fn init_done_includes_generated_count_when_init_prunes_or_dedups() {
        let t = SystemTime::UNIX_EPOCH;
        let ts = timestamp(t, ' ');
        let same_one = init_done(
            InitTotals {
                distinct: 1,
                generated: 1,
            },
            t,
        );
        assert_eq!(same_one.code, 2190);
        assert_eq!(
            same_one.text,
            format!("Finished computing initial states: 1 distinct state generated at {ts}.")
        );
        let same_two = init_done(
            InitTotals {
                distinct: 2,
                generated: 2,
            },
            t,
        );
        assert_eq!(same_two.code, 2190);
        assert_eq!(
            same_two.text,
            format!("Finished computing initial states: 2 distinct states generated at {ts}.")
        );
        let diff_many = init_done(
            InitTotals {
                distinct: 2,
                generated: 3,
            },
            t,
        );
        assert_eq!(diff_many.code, 2191);
        assert_eq!(
            diff_many.text,
            format!(
                "Finished computing initial states: 3 states generated, with 2 of them distinct at {ts}."
            )
        );
        let diff_one = init_done(
            InitTotals {
                distinct: 0,
                generated: 1,
            },
            t,
        );
        assert_eq!(diff_one.code, 2191);
        assert_eq!(
            diff_one.text,
            format!(
                "Finished computing initial states: 1 state generated, with 0 of them distinct at {ts}."
            )
        );
    }

    #[test]
    fn coverage_emits_code_2777_after_five_minutes() {
        let mut draft = Draft::new(None);
        draft.diagnostics.coverage = Some(outcome::Coverage {
            actions: vec![outcome::ActionCoverage {
                action: "Init".into(),
                distinct: 1,
                generated: 1,
            }],
            constraint_pruned: 0,
        });

        let short_clock = Clock {
            started: SystemTime::UNIX_EPOCH,
            finished: SystemTime::UNIX_EPOCH + Duration::from_micros(300_000_999),
        };
        let mut short_out = Lines(Vec::new());
        coverage(&mut short_out, &draft, &short_clock);
        let short_last = short_out.0.last().expect("closing message");
        assert!(
            matches!(short_last, Line::Msg(m) if m.code == 2202 && m.text == "End of statistics."),
            "{short_last:?}"
        );
        let short_framed = render(&short_out.0, true);
        assert!(
            short_framed
                .contains("@!@!@STARTMSG 2202:0 @!@!@\nEnd of statistics.\n@!@!@ENDMSG 2202 @!@!@"),
            "{short_framed}"
        );

        let long_clock = Clock {
            started: SystemTime::UNIX_EPOCH,
            finished: SystemTime::UNIX_EPOCH + Duration::from_millis(300_001),
        };
        let mut long_out = Lines(Vec::new());
        coverage(&mut long_out, &draft, &long_clock);
        let long_last = long_out.0.last().expect("closing message");
        assert!(
            matches!(
                long_last,
                Line::Msg(m)
                    if m.code == 2777
                        && m.text.contains("End of statistics (please note that for performance reasons")
            ),
            "{long_last:?}"
        );
        let long_framed = render(&long_out.0, true);
        assert!(
            long_framed.contains("@!@!@STARTMSG 2777:0 @!@!@\nEnd of statistics (please note that for performance reasons large models\nare best checked with coverage and cost statistics disabled).\n@!@!@ENDMSG 2777 @!@!@"),
            "{long_framed}"
        );
    }

    #[test]
    fn parses_generate_options_and_conflicts() {
        let bare = parsed(&["-generate", "S"]).expect("bare -generate parses");
        assert!(bare.generate);
        assert_eq!(bare.spec, PathBuf::from("S.tla"));
        assert_eq!(
            bare.simulate.map(|s| (s.traces, s.num)),
            Some((runner::Simulate::UNBOUNDED_TRACES, Some(i64::MAX)))
        );

        let full = parsed(&[
            "-workers",
            "2",
            "-generate",
            "num=4,file=gen_out,stats=off",
            "-depth",
            "-1",
            "-seed",
            "11",
            "-aril",
            "5",
            "S",
        ])
        .expect("-generate with num, file, stats=off, depth -1, seed, aril parses");
        assert!(full.generate);
        assert!(full.ignored.is_empty(), "{:?}", full.ignored);
        let sim = full.simulate.expect("generate populates simulate");
        assert_eq!(sim.traces, 8);
        assert_eq!(sim.num, Some(4));
        assert!(sim.unbounded_depth);
        assert_eq!(sim.aril, 5);
        assert!(sim.file.as_ref().is_some_and(|p| p.ends_with("gen_out")));

        assert_eq!(
            parsed(&["-generate", "num=1", "-simulate", "num=1", "S"]).unwrap_err(),
            ArgError::Conflict {
                flag: "-generate",
                with: "-simulate",
            }
        );
        assert_eq!(
            parsed(&["-generate", "num=1,stats=basic", "S"]).unwrap_err(),
            ArgError::Unsupported {
                flag: "-generate stats=basic".into(),
                why: "warpspec does not write simulation action-flow statistics",
            }
        );
        assert_eq!(
            parsed(&["-generate", "num=1,stats=full", "S"]).unwrap_err(),
            ArgError::Unsupported {
                flag: "-generate stats=full".into(),
                why: "warpspec does not write simulation action-flow statistics",
            }
        );
        assert!(matches!(
            parsed(&["-generate", "file=only_file", "S"]).unwrap_err(),
            ArgError::Tlc(m) if m.contains("specify a 'num' argument")
        ));
        assert_eq!(
            parsed(&["-generate", "-continue", "S"]).unwrap_err(),
            ArgError::Conflict {
                flag: "-generate",
                with: "-continue",
            }
        );
        assert_eq!(
            parsed(&["-coverage", "1", "-generate", "S"]).unwrap_err(),
            ArgError::Conflict {
                flag: "-coverage",
                with: "-generate",
            }
        );
    }
}
