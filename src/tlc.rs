//! Translate TLC's single-dash grammar before starting the search
use crate::{
    dispatch::tier0::RacePolicy,
    java::ModulePath,
    nvrtc,
    request::{
        self, Asked, Backend, Cuda, Depth, Effects, Features, Mode, Output, Request, Seed, Storage,
        Table, Walk,
        dumps::{Command, Dumps, StateDump},
    },
};
use std::{
    ffi::OsString,
    fmt,
    mem::discriminant,
    num::NonZeroU32,
    path::{Path, PathBuf},
    process::ExitCode,
    sync::Arc,
};
use warpspec_interp::{
    AfterAssigned, CommandCheck, CycleSearch, DumpFormat, JvmProperties, Options, OutputPath,
    Outputs, TraceDump, TraceFormat, ViewTraceOption, WalkKind,
};
#[path = "commands/tool.rs"]
pub(crate) mod tool;
const HELP: &str = "Usage: warpspec tlc [-option] SPEC[.tla]
  -config FILE  -workers N|auto  -deadlock  -fp N  -seed N  -maxSetSize N
  -tool  -userFile FILE  -nowarning  -lncheck final|seqfinal|off  -noGenerateSpecTE
  -noGenerateSpecTEBin  -noTE  -noTEBin
  -continue  (continue after invariant violations on the CPU)
  -dfid N  (depth-first safety check on one worker)
  -simulate|-generate [num=N,file=PREFIX,stats=off]
  -depth N  -aril N  (ignored outside simulation and generation)
  --cpu-backend auto|interp|jit
  --max-code-mb N  --max-temps N  (0 removes the limit)
  --sound-symmetry-liveness  (always on: check temporal properties on every state)
  -coverage MIN  -dump FILE  -dump dot[,actionlabels][,colorize] FILE
  -postCondition MOD!OP  (evaluated after the check; repeatable)
  -dumpTrace json|tla FILE  -difftrace
  -view  (print the states of a counterexample as the cfg's VIEW)
  -checkpoint MIN  (minutes between saves of a CPU safety search, 0 for none)
  -metadir DIR  (where -checkpoint saves; default states)  -recover DIR";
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
    /// `off`: a breadth-first search checks each state and step but looks for no cycles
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
/// Why a command line cannot run
#[derive(Debug, PartialEq)]
enum ArgError {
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

#[derive(Default)]
enum Search {
    #[default]
    Bfs,
    Continue,
    Dfid(NonZeroU32),
    Simulate(Option<String>),
    Generate(Option<String>),
}

impl Search {
    fn flag(&self) -> Option<&'static str> {
        match self {
            Self::Bfs => None,
            Self::Continue => Some("-continue"),
            Self::Dfid(_) => Some("-dfid"),
            Self::Simulate(_) => Some("-simulate"),
            Self::Generate(_) => Some("-generate"),
        }
    }
    fn select(&mut self, next: Self) -> Result<(), ArgError> {
        if let (Some(with), Some(flag)) = (self.flag(), next.flag())
            && flag != with
        {
            return Err(ArgError::Conflict {
                flag: with,
                with: flag,
            });
        }
        *self = next;
        Ok(())
    }
}

/// The options and spec of `warpspec tlc`, as `java tlc2.TLC` takes them
struct Invocation {
    request: Request,
    tool: bool,
    user: Option<tool::UserFiles>,
    warnings: Vec<(String, &'static str)>,
}
fn parse(
    args: &[OsString],
    path: &ModulePath,
    jvm: &JvmProperties,
) -> Result<Invocation, ArgError> {
    let mut args = args
        .iter()
        .map(|a| {
            a.to_str()
                .map(str::to_owned)
                .ok_or_else(|| ArgError::Tlc("expected UTF-8 arguments".into()))
        })
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .peekable();
    let mut spec: Option<String> = None;
    let mut config = None;
    let mut opts = Options {
        integers: warpspec_interp::IntegerPolicy::Tlc32,
        workers: 1,
        lib_first: std::env::current_dir().into_iter().collect(),
        libs: path.dirs().collect(),
        jvm: jvm.clone(),
        generate_spec_te: true,
        ..Default::default()
    };
    let mut features = Features::default();
    let mut dumps = Dumps::default();
    let mut view = false;
    let mut cpu = None;
    let (mut max_code_mb, mut max_temps) = (None, None);
    let mut warnings = vec![];
    let mut user: Option<tool::UserFiles> = None;
    let mut tool = false;
    let mut search = Search::default();
    let mut metadir = None;
    let (mut depth, mut seed, mut aril) = (None, None, None);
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
                config = Some(PathBuf::from(if v.ends_with(".cfg") {
                    v
                } else {
                    format!("{v}.cfg")
                }));
            }
            "-deadlock" => opts.no_deadlock = true,
            "-workers" => opts.workers = workers(&value("-workers")?)?,
            "-continue" => search.select(Search::Continue)?,
            "-dfid" => {
                let v = value("-dfid")?;
                search.select(Search::Dfid(
                    v.parse::<NonZeroU32>()
                        .ok()
                        .filter(|n| n.get() <= i32::MAX as u32)
                        .ok_or_else(|| {
                            bad("-dfid", &v, "expected a positive Java integer".into())
                        })?,
                ))?;
            }
            "-simulate" | "-generate" => {
                let options = args.next_if(|n| n.contains('=') && !n.starts_with('-'));
                search.select(if arg == "-simulate" {
                    Search::Simulate(options)
                } else {
                    Search::Generate(options)
                })?;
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
                opts.fp =
                    Some(v.parse().ok().filter(|n| *n <= 130).ok_or_else(|| {
                        bad("-fp", &v, "expected an integer from 0 to 130".into())
                    })?);
            }
            "-lncheck" => match LivenessCheck::parse(&value("-lncheck")?) {
                LivenessCheck::Final => opts.cycle_search = CycleSearch::Run,
                LivenessCheck::Off => opts.cycle_search = CycleSearch::Skip,
                LivenessCheck::Periodic => {
                    opts.cycle_search = CycleSearch::Run;
                    warnings.push((
                        "-lncheck".into(),
                        "warpspec checks liveness once the state graph is complete",
                    ));
                }
            },
            "-maxSetSize" => {
                let v = value("-maxSetSize")?;
                opts.max_set_size = u64::from(max_set_size(&v).map_err(ArgError::Tlc)?.get());
            }
            "-checkpoint" => {
                let v = value("-checkpoint")?;
                let minutes: u64 = v
                    .parse()
                    .map_err(|_| bad("-checkpoint", &v, "expected minutes".into()))?;
                features.checkpoint_interval = match minutes {
                    0 => None,
                    n => Some(
                        n.checked_mul(60)
                            .ok_or_else(|| bad("-checkpoint", &v, "interval too large".into()))?,
                    ),
                };
            }
            "-recover" => features.recover = Some(PathBuf::from(value("-recover")?)),
            "-userFile" => {
                let v = args.next().ok_or_else(|| {
                    ArgError::Tlc("Error: need to specify the full qualified file.".into())
                })?;
                let v = PathBuf::from(v);
                // created only once the command passes its checks, so a refused one leaves it
                user = Some(match user.take() {
                    None => tool::UserFiles {
                        earlier: Vec::new(),
                        last: v,
                    },
                    Some(tool::UserFiles { mut earlier, last }) => {
                        earlier.push(last);
                        tool::UserFiles { earlier, last: v }
                    }
                });
            }
            "-metadir" => metadir = Some(PathBuf::from(value("-metadir")?)),
            "-tool" => tool = true,
            "-noGenerateSpecTE" | "-noGenerateSpecTEBin" => opts.generate_spec_te = false,
            flag if flag.eq_ignore_ascii_case("-noTE") || flag.eq_ignore_ascii_case("-noTEBin") => {
                opts.generate_spec_te = false;
            }
            "-nowarning" => opts.after_assigned = AfterAssigned::Walk,
            // what every check does, so there is nothing to record
            "--sound-symmetry-liveness" => {}
            "--cpu-backend" => {
                let v = value("--cpu-backend")?;
                let named = request::Cpu::parse(&format!("--cpu-backend {v}"), &v);
                cpu = Some(named.map_err(|unknown| match unknown {
                    request::UnknownCpu::Removed(why) => ArgError::Tlc(why),
                    request::UnknownCpu::Never => {
                        bad("--cpu-backend", &v, format!("invalid variant: {v}"))
                    }
                })?);
            }
            "--max-code-mb" => {
                max_code_mb = Some(limit("--max-code-mb", &value("--max-code-mb")?)?)
            }
            "--max-temps" => max_temps = Some(limit("--max-temps", &value("--max-temps")?)?),
            "-difftrace" => dumps.diff_trace = true,
            "-view" => view = true,
            "-coverage" => {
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
                dumps.coverage = true;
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

                dumps.state = Some(match file {
                    Some(file) => dot_dump(&first, &file)?,
                    None => StateDump {
                        path: absolute(with_extension(&first, ".dump")),
                        format: DumpFormat::States,
                    },
                });
            }
            // TLC reads this option's name in any case
            flag if flag.eq_ignore_ascii_case("-postCondition") => {
                let v = args.next().ok_or_else(|| {
                    ArgError::Tlc("Error: Module!Operator for postCondition required.".into())
                })?;

                dumps
                    .command
                    .push(postcondition(&v).map_err(ArgError::Tlc)?);
            }
            // TLC reads this option's name in any case
            flag if flag.eq_ignore_ascii_case("-dumpTrace") => {
                let format = value("-dumpTrace")?;
                let file = value("-dumpTrace")?;

                // TLC reads the format's name in any case
                let format = match format.to_ascii_lowercase().as_str() {
                    "json" => TraceFormat::Json,
                    // the module takes the path as given without its first `.tla`, even when
                    // that is no module name
                    "tla" => TraceFormat::Tla {
                        module: file.replacen(".tla", "", 1),
                    },
                    _ => return Err(unsupported(&format!("-dumpTrace {format}"))),
                };
                let dump = TraceDump {
                    format,
                    path: file,
                    announce: true,
                };
                // TLC holds a format's file in one CONSTANT, which its last -dumpTrace sets,
                // and writes it once for each of them
                let same = |d: &TraceDump| discriminant(&d.format) == discriminant(&dump.format);
                for earlier in &mut dumps.command {
                    if earlier.trace_dump().is_some_and(same) {
                        *earlier = CommandCheck::TraceDump(dump.clone());
                    }
                }
                dumps.command.push(CommandCheck::TraceDump(dump));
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
                    warnings.push((name.to_string(), why));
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
    if let Some(with) = search.flag() {
        // TLC writes no counterexample file under -dfid
        if matches!(search, Search::Dfid(_)) && dumps.traces().next().is_some() {
            dumps.drop_traces();
            warnings.push((
                "-dumpTrace".into(),
                "TLC writes no counterexample file under -dfid",
            ));
        }
        if matches!(search, Search::Dfid(_)) && !dumps.command.is_empty() {
            warnings.push((
                "-postCondition".into(),
                "TLC checks no postcondition under -dfid",
            ));
        }
        for (given, flag) in [
            (dumps.state.is_some(), "-dump"),
            (dumps.coverage, "-coverage"),
        ] {
            if given {
                return Err(ArgError::Conflict { flag, with });
            }
        }
        // TLC prints these states by the VIEW too
        if view {
            return Err(ArgError::Conflict {
                flag: "-view",
                with,
            });
        }
    }
    if view {
        // TLC writes the VIEW of each state to the dump
        if dumps.state.is_some() {
            return Err(ArgError::Conflict {
                flag: "-view",
                with: "-dump",
            });
        }
        // the interpreter gives the rows, diffed where TLC diffs the states' variables
        opts.view_trace = Some(ViewTraceOption {
            diff: std::mem::take(&mut dumps.diff_trace),
        });
    }
    let saved = features.checkpoint_interval.is_some() || features.recover.is_some();
    if let Some(flag) = dumps.graph_flag().filter(|_| saved) {
        return Err(ArgError::Conflict {
            flag: match flag {
                "--coverage" => "-coverage",
                _ => "-dump",
            },
            with: match features.recover {
                Some(_) => "-recover",
                None => "-checkpoint",
            },
        });
    }
    let spec = spec.ok_or(ArgError::NoSpec)?;
    // TLC takes the module's name with or without its extension
    let spec = if spec.ends_with(".tla") {
        PathBuf::from(spec)
    } else {
        PathBuf::from(format!("{spec}.tla"))
    };
    opts.seed = seed.map(|n| n as u64);
    let mode = match search {
        Search::Bfs => Mode::Bfs,
        Search::Continue => Mode::Continue,
        Search::Dfid(n) => Mode::Dfid(n),
        Search::Simulate(options) => walk(false, options, depth, aril, &opts)?,
        Search::Generate(options) => walk(true, options, depth, aril, &opts)?,
    };
    opts.continue_search = matches!(mode, Mode::Continue);
    opts.continue_policy = warpspec_abi::check_order::ContinueExitPolicy::TlcLastRaise;
    opts.walk = match &mode {
        Mode::Walk(walk) if walk.generate => Some(WalkKind::Generate),
        Mode::Walk(_) => Some(WalkKind::Simulate),
        Mode::Bfs | Mode::Continue | Mode::Dfid(_) => None,
    };
    if opts.walk.is_none() {
        for (given, flag) in [(depth.is_some(), "-depth"), (aril.is_some(), "-aril")] {
            if given {
                warnings.push((flag.into(), "it applies only to -simulate and -generate"));
            }
        }
    }
    if features.checkpoint_interval.is_some() {
        features.checkpoint = Some(metadir.unwrap_or_else(|| "states".into()));
    }
    let spec = path.find(&spec);
    opts.tool_messages = tool;
    opts.generate_spec_te &= !tool
        && !opts.continue_search
        && !spec
            .file_name()
            .is_some_and(|n| n.to_string_lossy().contains("_TTrace"));
    let cfg = config.map_or_else(|| spec.with_extension("cfg"), |c| config_path(&c, &spec));
    let env = |key: &str| std::env::var_os(key);
    let log = |path: &PathBuf| ("-userFile".to_owned(), OutputPath::File(path.clone()));
    let walks = match &mode {
        Mode::Walk(walk) => walk.file.clone(),
        Mode::Bfs | Mode::Continue | Mode::Dfid(_) => None,
    };
    let walks = walks.map(|prefix| ("-simulate file=".into(), OutputPath::Numbered(prefix)));
    let logs = user
        .iter()
        .flat_map(|files| files.earlier.iter().chain([&files.last]));
    let outputs = dumps.outputs(Command::Tlc).into_iter();
    opts.outputs = Outputs::new(outputs.chain(logs.map(log)).chain(walks))
        .map_err(|clash| ArgError::Tlc(format!("{clash}; TLC would write one over the other")))?;
    let cpu_choice = request::CpuChoice::of_tlc(cpu);
    let cpu = request::cpu_backend(cpu, &env).map_err(ArgError::Tlc)?;
    let mut settings = request::settings::Settings::read(&env);
    // what only the CPU writes or orders as TLC does, so no GPU is looked for
    let on_cpu = match &mode {
        Mode::Dfid(_) => true,
        Mode::Walk(walk) => walk.generate || walk.file.is_some(),
        Mode::Bfs | Mode::Continue => dumps.state.is_some() || dumps.coverage,
    };
    let storage = Storage {
        table: Table::Growing,
        spill: None,
<<<<<<< HEAD
        live_spill_ram: request::settings::LiveSpillRam::read(&env, &mut settings.notes),
||||||| 3e86a7b80
        live_spill_ram: request::live_spill_ram(&env).map_err(ArgError::Tlc)?,
=======
        live_spill_ram: request::live_spill_ram(&env).map_err(ArgError::Tlc)?,
        cache_dir: None,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    };
    let cache = request::Cache::parse(None, None, false, &env, &mut settings.notes)
        .map_err(ArgError::Tlc)?;
    let compile = request::tlc_options(max_code_mb, max_temps).map_err(ArgError::Tlc)?;
    let backend = if on_cpu {
        Backend::Cpu(cpu)
    } else {
        let granted = request::settings::installs_nvrtc(&env, &mut settings.notes);
        Backend::Automatic {
            cpu,
            cuda: Cuda {
                compiler: request::settings::cuda_backend(&env, &mut settings.notes),
                device: None,
                install: nvrtc::Policy::of(granted, !tool),
            },
        }
    };
    let (backend, race_policy) = RacePolicy::resolve(
        &Asked {
            backend,
            mode: &mode,
            storage: &storage,
            compile: &compile,
            features: &features,
            dumps: &dumps,
        },
        request::settings::read_race_policy(&env).map_err(|e| ArgError::Tlc(e.to_string()))?,
        settings.tier0,
    )
    .map_err(ArgError::Tlc)?;
    let request = Request {
        spec,
        cfg,
        mode,
        storage,
        backend,
        race_policy,
        cpu_choice,
        effects: Effects {
            output: Output::new(false, true),
            no_trace: false,
            cache,
        },
        options: opts,
        compile,
        features,
        dumps,
        settings,
    };
    Ok(Invocation {
        request,
        tool,
        user,
        warnings,
    })
}

fn walk(
    generate: bool,
    options: Option<String>,
    depth: Option<Depth>,
    aril: Option<i64>,
    opts: &Options,
) -> Result<Mode, ArgError> {
    let (mut traces, mut sim_file) = (None, None);
    let sim_flag = if generate { "-generate" } else { "-simulate" };
    if let Some(options) = options {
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
                            "warpspec's -simulate takes only num=N, file=PREFIX, and stats=off"
                        },
                    });
                }
            }
        }
    }
    let unbounded_traces = traces.is_none_or(|n| n == i64::MAX);
    if sim_file.is_some() && unbounded_traces {
        return Err(ArgError::Tlc(
            "You need to specify a 'num' argument when using the 'file' argument.".into(),
        ));
    }
    let per_worker = traces.unwrap_or(i64::MAX);
    Ok(Mode::Walk(Walk {
        generate,
        file: sim_file,
        // TLC's Simulator stores Long.MAX_VALUE * workers and narrows it to Java int in createConfig
        configured_traces: Some(per_worker.wrapping_mul(i64::from(opts.workers))),
        traces: if unbounded_traces {
            u64::MAX
        } else {
            (per_worker.max(1) as u64)
                .checked_mul(u64::from(opts.workers))
                .ok_or_else(|| unsupported("simulation trace count"))?
        },
        depth: depth.unwrap_or(Depth::Steps(100)),
        seed: opts
            .seed
            .map_or(Seed::Random, |seed| Seed::Fixed { seed, replay: None }),
        aril: if opts.seed.is_some() {
            aril.unwrap_or_default().max(0)
        } else {
            0
        },
    }))
}

fn unsupported(flag: &str) -> ArgError {
    ArgError::Unsupported {
        flag: flag.into(),
        why: "not available with this search engine",
    }
}

/// The check `-postCondition` names, or TLC's message for a value it rejects
fn postcondition(value: &str) -> Result<CommandCheck, String> {
    // TLC splits with Java's `split`, which drops the empty parts at the end
    let parts: Vec<&str> = value.trim_end_matches('!').split('!').collect();
    let &[module, operator] = parts.as_slice() else {
        return Err(format!(
            "Module!Operator for postCondition required. Encountered: {value}"
        ));
    };

    if module.is_empty() {
        return Err(format!(
            "Module name for postCondition required. Encountered: {value}"
        ));
    }

    for (part, name) in [("Module", module), ("Operator", operator)] {
        if name.contains('.') {
            return Err(format!(
                "{part} name for postCondition must not contain a dot. Encountered: {name}"
            ));
        }
    }

    Ok(CommandCheck::Postcondition {
        module: module.into(),
        operator: operator.into(),
    })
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
    Ok(StateDump {
        path: absolute(with_extension(file, ".dot")),
        format: DumpFormat::Dot {
            labels: options.contains("actionlabels"),
            colorize: options.contains("colorize"),
        },
    })
}

/// `file` ending in `ext`, added when it lacks it, as TLC names its dumps
fn with_extension(file: &str, ext: &str) -> PathBuf {
    match file.ends_with(ext) {
        true => PathBuf::from(file),
        false => PathBuf::from(format!("{file}{ext}")),
    }
}

/// TLC's `-maxSetSize`, which TLC reads as a Java `int` and accepts only when positive, so a
/// count past `2147483647` stops the run as TLC's does rather than lift TLC's own limit
fn max_set_size(text: &str) -> Result<NonZeroU32, String> {
    let n: i32 = text
        .parse()
        .map_err(|_| format!("An integer for maxSetSize required. But encountered {text}"))?;
    u32::try_from(n)
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or_else(|| {
            format!(
                "Value in interval [0, 2147483647] for maxSetSize required. But encountered {n}"
            )
        })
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
fn workers(v: &str) -> Result<u32, ArgError> {
    if v == "auto" {
        return std::thread::available_parallelism()
            .map_err(|e| ArgError::Tlc(e.to_string()))
            .and_then(|n| u32::try_from(n.get()).map_err(|_| unsupported("-workers auto")));
    }
    let n: i32 = v.parse().map_err(|_| {
        ArgError::Tlc(format!(
            "worker number or 'auto' required. But encountered {v}"
        ))
    })?;
    u32::try_from(n)
        .ok()
        .filter(|n| *n > 0)
        .ok_or_else(|| ArgError::Tlc("at least one worker required.".into()))
}

/// `-simulate num=N` / `-generate num=N` as a Java long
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
fn sim_depth(v: &str) -> Result<Depth, ArgError> {
    let n: i32 = v.parse().map_err(|_| {
        ArgError::Tlc(format!(
            "An integer for trace length required. But encountered {v}"
        ))
    })?;
    if n == -1 || n == i32::MAX {
        return Ok(Depth::Unlimited);
    }
    u32::try_from(n)
        .ok()
        .filter(|&n| n > 0)
        .map(Depth::Steps)
        .ok_or_else(|| {
            bad(
                "-depth",
                v,
                "warpspec walks a positive number of steps, or -1 for unbounded".into(),
            )
        })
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

/// Run a native or Java TLC invocation with the same report publisher
pub fn main(args: &[OsString], path: &ModulePath, jvm: &JvmProperties) -> ExitCode {
    let Invocation {
        request,
        tool,
        user,
        warnings,
    } = match parse(args, path, jvm) {
        Ok(inv) => inv,
        Err(ArgError::Help) => {
            println!("{HELP}");
            return ExitCode::SUCCESS;
        }
        Err(e) => return tool::bad_command(args.iter().any(|a| a == "-tool"), &e),
    };
    let mut output = crate::report::Output::new(&request);
    output.tlc = Some(Arc::new(tool::Printer::new(tool, user, &request, warnings)));
    crate::dispatch::check_with_output(request, output)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn printer() -> tool::Printer {
        tool::Printer::new(true, None, &request(&["-tool", "M"]), vec![])
    }

    fn request(args: &[&str]) -> Request {
        let args = args.iter().map(OsString::from).collect::<Vec<_>>();
        parse(&args, &ModulePath::default(), &JvmProperties::default())
            .unwrap()
            .request
    }

    #[test]
    fn generator_limits_use_the_shared_units_and_defaults() {
        use std::num::NonZeroU64;
        use warpspec_gen::pipeline::types::GenerationLimit;

        let r = request(&["--max-code-mb", "3", "--max-temps", "0", "S"]);
        assert_eq!(r.compile.max_code_bytes, NonZeroU64::new(3 << 20));
        assert_eq!(r.compile.max_temps, None);
        assert_eq!(
            request(&["S"]).compile.max_temps,
            Some(GenerationLimit::Automatic(
                NonZeroU64::new(4_000_000).unwrap()
            ))
        );
    }

    /// `-noGenerateSpecTE` and its three other names, of which TLC reads the short two in any
    /// case, take no value and only turn off the module TLC loads to write a trace
    #[test]
    fn every_name_of_no_spec_te_is_read() {
        assert!(request(&["S"]).options.generate_spec_te);
        for flag in [
            "-noGenerateSpecTE",
            "-noGenerateSpecTEBin",
            "-noTE",
            "-noTEBin",
            "-note",
            "-NOTEBIN",
        ] {
            let r = request(&[flag, "S"]);
            assert!(!r.options.generate_spec_te, "{flag}");
            assert_eq!(r.spec, request(&["S"]).spec, "{flag}");
        }
        let long = ["-nogeneratespecte", "S"].map(OsString::from);
        let refused = parse(&long, &ModulePath::default(), &JvmProperties::default());
        assert!(matches!(refused, Err(ArgError::Unknown(f)) if f == "-nogeneratespecte"));
    }

    /// A GPU may take what it can answer as TLC does, which leaves out the depth-first search,
    /// the files of every state or behavior, the coverage counts and `-generate`
    #[test]
    fn a_gpu_may_take_the_plain_search_and_walks() {
        let gpu_may = |args: &[&str]| match request(args).backend {
            Backend::Automatic { .. } => true,
            Backend::Cpu(_) => false,
            Backend::Gpu { .. } => panic!("{args:?} requires a GPU"),
        };
        for args in [
            &["S"][..],
            &["-workers", "4", "S"],
            &["-simulate", "S"],
            &["-simulate", "num=3", "S"],
        ] {
            assert!(gpu_may(args), "{args:?}");
        }
        for args in [
            &["-dfid", "3", "S"][..],
            &["-dump", "states", "S"],
            &["-coverage", "1", "S"],
            &["-generate", "S"],
            &["-simulate", "num=3,file=walk", "S"],
        ] {
            assert!(!gpu_may(args), "{args:?}");
        }
    }

    #[test]
    fn resolves_worker_seed_and_depth_before_dispatch() {
        let r = request(&[
            "-workers",
            "2",
            "-simulate",
            "num=4",
            "-depth",
            "-1",
            "-seed",
            "-1",
            "-aril",
            "3",
            "-fp",
            "130",
            "-maxSetSize",
            "17",
            "-nowarning",
            "-noTEBin",
            "S",
        ]);
        assert_eq!(
            r.mode,
            Mode::Walk(Walk {
                generate: false,
                traces: 8,
                depth: Depth::Unlimited,
                seed: Seed::Fixed {
                    seed: u64::MAX,
                    replay: None
                },
                aril: 3,
                file: None,
                configured_traces: Some(8),
            })
        );
        assert_eq!(r.options.seed, Some(u64::MAX));
        assert_eq!(r.options.fp, Some(130));
        assert_eq!(r.options.max_set_size, 17);
        assert_eq!(r.options.after_assigned, AfterAssigned::Walk);
        assert!(!r.options.generate_spec_te);
        assert_eq!(r.options.integers, warpspec_interp::IntegerPolicy::Tlc32);
    }

    fn refused(args: &[&str]) -> ArgError {
        let os = args.iter().map(OsString::from).collect::<Vec<_>>();
        match parse(&os, &ModulePath::default(), &JvmProperties::default()) {
            Ok(_) => panic!("{args:?} is accepted"),
            Err(why) => why,
        }
    }

    /// The options a command line gives that are ignored, in its order
    fn ignored(args: &[&str]) -> Vec<String> {
        let os = args.iter().map(OsString::from).collect::<Vec<_>>();
        let parsed = parse(&os, &ModulePath::default(), &JvmProperties::default());
        let warnings = parsed.unwrap_or_else(|e| panic!("{args:?}: {e}")).warnings;
        warnings.into_iter().map(|(flag, _)| flag).collect()
    }

    fn walk_of(args: &[&str]) -> Walk {
        match request(args).mode {
            Mode::Walk(walk) => walk,
            other => panic!("{args:?}: {other:?}"),
        }
    }

    /// TLC adds the extension a dump's file lacks, reads a format only from an argument that
    /// starts with `dot` and that another one follows, and its options in any case
    #[test]
    fn dumps_take_tlcs_formats_and_extensions() {
        let dot = |labels, colorize| DumpFormat::Dot { labels, colorize };
        for (args, name, format) in [
            (
                &["-dump", "states", "S"][..],
                "states.dump",
                DumpFormat::States,
            ),
            (&["-dump", "s.dump", "S"], "s.dump", DumpFormat::States),
            (
                &["S", "-dump", "dotfile"],
                "dotfile.dump",
                DumpFormat::States,
            ),
            (&["-dump", "dot", "g.dot", "S"], "g.dot", dot(false, false)),
            (
                &["-dump", "dot,colorize", "g", "S"],
                "g.dot",
                dot(false, true),
            ),
            (
                &["-dump", "dot,Colorize,ActionLabels", "g", "S"],
                "g.dot",
                dot(true, true),
            ),
        ] {
            let r = request(args);
            let dump = r.dumps.state.expect("a dump");
            assert_eq!(dump.path, absolute(name.into()), "{args:?}");
            assert_eq!(dump.format, format, "{args:?}");
        }
    }

    /// The trace files and what a walk alone reads, where the search asked for does not use them
    #[test]
    fn options_a_search_does_not_use_are_named() {
        let dump = [
            "-dumptrace",
            "JSON",
            "t.json",
            "-dumpTrace",
            "tla",
            "t.tla",
            "S",
        ];
        let traces = |search: &[&str]| {
            let args = [search, &dump].concat();
            let r = request(&args);
            let paths = r.dumps.traces().map(|t| t.path.clone()).collect::<Vec<_>>();
            (paths, ignored(&args))
        };
        let both = vec!["t.json".to_string(), "t.tla".into()];
        assert_eq!(traces(&[]), (both.clone(), vec![]));
        assert_eq!(traces(&["-continue"]), (both, vec![]));
        assert_eq!(traces(&["-dfid", "3"]), (vec![], vec!["-dumpTrace".into()]));

        let deep = ["-depth", "5", "-seed", "-1", "-dfid", "6", "S"];
        assert_eq!(ignored(&deep), ["-depth"]);
        assert_eq!(request(&deep).mode, Mode::Dfid(NonZeroU32::new(6).unwrap()));
        assert_eq!(request(&deep).options.seed, Some(u64::MAX));
        let none = request(&["-checkpoint", "0", "S"]).features;
        assert_eq!((none.checkpoint, none.checkpoint_interval), (None, None));
        let asked = [
            "-config",
            "M.cfg",
            "-deadlock",
            "-cleanup",
            "-fpmem",
            "0.5",
            "S",
        ];
        assert_eq!(ignored(&asked), ["-cleanup", "-fpmem"]);
        assert!(request(&asked).options.no_deadlock);
    }

    /// What a walk takes from `num`, `-workers`, `-depth`, `-seed` and `-aril`: each worker walks
    /// `num` behaviors and at least one, and TLC reads `-aril` only beside `-seed`, a negative
    /// one as 0
    #[test]
    fn walks_take_tlcs_counts() {
        let flag = ["-simulate", "-generate"];
        for (generate, flag) in [false, true].into_iter().zip(flag) {
            let counts = |workers: &str, num: &str| {
                let walk = walk_of(&["-workers", workers, flag, num, "S"]);
                assert_eq!(walk.generate, generate);
                (walk.traces, walk.configured_traces)
            };
            assert_eq!(counts("3", "num=2"), (6, Some(6)), "{flag}");
            assert_eq!(counts("2", "num=0"), (2, Some(0)), "{flag}");
            assert_eq!(counts("2", "num=-3"), (2, Some(-6)), "{flag}");
            // the argument after a bare option is the spec
            let bare = walk_of(&[flag, "S"]);
            assert_eq!((bare.traces, bare.depth), (u64::MAX, Depth::Steps(100)));

            let full = [
                "-workers",
                "2",
                flag,
                "num=4,file=out,stats=off",
                "-depth",
                "-1",
                "-seed",
                "11",
                "-aril",
                "5",
                "S",
            ];
            assert!(ignored(&full).is_empty(), "{flag}");
            let walk = walk_of(&full);
            assert_eq!((walk.traces, walk.aril), (8, 5), "{flag}");
            assert_eq!(walk.depth, Depth::Unlimited, "{flag}");
            assert_eq!(walk.file, Some(absolute("out".into())), "{flag}");
            for (given, aril) in [
                (&["-aril", "7"][..], 0),
                (&["-seed", "9", "-aril", "-5"], 0),
            ] {
                let walk = walk_of(&[&[flag, "num=1"], given, &["S"]].concat());
                assert_eq!(walk.aril, aril, "{flag} {given:?}");
            }

            let stats = "warpspec does not write simulation action-flow statistics";
            for value in ["stats=basic", "stats=full"] {
                let why = ArgError::Unsupported {
                    flag: format!("{flag} {value}"),
                    why: stats,
                };
                assert_eq!(refused(&[flag, &format!("num=1,{value}"), "S"]), why);
            }
            let unknown = refused(&[flag, "unknown=t,num=3", "S"]);
            assert!(
                matches!(&unknown, ArgError::Unsupported { flag: f, .. } if *f == format!("{flag} unknown=t")),
                "{unknown:?}"
            );
            let unnamed = refused(&[flag, "file=only", "S"]);
            assert!(
                matches!(&unnamed, ArgError::Tlc(m) if m.contains("specify a 'num' argument")),
                "{unnamed:?}"
            );
        }
    }

    #[test]
    fn refuses_by_name_what_it_cannot_run() {
        let conflict = |flag, with| ArgError::Conflict { flag, with };
        let unsupported = |flag: &str, why| ArgError::Unsupported {
            flag: flag.into(),
            why,
        };
        for (args, why) in [
            (&["-bogus", "S"][..], ArgError::Unknown("-bogus".into())),
            (
                &["-dumpTrace", "tlcplain", "t", "S"],
                unsupported(
                    "-dumpTrace tlcplain",
                    "not available with this search engine",
                ),
            ),
            (
                &["-dump", "dot,constrained", "g", "S"],
                unsupported(
                    "-dump dot,constrained",
                    "warpspec does not write the states the CONSTRAINT prunes",
                ),
            ),
            (
                &["-coverage", "1", "-simulate", "S"],
                conflict("-coverage", "-simulate"),
            ),
            (
                &["-coverage", "1", "-generate", "S"],
                conflict("-coverage", "-generate"),
            ),
            (
                &["-dump", "d", "-continue", "S"],
                conflict("-dump", "-continue"),
            ),
            (
                &["-simulate", "-continue", "S"],
                conflict("-simulate", "-continue"),
            ),
            (
                &["-generate", "-continue", "S"],
                conflict("-generate", "-continue"),
            ),
            (
                &["-generate", "num=1", "-simulate", "num=1", "S"],
                conflict("-generate", "-simulate"),
            ),
            (&["-workers"], ArgError::MissingValue("-workers".into())),
            (&[], ArgError::NoSpec),
            (&["A", "B"], ArgError::TwoSpecs("A".into(), "B".into())),
            (&["-help"], ArgError::Help),
        ] {
            assert_eq!(refused(args), why, "{args:?}");
        }
    }

    /// The edges of what TLC accepts for each number, those of ignored options included, which
    /// TLC parses too. `-coverage` takes every Java int, where TLC 2026.11.28 stops on an
    /// interval whose milliseconds overflow one
    #[test]
    fn bounds_numbers_as_tlc() {
        for (flag, value) in [
            ("-fpbits", "0"),
            ("-fpbits", "30"),
            ("-aril", "-1"),
            ("-aril", "2147483648"),
            ("-fpmem", "0"),
            ("-fpmem", "1.5"),
        ] {
            assert_eq!(ignored(&[flag, value, "S"]), [flag], "{value}");
        }
        for value in [1, 2147483647] {
            let r = request(&["-maxSetSize", &value.to_string(), "S"]);
            assert_eq!(r.options.max_set_size, value);
        }
        assert_eq!(request(&["S"]).options.fp, None);
        for value in [0, 130] {
            let r = request(&["-fp", &value.to_string(), "S"]);
            assert_eq!(r.options.fp, Some(value));
        }
        for value in ["0", "2147483647"] {
            assert!(
                request(&["-coverage", value, "S"]).dumps.coverage,
                "{value}"
            );
        }
        assert_eq!(
            request(&["-workers", "+2147483647", "S"]).options.workers,
            2147483647
        );
        for (flag, value) in [
            ("-fpbits", "-1"),
            ("-fpbits", "31"),
            ("-coverage", "-1"),
            ("-coverage", "2147483648"),
            ("-fp", "131"),
            ("-fp", "-1"),
            ("-aril", "9223372036854775808"),
            ("-fpmem", "NaN"),
            ("-fpmem", "inf"),
            ("-fpmem", "-0.5"),
            ("--max-code-mb", "-1"),
        ] {
            let bad = refused(&[flag, value, "S"]);
            assert!(
                matches!(&bad, ArgError::BadValue { flag: f, value: v, .. } if f == flag && v == value),
                "{bad:?}"
            );
        }
        for (flag, value, said) in [
            ("-workers", "-1", "at least one worker required."),
            (
                "-workers",
                "zero",
                "worker number or 'auto' required. But encountered zero",
            ),
            (
                "-maxSetSize",
                "0",
                "Value in interval [0, 2147483647] for maxSetSize required. But encountered 0",
            ),
            (
                "-maxSetSize",
                "2147483648",
                "An integer for maxSetSize required. But encountered 2147483648",
            ),
        ] {
            assert_eq!(refused(&[flag, value, "S"]), ArgError::Tlc(said.into()));
        }
    }

    #[test]
    fn refuses_what_it_cannot_run_by_name() {
        let unsupported = |flag: &str, why| ArgError::Unsupported {
            flag: flag.into(),
            why,
        };
        let conflict = |flag, with| ArgError::Conflict { flag, with };
        for (args, want) in [
            (
                &["-dumpTrace", "tlcplain", "t", "S"][..],
                unsupported(
                    "-dumpTrace tlcplain",
                    "not available with this search engine",
                ),
            ),
            (
                &["-dump", "dot,constrained", "g", "S"],
                unsupported(
                    "-dump dot,constrained",
                    "warpspec does not write the states the CONSTRAINT prunes",
                ),
            ),
            (
                &["-simulate", "unknown=t,num=3", "S"],
                unsupported(
                    "-simulate unknown=t",
                    "warpspec's -simulate takes only num=N, file=PREFIX, and stats=off",
                ),
            ),
            (
                &["-coverage", "1", "-simulate", "S"],
                conflict("-coverage", "-simulate"),
            ),
            (
                &["-dump", "d", "-continue", "S"],
                conflict("-dump", "-continue"),
            ),
            (
                &["-simulate", "-continue", "S"],
                conflict("-simulate", "-continue"),
            ),
            (&["-bogus", "S"], ArgError::Unknown("-bogus".into())),
            (&["-workers"], ArgError::MissingValue("-workers".into())),
            (&[], ArgError::NoSpec),
            (&["A", "B"], ArgError::TwoSpecs("A".into(), "B".into())),
            (&["-help"], ArgError::Help),
            // TLC's own words for a count it does not take
            (
                &["-workers", "zero", "S"],
                ArgError::Tlc("worker number or 'auto' required. But encountered zero".into()),
            ),
            (
                &["-workers", "-1", "S"],
                ArgError::Tlc("at least one worker required.".into()),
            ),
        ] {
            assert_eq!(refused(args), want, "{args:?}");
        }
        let largest = request(&["-workers", "+2147483647", "S"]);
        assert_eq!(largest.options.workers, 2_147_483_647);
    }

    #[test]
    fn bounds_the_numbers_of_ignored_options_as_tlc() {
        // the edges of what TLC 2026.12.01 accepts for each option
        for (flag, v) in [
            ("-fpbits", "0"),
            ("-fpbits", "30"),
            ("-fpmem", "0"),
            ("-fpmem", "1.5"),
        ] {
            let args = [flag, v, "S"].map(OsString::from);
            let inv = parse(&args, &ModulePath::default(), &JvmProperties::default())
                .unwrap_or_else(|e| panic!("{flag} {v}: {e}"));
            assert_eq!(inv.warnings[0].0, flag);
        }
        for v in ["-1", "2147483648"] {
            assert_eq!(
                request(&["-aril", v, "S"]).mode,
                Mode::Bfs,
                "-aril {v} applies only to a walk"
            );
        }
        for v in [1, 2_147_483_647] {
            let r = request(&["-maxSetSize", &v.to_string(), "S"]);
            assert_eq!(r.options.max_set_size, v);
        }
        for v in [0, 130] {
            assert_eq!(request(&["-fp", &v.to_string(), "S"]).options.fp, Some(v));
        }
        assert_eq!(request(&["S"]).options.fp, None);
        for v in ["0", "2147483647"] {
            assert!(request(&["-coverage", v, "S"]).dumps.coverage, "{v}");
        }
        for (flag, v) in [
            ("-fpbits", "-1"),
            ("-fpbits", "31"),
            ("-coverage", "-1"),
            ("-coverage", "2147483648"),
            ("-fp", "131"),
            ("-fp", "-1"),
            ("-aril", "9223372036854775808"),
            ("-fpmem", "NaN"),
            ("-fpmem", "inf"),
            ("-fpmem", "-0.5"),
        ] {
            let bad = refused(&[flag, v, "S"]);
            assert!(
                matches!(&bad, ArgError::BadValue { flag: f, value, .. } if f == flag && value == v),
                "{bad:?}"
            );
        }
        for v in ["0", "2147483648"] {
            let ArgError::Tlc(text) = refused(&["-maxSetSize", v, "S"]) else {
                panic!("-maxSetSize {v}");
            };
            assert!(text.ends_with(&format!("But encountered {v}")), "{text}");
        }
    }

    #[test]
    fn parses_generate_options_and_conflicts() {
        let Mode::Walk(bare) = request(&["-generate", "S"]).mode else {
            panic!("-generate walks");
        };
        assert!(bare.generate);
        assert_eq!(bare.traces, u64::MAX);
        assert_eq!(bare.configured_traces, Some(i64::MAX));

        let full = request(&[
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
        ]);
        let Mode::Walk(walk) = full.mode else {
            panic!("-generate walks");
        };
        assert!(walk.file.as_ref().is_some_and(|p| p.ends_with("gen_out")));
        assert_eq!(
            walk,
            Walk {
                generate: true,
                file: walk.file.clone(),
                traces: 8,
                configured_traces: Some(8),
                depth: Depth::Unlimited,
                seed: Seed::Fixed {
                    seed: 11,
                    replay: None
                },
                aril: 5,
            }
        );

        let statistics = |flag: &str| ArgError::Unsupported {
            flag: flag.into(),
            why: "warpspec does not write simulation action-flow statistics",
        };
        let conflict = |flag, with| ArgError::Conflict { flag, with };
        for (args, want) in [
            (
                &["-generate", "num=1", "-simulate", "num=1", "S"][..],
                conflict("-generate", "-simulate"),
            ),
            (
                &["-generate", "-continue", "S"],
                conflict("-generate", "-continue"),
            ),
            (
                &["-coverage", "1", "-generate", "S"],
                conflict("-coverage", "-generate"),
            ),
            (
                &["-generate", "num=1,stats=basic", "S"],
                statistics("-generate stats=basic"),
            ),
            (
                &["-generate", "num=1,stats=full", "S"],
                statistics("-generate stats=full"),
            ),
            (
                &["-generate", "file=only_file", "S"],
                ArgError::Tlc(
                    "You need to specify a 'num' argument when using the 'file' argument.".into(),
                ),
            ),
        ] {
            assert_eq!(refused(args), want, "{args:?}");
        }
    }

    #[test]
    fn carries_checkpoint_paths_and_seconds_into_preflight() {
        let r = request(&[
            "-workers",
            "auto",
            "-checkpoint",
            "2",
            "-metadir",
            "snapshot",
            "-recover",
            "old",
            "-config",
            "CounterInvariant",
            "tests/specs/tlc/Counter",
        ]);
        assert_eq!(
            r.options.workers as usize,
            std::thread::available_parallelism().unwrap().get()
        );
        assert_eq!(r.cfg, Path::new("tests/specs/tlc/CounterInvariant.cfg"));
        assert_eq!(r.features.checkpoint_interval, Some(120));
        assert_eq!(
            r.features.checkpoint.as_deref(),
            Some(Path::new("snapshot"))
        );
        assert_eq!(r.features.recover.as_deref(), Some(Path::new("old")));
    }

    #[test]
    fn unbounded_simulation_traces_do_not_overflow_multi_worker_counts() {
        for args in [
            &["-workers", "3", "-simulate", "-depth", "5", "S"][..],
            &[
                "-workers",
                "3",
                "-simulate",
                "num=9223372036854775807",
                "-depth",
                "5",
                "S",
            ][..],
        ] {
            let r = request(args);
            assert_eq!(
                r.mode,
                Mode::Walk(Walk {
                    generate: false,
                    traces: u64::MAX,
                    depth: Depth::Steps(5),
                    seed: Seed::Random,
                    aril: 0,
                    file: None,
                    configured_traces: Some(i64::MAX.wrapping_mul(3)),
                })
            );
            assert_eq!(i64::MAX.wrapping_mul(3) as i32, -3);
        }
    }
}
